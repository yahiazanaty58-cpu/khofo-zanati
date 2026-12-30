// Single-process authoritative game server. Deploy with `node server.js`.
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');

const ROOT = __dirname;
const PORT = Number(process.env.PORT || 3000);
const rooms = new Map();
const sockets = new Set();
const mime = { '.html':'text/html; charset=utf-8', '.css':'text/css; charset=utf-8', '.js':'text/javascript; charset=utf-8', '.json':'application/json; charset=utf-8', '.webmanifest':'application/manifest+json; charset=utf-8', '.svg':'image/svg+xml' };

const definitions = [
  ['خدلك لفة',6,6,'survival'], ['هتحط هنا',4,null,'danger'],
  ['شقلبهالك',4,3,'trick'], ['را',4,4,'response'], ['اتقل سيكة',4,3,'turn'],
  ['سحرالك',4,5,'trick'], ['مومياء سوابق',4,3,'trick'], ['يا أنا يا أنت',4,4,'trick'],
  ['طريق السلامة',4,3,'turn'], ['كلك نظر يا خويا',4,1,'trick'],
  ['الدنيا أخد وعطا',4,.5,'pair'], ['فيها لخفيها',4,.5,'pair'], ['البس أنت',4,.5,'pair'], ['اقلب الترابيزة',4,.5,'pair']
];
const descriptions = {
 'خدلك لفة':'كارت نجاة من «هتحط هنا». بعد النجاة يتحرق.', 'هتحط هنا':'كارت خطر: استخدم «خدلك لفة» أو تخرج من الجولة.',
 'شقلبهالك':'اخلط كومة السحب.', 'را':'ألغِ تأثير كارت موجّه إليك قبل تنفيذه.', 'اتقل سيكة':'أنهِ دورك من غير سحب.',
 'سحرالك':'اطلب كارتًا محددًا من لاعب. إن لم يكن معه، تسحب كارتًا.', 'مومياء سوابق':'خذ كارتًا عشوائيًا من لاعب آخر.',
 'يا أنا يا أنت':'اسحب أنت ثم اللاعب. الأعلى قوة يأخذ الكارتين؛ التعادل لصاحب الدور.', 'طريق السلامة':'أنهِ دورك بلا سحب، واللاعب التالي يلعب دورين.',
 'كلك نظر يا خويا':'شاهد أول ثلاثة كروت من غير تغيير ترتيبها.', 'الدنيا أخد وعطا':'بزوج مطابق: بدّل أضعف كارت عندك بأقوى كارت عنده.',
 'فيها لخفيها':'بزوج مطابق: اكشف يده واحرق كارتًا تختاره.', 'البس أنت':'بزوج مطابق: أجبر لاعبًا على السحب فورًا.',
 'اقلب الترابيزة':'بزوج مطابق: رتّب أول خمسة كروت.'
};
const power = Object.fromEntries(definitions.map(([name,,p])=>[name,p]));
const pairNames = new Set(['الدنيا أخد وعطا','فيها لخفيها','البس أنت','اقلب الترابيزة']);
const alive = room => room.players.filter(p=>p.alive);
const playerBy = (room,id) => room.players.find(p=>p.id===id);
const shuffle = a => { for(let i=a.length-1;i>0;i--){const j=crypto.randomInt(i+1);[a[i],a[j]]=[a[j],a[i]];} return a; };
const card = name => ({id:crypto.randomUUID(),name,power:power[name] ?? null});
function send(ws,obj){ if(!ws||ws.destroyed||!ws.writable)return;const data=Buffer.from(JSON.stringify(obj));let head;if(data.length<126){head=Buffer.from([0x81,data.length]);}else if(data.length<65536){head=Buffer.alloc(4);head[0]=0x81;head[1]=126;head.writeUInt16BE(data.length,2);}else{head=Buffer.alloc(10);head[0]=0x81;head[1]=127;head.writeBigUInt64BE(BigInt(data.length),2);}ws.write(Buffer.concat([head,data])); }
function publicState(room,viewer){
 const you=playerBy(room,viewer);
 return {type:'state',room:{code:room.code,status:room.status,host:room.host,turn:room.turn,turnStep:room.turnStep,extraTurns:room.extraTurns||0,drawCount:room.deck.length,burnCount:room.burned.length,players:room.players.map(p=>({id:p.id,name:p.name,ready:p.ready,alive:p.alive,handCount:p.hand.length,connected:!!p.ws})),events:room.events.slice(-18),pending:room.pending?{by:room.pending.by,target:room.pending.target,cardName:room.pending.cardName}:null,winner:room.winner||null},you:you?{id:you.id,hand:you.hand,ready:you.ready}:null};
}
function broadcast(room){ for(const p of room.players) if(p.ws) send(p.ws,publicState(room,p.id)); }
function event(room,text){ room.events.push(text); if(room.events.length>40)room.events.shift(); }
function end(room,message){
 if(message)event(room,message);
 const living=alive(room); if(living.length<=1){room.status='finished';room.winner=living[0]?.id||null;event(room,living.length?`الفائز هو ${living[0].name}!`:'انتهت الجولة بلا فائز.');return true;} return false;
}
function makeDeck(playerCount){
 const regular=[]; for(const [name,qty] of definitions) if(name!=='خدلك لفة'&&name!=='هتحط هنا') for(let n=0;n<qty;n++)regular.push(card(name));
 shuffle(regular); const deck=[]; const playersDanger=playerCount-1;
 const hands=new Map();
 for(let n=0;n<playerCount;n++){const hand=[card('خدلك لفة')];for(let i=0;i<4;i++)hand.push(regular.pop());hands.set(n,hand);}
 // Each player receives one safety card; the extra copy remains in the draw pile.
 deck.push(...regular,card('خدلك لفة'));
 for(let i=0;i<playersDanger;i++)deck.push(card('هتحط هنا'));
 shuffle(deck);
 return {deck,hands};
}
function nextAlive(room,from,steps=1){let i=from;while(steps>0){i=(i+1)%room.players.length;if(room.players[i].alive)steps--;}return i;}
function nextTurn(room){if(room.status!=='playing')return;if(room.extraTurns>0&&room.players[room.turn]?.alive){room.extraTurns--;room.turnStep=0;return;}room.extraTurns=0;room.turn=nextAlive(room,room.turn);room.turnStep=0;if(room.extraTurnPlayer===room.players[room.turn]?.id){room.extraTurns=1;room.extraTurnPlayer=null;}}
function top(room){return room.deck.pop()||null;}
function drawTo(room,p,endsTurn=false){const c=top(room);if(!c){event(room,'كومة السحب خلصت.');return null;}if(c.name==='هتحط هنا'){const save=p.hand.findIndex(x=>x.name==='خدلك لفة');if(save>=0){const survival=p.hand.splice(save,1)[0];room.burned.push(survival);event(room,`${p.name} نجا بكارت «خدلك لفة».`);room.pendingDanger={player:p.id,card:c,endsTurn};return c;}p.alive=false;room.burned.push(c);event(room,`${p.name} خرج من الجولة بعد سحب «هتحط هنا».`);end(room);return c;}p.hand.push(c);return c;}
function finishDanger(room,p,at){const d=room.pendingDanger;if(!d||d.player!==p.id)return;room.pendingDanger=null;const index=Math.max(0,Math.min(room.deck.length,Number(at)||0));room.deck.splice(index,0,d.card);event(room,`${p.name} أعاد كارت الخطر إلى مكان سرّي في الكومة.`);}
function requireTurn(room,p){if(room.status!=='playing'||room.players[room.turn]?.id!==p.id)throw Error('مش دورك دلوقتي.');if(room.pending)throw Error('استنى لحد ما الرد يخلص.');}
function resolveCard(room,p,c,data={}){
 const target=playerBy(room,data.target);const needsTarget=['سحرالك','مومياء سوابق','يا أنا يا أنت','الدنيا أخد وعطا','فيها لخفيها','البس أنت'].includes(c.name);if(needsTarget&&(!target||!target.alive||target.id===p.id))throw Error('اختار لاعبًا آخر موجودًا في الجولة.');
 if(c.name==='شقلبهالك'){shuffle(room.deck);event(room,`${p.name} لعب «شقلبهالك» وخلط الكومة.`);return 'continue';}
 if(c.name==='را')throw Error('كارت «را» ردّ فقط، ولا يتلعب من غير تأثير موجّه.');
 if(c.name==='اتقل سيكة'){event(room,`${p.name} لعب «اتقل سيكة».`);nextTurn(room);return 'ended';}
 if(c.name==='طريق السلامة'){room.extraTurns=0;room.extraTurnPlayer=room.players[nextAlive(room,room.turn)].id;event(room,`${p.name} لعب «طريق السلامة»؛ اللاعب التالي له دورين.`);nextTurn(room);return 'ended';}
 if(c.name==='سحرالك'){
   const requested=data.cardName;if(!definitions.some(d=>d[0]===requested))throw Error('اختار نوع كارت صحيح.');
   const idx=target.hand.findIndex(x=>x.name===requested);if(idx>=0){p.hand.push(target.hand.splice(idx,1)[0]);event(room,`${p.name} أخذ كارتًا طلبه من ${target.name}.`);}else{event(room,`${target.name} ماكانش معاه الكارت المطلوب؛ ${p.name} يسحب.`);drawTo(room,p);}return 'continue';
 }
 if(c.name==='مومياء سوابق'){if(!target.hand.length)throw Error('إيد اللاعب فاضية.');const i=crypto.randomInt(target.hand.length);p.hand.push(target.hand.splice(i,1)[0]);event(room,`${p.name} أخذ كارتًا عشوائيًا من ${target.name}.`);return 'continue';}
 if(c.name==='يا أنا يا أنت'){
   if(!room.deck.length)throw Error('كومة السحب خلصت.');const a=drawTo(room,p);if(!a||!p.alive)return 'continue';if(a.name!=='هتحط هنا'){const ai=p.hand.findIndex(x=>x.id===a.id);if(ai>=0)p.hand.splice(ai,1);}const b=drawTo(room,target);if(!b||!target.alive)return 'continue';if(b.name!=='هتحط هنا'){const bi=target.hand.findIndex(x=>x.id===b.id);if(bi>=0)target.hand.splice(bi,1);}
   const pa=a.power??-1,pb=b.power??-1;const winner=pa>=pb?p:target;winner.hand.push(a,b);event(room,`${p.name} سحب «${a.name}» (قوة ${pa<0?'غير معروفة':pa}) و${target.name} سحب «${b.name}» (قوة ${pb<0?'غير معروفة':pb})؛ ${winner.name} كسب الكارتين${pa===pb?' بالتعادل':''}.`);return 'continue';
 }
 if(c.name==='كلك نظر يا خويا'){p.peek=room.deck.slice(-3).reverse().map(x=>({...x}));return 'continue';}
 if(pairNames.has(c.name)){
   if(c.name!=='اقلب الترابيزة'&&!target)throw Error('اختار لاعبًا.');
   if(c.name==='الدنيا أخد وعطا'){if(!p.hand.length||!target.hand.length)throw Error('لازم يكون عند كل لاعب كارت.');const low=p.hand.reduce((a,x,i)=>((x.power??-1)<(p.hand[a].power??-1)?i:a),0);const high=target.hand.reduce((a,x,i)=>((x.power??-1)>(target.hand[a].power??-1)?i:a),0);const a=p.hand.splice(low,1)[0],b=target.hand.splice(high,1)[0];p.hand.push(b);target.hand.push(a);event(room,`${p.name} بدّل أقل كارت عنده بأعلى كارت عند ${target.name}.`);}
   else if(c.name==='فيها لخفيها'){
     const id=data.burnId;
     if(!id){room.choice={by:p.id,target:target.id,kind:'burn'};send(p.ws,{type:'chooseBurn',player:target.name,cards:target.hand.map(x=>({...x}))});return 'choice';}
     if(!target.hand.some(x=>x.id===id))throw Error('اختار كارتًا من اليد المكشوفة.');const [burn]=target.hand.splice(target.hand.findIndex(x=>x.id===id),1);room.burned.push(burn);event(room,`${p.name} حرق كارتًا من يد ${target.name}.`);
   }
   else if(c.name==='البس أنت'){const x=drawTo(room,target);event(room,`${p.name} أجبر ${target.name} على السحب${x?`؛ ظهر «${x.name}»`:''}.`);}
   else if(c.name==='اقلب الترابيزة'){const n=Math.min(5,room.deck.length);p.peek=room.deck.slice(-n).reverse().map(x=>({...x}));p.reorderIds=p.peek.map(x=>x.id);return 'reorder';}
   return 'continue';
 }
 throw Error('تأثير الكارت غير معروف.');
}
function start(room){if(room.status!=='waiting')throw Error('الجولة بدأت بالفعل.');if(room.players.length<3)throw Error('لازم يكون في ٣ لاعبين على الأقل.');if(room.players.length>5)throw Error('الحد الأقصى ٥ لاعبين.');if(room.players.some(p=>!p.ready))throw Error('كل اللاعبين لازم يأكدوا جاهزيتهم.');
 const {deck,hands}=makeDeck(room.players.length);room.deck=deck;room.players.forEach((p,i)=>{p.hand=hands.get(i);p.alive=true;});room.status='playing';room.turn=crypto.randomInt(room.players.length);room.turnStep=0;event(room,`بدأت الجولة! أول دور لـ ${room.players[room.turn].name}.`);event(room,`اتوزع ٥ كروت لكل لاعب؛ في كومة السحب ${room.deck.length} كارت.`);
}
function dispatch(p,msg){const room=p.room;if(!room)throw Error('ادخل غرفة الأول.');
 if(msg.action==='ready'){if(room.status!=='waiting')throw Error('الجولة بدأت.');p.ready=!!msg.ready;event(room,`${p.name} ${p.ready?'جاهز':'لسه مش جاهز'}.`);broadcast(room);return;}
 if(msg.action==='start'){if(room.host!==p.id)throw Error('المضيف بس يبدأ الجولة.');start(room);broadcast(room);return;}
 if(msg.action==='leave'){
   const wasCurrent=room.players[room.turn]?.id===p.id;let nextId=wasCurrent&&room.status==='playing'?room.players[nextAlive(room,room.turn)].id:room.players[room.turn]?.id;
   if(room.status==='playing'&&p.alive){p.alive=false;room.burned.push(...p.hand);p.hand=[];event(room,`${p.name} خرج من الغرفة والجولة.`);end(room);}
   else event(room,`${p.name} خرج من الغرفة.`);
   if(room.pending&&(room.pending.by===p.id||room.pending.target===p.id))room.pending=null;
   if(room.extraTurnPlayer===p.id)room.extraTurnPlayer=null;
   room.players=room.players.filter(x=>x.id!==p.id);p.room=null;if(!room.players.length){rooms.delete(room.code);send(p.ws,{type:'left'});return;}
   if(room.host===p.id)room.host=room.players[0].id;
   if(room.status==='playing'&&room.players[room.turn]?.id!==nextId){const newIndex=room.players.findIndex(x=>x.id===nextId&&x.alive);if(newIndex>=0)room.turn=newIndex;else room.turn=room.players.findIndex(x=>x.alive);room.turnStep=0;}
   else {const index=room.players.findIndex(x=>x.id===nextId);if(index>=0)room.turn=index;}
   broadcast(room);send(p.ws,{type:'left'});return;
 }
 if(msg.action==='chat'){const text=String(msg.text||'').trim().slice(0,240);if(text)event(room,`${p.name}: ${text}`);broadcast(room);return;}
 if(msg.action==='play'){
   requireTurn(room,p);const i=p.hand.findIndex(x=>x.id===msg.cardId);if(i<0)throw Error('الكارت مش في إيدك.');const c=p.hand[i];if(c.name==='خدلك لفة'||c.name==='هتحط هنا')throw Error('الكارت ده مش بيتلعب من الإيد.');
   const needsTarget=['سحرالك','مومياء سوابق','يا أنا يا أنت','الدنيا أخد وعطا','فيها لخفيها','البس أنت'].includes(c.name);const target=playerBy(room,msg.target);
   if(needsTarget&&(!target||!target.alive||target.id===p.id))throw Error('اختار لاعبًا آخر موجودًا.');
   if(c.name==='سحرالك'&&(!msg.cardName||!definitions.some(d=>d[0]===msg.cardName)))throw Error('اختار نوع كارت صحيح.');
   let played=[c];if(pairNames.has(c.name)){played=p.hand.filter(x=>x.name===c.name).slice(0,2);if(played.length<2)throw Error('لازم تلعب كارتين من نفس النوع.');p.hand.splice(p.hand.findIndex(x=>x.id===played[0].id),1);p.hand.splice(p.hand.findIndex(x=>x.id===played[1].id),1);}
   else p.hand.splice(i,1);room.burned.push(...played);
   if(needsTarget&&target.ws){room.pending={by:p.id,target:target.id,cardName:c.name,card:c,data:msg};event(room,`${p.name} لعب «${c.name}» على ${target.name}. ردّوا قبل تنفيذ التأثير.`);broadcast(room);return;}
   const result=resolveCard(room,p,c,msg);event(room,`${p.name} لعب «${c.name}».`);if(result==='reorder'){broadcast(room);send(p.ws,{type:'peek',cards:p.peek,reorder:true});return;}if(result==='choice'){broadcast(room);return;}if(result!=='ended')room.turnStep=1;broadcast(room);if(p.peek)send(p.ws,{type:'peek',cards:p.peek,reorder:false});if(room.pendingDanger){const victim=playerBy(room,room.pendingDanger.player);if(victim?.ws)send(victim.ws,{type:'survival',cardId:room.pendingDanger.card.id});}return;
 }
 if(msg.action==='cancel'){
   const pending=room.pending;if(!pending||pending.target!==p.id)throw Error('مفيش تأثير تقدر تلغيه.');const idx=p.hand.findIndex(x=>x.name==='را');if(idx<0)throw Error('مش معاك كارت «را».');p.hand.splice(idx,1);room.burned.push(card('را'));room.pending=null;event(room,`${p.name} ألغى التأثير بكارت «را».`);broadcast(room);return;
 }
 if(msg.action==='allow'){
   const pending=room.pending;if(!pending||pending.target!==p.id)throw Error('مفيش تأثير منتظر ردك.');room.pending=null;const actor=playerBy(room,pending.by);let result='continue';if(actor&&actor.alive){result=resolveCard(room,actor,pending.card,pending.data);event(room,`اتنفذ تأثير «${pending.cardName}».`);if(!['ended','choice','reorder'].includes(result))room.turnStep=1;}broadcast(room);if(result==='choice'){if(actor?.ws&&actor.peek)send(actor.ws,{type:'peek',cards:actor.peek});}if(result==='reorder'&&actor?.ws)send(actor.ws,{type:'peek',cards:actor.peek,reorder:true});if(room.pendingDanger){const victim=playerBy(room,room.pendingDanger.player);if(victim?.ws)send(victim.ws,{type:'survival',cardId:room.pendingDanger.card.id});}return;
 }
 if(msg.action==='choose_burn'){
   const choice=room.choice;if(!choice||choice.by!==p.id||choice.kind!=='burn')throw Error('مفيش اختيار حرق منتظر.');const target=playerBy(room,choice.target);const i=target?.hand.findIndex(x=>x.id===msg.id)??-1;if(i<0)throw Error('الكارت مش موجود في اليد.');room.burned.push(target.hand.splice(i,1)[0]);room.choice=null;room.turnStep=1;event(room,`${p.name} حرق كارتًا من يد ${target.name}.`);broadcast(room);return;
 }
 if(msg.action==='draw'){
   requireTurn(room,p);if(room.turnStep!==0&&room.turnStep!==1)throw Error('مش وقت السحب.');const c=drawTo(room,p,true);if(room.pendingDanger?.player===p.id){broadcast(room);send(p.ws,{type:'survival',cardId:room.pendingDanger.card.id});return;}
   if(!p.alive){nextTurn(room);broadcast(room);return;}
   event(room,`${p.name} سحب كارتًا.`);nextTurn(room);broadcast(room);return;
 }
 if(msg.action==='survive'){
   const pd=room.pendingDanger;if(!pd||pd.player!==p.id)throw Error('مفيش كارت خطر منتظر.');if(!Number.isInteger(Number(msg.at)))throw Error('اختار مكان الكارت.');finishDanger(room,p,Number(msg.at));if(pd.endsTurn)nextTurn(room);broadcast(room);return;
 }
 if(msg.action==='reorder'){
   requireTurn(room,p);if(!p.reorderIds||!Array.isArray(msg.ids))throw Error('مفيش ترتيب منتظر.');const ids=p.reorderIds;if(msg.ids.length!==ids.length||new Set(msg.ids).size!==ids.length||msg.ids.some(id=>!ids.includes(id)))throw Error('ترتيب غير صالح.');const topCards=ids.map(id=>p.peek.find(x=>x.id===id));room.deck=room.deck.filter(x=>!ids.includes(x.id));room.deck.push(...topCards.slice().reverse());p.peek=null;p.reorderIds=null;room.turnStep=1;event(room,`${p.name} أعاد ترتيب الكروت.`);broadcast(room);return;
 }
 throw Error('طلب غير معروف.');
}
function roomCode(){let s;do{s=crypto.randomBytes(3).toString('hex').toUpperCase();}while(rooms.has(s));return s;}
function attach(ws){
 const peer={ws,id:null,name:'لاعب',room:null,token:null,buffer:Buffer.alloc(0)};sockets.add(peer);
 ws.on('data',chunk=>{peer.buffer=Buffer.concat([peer.buffer,chunk]);while(peer.buffer.length>=2){const b0=peer.buffer[0],b1=peer.buffer[1];let len=b1&127,off=2;if(len===126){if(peer.buffer.length<4)return;len=peer.buffer.readUInt16BE(2);off=4;}else if(len===127){if(peer.buffer.length<10)return;len=Number(peer.buffer.readBigUInt64BE(2));off=10;}const masked=(b1&128)!==0;if(masked)off+=4;if(peer.buffer.length<off+len)return;const frame=peer.buffer.subarray(0,off+len);peer.buffer=peer.buffer.subarray(off+len);if((b0&15)===8){ws.end();return;}if((b0&15)!==1)continue;let data=frame.subarray(off);if(masked){const key=frame.subarray(off-4,off);data=Buffer.from(data);for(let i=0;i<data.length;i++)data[i]^=key[i%4];}try{onMessage(peer,JSON.parse(data.toString()));}catch(e){send(ws,{type:'error',message:e.message||'حصلت مشكلة.'});}}});
 ws.on('close',()=>{sockets.delete(peer);if(peer.room){const p=playerBy(peer.room,peer.id);if(p&&p.ws===ws){p.ws=null;event(peer.room,`${p.name} انقطع اتصاله؛ يقدر يرجع بنفس الجهاز.`);broadcast(peer.room);}}});
}
function onMessage(peer,msg){
 if(msg.action==='hello'){
   peer.name=String(msg.name||'لاعب').trim().slice(0,18)||'لاعب';peer.token=String(msg.token||crypto.randomUUID());peer.id=crypto.createHash('sha256').update(peer.token).digest('hex').slice(0,16);
   const r=Array.from(rooms.values()).find(x=>x.players.some(p=>p.id===peer.id));if(r){const p=playerBy(r,peer.id);p.ws=peer.ws;p.name=peer.name;peer.room=r;send(peer.ws,{type:'welcome',token:peer.token});broadcast(r);}else send(peer.ws,{type:'welcome',token:peer.token});return;
 }
 try{
   if(msg.action==='create'){
     if(peer.room)throw Error('أنت بالفعل داخل غرفة.');const code=roomCode();const room={code,status:'waiting',host:peer.id,players:[{id:peer.id,name:peer.name,ready:true,alive:true,hand:[],ws:peer.ws}],deck:[],burned:[],events:[],turn:0,turnStep:0,extraTurns:0,pending:null,pendingDanger:null};rooms.set(code,room);peer.room=room;event(room,`${peer.name} أنشأ الغرفة.`);broadcast(room);return;
   }
   if(msg.action==='join'){
     if(peer.room)throw Error('أنت بالفعل داخل غرفة.');const code=String(msg.code||'').trim().toUpperCase();const room=rooms.get(code);if(!room)throw Error('الكود مش صحيح أو الغرفة انتهت.');if(room.status!=='waiting')throw Error('الجولة بدأت بالفعل.');if(room.players.length>=5)throw Error('الغرفة وصلت للحد الأقصى.');if(room.players.some(x=>x.name===peer.name))peer.name=peer.name.slice(0,14)+' '+crypto.randomInt(10,99);room.players.push({id:peer.id,name:peer.name,ready:false,alive:true,hand:[],ws:peer.ws});peer.room=room;event(room,`${peer.name} دخل الغرفة.`);broadcast(room);return;
   }
   dispatch(playerBy(peer.room,peer.id),msg);
 }catch(e){send(peer.ws,{type:'error',message:e.message||'حصلت مشكلة.'});}
}

const server=http.createServer((req,res)=>{
 const url=new URL(req.url,'http://localhost');
 if(url.pathname==='/health'){res.writeHead(200,{'content-type':'application/json'});res.end(JSON.stringify({ok:true,rooms:rooms.size,players:sockets.size}));return;}
 const pathname=decodeURIComponent(url.pathname==='/'?'/index.html':url.pathname);const file=path.resolve(ROOT,'.'+pathname);
 if(!file.startsWith(ROOT+path.sep)){res.writeHead(403);res.end('ممنوع');return;}
 fs.readFile(file,(err,data)=>{if(err){res.writeHead(404,{'content-type':'text/plain; charset=utf-8'});res.end('الصفحة مش موجودة');return;}res.writeHead(200,{'content-type':mime[path.extname(file)]||'application/octet-stream','cache-control':'no-cache'});res.end(data);});
});
server.on('upgrade',(req,socket)=>{if(req.url!=='/ws'){socket.destroy();return;}const key=req.headers['sec-websocket-key'];if(!key){socket.destroy();return;}const accept=crypto.createHash('sha1').update(key+'258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: '+accept+'\r\n\r\n');socket.setNoDelay(true);socket.on('error',()=>{});attach(socket);});
server.listen(PORT,'0.0.0.0',()=>console.log(`خوفو زاناتي على المنفذ ${PORT}`));
