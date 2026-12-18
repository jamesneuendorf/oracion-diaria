if(typeof window!=='undefined'){
(function(){
'use strict';
var PIANO_MULTI_BASE='https://tambien.github.io/Piano/audio/';
var SALAMANDER_BASE='https://tonejs.github.io/audio/salamander/';
var SALAMANDER_SAMPLES=[
[60,'C4'],[63,'Ds4'],[66,'Fs4'],[69,'A4'],
[48,'C3'],[51,'Ds3'],[54,'Fs3'],[57,'A3'],
[72,'C5'],[45,'A2'],[42,'Fs2'],[75,'Ds5'],
[36,'C2'],[39,'Ds2'],
[78,'Fs5'],[81,'A5'],[84,'C6']
];
var STEP_SEMITONE={C:0,D:2,E:4,F:5,G:7,A:9,B:11};
var SHARP_SPELLING=[
['C',0],['C',1],['D',0],['D',1],['E',0],['F',0],
['F',1],['G',0],['G',1],['A',0],['A',1],['B',0]
];
var FLAT_SPELLING=[
['C',0],['D',-1],['D',0],['E',-1],['E',0],['F',0],
['G',-1],['G',0],['A',-1],['A',0],['B',-1],['B',0]
];
var SHARP_NAMES=['C','C#','D','D#','E','F','F#','G','G#','A','A#','B'];
var FLAT_NAMES=['C','Db','D','Eb','E','F','Gb','G','Ab','A','Bb','B'];
var CHORD_INTERVALS={
major:[0,4,7],'':[0,4,7],
minor:[0,3,7],m:[0,3,7],
dominant:[0,4,7,10],'7':[0,4,7,10],
'minor-seventh':[0,3,7,10],m7:[0,3,7,10],
'suspended-fourth':[0,5,7],sus4:[0,5,7],
diminished:[0,3,6],dim:[0,3,6],
'major-seventh':[0,4,7,11],maj7:[0,4,7,11],
'6':[0,4,7,9],m6:[0,3,7,9],
'9':[0,4,7,10,14],m9:[0,3,7,10,14],maj9:[0,4,7,11,14],
'7sus4':[0,5,7,10],sus2:[0,2,7],add9:[0,4,7,14],
dim7:[0,3,6,9],aug:[0,4,8],m7b5:[0,3,6,10],'5':[0,7]
};
var TYPE_TO_DIV={
'16th':3,eighth3:4,eighth:6,'eighth.':9,
quarter3:8,quarter:12,'quarter.':18,
half3:16,half:24,'half.':36,
whole:48,'whole.':72,breve:96
};
var KEY_SHARPS=['F','C','G','D','A','E','B'];
var KEY_FLATS=['B','E','A','D','G','C','F'];
var KIND_MAP={
'':'major',m:'minor','7':'dominant',m7:'minor-seventh',
maj7:'major-seventh',maj9:'major-ninth','9':'dominant-ninth',m9:'minor-ninth',
'6':'major-sixth',m6:'minor-sixth',sus4:'suspended-fourth','7sus4':'suspended-fourth',
sus2:'suspended-second',add9:'major',dim:'diminished',dim7:'diminished-seventh',
aug:'augmented',m7b5:'half-diminished','5':'power'
};
var DIATONIC_SCALE_PCS=[0,2,4,5,7,9,11];
var audioCtx=null;
var masterOutGain=null;
var audioUnlockedOnce=false;
var dryGain=null;
var wetGain=null;
var reverbNode=null;
var reverbHpFilter=null;
var sympFilter=null;
var sympGain=null;
var compressor=null;
var limiter=null;
var sampleProgressListeners=new Set();
var exprFilter=null;
var mudTrimFilter=null;
var warmBodyFilter=null;
var presenceShelf=null;
var exprGain=null;
var melodyBus=null;
var accompBus=null;
var noiseBuffer=null;
var damperNoiseBuffer=null;
var liveAftertouch=0.38;
var sampleLoadState='idle';
var decodePromise=null;
var rawSampleBytes=new Map();
var rawFetchInflight=new Map();
var pianoSoftBuffers=new Map();
var pianoMedBuffers=new Map();
var pianoLoudBuffers=new Map();
var lastPedalCycleTime=-1;
var activeVoices=new Set();
var sustainPedalDown=false;
var midiCC64Value=0;
var midiEventLog=[];
var engineSettings={
timbre:'piano',
melodyLevel:1.0,
accompLevel:1.0,
melodyFade:false,
stanzaIdx:0,
echoMute:false 
};
var lastRawCtxTime=-1;
var lastRawPerfMs=0;
var reverbIdleTimer=null;
var idleBgTimer=null;
var cachedIrSR=0;
var cachedIrDur=0;
var cachedIrL=null;
var cachedIrR=null;
var cachedNoiseSR=0;
var cachedNoiseArr=null;
var cachedDamperSR=0;
var cachedDamperArr=null;
function createLRU(maxSize){
var cap=maxSize||256;
var map=new Map();
return{
get:function(key){
if(!map.has(key))return undefined;
var val=map.get(key);
map.delete(key);
map.set(key,val);
return val;
},
set:function(key,val){
if(map.has(key))map.delete(key);
else if(map.size>=cap){
var firstKey=map.keys().next().value;
map.delete(firstKey);
}
map.set(key,val);
return val;
}
};
}
var chordParseCache=createLRU(256);
var satbCandCache=createLRU(256);
var satbSolveCache=createLRU(256);
var accompBuildCache=createLRU(256);
var compilePhraseCache=createLRU(256);
var hymnDefIds=(typeof WeakMap!=='undefined')?new WeakMap():null;
var nextHymnDefId=1;
function getHymnDefId(hymnDef){
if(!hymnDef||typeof hymnDef!=='object'||!hymnDefIds)return 0;
var id=hymnDefIds.get(hymnDef);
if(!id){
id=nextHymnDefId++;
hymnDefIds.set(hymnDef,id);
}
return id;
}
function escXml(s){
var str=String(s);
if(str.indexOf('&')===-1&&str.indexOf('<')===-1&&str.indexOf('>')===-1&&str.indexOf('"')===-1)return str;
return str.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
}
function midiToFreq(midi){
return 440*Math.pow(2,(midi - 69)/ 12);
}
function midiToNoteLabel(midi){
if(!Number.isFinite(midi))return '';
var idx=((Math.round(midi)% 12)+ 12)% 12;
var oct=Math.floor(Math.round(midi)/ 12)- 1;
var names=['Do','Do#','Re','Mib','Mi','Fa','Fa#','Sol','Sol#','La','Sib','Si'];
return names[idx]+ oct;
}
function keyNameFromFifths(fifths){
var majNames={
'-7':'Dob','-6':'Solb','-5':'Reb','-4':'Lab','-3':'Mib','-2':'Sib','-1':'Fa',
'0':'Do','1':'Sol','2':'Re','3':'La','4':'Mi','5':'Si','6':'Fa#','7':'Do#'
};
return majNames[String(fifths)]||'Do';
}
function transposeFifths(baseFifths,semitones){
var s=Math.round(Number(semitones)||0);
if(!s)return baseFifths||0;
var tonicPc=((((baseFifths||0)*7)% 12)+ 12)% 12;
var newPc=((tonicPc + s)% 12 + 12)% 12;
var pcToFifths=[0,-5,2,-3,4,-1,6,1,-4,3,-2,5];
var cand=pcToFifths[newPc];
if(cand===6&&(baseFifths<0||s<0))cand=-6;
return cand;
}
function spellMidiForKey(midi,fifths){
var m=Math.round(midi);
var pc=((m % 12)+ 12)% 12;
var table=(fifths<0)?FLAT_SPELLING:SHARP_SPELLING;
var pair=table[pc];
var step=pair[0];
var alter=pair[1];
var octave=Math.floor((m - STEP_SEMITONE[step]- alter)/ 12)- 1;
return{step:step,alter:alter,octave:octave,midi:m};
}
function transposeChordSym(sym,semitones,preferFlats){
if(!sym||!semitones)return sym;
var parts=String(sym).split('/',2);
var main=parts[0];
var bass=parts.length>1?parts[1]:null;
var names=preferFlats?FLAT_NAMES:SHARP_NAMES;
function shiftRoot(rStr){
if(!rStr)return rStr;
var st=rStr[0].toUpperCase();
if(STEP_SEMITONE[st]===undefined)return rStr;
var rest=rStr.slice(1);
var alt=0;
if(rest.startsWith('#')){alt=1;rest=rest.slice(1);}
else if(rest.startsWith('b')){alt=-1;rest=rest.slice(1);}
var pc=((STEP_SEMITONE[st]+ alt + semitones)% 12 + 12)% 12;
return names[pc]+ rest;
}
var out=shiftRoot(main);
if(bass){
out +='/' + shiftRoot(bass);
}
return out;
}
function computeEffectiveMelodyMult(){
if(engineSettings.echoMute)return 0.0;
var fadeMult=1.0;
if(engineSettings.melodyFade){
if(engineSettings.stanzaIdx===1)fadeMult=0.42;
else if(engineSettings.stanzaIdx>=2)fadeMult=0.0;
}
return Math.max(0,Math.min(1,engineSettings.melodyLevel*fadeMult));
}
function syncMixBuses(immediate){
if(!audioCtx||!melodyBus||!accompBus)return;
var now=audioCtx.currentTime;
var melT=Math.max(0.0001,computeEffectiveMelodyMult());
var accT=engineSettings.echoMute?0.0001:Math.max(0.0001,engineSettings.accompLevel);
if(immediate){
melodyBus.gain.setValueAtTime(melT,now);
accompBus.gain.setValueAtTime(accT,now);
}else{
melodyBus.gain.setTargetAtTime(melT,now,0.045);
accompBus.gain.setTargetAtTime(accT,now,0.045);
}
}
function setEngineSettings(patch){
if(!patch)return;
if(patch.timbre!==undefined)engineSettings.timbre='piano';
if(patch.melodyLevel!==undefined)engineSettings.melodyLevel=Math.max(0,Math.min(1,Number(patch.melodyLevel)));
if(patch.accompLevel!==undefined)engineSettings.accompLevel=Math.max(0,Math.min(1,Number(patch.accompLevel)));
if(patch.melodyFade!==undefined)engineSettings.melodyFade=Boolean(patch.melodyFade);
if(patch.stanzaIdx!==undefined)engineSettings.stanzaIdx=Math.max(0,Number(patch.stanzaIdx)||0);
if(patch.echoMute!==undefined)engineSettings.echoMute=Boolean(patch.echoMute);
syncMixBuses(false);
}
function getEngineSettings(){
return{
timbre:engineSettings.timbre,
melodyLevel:engineSettings.melodyLevel,
accompLevel:engineSettings.accompLevel,
melodyFade:engineSettings.melodyFade,
stanzaIdx:engineSettings.stanzaIdx,
echoMute:engineSettings.echoMute,
effectiveMelodyMult:computeEffectiveMelodyMult()
};
}
function recordMidiEvent(evt){
midiEventLog.push(evt);
if(midiEventLog.length>400)midiEventLog.shift();
}
function sendMidiCC64(value,atTime){
var clamped=Math.max(0,Math.min(127,Math.round(Number(value)||0)));
var ctxAlive=audioCtx&&audioCtx.state!=='closed';
var now=ctxAlive?audioCtx.currentTime:0;
var t=Math.max(now,Number.isFinite(atTime)?atTime:now);
var isDown=clamped>=64;
recordMidiEvent({
time:t,status:0xB0,channel:0,cc:64,value:clamped,
label:isDown?'CC64_DOWN':'CC64_UP'
});
midiCC64Value=clamped;
sustainPedalDown=isDown;
if(ctxAlive){
if(!isDown){
activeVoices.forEach(function(v){
if(typeof v.dampAt==='function'&&v.startTime<t - 0.002&&v.keyReleaseTime<=t + 0.004&&(!v._damped||v._dampedAt>t)){
v.dampAt(t,0.060);
}
});
if(wetGain){
var baseWet=0.19 + liveAftertouch*0.08;
try{wetGain.gain.setTargetAtTime(baseWet,t,0.035);}catch(_){}
}
}else if(wetGain){
var pedalWet=Math.min(0.32,0.19 + liveAftertouch*0.08 + 0.025);
try{wetGain.gain.setTargetAtTime(pedalWet,t,0.045);}catch(_){}
}
}
}
function getVisualAudioTime(ctx){
if(!ctx)return 0;
if(ctx.state&&ctx.state!=='running')return ctx.currentTime||0;
var pNow=(typeof performance!=='undefined'&&performance.now)?performance.now():Date.now();
var rawCtx=ctx.currentTime;
if(rawCtx!==lastRawCtxTime||lastRawPerfMs===0){
lastRawCtxTime=rawCtx;
lastRawPerfMs=pNow;
}
var smoothCtx=rawCtx + Math.max(0,Math.min(0.05,(pNow - lastRawPerfMs)/ 1000));
var frameLead=0.016;
if(typeof ctx.getOutputTimestamp==='function'){
try{
var ts=ctx.getOutputTimestamp();
if(ts&&ts.contextTime>0&&ts.performanceTime>0){
var interp=ts.contextTime +(pNow - ts.performanceTime)/ 1000;
if(isFinite(interp)&&Math.abs(interp - rawCtx)<0.35){
return Math.max(0,interp + frameLead);
}
}
}catch(_){}
}
var lat=(typeof ctx.outputLatency==='number'&&ctx.outputLatency>0)
?ctx.outputLatency
:((typeof ctx.baseLatency==='number'&&ctx.baseLatency>0)?ctx.baseLatency:0.020);
var safeLat=Math.max(0,Math.min(0.25,lat));
return Math.max(0,smoothCtx - safeLat + frameLead);
}
function notifySampleState(){
var st={
state:sampleLoadState,
loadedCount:pianoMedBuffers.size,
totalCount:SALAMANDER_SAMPLES.length
};
sampleProgressListeners.forEach(function(fn){
try{fn(st);}catch(_){}
});
}
function onSampleStateChange(fn){
if(typeof fn==='function')sampleProgressListeners.add(fn);
return function(){sampleProgressListeners.delete(fn);};
}
var IS_APPLE_TOUCH=(typeof navigator!=='undefined')&&(
/iPad|iPhone|iPod/i.test(navigator.userAgent||'')||
(/Macintosh/i.test(navigator.userAgent||'')&&Number(navigator.maxTouchPoints)>1)
);
var IS_COMPACT_DEVICE=IS_APPLE_TOUCH||(typeof navigator!=='undefined'&&(
/Android/i.test(navigator.userAgent||'')||
(Number(navigator.deviceMemory)>0&&Number(navigator.deviceMemory)<=4)
));
var imulFn=Math.imul||function(a,b){
var ah=(a>>>16)&0xffff,al=a&0xffff;
var bh=(b>>>16)&0xffff,bl=b&0xffff;
return((al*bl)+(((ah*bl + al*bh)<<16)>>>0)|0);
};
var iosSilentAudioEl=null;
var iosSilentAudioUrl='';
var iosSilentAudioPlayedOnce=false;
var silentAudioIdleTimer=null;
var audioUnlockedWhileRunning=false;
var audioGraphPrimed=false;
var globalUnlockArmed=false;
var lastSampleFailMs=0;
var GLOBAL_UNLOCK_EVENTS=['touchstart','touchend','mousedown','mouseup','click','keydown'];
function cancelSilentAudioIdlePause(){
if(silentAudioIdleTimer){
clearTimeout(silentAudioIdleTimer);
silentAudioIdleTimer=null;
}
}
function scheduleSilentAudioIdlePause(){
cancelSilentAudioIdlePause();
if(!iosSilentAudioEl||iosSilentAudioEl.paused)return;
silentAudioIdleTimer=setTimeout(function(){
silentAudioIdleTimer=null;
if(activeVoices.size===0&&iosSilentAudioEl&&!iosSilentAudioEl.paused){
try{iosSilentAudioEl.pause();}catch(_){}
iosSilentAudioPlayedOnce=false;
}
},12000);
}
function buildSilentWavUrl(){
if(iosSilentAudioUrl)return iosSilentAudioUrl;
var numSamples=800;
var totalLen=44 + numSamples;
var buf=new Uint8Array(totalLen);
var writeStr=function(off,s){for(var i=0;i<s.length;i++)buf[off + i]=s.charCodeAt(i);};
var writeU32=function(off,v){
buf[off]=v&255;buf[off + 1]=(v>>8)&255;
buf[off + 2]=(v>>16)&255;buf[off + 3]=(v>>24)&255;
};
var writeU16=function(off,v){buf[off]=v&255;buf[off + 1]=(v>>8)&255;};
writeStr(0,'RIFF');
writeU32(4,36 + numSamples);
writeStr(8,'WAVE');
writeStr(12,'fmt ');
writeU32(16,16);
writeU16(20,1);
writeU16(22,1);
writeU32(24,8000);
writeU32(28,8000);
writeU16(32,1);
writeU16(34,8);
writeStr(36,'data');
writeU32(40,numSamples);
buf.fill(128,44);
try{
if(typeof Blob!=='undefined'&&typeof URL!=='undefined'&&URL.createObjectURL){
iosSilentAudioUrl=URL.createObjectURL(new Blob([buf],{type:'audio/wav'}));
return iosSilentAudioUrl;
}
}catch(_){}
var bin='';
for(var j=0;j<totalLen;j++)bin +=String.fromCharCode(buf[j]);
iosSilentAudioUrl='data:audio/wav;base64,' + btoa(bin);
return iosSilentAudioUrl;
}
function syncAudioSessionCategory(forceMic){
var micOn=forceMic!=null?Boolean(forceMic):Boolean(window.__HM_COACH__&&window.__HM_COACH__.isMicActive&&window.__HM_COACH__.isMicActive());
var targetType=micOn?'play-and-record':'playback';
var hasNativeSession=false;
try{
if(typeof navigator!=='undefined'&&navigator.audioSession){
hasNativeSession=true;
if(navigator.audioSession.type!==targetType){
navigator.audioSession.type=targetType;
}
}
}catch(_){}
if(hasNativeSession)return;
if(!IS_APPLE_TOUCH||typeof document==='undefined'||micOn)return;
cancelSilentAudioIdlePause();
try{
if(!iosSilentAudioEl){
var el=document.createElement('audio');
el.setAttribute('playsinline','');
el.setAttribute('webkit-playsinline','');
el.setAttribute('x-webkit-airplay','deny');
el.preload='auto';
el.loop=true;
el.volume=0.01;
el.style.display='none';
el.src=buildSilentWavUrl();
if(document.body)document.body.appendChild(el);
iosSilentAudioEl=el;
}else if(!iosSilentAudioEl.parentNode&&document.body){
document.body.appendChild(iosSilentAudioEl);
}
if(iosSilentAudioEl&&(iosSilentAudioEl.paused||!iosSilentAudioPlayedOnce)){
var playP=iosSilentAudioEl.play();
if(playP&&typeof playP.then==='function'){
playP.then(function(){
iosSilentAudioPlayedOnce=true;
if(activeVoices.size===0)scheduleSilentAudioIdlePause();
}).catch(function(){});
}else{
iosSilentAudioPlayedOnce=true;
if(activeVoices.size===0)scheduleSilentAudioIdlePause();
}
}
}catch(_){}
}
function onGlobalUserGesture(){
if(!audioCtx){
disarmGlobalGestureUnlock();
return;
}
var ctx=unlockAudio();
if(ctx&&ctx.state==='running'&&audioUnlockedWhileRunning){
disarmGlobalGestureUnlock();
}
}
function armGlobalGestureUnlock(){
if(globalUnlockArmed||typeof window==='undefined')return;
globalUnlockArmed=true;
for(var i=0;i<GLOBAL_UNLOCK_EVENTS.length;i++){
window.addEventListener(GLOBAL_UNLOCK_EVENTS[i],onGlobalUserGesture,{capture:true,passive:true});
}
}
function disarmGlobalGestureUnlock(){
if(!globalUnlockArmed||typeof window==='undefined')return;
globalUnlockArmed=false;
for(var i=0;i<GLOBAL_UNLOCK_EVENTS.length;i++){
window.removeEventListener(GLOBAL_UNLOCK_EVENTS[i],onGlobalUserGesture,true);
}
}
if(typeof document!=='undefined'&&document.addEventListener){
document.addEventListener('visibilitychange',function(){
if(document.hidden){
audioGraphPrimed=false;
cancelSilentAudioIdlePause();
if(iosSilentAudioEl&&!iosSilentAudioEl.paused){
try{iosSilentAudioEl.pause();}catch(_){}
}
}else{
iosSilentAudioPlayedOnce=false;
if(audioCtx&&audioCtx.state!=='running'){
audioUnlockedWhileRunning=false;
audioGraphPrimed=false;
armGlobalGestureUnlock();
}
}
});
}
if(typeof window!=='undefined'&&window.addEventListener){
window.addEventListener('pageshow',function(){
audioGraphPrimed=false;
iosSilentAudioPlayedOnce=false;
if(audioCtx&&audioCtx.state!=='running'){
audioUnlockedWhileRunning=false;
armGlobalGestureUnlock();
}
});
}
function primeAudioGraphSilence(ctx){
if(!ctx||ctx.state==='closed')return;
try{
var b=ctx.createBuffer(1,128,ctx.sampleRate||48000);
var s=ctx.createBufferSource();
var g=ctx.createGain();
g.gain.value=0;
s.buffer=b;
s.connect(g);
g.connect(exprGain||dryGain||ctx.destination);
var disc=disconnectNodesSafe(s,[s,g]);
disc.arm(ctx,(ctx.currentTime||0)+ 0.06);
if(typeof s.start==='function')s.start(0);
else if(typeof s.noteOn==='function')s.noteOn(0);
}catch(_){}
}
function ensureAudioRunningAndSettled(){
var ctx=ensureAudioContext();
if(!ctx)return Promise.resolve(null);
if(ctx.state==='closed'){
ctx=ensureAudioContext();
if(!ctx)return Promise.resolve(null);
}
if(ctx.state==='running'&&audioGraphPrimed&&ctx.currentTime>0){
audioUnlockedWhileRunning=true;
ensureReverbBufferReady();
return Promise.resolve(ctx);
}
syncAudioSessionCategory();
return new Promise(function(resolve){
var done=false;
var settling=false;
var pollTimer=null;
var finish=function(){
if(done)return;
done=true;
clearTimeout(timer);
if(pollTimer){clearTimeout(pollTimer);pollTimer=null;}
if(ctx&&ctx.removeEventListener){
try{ctx.removeEventListener('statechange',onState);}catch(_){}
}
var curCtx=audioCtx||ctx;
if(curCtx&&curCtx.state==='running'){
audioUnlockedWhileRunning=true;
ensureReverbBufferReady();
}
resolve(curCtx);
};
var waitForHardwareClock=function(){
if(done||settling)return;
settling=true;
var curCtx=audioCtx||ctx;
if(!curCtx||curCtx.state==='closed'){finish();return;}
ensureReverbBufferReady();
if(audioGraphPrimed&&curCtx.currentTime>0){finish();return;}
primeAudioGraphSilence(curCtx);
var tSnap=curCtx.currentTime||0;
var startMs=Date.now();
var poll=function(){
if(done)return;
var active=audioCtx||curCtx;
if(!active||active.state==='closed'){finish();return;}
var ct=active.currentTime||0;
if((ct>0&&ct>=tSnap + 0.045)||(Date.now()- startMs>=140)){
audioGraphPrimed=true;
finish();
return;
}
pollTimer=setTimeout(poll,10);
};
pollTimer=setTimeout(poll,10);
};
var onState=function(){
if(ctx&&ctx.state==='running')waitForHardwareClock();
};
var timer=setTimeout(function(){
if(ctx&&ctx.state==='running')waitForHardwareClock();
else finish();
},650);
if(ctx.state==='running'){
waitForHardwareClock();
return;
}
if(ctx.addEventListener){
try{ctx.addEventListener('statechange',onState);}catch(_){}
}
try{
var p=ctx.resume();
if(p&&typeof p.then==='function'){
p.then(function(){
if(ctx&&ctx.state==='running')waitForHardwareClock();
else finish();
},finish);
}else if(ctx.state==='running'){
waitForHardwareClock();
}
}catch(_){
finish();
}
});
}
function buildSanctuaryImpulseResponse(ctx){
var sr=ctx.sampleRate||48000;
var durSec=IS_COMPACT_DEVICE?1.45:2.25;
var len=Math.floor(sr*durSec);
var ir=ctx.createBuffer(2,len,sr);
if(cachedIrSR===sr&&cachedIrDur===durSec&&cachedIrL&&cachedIrR&&cachedIrL.length===len){
ir.getChannelData(0).set(cachedIrL);
ir.getChannelData(1).set(cachedIrR);
return ir;
}
var s=0x5A17C0DE>>>0;
var imul=imulFn;
var randScale=2 / 4294967296;
var erTaps=[
[0.011,0.42,-0.55],[0.016,0.38,0.58],[0.022,0.34,-0.40],
[0.027,0.31,0.48],[0.033,0.27,-0.68],[0.039,0.25,0.62],
[0.044,0.22,-0.25],[0.049,0.20,0.34],[0.054,0.17,-0.52],
[0.059,0.15,0.46],[0.064,0.13,-0.30],[0.068,0.11,0.38]
];
var preDelay=Math.floor(sr*0.022);
var decayLow=Math.exp(-6.91 / Math.max(1,sr*2.15));
var decayHigh=Math.exp(-6.91 / Math.max(1,sr*1.05));
var fadeDecay=Math.exp(-1 / Math.max(1,sr*0.042));
var fadeEnd=Math.min(len,preDelay + Math.ceil(sr*0.45));
for(var ch=0;ch<2;ch++){
var data=ir.getChannelData(ch);
var chOff=ch===1?0.0014:0;
for(var ti=0;ti<erTaps.length;ti++){
var tap=erTaps[ti];
var idx=Math.floor(sr*(tap[0]+ chOff));
if(idx>=0&&idx<len - 3){
var panGain=ch===0?(0.5 - tap[2]*0.42):(0.5 + tap[2]*0.42);
var amp=tap[1]*panGain*0.46;
data[idx]+=amp;
data[idx + 1]+=amp*0.48;
data[idx + 2]+=amp*0.18;
}
}
var lpLow=0,lpHigh=0;
var eLow=0.44,eHigh=0.22;
var fadeEnv=1.0;
var t,n;
for(var i=preDelay;i<fadeEnd;i++){
eLow*=decayLow;
eHigh*=decayHigh;
s=(s + 0x6D2B79F5)>>>0;
t=imul(s ^(s>>>15),1|s);
t=(t + imul(t ^(t>>>7),61|t))^ t;
n=((t ^(t>>>14))>>>0)*randScale - 1;
lpLow=lpLow*0.84 + n*0.16;
lpHigh=lpHigh*0.42 + n*0.58;
data[i]+=(1.0 - fadeEnv)*(lpLow*eLow +(lpHigh - lpLow)*eHigh);
fadeEnv*=fadeDecay;
}
for(var i2=fadeEnd;i2<len;i2++){
eLow*=decayLow;
eHigh*=decayHigh;
s=(s + 0x6D2B79F5)>>>0;
t=imul(s ^(s>>>15),1|s);
t=(t + imul(t ^(t>>>7),61|t))^ t;
n=((t ^(t>>>14))>>>0)*randScale - 1;
lpLow=lpLow*0.84 + n*0.16;
lpHigh=lpHigh*0.42 + n*0.58;
data[i2]+=lpLow*eLow +(lpHigh - lpLow)*eHigh;
}
}
try{
cachedIrSR=sr;
cachedIrDur=durSec;
cachedIrL=new Float32Array(ir.getChannelData(0));
cachedIrR=new Float32Array(ir.getChannelData(1));
}catch(_){
cachedIrSR=0;
cachedIrL=null;
cachedIrR=null;
}
return ir;
}
function ensureReverbBufferReady(){
if(reverbIdleTimer){
clearTimeout(reverbIdleTimer);
reverbIdleTimer=null;
}
if(!audioCtx||audioCtx.state==='closed'||!reverbNode||reverbNode.buffer)return;
try{
reverbNode.buffer=buildSanctuaryImpulseResponse(audioCtx);
}catch(_){}
}
function scheduleLazyReverbBuffer(){
if(reverbIdleTimer||!audioCtx||!reverbNode||reverbNode.buffer)return;
reverbIdleTimer=setTimeout(function(){
reverbIdleTimer=null;
ensureReverbBufferReady();
},24);
}
function disconnectNodesSafe(src,nodes){
var done=false;
var timer=null;
var cleanup=function(){
if(done)return;
done=true;
if(timer){clearTimeout(timer);timer=null;}
if(src){try{src.onended=null;}catch(_){}}
for(var i=0;i<nodes.length;i++){
if(nodes[i]){try{nodes[i].disconnect();}catch(_){}}
}
};
return{
cleanup:cleanup,
arm:function(ctx,stopAt){
if(src){try{src.onended=cleanup;}catch(_){}}
var ms=Math.max(60,Math.ceil((stopAt -(ctx?ctx.currentTime:0))*1000)+ 120);
timer=setTimeout(cleanup,ms);
}
};
}
function playDamperFeltNoise(atTime){
if(!audioCtx||audioCtx.state==='closed'||!damperNoiseBuffer||!exprFilter)return;
ensureReverbBufferReady();
try{
var now=audioCtx.currentTime;
var t0=Math.max(now + 0.002,atTime);
var src=audioCtx.createBufferSource();
src.buffer=damperNoiseBuffer;
var lp=audioCtx.createBiquadFilter();
lp.type='bandpass';
lp.frequency.value=340;
lp.frequency.setValueAtTime(340,t0);
lp.Q.value=1.1;
var g=audioCtx.createGain();
g.gain.value=0.0001;
g.gain.setValueAtTime(0.0001,t0);
g.gain.linearRampToValueAtTime(0.014,t0 + 0.008);
g.gain.exponentialRampToValueAtTime(0.0001,t0 + 0.042);
src.connect(lp);
lp.connect(g);
g.connect(exprFilter);
var disc=disconnectNodesSafe(src,[src,lp,g]);
disc.arm(audioCtx,t0 + 0.050);
src.start(t0);
src.stop(t0 + 0.050);
}catch(_){}
}
function cycleSustainPedal(chordTime){
if(!audioCtx||audioCtx.state==='closed')return;
var now=audioCtx.currentTime;
var effChord=Math.max(now + 0.004,chordTime);
if(Math.abs(effChord - lastPedalCycleTime)<0.035)return;
lastPedalCycleTime=effChord;
var clearAt=effChord + 0.036;
var dampedAny=false;
activeVoices.forEach(function(v){
if(v.voice!=='soprano'&&v.startTime<effChord - 0.025&&typeof v.dampAt==='function'&&(!v._damped||v._dampedAt>clearAt)){
v.dampAt(clearAt,v.midi<55?0.145:0.110);
dampedAny=true;
}
});
if(dampedAny)playDamperFeltNoise(clearAt);
if(sympGain){
try{
sympGain.gain.setTargetAtTime(0.022 + liveAftertouch*0.020,clearAt,0.035);
sympGain.gain.setTargetAtTime(0.038 + liveAftertouch*0.028,clearAt + 0.045,0.085);
}catch(_){}
}
}
function resetClosedAudioContext(){
cancelSilentAudioIdlePause();
if(reverbIdleTimer){clearTimeout(reverbIdleTimer);reverbIdleTimer=null;}
if(idleBgTimer){clearTimeout(idleBgTimer);idleBgTimer=null;}
activeVoices.forEach(function(v){
if(v&&typeof v._cancelTimer==='function')v._cancelTimer();
});
activeVoices.clear();
audioCtx=null;
masterOutGain=null;
dryGain=null;
wetGain=null;
reverbNode=null;
reverbHpFilter=null;
sympFilter=null;
sympGain=null;
compressor=null;
limiter=null;
exprFilter=null;
mudTrimFilter=null;
warmBodyFilter=null;
presenceShelf=null;
exprGain=null;
melodyBus=null;
accompBus=null;
noiseBuffer=null;
damperNoiseBuffer=null;
audioUnlockedOnce=false;
audioUnlockedWhileRunning=false;
audioGraphPrimed=false;
pianoSoftBuffers.clear();
pianoMedBuffers.clear();
pianoLoudBuffers.clear();
sampleLoadState='idle';
decodePromise=null;
}
function ensureAudioContext(){
var AC=window.AudioContext||window.webkitAudioContext;
if(!AC)return null;
if(audioCtx&&audioCtx.state==='closed'){
resetClosedAudioContext();
}
if(!audioCtx){
try{
audioCtx=new AC({latencyHint:'interactive'});
}catch(_){
audioCtx=new AC();
}
masterOutGain=audioCtx.createGain();
masterOutGain.gain.value=1.0;
try{masterOutGain.gain.setValueAtTime(1.0,audioCtx.currentTime);}catch(_){}
masterOutGain.connect(audioCtx.destination);
var onCtxStateChange=function(){
if(!audioCtx)return;
if(audioCtx.state==='running'){
audioUnlockedWhileRunning=true;
disarmGlobalGestureUnlock();
}else if(audioCtx.state==='closed'){
resetClosedAudioContext();
disarmGlobalGestureUnlock();
}else{
audioUnlockedWhileRunning=false;
audioGraphPrimed=false;
armGlobalGestureUnlock();
}
};
if(audioCtx.addEventListener){
try{audioCtx.addEventListener('statechange',onCtxStateChange);}catch(_){}
}else{
audioCtx.onstatechange=onCtxStateChange;
}
compressor=audioCtx.createDynamicsCompressor();
compressor.threshold.value=-8;
compressor.knee.value=18;
compressor.ratio.value=1.75;
compressor.attack.value=0.028;
compressor.release.value=0.24;
limiter=audioCtx.createDynamicsCompressor();
limiter.threshold.value=-1.5;
limiter.knee.value=3;
limiter.ratio.value=12;
limiter.attack.value=0.002;
limiter.release.value=0.08;
compressor.connect(limiter);
limiter.connect(masterOutGain);
dryGain=audioCtx.createGain();
dryGain.gain.value=0.84;
dryGain.connect(compressor);
wetGain=audioCtx.createGain();
wetGain.gain.value=0.22;
wetGain.connect(compressor);
exprGain=audioCtx.createGain();
exprGain.gain.value=0.95;
mudTrimFilter=audioCtx.createBiquadFilter();
mudTrimFilter.type='peaking';
mudTrimFilter.frequency.value=280;
mudTrimFilter.Q.value=1.05;
mudTrimFilter.gain.value=-1.6;
warmBodyFilter=audioCtx.createBiquadFilter();
warmBodyFilter.type='lowshelf';
warmBodyFilter.frequency.value=135;
warmBodyFilter.gain.value=1.2;
presenceShelf=audioCtx.createBiquadFilter();
presenceShelf.type='highshelf';
presenceShelf.frequency.value=3600;
presenceShelf.gain.value=1.35;
exprFilter=audioCtx.createBiquadFilter();
exprFilter.type='lowpass';
exprFilter.frequency.value=11500;
exprFilter.Q.value=0.55;
exprGain.connect(mudTrimFilter);
mudTrimFilter.connect(warmBodyFilter);
warmBodyFilter.connect(presenceShelf);
presenceShelf.connect(exprFilter);
exprFilter.connect(dryGain);
melodyBus=audioCtx.createGain();
accompBus=audioCtx.createGain();
melodyBus.connect(exprGain);
accompBus.connect(exprGain);
syncMixBuses(true);
try{
reverbHpFilter=audioCtx.createBiquadFilter();
reverbHpFilter.type='highpass';
reverbHpFilter.frequency.value=185;
reverbHpFilter.Q.value=0.65;
reverbNode=audioCtx.createConvolver();
reverbHpFilter.connect(reverbNode);
reverbNode.connect(wetGain);
wetGain._convolver=reverbNode;
exprFilter.connect(reverbHpFilter);
sympFilter=audioCtx.createBiquadFilter();
sympFilter.type='bandpass';
sympFilter.frequency.value=620;
sympFilter.Q.value=0.72;
sympGain=audioCtx.createGain();
sympGain.gain.value=0.032;
exprFilter.connect(sympFilter);
sympFilter.connect(sympGain);
sympGain.connect(reverbNode);
scheduleLazyReverbBuffer();
}catch(_){
exprFilter.connect(wetGain);
}
try{
var srN=audioCtx.sampleRate||48000;
var nLen=Math.floor(srN*0.025);
noiseBuffer=audioCtx.createBuffer(1,nLen,srN);
var d=noiseBuffer.getChannelData(0);
if(cachedNoiseSR===srN&&cachedNoiseArr&&cachedNoiseArr.length===nLen){
d.set(cachedNoiseArr);
}else{
var invN=1 / Math.max(1,nLen);
for(var j=0;j<nLen;j++)d[j]=(Math.random()*2 - 1)*(1 - j*invN);
try{cachedNoiseSR=srN;cachedNoiseArr=new Float32Array(d);}catch(_){}
}
var dLen=Math.floor(srN*0.048);
damperNoiseBuffer=audioCtx.createBuffer(1,dLen,srN);
var dd=damperNoiseBuffer.getChannelData(0);
if(cachedDamperSR===srN&&cachedDamperArr&&cachedDamperArr.length===dLen){
dd.set(cachedDamperArr);
}else{
var dlp=0;
var omega=Math.PI / Math.max(1,dLen);
var sinW=Math.sin(omega);
var cosW=Math.cos(omega);
var sCur=0,cCur=1;
for(var dj=0;dj<dLen;dj++){
dlp=dlp*0.88 +(Math.random()*2 - 1)*0.12;
dd[dj]=dlp*sCur;
var sNext=sCur*cosW + cCur*sinW;
cCur=cCur*cosW - sCur*sinW;
sCur=sNext;
}
try{cachedDamperSR=srN;cachedDamperArr=new Float32Array(dd);}catch(_){}
}
}catch(_){}
}
return audioCtx;
}
function applyLiveAftertouch(val){
var clamped=Math.max(0,Math.min(1,Number(val)||0));
liveAftertouch=clamped;
if(audioCtx&&exprFilter&&warmBodyFilter&&exprGain&&wetGain){
var now=audioCtx.currentTime;
exprFilter.frequency.setTargetAtTime(7200 + clamped*6300,now,0.045);
warmBodyFilter.gain.setTargetAtTime(0.9 + clamped*1.3,now,0.045);
if(presenceShelf)presenceShelf.gain.setTargetAtTime(0.9 + clamped*1.2,now,0.045);
exprGain.gain.setTargetAtTime(0.90 + clamped*0.16,now,0.045);
wetGain.gain.setTargetAtTime(0.19 + clamped*0.08,now,0.055);
if(sympGain)sympGain.gain.setTargetAtTime(0.026 + clamped*0.030,now,0.060);
activeVoices.forEach(function(v){
if(typeof v.onAftertouch==='function')v.onAftertouch(clamped,now);
});
}
}
function unlockAudio(opts){
var o=opts||{};
syncAudioSessionCategory();
var ctx=ensureAudioContext();
if(!ctx)return null;
if(ctx.state==='closed'){
ctx=ensureAudioContext();
if(!ctx)return null;
}
if(ctx.state!=='running'){
audioUnlockedWhileRunning=false;
}
if(masterOutGain&&masterOutGain.gain.value<0.99){
try{
masterOutGain.gain.cancelScheduledValues(ctx.currentTime);
masterOutGain.gain.setValueAtTime(1.0,ctx.currentTime);
}catch(_){
masterOutGain.gain.value=1.0;
}
}
if(ctx.state!=='running'){
try{
var resP=ctx.resume();
if(resP&&typeof resP.catch==='function')resP.catch(function(){});
}catch(_){}
}
if(!audioUnlockedOnce||ctx.state!=='running'||!audioUnlockedWhileRunning){
audioUnlockedOnce=true;
try{
var b=ctx.createBuffer(1,1,ctx.sampleRate||48000);
var s=ctx.createBufferSource();
var g=ctx.createGain();
g.gain.value=0;
s.buffer=b;
s.connect(g);
g.connect(ctx.destination);
var unlockDisc=disconnectNodesSafe(s,[s,g]);
unlockDisc.arm(ctx,(ctx.currentTime||0)+ 0.05);
if(typeof s.start==='function')s.start(0);
else if(typeof s.noteOn==='function')s.noteOn(0);
if(ctx.state==='running')audioUnlockedWhileRunning=true;
}catch(_){}
}
if(ctx.state==='running'&&audioUnlockedWhileRunning){
disarmGlobalGestureUnlock();
}else{
armGlobalGestureUnlock();
}
var canRetryOffline=sampleLoadState==='offline'&&(Date.now()- lastSampleFailMs>4000)&&(typeof navigator==='undefined'||navigator.onLine!==false);
if(!o.skipWarmup&&(sampleLoadState==='idle'||canRetryOffline)){
if(canRetryOffline)sampleLoadState='idle';
warmupSamples();
}
return ctx;
}
function getBusForVoice(voice,ignoreMix){
if(ignoreMix||!melodyBus||!accompBus)return exprGain||dryGain;
return voice==='soprano'?melodyBus:accompBus;
}
function connectWithPan(node,midi,width,voice,ignoreMix){
if(!audioCtx)return node;
var dest=getBusForVoice(voice,ignoreMix);
var w=width!=null?width:0.24;
if(w>0&&typeof audioCtx.createStereoPanner==='function'){
try{
var p=audioCtx.createStereoPanner();
p.pan.value=Math.max(-w,Math.min(w,((midi - 60)/ 24)*w));
node.connect(p);
p.connect(dest);
return p;
}catch(_){}
}
node.connect(dest);
return node;
}
function fetchUrlBytes(cacheKey,url,fallbackUrl){
if(rawSampleBytes.has(cacheKey))return Promise.resolve(rawSampleBytes.get(cacheKey));
if(rawFetchInflight.has(cacheKey))return rawFetchInflight.get(cacheKey);
var tryFetch=function(u){
var ctrl=typeof AbortController!=='undefined'?new AbortController():null;
var timer=ctrl?setTimeout(function(){try{ctrl.abort();}catch(_){}},10000):null;
return fetch(u,ctrl?{signal:ctrl.signal}:undefined)
.then(function(r){return(r&&r.ok?r.arrayBuffer():null);})
.catch(function(){return null;})
.finally(function(){if(timer)clearTimeout(timer);});
};
var p=tryFetch(url).then(function(arr){
if(arr){rawSampleBytes.set(cacheKey,arr);return arr;}
if(fallbackUrl){
return tryFetch(fallbackUrl).then(function(fb){
if(fb)rawSampleBytes.set(cacheKey,fb);
return fb||null;
});
}
return null;
}).finally(function(){
rawFetchInflight.delete(cacheKey);
});
rawFetchInflight.set(cacheKey,p);
return p;
}
var prefetchStarted=false;
function prefetchSampleBytes(fullSet){
var stage1Count=IS_COMPACT_DEVICE?9:12;
var list=fullSet?SALAMANDER_SAMPLES:SALAMANDER_SAMPLES.slice(0,stage1Count);
var tasks=[];
list.forEach(function(pair,idx){
var midi=pair[0],note=pair[1];
var isStage1=idx<stage1Count;
if(!pianoMedBuffers.has(midi)){
tasks.push(fetchUrlBytes('med:' + midi,PIANO_MULTI_BASE + note + 'v10.mp3',SALAMANDER_BASE + note + '.mp3'));
}
if((!IS_COMPACT_DEVICE||isStage1)&&!pianoSoftBuffers.has(midi)){
tasks.push(fetchUrlBytes('soft:' + midi,PIANO_MULTI_BASE + note + 'v4.mp3',null));
}
if(!IS_COMPACT_DEVICE&&fullSet&&!pianoLoudBuffers.has(midi)){
tasks.push(fetchUrlBytes('loud:' + midi,PIANO_MULTI_BASE + note + 'v12.mp3',null));
}
});
if(!prefetchStarted&&!fullSet){
prefetchStarted=true;
if(!IS_COMPACT_DEVICE){
Promise.all(tasks).then(function(){
var idleFn=window.requestIdleCallback||function(cb){setTimeout(cb,350);};
idleFn(function(){prefetchSampleBytes(true);});
}).catch(function(){});
}
}
return Promise.all(tasks);
}
function trimAudioBuffer(ctx,decoded,maxDurSec){
if(!decoded||!ctx)return decoded;
var chs=decoded.numberOfChannels||1;
var needTrim=decoded.duration>maxDurSec + 0.25;
var needMono=IS_COMPACT_DEVICE&&chs>1;
if(!needTrim&&!needMono)return decoded;
try{
var sr=decoded.sampleRate||ctx.sampleRate||48000;
var keepFrames=needTrim?Math.min(decoded.length,Math.floor(sr*maxDurSec)):decoded.length;
if(keepFrames<=0)return decoded;
var outChs=needMono?1:chs;
var out=ctx.createBuffer(outChs,keepFrames,sr);
var fadeLen=needTrim?Math.min(keepFrames,Math.floor(sr*0.05)):0;
var fadeStart=keepFrames - fadeLen;
if(needMono){
var dstMono=out.getChannelData(0);
var srcL=decoded.getChannelData(0);
var srcR=chs>1?decoded.getChannelData(1):null;
for(var m=0;m<keepFrames;m++){
dstMono[m]=srcR?(srcL[m]+ srcR[m])*0.5:srcL[m];
}
for(var fi=0;fi<fadeLen;fi++){
dstMono[fadeStart + fi]*=(1 - fi / fadeLen);
}
}else{
for(var c=0;c<chs;c++){
var srcData=decoded.getChannelData(c);
var dstData=out.getChannelData(c);
dstData.set(srcData.subarray(0,keepFrames));
for(var i=0;i<fadeLen;i++){
dstData[fadeStart + i]*=(1 - i / fadeLen);
}
}
}
return out;
}catch(_){
return decoded;
}
}
function decodeAudioBufferSafe(ctx,arr){
if(!ctx||!arr||(arr.byteLength===0))return Promise.resolve(null);
var maxDur=IS_COMPACT_DEVICE?4.5:8.5;
var copy=arr;
try{
if(typeof arr.slice==='function')copy=arr.slice(0);
}catch(_){
return Promise.resolve(null);
}
return new Promise(function(resolve){
var settled=false;
var timer=null;
var done=function(buf){
if(settled)return;
settled=true;
if(timer){clearTimeout(timer);timer=null;}
resolve(buf?trimAudioBuffer(ctx,buf,maxDur):null);
};
timer=setTimeout(function(){done(null);},6000);
try{
var ret=ctx.decodeAudioData(copy,function(decoded){done(decoded);},function(){done(null);});
if(ret&&typeof ret.then==='function'){
ret.then(function(decoded){done(decoded);},function(){done(null);});
}
}catch(_){
done(null);
}
});
}
function warmupSamples(){
if(sampleLoadState==='ready')return Promise.resolve();
if(sampleLoadState==='offline'){
if(Date.now()- lastSampleFailMs<=4000||(typeof navigator!=='undefined'&&navigator.onLine===false)){
return Promise.resolve();
}
sampleLoadState='idle';
}
if(sampleLoadState==='loading'&&decodePromise)return decodePromise;
var ctx=ensureAudioContext();
if(!ctx)return Promise.resolve();
sampleLoadState='loading';
notifySampleState();
var okCount=0;
var decodeItem=function(cacheKey,mapRef,midi,url,fb){
if(mapRef.has(midi)){rawSampleBytes.delete(cacheKey);okCount++;return Promise.resolve();}
return fetchUrlBytes(cacheKey,url,fb).then(function(arr){
if(!arr)return;
rawSampleBytes.delete(cacheKey);
return decodeAudioBufferSafe(ctx,arr).then(function(decoded){
if(decoded){
mapRef.set(midi,decoded);
okCount++;
notifySampleState();
}
});
}).catch(function(){});
};
var buildJobs=function(list,includeSoft,includeLoud){
var jobs=[];
list.forEach(function(pair){
var midi=pair[0],note=pair[1];
jobs.push(function(){return decodeItem('med:' + midi,pianoMedBuffers,midi,PIANO_MULTI_BASE + note + 'v10.mp3',SALAMANDER_BASE + note + '.mp3');});
if(includeSoft){
jobs.push(function(){return decodeItem('soft:' + midi,pianoSoftBuffers,midi,PIANO_MULTI_BASE + note + 'v4.mp3',null);});
}
if(includeLoud){
jobs.push(function(){return decodeItem('loud:' + midi,pianoLoudBuffers,midi,PIANO_MULTI_BASE + note + 'v12.mp3',null);});
}
});
return jobs;
};
var runPaced=function(jobs,concurrency){
var idx=0;
var workers=[];
var n=Math.min(concurrency,jobs.length);
for(var w=0;w<n;w++){
workers.push((function next(){
if(idx>=jobs.length)return Promise.resolve();
var job=jobs[idx++];
return job().then(next,next);
})());
}
return Promise.all(workers);
};
var runIdleBackground=function(jobs){
var idx=0;
var ownerCtx=ctx;
if(idleBgTimer){clearTimeout(idleBgTimer);idleBgTimer=null;}
function step(){
idleBgTimer=null;
if(ownerCtx!==audioCtx||!audioCtx||audioCtx.state==='closed')return;
if(idx>=jobs.length){notifySampleState();return;}
if(activeVoices.size>0){
idleBgTimer=setTimeout(step,320);
return;
}
var job=jobs[idx++];
job().then(function(){
if(ownerCtx!==audioCtx||!audioCtx||audioCtx.state==='closed')return;
idleBgTimer=setTimeout(step,90);
},function(){
if(ownerCtx!==audioCtx||!audioCtx||audioCtx.state==='closed')return;
idleBgTimer=setTimeout(step,90);
});
}
idleBgTimer=setTimeout(step,300);
};
var stage1Count=9;
var stage1List=SALAMANDER_SAMPLES.slice(0,stage1Count);
var stage2List=SALAMANDER_SAMPLES.slice(stage1Count);
var stage1Concurrency=IS_COMPACT_DEVICE?3:4;
decodePromise=runPaced(buildJobs(stage1List,false,false),stage1Concurrency).then(function(){
if(okCount>0){
sampleLoadState='ready';
}else{
sampleLoadState='offline';
lastSampleFailMs=Date.now();
}
notifySampleState();
if(okCount>0){
var bgJobs=[];
if(!IS_COMPACT_DEVICE){
stage1List.forEach(function(pair){
var midi=pair[0],note=pair[1];
bgJobs.push(function(){return decodeItem('soft:' + midi,pianoSoftBuffers,midi,PIANO_MULTI_BASE + note + 'v4.mp3',null);});
bgJobs.push(function(){return decodeItem('loud:' + midi,pianoLoudBuffers,midi,PIANO_MULTI_BASE + note + 'v12.mp3',null);});
});
}
bgJobs=bgJobs.concat(buildJobs(stage2List,!IS_COMPACT_DEVICE,!IS_COMPACT_DEVICE));
runIdleBackground(bgJobs);
}
}).finally(function(){
decodePromise=null;
});
return decodePromise;
}
function ensurePianoReady(timeoutMs){
var ctx=unlockAudio();
if(!ctx)return Promise.resolve(null);
ensureReverbBufferReady();
var settleP=ensureAudioRunningAndSettled();
var needsSamples=sampleLoadState!=='ready'&&sampleLoadState!=='offline';
if(!needsSamples){
return settleP.then(function(){return ctx;});
}
var waitSamplesP=warmupSamples();
var reqWait=(Number.isFinite(timeoutMs)&&timeoutMs>0)?timeoutMs:1800;
var maxWait=pianoMedBuffers.size<3
?Math.max(2600,Math.min(3800,Math.max(reqWait,2600)))
:Math.max(350,Math.min(3500,reqWait));
var raceP=new Promise(function(resolve){
var done=false;
var timer=setTimeout(function(){if(!done){done=true;resolve();}},maxWait);
waitSamplesP.then(function(){
if(!done){done=true;clearTimeout(timer);resolve();}
}).catch(function(){
if(!done){done=true;clearTimeout(timer);resolve();}
});
});
return Promise.all([settleP,raceP]).then(function(){return ctx;});
}
function findNearestFrom(mapRef,midi,readyFlag){
var bestMidi=null,bestDist=Infinity;
mapRef.forEach(function(_,k){
var dist=Math.abs(k - midi);
if(dist<bestDist){bestDist=dist;bestMidi=k;}
});
if(bestMidi==null||(!readyFlag&&bestDist>5))return null;
return{sampleMidi:bestMidi,dist:bestDist,buffer:mapRef.get(bestMidi)};
}
function computeEnvelopeGain(now,startTime,attackEnd,peak,sustainEnd,sustainLevel,stopAt){
if(now<=startTime)return 0.0001;
if(now<attackEnd)return Math.max(0.0001,0.0001 +(peak - 0.0001)*((now - startTime)/ Math.max(0.001,attackEnd - startTime)));
if(now<sustainEnd)return Math.max(0.0001,peak*Math.pow(sustainLevel / peak,(now - attackEnd)/ Math.max(0.001,sustainEnd - attackEnd)));
if(now<stopAt)return Math.max(0.0001,sustainLevel*Math.pow(0.0001 / sustainLevel,(now - sustainEnd)/ Math.max(0.001,stopAt - sustainEnd)));
return 0.0001;
}
function registerVoice(vObj,stopAt,primarySrc,outNode,extraNodes){
cancelSilentAudioIdlePause();
activeVoices.add(vObj);
var cleaned=false;
var timer=null;
var cleanup=function(){
if(cleaned)return;
cleaned=true;
if(timer){clearTimeout(timer);timer=null;}
activeVoices.delete(vObj);
if(primarySrc){try{primarySrc.onended=null;}catch(_){}}
if(outNode){try{outNode.disconnect();}catch(_){}}
if(extraNodes){
for(var ni=0;ni<extraNodes.length;ni++){
if(extraNodes[ni]){try{extraNodes[ni].disconnect();}catch(_){}}
}
}
vObj._cleanup=null;
vObj._cancelTimer=null;
vObj._rescheduleCleanup=null;
if(activeVoices.size===0)scheduleSilentAudioIdlePause();
};
vObj._cleanup=cleanup;
vObj._cancelTimer=function(){
if(timer){clearTimeout(timer);timer=null;}
if(primarySrc){try{primarySrc.onended=null;}catch(_){}}
};
vObj._rescheduleCleanup=function(endCtxTime){
if(cleaned)return;
if(timer){clearTimeout(timer);timer=null;}
if(audioCtx&&audioCtx.state!=='closed'){
var ms=Math.max(60,Math.ceil((endCtxTime - audioCtx.currentTime)*1000)+ 120);
timer=setTimeout(cleanup,ms);
}else{
cleanup();
}
};
if(primarySrc){
try{primarySrc.onended=cleanup;}catch(_){}
}
if(audioCtx){
var ms=Math.max(80,Math.ceil((stopAt - audioCtx.currentTime)*1000)+ 220);
timer=setTimeout(cleanup,ms);
}
}
function playSampledPiano(midi,startTime,durSec,velocity,opts){
if(!audioCtx||audioCtx.state==='closed')return false;
ensureReverbBufferReady();
var isReady=sampleLoadState==='ready';
var softHit=findNearestFrom(pianoSoftBuffers,midi,isReady);
var medHit=findNearestFrom(pianoMedBuffers,midi,isReady);
var loudHit=findNearestFrom(pianoLoudBuffers,midi,isReady);
if(!softHit&&!medHit&&!loudHit)return false;
startTime=Math.max(audioCtx.currentTime + 0.005,startTime);
var hand=opts.hand||'rh';
var voice=opts.voice||(hand==='rh'?'soprano':'bass');
var pedaled=Boolean(opts.pedaled);
var velNorm=Math.max(0,Math.min(1,(velocity - 0.30)/ 0.64));
var hit=null;
var layerGain=1.0;
if(velocity<0.57&&softHit&&softHit.dist<=4){
hit=softHit;
layerGain=1.22;
}else if(velocity>=0.85&&loudHit&&loudHit.dist<=4){
hit=loudHit;
layerGain=0.88;
}else if(medHit){
hit=medHit;
layerGain=1.0;
}else{
hit=softHit||loudHit;
layerGain=hit===softHit?1.22:0.88;
}
var g=audioCtx.createGain();
g.gain.value=0.0001;
var noteFilter=audioCtx.createBiquadFilter();
noteFilter.type='lowpass';
var hammerCutoff=Math.min(11200,Math.max(3000,2900 + velNorm*7600 +(midi - 48)*55));
var filterEndAt=Math.max(startTime + 0.05,startTime + Math.max(0.45,durSec));
noteFilter.frequency.value=hammerCutoff;
noteFilter.frequency.setValueAtTime(hammerCutoff,startTime);
noteFilter.frequency.exponentialRampToValueAtTime(Math.max(2200,hammerCutoff*0.72),filterEndAt);
var peak=Math.min(0.76,Math.max(0.05,Math.pow(velocity,1.32)*0.74*layerGain));
var attackEnd=startTime + Math.max(0.004,0.006 +(1 - velNorm)*0.007);
var keyReleaseTime=Math.max(attackEnd + 0.02,startTime + Math.max(0.10,durSec));
var sustainEnd=Math.max(attackEnd + 0.02,pedaled?startTime + Math.max(durSec,midi<55?2.85:2.30):(keyReleaseTime + 0.04));
var sustainLevel=Math.max(0.02,peak*0.93);
var stopAt=Math.max(sustainEnd + 0.05,sustainEnd +(pedaled?(midi<55?1.55:1.25):(midi<52?0.34:0.24)));
g.gain.setValueAtTime(0.0001,startTime);
g.gain.linearRampToValueAtTime(peak,attackEnd);
g.gain.exponentialRampToValueAtTime(Math.max(0.0001,sustainLevel),sustainEnd);
g.gain.exponentialRampToValueAtTime(0.0001,stopAt);
noteFilter.connect(g);
var outNode=connectWithPan(g,midi,0.36,voice,opts.ignoreMix);
var src=audioCtx.createBufferSource();
src.buffer=hit.buffer;
src.playbackRate.setValueAtTime(Math.pow(2,(midi - hit.sampleMidi)/ 12),startTime);
src.connect(noteFilter);
src.start(startTime);
src.stop(stopAt + 0.05);
var sources=[src];
var vObj={
midi:midi,hand:hand,voice:voice,startTime:startTime,keyReleaseTime:keyReleaseTime,
_damped:false,_dampedAt:Infinity,
onAftertouch:function(atVal,now){
try{
noteFilter.frequency.setTargetAtTime(Math.min(12500,hammerCutoff*(0.86 + atVal*0.30)),now,0.05);
}catch(_){}
},
dampAt:function(dampTime,fadeSec){
var fs=Math.max(0.022,Number(fadeSec)||0.095);
try{
if(!audioCtx||audioCtx.state==='closed')return;
var now=audioCtx.currentTime;
var effT=Math.max(now,dampTime);
if(startTime>effT + 0.002)return;
if(vObj._damped&&vObj._dampedAt<=effT)return;
var cur=Math.max(0.0001,computeEnvelopeGain(effT,startTime,attackEnd,peak,sustainEnd,sustainLevel,stopAt));
g.gain.cancelScheduledValues(effT);
g.gain.setValueAtTime(cur,effT);
g.gain.exponentialRampToValueAtTime(0.0001,effT + fs);
sources.forEach(function(s){try{s.stop(effT + fs + 0.04);}catch(_){}});
vObj._damped=true;
vObj._dampedAt=effT;
if(vObj._rescheduleCleanup)vObj._rescheduleCleanup(effT + fs + 0.04);
}catch(_){}
},
release:function(fadeSec){
var fs=Math.max(0.015,Number(fadeSec)||0.14);
try{
if(!audioCtx||audioCtx.state==='closed'){
if(vObj._cleanup)vObj._cleanup();
return;
}
var now=audioCtx.currentTime;
if(startTime>now + 0.004){
g.gain.cancelScheduledValues(now);
g.gain.setValueAtTime(0.0001,now);
sources.forEach(function(s){try{s.stop(now);}catch(_){}});
if(vObj._cleanup)vObj._cleanup();
return;
}
var cur=Math.max(0.0001,computeEnvelopeGain(now,startTime,attackEnd,peak,sustainEnd,sustainLevel,stopAt));
g.gain.cancelScheduledValues(now);
g.gain.setValueAtTime(cur,now);
g.gain.exponentialRampToValueAtTime(0.0001,now + fs);
sources.forEach(function(s){try{s.stop(now + fs + 0.04);}catch(_){}});
vObj._damped=true;
vObj._dampedAt=now;
if(vObj._rescheduleCleanup)vObj._rescheduleCleanup(now + fs + 0.04);
}catch(_){}
}
};
registerVoice(vObj,stopAt,sources[0],outNode,[src,noteFilter,g]);
return true;
}
function makeOscVoice(midi,startTime,durSec,velocity,opts,partials,config){
if(!audioCtx||audioCtx.state==='closed')return;
ensureReverbBufferReady();
startTime=Math.max(audioCtx.currentTime + 0.005,startTime);
var hand=opts.hand||'rh';
var voice=opts.voice||(hand==='rh'?'soprano':'bass');
var pedaled=Boolean(opts.pedaled);
var freq=midiToFreq(midi);
var vGain=audioCtx.createGain();
vGain.gain.value=0.0001;
var filter=audioCtx.createBiquadFilter();
filter.type='lowpass';
var startCutoff=config.startCutoff(freq,velocity);
var endCutoff=config.endCutoff(freq,velocity);
filter.frequency.value=startCutoff;
filter.frequency.setValueAtTime(startCutoff,startTime);
if(endCutoff!==startCutoff){
filter.frequency.exponentialRampToValueAtTime(Math.max(360,endCutoff),startTime + Math.max(0.28,durSec*0.85));
}
filter.Q.value=config.q||0.8;
var peak=Math.min(config.maxPeak||0.62,Math.max(0.06,velocity*(config.velScale||0.48)));
var attackEnd=startTime + Math.max(0.004,config.attackSec||0.008);
var keyReleaseTime=Math.max(attackEnd + 0.02,startTime + Math.max(0.10,durSec));
var sustainEnd=Math.max(attackEnd + 0.02,config.sustained
?keyReleaseTime +(pedaled?0.35:0.02)
:(pedaled?startTime + Math.max(durSec,midi<55?2.4:1.9):keyReleaseTime));
var sustainLevel=Math.max(0.025,peak*(config.sustainRatio||0.48));
var releaseTail=Math.max(0.05,config.sustained?(pedaled?0.55:0.14):(pedaled?(midi<55?1.25:0.98):(midi<52?0.22:0.16)));
var stopAt=sustainEnd + releaseTail;
vGain.gain.setValueAtTime(0.0001,startTime);
vGain.gain.linearRampToValueAtTime(peak,attackEnd);
if(config.sustained){
vGain.gain.setValueAtTime(Math.max(0.0001,peak*(config.sustainRatio||0.92)),sustainEnd);
}else{
vGain.gain.exponentialRampToValueAtTime(Math.max(0.0001,sustainLevel),sustainEnd);
}
vGain.gain.exponentialRampToValueAtTime(0.0001,stopAt);
filter.connect(vGain);
var outNode=connectWithPan(vGain,midi,config.panWidth||0.22,voice,opts.ignoreMix);
var oscs=[];
var extraNodes=[filter,vGain];
var lfo=null;
var lfoGain=null;
if(config.vibratoHz&&durSec>0.22){
try{
lfo=audioCtx.createOscillator();
lfoGain=audioCtx.createGain();
lfo.frequency.setValueAtTime(config.vibratoHz,startTime);
lfoGain.gain.setValueAtTime(0,startTime);
lfoGain.gain.linearRampToValueAtTime(config.vibratoCents||6.5,startTime + Math.min(0.35,durSec*0.5));
lfo.connect(lfoGain);
lfo.start(startTime);
lfo.stop(stopAt + 0.05);
extraNodes.push(lfo,lfoGain);
}catch(_){lfo=null;lfoGain=null;}
}
partials.forEach(function(p){
if(freq*p.mult>11000)return;
var osc=audioCtx.createOscillator();
var og=audioCtx.createGain();
osc.type=p.type;
osc.frequency.setValueAtTime(freq*p.mult,startTime);
osc.detune.setValueAtTime(p.detune||0,startTime);
og.gain.setValueAtTime(p.amp,startTime);
if(config.harmonicDecay&&p.mult>=2){
og.gain.exponentialRampToValueAtTime(0.008,startTime + Math.max(0.18,durSec / p.mult));
}
if(lfoGain&&p.mult===1)lfoGain.connect(osc.detune);
osc.connect(og);
og.connect(filter);
osc.start(startTime);
osc.stop(stopAt + 0.05);
oscs.push(osc);
extraNodes.push(osc,og);
});
var vObj={
midi:midi,hand:hand,voice:voice,startTime:startTime,keyReleaseTime:keyReleaseTime,
_damped:false,_dampedAt:Infinity,
dampAt:function(dampTime,fadeSec){
var fs=Math.max(0.015,Number(fadeSec)||0.065);
try{
if(!audioCtx||audioCtx.state==='closed')return;
var now=audioCtx.currentTime;
var effT=Math.max(now,dampTime);
if(startTime>effT + 0.002)return;
if(vObj._damped&&vObj._dampedAt<=effT)return;
var cur=Math.max(0.0001,computeEnvelopeGain(effT,startTime,attackEnd,peak,sustainEnd,sustainLevel,stopAt));
vGain.gain.cancelScheduledValues(effT);
vGain.gain.setValueAtTime(cur,effT);
vGain.gain.exponentialRampToValueAtTime(0.0001,effT + fs);
oscs.forEach(function(o){try{o.stop(effT + fs + 0.04);}catch(_){}});
if(lfo)try{lfo.stop(effT + fs + 0.04);}catch(_){}
vObj._damped=true;
vObj._dampedAt=effT;
if(vObj._rescheduleCleanup)vObj._rescheduleCleanup(effT + fs + 0.04);
}catch(_){}
},
release:function(fadeSec){
var fs=Math.max(0.015,Number(fadeSec)||0.12);
try{
if(!audioCtx||audioCtx.state==='closed'){
if(vObj._cleanup)vObj._cleanup();
return;
}
var now=audioCtx.currentTime;
if(startTime>now + 0.004){
vGain.gain.cancelScheduledValues(now);
vGain.gain.setValueAtTime(0.0001,now);
oscs.forEach(function(o){try{o.stop(now);}catch(_){}});
if(lfo)try{lfo.stop(now);}catch(_){}
if(vObj._cleanup)vObj._cleanup();
return;
}
var cur=Math.max(0.0001,computeEnvelopeGain(now,startTime,attackEnd,peak,sustainEnd,sustainLevel,stopAt));
vGain.gain.cancelScheduledValues(now);
vGain.gain.setValueAtTime(cur,now);
vGain.gain.exponentialRampToValueAtTime(0.0001,now + fs);
oscs.forEach(function(o){try{o.stop(now + fs + 0.04);}catch(_){}});
if(lfo)try{lfo.stop(now + fs + 0.04);}catch(_){}
vObj._damped=true;
vObj._dampedAt=now;
if(vObj._rescheduleCleanup)vObj._rescheduleCleanup(now + fs + 0.04);
}catch(_){}
}
};
registerVoice(vObj,stopAt,oscs[0],outNode,extraNodes);
}
function playSynthPiano(midi,startTime,durSec,velocity,opts){
makeOscVoice(midi,startTime,durSec,velocity,opts,[
{mult:1.0,detune:-1.1,type:'sine',amp:0.68},
{mult:1.0,detune:1.1,type:'triangle',amp:0.28},
{mult:2.0,detune:0.6,type:'sine',amp:0.19},
{mult:3.0,detune:-0.8,type:'sine',amp:0.065},
{mult:4.0,detune:0.4,type:'sine',amp:0.024}
],{
startCutoff:function(freq,vel){return Math.min(4200,Math.max(1100,freq*(3.8 + vel*2.8)));},
endCutoff:function(freq){return Math.max(420,freq*1.75);},
maxPeak:0.56,velScale:0.46,attackSec:0.008,sustainRatio:0.42,harmonicDecay:true,sustained:false
});
}
function schedulePianoVoice(midi,startTime,durationSec,velocity,opts){
if(!audioCtx||audioCtx.state==='closed'||!Number.isFinite(midi))return;
ensureReverbBufferReady();
if(audioCtx.state!=='running'){
try{
var rp=audioCtx.resume();
if(rp&&typeof rp.catch==='function')rp.catch(function(){});
}catch(_){}
}
var o=opts||{};
var clamped=Math.max(21,Math.min(108,Math.round(midi)));
var hand=o.hand||'rh';
var voice=o.voice||(hand==='rh'?'soprano':'bass');
var dampAtT=startTime + 0.022;
activeVoices.forEach(function(v){
if(v.voice===voice&&v.startTime<startTime - 0.002&&typeof v.dampAt==='function'&&(!v._damped||v._dampedAt>dampAtT)){
v.dampAt(dampAtT,v.midi<55?0.115:0.090);
}
});
recordMidiEvent({
time:startTime,status:0x90,channel:0,midi:clamped,
velocity:Math.max(1,Math.min(127,Math.round(velocity*127))),
hand:hand,voice:voice,label:'NOTE_ON'
});
if(!playSampledPiano(clamped,startTime,durationSec,velocity,o)){
playSynthPiano(clamped,startTime,durationSec,velocity,o);
}
}
function releasePianoNaturally(){
var list=Array.from(activeVoices);
for(var i=0;i<list.length;i++){
list[i].release(list[i].midi<56?0.55:0.42);
}
activeVoices.clear();
sendMidiCC64(0,audioCtx&&audioCtx.state!=='closed'?audioCtx.currentTime:0);
}
function dampPianoQuickly(){
var list=Array.from(activeVoices);
for(var i=0;i<list.length;i++){
list[i].release(0.12);
}
activeVoices.clear();
sendMidiCC64(0,audioCtx&&audioCtx.state!=='closed'?audioCtx.currentTime:0);
}
function auditionSingleNote(midi){
ensurePianoReady(1800).then(function(ctx){
if(!ctx)return;
schedulePianoVoice(midi,ctx.currentTime + 0.028,0.85,95 / 127,{
hand:'rh',voice:'soprano',pedaled:false,ignoreMix:true
});
});
}
function auditionChord(chordOrNotes){
if(!chordOrNotes)return;
ensurePianoReady(1800).then(function(ctx){
if(!ctx)return;
var t0=ctx.currentTime + 0.030;
var voices=null;
if(!Array.isArray(chordOrNotes)&&Number.isFinite(chordOrNotes.bassMidi)&&
Number.isFinite(chordOrNotes.tenorMidi)&&Number.isFinite(chordOrNotes.altoMidi)){
voices=[
{voice:'bass',midi:chordOrNotes.bassMidi},
{voice:'tenor',midi:chordOrNotes.tenorMidi},
{voice:'alto',midi:chordOrNotes.altoMidi}
];
if(Number.isFinite(chordOrNotes.sopranoMidi)){
voices.push({voice:'soprano',midi:chordOrNotes.sopranoMidi});
}
}else{
var arr=(Array.isArray(chordOrNotes)?chordOrNotes:(chordOrNotes.midiNotes||[])).slice().sort(function(a,b){return a - b;});
if(!arr.length)return;
var names=arr.length>=4?['bass','tenor','alto','soprano']:['bass','tenor','alto'];
voices=arr.map(function(m,idx){return{voice:names[Math.min(idx,names.length - 1)],midi:m};});
}
triggerAccompEvent({
voices:voices,notes:voices.map(function(v){return v.midi;}),
isChordChange:true,isFinalHarm:true,
harmIdx:chordOrNotes.harmIdx!=null?chordOrNotes.harmIdx:-1,
durPulses:2.0,kind:'chorale'
},t0,0.60,{ignoreMix:true});
});
}
function playBreathPulseTick(atTime,accent){
if(!audioCtx||audioCtx.state==='closed'||!noiseBuffer)return;
try{
var src=audioCtx.createBufferSource();
src.buffer=noiseBuffer;
var bp=audioCtx.createBiquadFilter();
bp.type='bandpass';
var tickFreq=accent?1350:980;
bp.frequency.value=tickFreq;
bp.frequency.setValueAtTime(tickFreq,atTime);
bp.Q.value=3.2;
var g=audioCtx.createGain();
g.gain.value=0.0001;
g.gain.setValueAtTime(0.0001,atTime);
g.gain.linearRampToValueAtTime(accent?0.14:0.09,atTime + 0.004);
g.gain.exponentialRampToValueAtTime(0.0001,atTime + 0.045);
src.connect(bp);
bp.connect(g);
g.connect(dryGain||masterOutGain||audioCtx.destination);
var disc=disconnectNodesSafe(src,[src,bp,g]);
disc.arm(audioCtx,atTime + 0.055);
src.start(atTime);
src.stop(atTime + 0.055);
}catch(_){}
}
function scheduleIntonationCadence(compiled,bpm,onTick,onDone){
var ctx=unlockAudio();
if(!ctx||!compiled){
if(onDone)onDone();
return function(){};
}
var cancelled=false;
var timers=[];
var secPerPulse=60 / Math.max(40,bpm||100);
var firstNote=compiled.notes&&compiled.notes[0];
var sopMidi=firstNote?firstNote.midi:67;
var chordNotes=null;
if(compiled.harmonies&&compiled.harmonies[0]){
chordNotes=compiled.harmonies[0].voices.slice();
}else{
chordNotes=[sopMidi - 12,sopMidi - 5,sopMidi];
}
var t0=ctx.currentTime + 0.050;
var vNames=['bass','tenor','alto','soprano'];
chordNotes.forEach(function(m,idx){
schedulePianoVoice(m,t0,secPerPulse*1.45,idx===chordNotes.length - 1?0.56:0.44,{
hand:idx>=chordNotes.length - 1?'rh':'lh',
voice:vNames[Math.min(idx,3)],
pedaled:true,
ignoreMix:true
});
});
playBreathPulseTick(t0,true);
if(onTick)onTick(1,2);
timers.push(setTimeout(function(){
if(cancelled)return;
var t1=ctx.currentTime + 0.01;
playBreathPulseTick(t1,false);
if(onTick)onTick(2,2);
},Math.round(secPerPulse*1000)));
timers.push(setTimeout(function(){
if(cancelled)return;
if(onDone)onDone();
},Math.round(secPerPulse*2*1000)));
return function cancel(){
cancelled=true;
timers.forEach(clearTimeout);
};
}
function getDiatonicPitchClasses(fifths){
var f=fifths||0;
var tonicPc=((f*7)% 12 + 12)% 12;
return new Set(DIATONIC_SCALE_PCS.map(function(iv){return(tonicPc + iv)% 12;}));
}
function parseChordSymbol(sym){
if(!sym)return null;
var cached=chordParseCache.get(sym);
if(cached!==undefined)return cached;
var main=sym,bass=null;
if(sym.indexOf('/')!==-1){
var sp=sym.split('/',2);
main=sp[0];
bass=sp[1];
}
var rStep=main[0].toUpperCase();
var rest=main.slice(1),rAlt=0;
if(rest.startsWith('#')){rAlt=1;rest=rest.slice(1);}
else if(rest.startsWith('b')){rAlt=-1;rest=rest.slice(1);}
var rootPc=((STEP_SEMITONE[rStep]+ rAlt)% 12 + 12)% 12;
var bassPc=rootPc;
if(bass){
var bStep=bass[0].toUpperCase();
var bRest=bass.slice(1);
var bAlt=bRest.startsWith('#')?1:(bRest.startsWith('b')?-1:0);
bassPc=((STEP_SEMITONE[bStep]+ bAlt)% 12 + 12)% 12;
}
var out={sym:sym,rootStep:rStep,rootAlter:rAlt,rootPc:rootPc,suffix:rest,bass:bass,bassPc:bassPc};
return chordParseCache.set(sym,out);
}
function analyzeChoraleChord(parsed,opts){
var o=opts||{};
var rootPc=parsed.rootPc,suffix=parsed.suffix,bassPc=parsed.bassPc;
var isCadentialDom=Boolean(o.isCadentialDom);
var canSuspend43=Boolean(o.canSuspend43);
var isMinor=suffix==='m'||suffix==='m7'||suffix==='m6'||suffix==='m9'||suffix==='minor'||suffix==='minor-seventh';
var isDim=suffix==='dim'||suffix==='dim7'||suffix==='m7b5'||suffix==='diminished';
var isAug=suffix==='aug'||suffix==='augmented';
var thirdPc=(rootPc +(isMinor||isDim?3:4))% 12;
var fifthPc=(rootPc +(isDim?6:(isAug?8:7)))% 12;
var seventhPc=null;
var cadenceType='triad';
if(isCadentialDom&&!isMinor&&!isDim&&!isAug){
if(canSuspend43){
cadenceType='sus4-3';
}else{
cadenceType='V7';
seventhPc=(rootPc + 10)% 12;
}
}
var allowedPcs=[rootPc];
var allowedMask=(1<<rootPc);
if(!(allowedMask&(1<<thirdPc))){allowedPcs.push(thirdPc);allowedMask|=(1<<thirdPc);}
if(!(allowedMask&(1<<fifthPc))){allowedPcs.push(fifthPc);allowedMask|=(1<<fifthPc);}
if(seventhPc!==null&&!(allowedMask&(1<<seventhPc))){allowedPcs.push(seventhPc);allowedMask|=(1<<seventhPc);}
return{
sym:parsed.sym,rootStep:parsed.rootStep,rootAlter:parsed.rootAlter,
suffix:parsed.suffix,bass:parsed.bass,bassPc:bassPc,
isMinor:isMinor,isDim:isDim,isAug:isAug,
isFirstInversion:bassPc===thirdPc,
cadenceType:cadenceType,
rootPc:rootPc,thirdPc:thirdPc,fifthPc:fifthPc,seventhPc:seventhPc,
allowedPcs:allowedPcs,allowedMask:allowedMask
};
}
function enumerateSATBFlat(chordSpec,sopranoMidi){
var rootPc=chordSpec.rootPc,thirdPc=chordSpec.thirdPc,fifthPc=chordSpec.fifthPc;
var seventhPc=chordSpec.seventhPc,bassPc=chordSpec.bassPc;
var isFirstInversion=chordSpec.isFirstInversion,cadenceType=chordSpec.cadenceType;
var s=Math.round(sopranoMidi);
var sevKey=seventhPc===null?-1:seventhPc;
var cacheKey=rootPc + ':' + thirdPc + ':' + fifthPc + ':' + sevKey + ':' + bassPc + ':' +(isFirstInversion?1:0)+ ':' + cadenceType + ':' + s;
var cached=satbCandCache.get(cacheKey);
if(cached!==undefined)return cached;
var allowedMask=chordSpec.allowedMask;
if(allowedMask===undefined){
allowedMask=0;
var ap=chordSpec.allowedPcs;
for(var ai0=0;ai0<ap.length;ai0++)allowedMask|=(1<<ap[ai0]);
}
var sPc=((s % 12)+ 12)% 12;
var innerMin=s - 12;
if(innerMin<43)innerMin=43;
var innerStart=innerMin<45?45:innerMin;
var innerPool=[];
var innerPcs=[];
for(var m=innerStart;m<=s;m++){
var pc=((m % 12)+ 12)% 12;
if(allowedMask&(1<<pc)){
innerPool.push(m);
innerPcs.push(pc);
}
}
if(innerPool.length<2){
innerPool.length=0;
innerPcs.length=0;
for(var m2=innerMin;m2<=s;m2++){
innerPool.push(m2);
innerPcs.push(((m2 % 12)+ 12)% 12);
}
}
var bassPool=[];
for(var b=36;b<=57;b++){
if(((b % 12)+ 12)% 12===bassPc)bassPool.push(b);
}
var outB=[];
var outT=[];
var outA=[];
var outTPc=[];
var outAPc=[];
var outScore=[];
var isV7=cadenceType==='V7'&&sevKey>=0;
var bHasRoot=bassPc===rootPc;
var bHasThird=bassPc===thirdPc;
var bHasFifth=bassPc===fifthPc;
var bHasSev=sevKey>=0&&bassPc===sevKey;
var sHasRoot=sPc===rootPc;
var sHasThird=sPc===thirdPc;
var sHasFifth=sPc===fifthPc;
var sHasSev=sevKey>=0&&sPc===sevKey;
var baseRootCnt=(bHasRoot?1:0)+(sHasRoot?1:0);
var baseThirdCnt=(bHasThird?1:0)+(sHasThird?1:0);
var baseFifthCnt=(bHasFifth?1:0)+(sHasFifth?1:0);
var baseSevCnt=(bHasSev?1:0)+(sHasSev?1:0);
var innerLen=innerPool.length;
for(var bi=0;bi<bassPool.length;bi++){
var bVal=bassPool[bi];
for(var ti=0;ti<innerLen;ti++){
var t=innerPool[ti];
if(t<=bVal + 2)continue;
var tPc=innerPcs[ti];
var btRoot=baseRootCnt +(tPc===rootPc?1:0);
var btThird=baseThirdCnt +(tPc===thirdPc?1:0);
var btFifth=baseFifthCnt +(tPc===fifthPc?1:0);
var btSev=baseSevCnt +(sevKey>=0&&tPc===sevKey?1:0);
for(var ai=ti;ai<innerLen;ai++){
var a=innerPool[ai];
if(a>s)continue;
var aPc=innerPcs[ai];
var rootCnt=btRoot +(aPc===rootPc?1:0);
if(rootCnt===0)continue;
var thirdCnt=btThird +(aPc===thirdPc?1:0);
if(thirdCnt===0)continue;
var sevCnt=btSev +(sevKey>=0&&aPc===sevKey?1:0);
if(isV7&&sevCnt===0)continue;
if(sevCnt>1)continue;
if(isFirstInversion&&thirdCnt>1)continue;
var fifthCnt=btFifth;
if(aPc!==rootPc&&aPc!==thirdPc&&aPc===fifthPc)fifthCnt++;
var staticScore=0;
if(rootCnt===2)staticScore -=2.8;
else if(rootCnt===1&&cadenceType!=='V7')staticScore +=1.4;
if(fifthCnt>=1)staticScore -=2.4;
else staticScore +=1.6;
if(thirdCnt>1)staticScore +=3.8;
if(t<a&&a<s)staticScore -=1.1;
else staticScore +=2.2;
if(a - t>9)staticScore +=1.8;
if(t - bVal>17)staticScore +=(t - bVal - 17)*0.45;
if(bVal<40)staticScore +=(40 - bVal)*0.35;
if(bVal>55)staticScore +=(bVal - 55)*0.6;
if(t<48)staticScore +=(48 - t)*0.5;
if(a>71)staticScore +=(a - 71)*0.6;
outB.push(bVal);
outT.push(t);
outA.push(a);
outTPc.push(tPc);
outAPc.push(aPc);
outScore.push(staticScore);
}
}
}
if(!outB.length){
for(var bIdx=0;bIdx<bassPool.length;bIdx++){
var bb=bassPool[bIdx];
for(var ti2=0;ti2<innerLen;ti2++){
var tt=innerPool[ti2];
if(tt<=bb)continue;
var tPc2=innerPcs[ti2];
for(var ai2=0;ai2<innerLen;ai2++){
var aa=innerPool[ai2];
if(aa<tt||aa>s)continue;
var aPc2=innerPcs[ai2];
if(!(bHasRoot||tPc2===rootPc||aPc2===rootPc||sHasRoot))continue;
if(!(bHasThird||tPc2===thirdPc||aPc2===thirdPc||sHasThird))continue;
outB.push(bb);
outT.push(tt);
outA.push(aa);
outTPc.push(tPc2);
outAPc.push(aPc2);
outScore.push(8.0);
}
}
}
}
if(!outB.length){
var bf=36 + bassPc;
var af=Math.max(s - 12,Math.min(s - 3,bf + 12));
var tf=Math.max(s - 12,Math.min(af - 3,bf + 7));
outB.push(bf);
outT.push(tf);
outA.push(af);
outTPc.push(((tf % 12)+ 12)% 12);
outAPc.push(((af % 12)+ 12)% 12);
outScore.push(20.0);
}
var n=outB.length;
var flat={
len:n,
s:s,
bass:new Int16Array(outB),
tenor:new Int16Array(outT),
alto:new Int16Array(outA),
tPc:new Uint8Array(outTPc),
aPc:new Uint8Array(outAPc),
score:new Float64Array(outScore)
};
return satbCandCache.set(cacheKey,flat);
}
function flatCandToObject(flat,idx){
var bVal=flat.bass[idx];
var tVal=flat.tenor[idx];
var aVal=flat.alto[idx];
var sVal=flat.s;
return{
voices:[bVal,tVal,aVal,sVal],
bassMidi:bVal,tenorMidi:tVal,altoMidi:aVal,sopranoMidi:sVal,
staticScore:flat.score[idx]
};
}
function enumerateSATBCandidates(chordSpec,sopranoMidi){
var flat=enumerateSATBFlat(chordSpec,sopranoMidi);
var results=new Array(flat.len);
for(var i=0;i<flat.len;i++){
results[i]=flatCandToObject(flat,i);
}
return results;
}
function hasParallelFifthOrOctave(prevVoices,currVoices){
if(!prevVoices||!currVoices||prevVoices.length<4||currVoices.length<4)return false;
var p0=prevVoices[0],p1=prevVoices[1],p2=prevVoices[2],p3=prevVoices[3];
var c0=currVoices[0],c1=currVoices[1],c2=currVoices[2],c3=currVoices[3];
var d0=c0 - p0,d1=c1 - p1,d2=c2 - p2,d3=c3 - p3;
var pd,cd,pm,cm;
if(d0!==0&&d1!==0&&d0*d1>0){
pd=p1 - p0;if(pd<0)pd=-pd;pm=pd % 12;
if(pm===0||pm===7){cd=c1 - c0;if(cd<0)cd=-cd;cm=cd % 12;if(pm===cm)return true;}
}
if(d0!==0&&d2!==0&&d0*d2>0){
pd=p2 - p0;if(pd<0)pd=-pd;pm=pd % 12;
if(pm===0||pm===7){cd=c2 - c0;if(cd<0)cd=-cd;cm=cd % 12;if(pm===cm)return true;}
}
if(d0!==0&&d3!==0&&d0*d3>0){
pd=p3 - p0;if(pd<0)pd=-pd;pm=pd % 12;
if(pm===0||pm===7){cd=c3 - c0;if(cd<0)cd=-cd;cm=cd % 12;if(pm===cm)return true;}
}
if(d1!==0&&d2!==0&&d1*d2>0){
pd=p2 - p1;if(pd<0)pd=-pd;pm=pd % 12;
if(pm===0||pm===7){cd=c2 - c1;if(cd<0)cd=-cd;cm=cd % 12;if(pm===cm)return true;}
}
if(d1!==0&&d3!==0&&d1*d3>0){
pd=p3 - p1;if(pd<0)pd=-pd;pm=pd % 12;
if(pm===0||pm===7){cd=c3 - c1;if(cd<0)cd=-cd;cm=cd % 12;if(pm===cm)return true;}
}
if(d2!==0&&d3!==0&&d2*d3>0){
pd=p3 - p2;if(pd<0)pd=-pd;pm=pd % 12;
if(pm===0||pm===7){cd=c3 - c2;if(cd<0)cd=-cd;cm=cd % 12;if(pm===cm)return true;}
}
return false;
}
function satbTransitionCost(prevCand,currCand,prevSpec){
var p=prevCand.voices;
var c=currCand.voices;
if(hasParallelFifthOrOctave(p,c))return 100000;
var cost=0;
if(c[1]>p[2]||c[2]<p[1]||c[0]>=p[1]||c[1]<=p[0])cost +=18.0;
for(var v=1;v<=2;v++){
var move=Math.abs(c[v]- p[v]);
if(move===0)cost -=2.4;
else if(move<=2)cost +=0.35*move;
else if(move<=4)cost +=2.2 +(move - 2)*0.9;
else cost +=5.5 +(move - 4)*1.8;
}
var bMove=Math.abs(c[0]- p[0]);
if(bMove===0)cost -=0.8;
else if(bMove<=2)cost +=0.25;
else if(bMove===5||bMove===7||bMove===12)cost +=0.7;
else if(bMove<=4)cost +=0.9;
else cost +=3.5 +(bMove - 5)*0.8;
var dB=c[0]- p[0];
var dS=c[3]- p[3];
if(dB!==0&&dS!==0){
if(dB*dS<0)cost -=2.6;
else{
cost +=1.6;
var outerMod=Math.abs(c[3]- c[0])% 12;
if((outerMod===0||outerMod===7)&&Math.abs(dS)>2)cost +=9.5;
}
if(dB*dS<0){
var prevOuter=Math.abs(p[3]- p[0])% 12;
var currOuter=Math.abs(c[3]- c[0])% 12;
if((prevOuter===0&&currOuter===0)||(prevOuter===7&&currOuter===7))cost +=12.0;
}
}
if(prevSpec&&prevSpec.cadenceType==='V7'&&prevSpec.seventhPc!==null){
for(var vv=1;vv<=2;vv++){
var pPc=((p[vv]% 12)+ 12)% 12;
if(pPc===prevSpec.seventhPc){
var diff=c[vv]- p[vv];
if(diff===-1||diff===-2)cost -=4.2;
else cost +=6.0;
}else if(pPc===prevSpec.thirdPc){
if(c[vv]- p[vv]===1)cost -=2.6;
}
}
}
return cost;
}
function cloneChordSpec(sp){
if(!sp)return sp;
return{
sym:sp.sym,rootStep:sp.rootStep,rootAlter:sp.rootAlter,
suffix:sp.suffix,bass:sp.bass,bassPc:sp.bassPc,
isMinor:sp.isMinor,isDim:sp.isDim,isAug:sp.isAug,
isFirstInversion:sp.isFirstInversion,
cadenceType:sp.cadenceType,
rootPc:sp.rootPc,thirdPc:sp.thirdPc,fifthPc:sp.fifthPc,seventhPc:sp.seventhPc,
allowedPcs:sp.allowedPcs?sp.allowedPcs.slice():[]
};
}
function cloneSATBCand(ch){
if(!ch)return ch;
return{
voices:ch.voices?ch.voices.slice():[],
bassMidi:ch.bassMidi,tenorMidi:ch.tenorMidi,altoMidi:ch.altoMidi,sopranoMidi:ch.sopranoMidi,
staticScore:ch.staticScore
};
}
function cloneSATBHarmonies(list){
var out=new Array(list.length);
for(var i=0;i<list.length;i++){
var h=list[i];
var sus=h.suspension?{voice:h.suspension.voice,fromMidi:h.suspension.fromMidi,toMidi:h.suspension.toMidi,resolvePulse:h.suspension.resolvePulse}:null;
out[i]={
harmIdx:h.harmIdx,seqPulse:h.seqPulse,durPulses:h.durPulses,sym:h.sym,fifths:h.fifths,
cadenceType:h.cadenceType,spec:cloneChordSpec(h.spec),voices:h.voices?h.voices.slice():[],
bassMidi:h.bassMidi,tenorMidi:h.tenorMidi,altoMidi:h.altoMidi,sopranoMidi:h.sopranoMidi,
upperNotes:h.upperNotes?h.upperNotes.slice():[],midiNotes:h.midiNotes?h.midiNotes.slice():[],
suspension:sus,cand:cloneSATBCand(h.cand)
};
}
return out;
}
function buildSatbCacheKey(rawHarmonies,notes,totalPulses,prevPhraseSATB){
var k=totalPulses + '|';
if(prevPhraseSATB&&prevPhraseSATB.voices){
var pv=prevPhraseSATB.voices;
k +=pv[0]+ ',' + pv[1]+ ',' + pv[2]+ ',' + pv[3];
}else{
k +='N';
}
k +='|H';
for(var i=0;i<rawHarmonies.length;i++){
var rh=rawHarmonies[i];
k +=rh.harmIdx + ',' + rh.seqPulse + ',' + rh.sym + ',' + rh.fifths + ';';
}
k +='|N';
var nLen=notes?notes.length:0;
for(var ni=0;ni<nLen;ni++){
var n=notes[ni];
k +=n.seqPulse + ',' + n.durPulses + ',' + n.midi + ';';
}
return k;
}
var dpRowA=new Float64Array(64);
var dpRowB=new Float64Array(64);
var dpBackPool=new Int32Array(2048);
var dpBackOffs=new Int32Array(128);
function solvePhraseSATB(rawHarmonies,notes,totalPulses,prevPhraseSATB){
if(!rawHarmonies||!rawHarmonies.length)return[];
var cacheKey=buildSatbCacheKey(rawHarmonies,notes,totalPulses,prevPhraseSATB);
var cached=satbSolveCache.get(cacheKey);
if(cached!==undefined)return cloneSATBHarmonies(cached);
var nCount=notes?notes.length:0;
var hCount=rawHarmonies.length;
var specs=new Array(hCount);
var maxCLen=0;
var totalBackSlots=0;
for(var i=0;i<hCount;i++){
var rh=rawHarmonies[i];
var nextP=(i + 1<hCount)?rawHarmonies[i + 1].seqPulse:totalPulses;
var durPulses=Math.max(0.5,nextP - rh.seqPulse);
var parsed=parseChordSymbol(rh.sym);
var sopranoMidi=null;
for(var k=0;k<nCount;k++){
var n=notes[k];
if(n.seqPulse<=rh.seqPulse + 0.01&&(n.seqPulse + n.durPulses)>rh.seqPulse + 0.01){
sopranoMidi=n.midi;
break;
}
}
if(sopranoMidi===null&&nCount){
var bestDist=Infinity;
for(var k2=0;k2<nCount;k2++){
var d=Math.abs(notes[k2].seqPulse - rh.seqPulse);
if(d<bestDist){bestDist=d;sopranoMidi=notes[k2].midi;}
}
}
if(sopranoMidi===null)sopranoMidi=67;
var isCadentialDom=false;
var canSuspend43=false;
if(hCount>=2&&i===hCount - 2){
var finalParsed=parseChordSymbol(rawHarmonies[hCount - 1].sym);
if(parsed&&finalParsed){
var rootUp5=(parsed.rootPc - finalParsed.rootPc + 12)% 12===7;
var isMajorDom=!parsed.suffix||parsed.suffix==='7'||parsed.suffix==='sus4'||parsed.suffix==='7sus4';
if((rootUp5&&isMajorDom)||parsed.suffix==='7'||parsed.suffix==='sus4'||parsed.suffix==='7sus4'){
isCadentialDom=true;
}
}
}
if(isCadentialDom&&(durPulses>=1.5||(parsed&&(parsed.suffix==='sus4'||parsed.suffix==='7sus4')))){
var sus4Pc=(parsed.rootPc + 5)% 12;
var maj3Pc=(parsed.rootPc + 4)% 12;
var midP=rh.seqPulse + durPulses*0.5;
var melClash=false;
for(var k3=0;k3<nCount;k3++){
var nn=notes[k3];
if(nn.seqPulse<midP - 0.01&&(nn.seqPulse + nn.durPulses)>rh.seqPulse + 0.01){
var mPc=((nn.midi % 12)+ 12)% 12;
var diff=(sus4Pc - mPc + 12)% 12;
if(diff===1||diff===11||mPc===maj3Pc){melClash=true;break;}
}
}
if(!melClash)canSuspend43=true;
}
var spec=analyzeChoraleChord(parsed,{
isCadentialDom:isCadentialDom,
canSuspend43:canSuspend43,
isFinalHarm:i===hCount - 1
});
var flat=enumerateSATBFlat(spec,sopranoMidi);
if(flat.len>maxCLen)maxCLen=flat.len;
totalBackSlots +=flat.len;
specs[i]={
harmIdx:rh.harmIdx,seqPulse:rh.seqPulse,sym:rh.sym,fifths:rh.fifths,
durPulses:durPulses,sopranoMidi:sopranoMidi,spec:spec,flat:flat
};
}
if(maxCLen>dpRowA.length){
var newCap=Math.max(maxCLen,dpRowA.length*2);
dpRowA=new Float64Array(newCap);
dpRowB=new Float64Array(newCap);
}
if(totalBackSlots>dpBackPool.length){
dpBackPool=new Int32Array(Math.max(totalBackSlots,dpBackPool.length*2));
}
if(hCount>dpBackOffs.length){
dpBackOffs=new Int32Array(Math.max(hCount,dpBackOffs.length*2));
}
var prevCosts=dpRowA;
var costs=dpRowB;
var backWrite=0;
var prevFlat,currFlat;
for(var si=0;si<hCount;si++){
currFlat=specs[si].flat;
var cLen=currFlat.len;
var cB=currFlat.bass,cT=currFlat.tenor,cA=currFlat.alto,cScore=currFlat.score;
var currS=currFlat.s;
dpBackOffs[si]=backWrite;
if(si===0){
if(prevPhraseSATB&&prevPhraseSATB.voices){
var pv0=prevPhraseSATB.voices[0],pv1=prevPhraseSATB.voices[1],pv2=prevPhraseSATB.voices[2],pv3=prevPhraseSATB.voices[3];
var pt1=pv1 - pv0;if(pt1<0)pt1=-pt1;var pm01_0=pt1 % 12;if(pm01_0!==0&&pm01_0!==7)pm01_0=-1;
var pt2=pv2 - pv0;if(pt2<0)pt2=-pt2;var pm02_0=pt2 % 12;if(pm02_0!==0&&pm02_0!==7)pm02_0=-1;
var pt3=pv3 - pv0;if(pt3<0)pt3=-pt3;var pm03_0=pt3 % 12;var prevO0=pm03_0;if(pm03_0!==0&&pm03_0!==7)pm03_0=-1;
var pt4=pv2 - pv1;if(pt4<0)pt4=-pt4;var pm12_0=pt4 % 12;if(pm12_0!==0&&pm12_0!==7)pm12_0=-1;
var pt5=pv3 - pv1;if(pt5<0)pt5=-pt5;var pm13_0=pt5 % 12;if(pm13_0!==0&&pm13_0!==7)pm13_0=-1;
var pt6=pv3 - pv2;if(pt6<0)pt6=-pt6;var pm23_0=pt6 % 12;if(pm23_0!==0&&pm23_0!==7)pm23_0=-1;
var dS0=currS - pv3;
var dS0Zero=dS0===0,dS0Pos=dS0>0,dS0Neg=dS0<0,dS0Leap=dS0>2||dS0<-2;
for(var ci=0;ci<cLen;ci++){
var cb0=cB[ci],ct0=cT[ci],ca0=cA[ci];
var dd0=cb0 - pv0,dd1=ct0 - pv1,dd2=ca0 - pv2;
var par0=false,cd0;
if(pm01_0>=0&&dd0!==0&&dd1!==0&&dd0*dd1>0){cd0=ct0 - cb0;if(cd0<0)cd0=-cd0;if(cd0 % 12===pm01_0)par0=true;}
if(!par0&&pm02_0>=0&&dd0!==0&&dd2!==0&&dd0*dd2>0){cd0=ca0 - cb0;if(cd0<0)cd0=-cd0;if(cd0 % 12===pm02_0)par0=true;}
if(!par0&&!dS0Zero&&pm03_0>=0&&dd0!==0&&(dS0Pos?dd0>0:dd0<0)){cd0=currS - cb0;if(cd0<0)cd0=-cd0;if(cd0 % 12===pm03_0)par0=true;}
if(!par0&&pm12_0>=0&&dd1!==0&&dd2!==0&&dd1*dd2>0){cd0=ca0 - ct0;if(cd0<0)cd0=-cd0;if(cd0 % 12===pm12_0)par0=true;}
if(!par0&&!dS0Zero&&pm13_0>=0&&dd1!==0&&(dS0Pos?dd1>0:dd1<0)){cd0=currS - ct0;if(cd0<0)cd0=-cd0;if(cd0 % 12===pm13_0)par0=true;}
if(!par0&&!dS0Zero&&pm23_0>=0&&dd2!==0&&(dS0Pos?dd2>0:dd2<0)){cd0=currS - ca0;if(cd0<0)cd0=-cd0;if(cd0 % 12===pm23_0)par0=true;}
var tr0;
if(par0){tr0=100000;}else{
tr0=0;
if(ct0>pv2||ca0<pv1||cb0>=pv1||ct0<=pv0)tr0 +=18.0;
var mv1=dd1<0?-dd1:dd1;
if(mv1===0)tr0 -=2.4;else if(mv1<=2)tr0 +=0.35*mv1;else if(mv1<=4)tr0 +=2.2 +(mv1 - 2)*0.9;else tr0 +=5.5 +(mv1 - 4)*1.8;
var mv2=dd2<0?-dd2:dd2;
if(mv2===0)tr0 -=2.4;else if(mv2<=2)tr0 +=0.35*mv2;else if(mv2<=4)tr0 +=2.2 +(mv2 - 2)*0.9;else tr0 +=5.5 +(mv2 - 4)*1.8;
var bmv=dd0<0?-dd0:dd0;
if(bmv===0)tr0 -=0.8;else if(bmv<=2)tr0 +=0.25;else if(bmv===5||bmv===7||bmv===12)tr0 +=0.7;else if(bmv<=4)tr0 +=0.9;else tr0 +=3.5 +(bmv - 5)*0.8;
if(dd0!==0&&!dS0Zero){
var ctr0=dS0Neg?dd0>0:dd0<0;
var od0=currS - cb0;if(od0<0)od0=-od0;var om0=od0 % 12;
if(ctr0){tr0 -=2.6;if((prevO0===0&&om0===0)||(prevO0===7&&om0===7))tr0 +=12.0;}
else{tr0 +=1.6;if((om0===0||om0===7)&&dS0Leap)tr0 +=9.5;}
}
}
costs[ci]=cScore[ci]+ tr0*0.6;
dpBackPool[backWrite + ci]=-1;
}
}else{
for(var ci0=0;ci0<cLen;ci0++){
costs[ci0]=cScore[ci0];
dpBackPool[backWrite + ci0]=-1;
}
}
}else{
for(var ciInit=0;ciInit<cLen;ciInit++){
costs[ciInit]=Infinity;
dpBackPool[backWrite + ciInit]=0;
}
prevFlat=specs[si - 1].flat;
var prevSpec=specs[si - 1].spec;
var pLen=prevFlat.len;
var pB=prevFlat.bass,pT=prevFlat.tenor,pA=prevFlat.alto;
var pTPc=prevFlat.tPc,pAPc=prevFlat.aPc;
var prevS=prevFlat.s;
var dS=currS - prevS;
var dSZero=dS===0;
var dSPos=dS>0;
var dSNeg=dS<0;
var dSLeap=dS>2||dS<-2;
var pIsV7=Boolean(prevSpec&&prevSpec.cadenceType==='V7'&&prevSpec.seventhPc!==null);
var pSevPc=pIsV7?prevSpec.seventhPc:-1;
var pThirdPc=pIsV7?prevSpec.thirdPc:-1;
for(var p=0;p<pLen;p++){
var pCost=prevCosts[p];
var p0=pB[p],p1=pT[p],p2=pA[p],p3=prevS;
var t1=p1 - p0;if(t1<0)t1=-t1;var pm01=t1 % 12;if(pm01!==0&&pm01!==7)pm01=-1;
var t2=p2 - p0;if(t2<0)t2=-t2;var pm02=t2 % 12;if(pm02!==0&&pm02!==7)pm02=-1;
var t3=p3 - p0;if(t3<0)t3=-t3;var pm03=t3 % 12;var prevOuter=pm03;if(pm03!==0&&pm03!==7)pm03=-1;
var t4=p2 - p1;if(t4<0)t4=-t4;var pm12=t4 % 12;if(pm12!==0&&pm12!==7)pm12=-1;
var t5=p3 - p1;if(t5<0)t5=-t5;var pm13=t5 % 12;if(pm13!==0&&pm13!==7)pm13=-1;
var t6=p3 - p2;if(t6<0)t6=-t6;var pm23=t6 % 12;if(pm23!==0&&pm23!==7)pm23=-1;
var p1Sev=pIsV7&&pTPc[p]===pSevPc;
var p1Third=pIsV7&&!p1Sev&&pTPc[p]===pThirdPc;
var p2Sev=pIsV7&&pAPc[p]===pSevPc;
var p2Third=pIsV7&&!p2Sev&&pAPc[p]===pThirdPc;
for(var c2=0;c2<cLen;c2++){
var base=pCost + cScore[c2];
var bestCur=costs[c2];
if(base - 17.0>=bestCur)continue;
var c0=cB[c2],c1=cT[c2],c2v=cA[c2];
var d0=c0 - p0;
var d1=c1 - p1;
var d2=c2v - p2;
var par=false;
var cd;
if(pm01>=0&&d0!==0&&d1!==0&&d0*d1>0){
cd=c1 - c0;if(cd<0)cd=-cd;if(cd % 12===pm01)par=true;
}
if(!par&&pm02>=0&&d0!==0&&d2!==0&&d0*d2>0){
cd=c2v - c0;if(cd<0)cd=-cd;if(cd % 12===pm02)par=true;
}
if(!par&&!dSZero&&pm03>=0&&d0!==0&&(dSPos?d0>0:d0<0)){
cd=currS - c0;if(cd<0)cd=-cd;if(cd % 12===pm03)par=true;
}
if(!par&&pm12>=0&&d1!==0&&d2!==0&&d1*d2>0){
cd=c2v - c1;if(cd<0)cd=-cd;if(cd % 12===pm12)par=true;
}
if(!par&&!dSZero&&pm13>=0&&d1!==0&&(dSPos?d1>0:d1<0)){
cd=currS - c1;if(cd<0)cd=-cd;if(cd % 12===pm13)par=true;
}
if(!par&&!dSZero&&pm23>=0&&d2!==0&&(dSPos?d2>0:d2<0)){
cd=currS - c2v;if(cd<0)cd=-cd;if(cd % 12===pm23)par=true;
}
var trans;
if(par){
trans=100000;
}else{
trans=0;
if(c1>p2||c2v<p1||c0>=p1||c1<=p0)trans +=18.0;
var m1=d1<0?-d1:d1;
if(m1===0)trans -=2.4;
else if(m1<=2)trans +=0.35*m1;
else if(m1<=4)trans +=2.2 +(m1 - 2)*0.9;
else trans +=5.5 +(m1 - 4)*1.8;
var m2=d2<0?-d2:d2;
if(m2===0)trans -=2.4;
else if(m2<=2)trans +=0.35*m2;
else if(m2<=4)trans +=2.2 +(m2 - 2)*0.9;
else trans +=5.5 +(m2 - 4)*1.8;
var bMove=d0<0?-d0:d0;
if(bMove===0)trans -=0.8;
else if(bMove<=2)trans +=0.25;
else if(bMove===5||bMove===7||bMove===12)trans +=0.7;
else if(bMove<=4)trans +=0.9;
else trans +=3.5 +(bMove - 5)*0.8;
if(d0!==0&&!dSZero){
var contrary=dSNeg?d0>0:d0<0;
var outerDiff=currS - c0;if(outerDiff<0)outerDiff=-outerDiff;
var outerMod=outerDiff % 12;
if(contrary){
trans -=2.6;
if((prevOuter===0&&outerMod===0)||(prevOuter===7&&outerMod===7))trans +=12.0;
}else{
trans +=1.6;
if((outerMod===0||outerMod===7)&&dSLeap)trans +=9.5;
}
}
if(pIsV7){
if(p1Sev){if(d1===-1||d1===-2)trans -=4.2;else trans +=6.0;}
else if(p1Third&&d1===1)trans -=2.6;
if(p2Sev){if(d2===-1||d2===-2)trans -=4.2;else trans +=6.0;}
else if(p2Third&&d2===1)trans -=2.6;
}
}
var total=base + trans;
if(total<bestCur){
costs[c2]=total;
dpBackPool[backWrite + c2]=p;
}
}
}
}
backWrite +=cLen;
var tmpRow=prevCosts;
prevCosts=costs;
costs=tmpRow;
}
var chosen=new Array(hCount);
var lastIdx=0;
var finalLen=specs[hCount - 1].flat.len;
for(var c3=1;c3<finalLen;c3++){
if(prevCosts[c3]<prevCosts[lastIdx])lastIdx=c3;
}
for(var i2=hCount - 1;i2>=0;i2--){
chosen[i2]=flatCandToObject(specs[i2].flat,lastIdx);
lastIdx=dpBackPool[dpBackOffs[i2]+ lastIdx];
}
var result=new Array(hCount);
for(var r=0;r<hCount;r++){
var sp=specs[r];
var ch=chosen[r];
var suspension=null;
if(sp.spec.cadenceType==='sus4-3'){
var thirdPc=sp.spec.thirdPc;
var susVoice=null,toMidi=null;
if(((ch.altoMidi % 12)+ 12)% 12===thirdPc){susVoice='alto';toMidi=ch.altoMidi;}
else if(((ch.tenorMidi % 12)+ 12)% 12===thirdPc){susVoice='tenor';toMidi=ch.tenorMidi;}
if(susVoice&&toMidi!==null&&toMidi + 1<=ch.sopranoMidi){
suspension={voice:susVoice,fromMidi:toMidi + 1,toMidi:toMidi,resolvePulse:sp.seqPulse + sp.durPulses*0.5};
}else{
sp.spec.cadenceType='V7';
}
}
result[r]={
harmIdx:sp.harmIdx,seqPulse:sp.seqPulse,durPulses:sp.durPulses,sym:sp.sym,fifths:sp.fifths,
cadenceType:sp.spec.cadenceType,spec:sp.spec,voices:ch.voices,
bassMidi:ch.bassMidi,tenorMidi:ch.tenorMidi,altoMidi:ch.altoMidi,sopranoMidi:ch.sopranoMidi,
upperNotes:[ch.tenorMidi,ch.altoMidi],midiNotes:[ch.bassMidi,ch.tenorMidi,ch.altoMidi],
suspension:suspension,cand:ch
};
}
satbSolveCache.set(cacheKey,result);
return cloneSATBHarmonies(result);
}
function buildChordVoicing(sym,options){
var o=options||{};
var parsed=parseChordSymbol(sym);
if(!parsed)return null;
var spec=analyzeChoraleChord(parsed,{isCadentialDom:Boolean(o.isCadentialDom),canSuspend43:false});
var sop=Number.isFinite(o.sopranoMidi)?o.sopranoMidi:(Number.isFinite(o.minMelodyMidi)?o.minMelodyMidi:67);
var cands=enumerateSATBCandidates(spec,sop);
var best=cands[0];
if(o.prevSATB){
var bestCost=Infinity;
cands.forEach(function(c){
var cost=c.staticScore + satbTransitionCost(o.prevSATB,c,null);
if(cost<bestCost){bestCost=cost;best=c;}
});
}else{
var bestSt=Infinity;
cands.forEach(function(c){
if(c.staticScore<bestSt){bestSt=c.staticScore;best=c;}
});
}
return{
rootStep:parsed.rootStep,rootAlter:parsed.rootAlter,suffix:parsed.suffix,bass:parsed.bass,
spec:spec,bassMidi:best.bassMidi,tenorMidi:best.tenorMidi,altoMidi:best.altoMidi,sopranoMidi:best.sopranoMidi,
voices:best.voices,upperNotes:[best.tenorMidi,best.altoMidi],midiNotes:[best.bassMidi,best.tenorMidi,best.altoMidi]
};
}
function findDiatonicPassingMidi(currMidi,nextMidi,diatonicPcs,lowBound,highBound,avoidPcs){
var diff=nextMidi - currMidi;
if(Math.abs(diff)!==3&&Math.abs(diff)!==4)return null;
var dir=diff>0?1:-1;
for(var step=1;step<=2;step++){
var cand=currMidi + dir*step;
if((dir>0&&cand>=nextMidi)||(dir<0&&cand<=nextMidi))continue;
if(cand<=lowBound||cand>=highBound)continue;
var pc=((cand % 12)+ 12)% 12;
if(diatonicPcs&&!diatonicPcs.has(pc))continue;
if(avoidPcs){
var clash=false;
avoidPcs.forEach(function(apc){
var d=(pc - apc + 12)% 12;
if(d===1||d===11)clash=true;
});
if(clash)continue;
}
return cand;
}
return null;
}
function cloneAccompEvents(list){
var out=new Array(list.length);
for(var i=0;i<list.length;i++){
var ev=list[i];
var vs=ev.voices||[];
var cVs=new Array(vs.length);
for(var j=0;j<vs.length;j++){
var v=vs[j];
var cv={voice:v.voice,midi:v.midi};
if(v.durPulses!==undefined)cv.durPulses=v.durPulses;
if(v.humanSharedMs!==undefined)cv.humanSharedMs=v.humanSharedMs;
if(v.humanRollMs!==undefined)cv.humanRollMs=v.humanRollMs;
if(v.humanTotalMs!==undefined)cv.humanTotalMs=v.humanTotalMs;
if(v.humanDurFactor!==undefined)cv.humanDurFactor=v.humanDurFactor;
if(v.humanVelDelta!==undefined)cv.humanVelDelta=v.humanVelDelta;
cVs[j]=cv;
}
out[i]={
harmIdx:ev.harmIdx,seqPulse:ev.seqPulse,durPulses:ev.durPulses,
voices:cVs,notes:ev.notes?ev.notes.slice():[],
isChordChange:ev.isChordChange,isFinalHarm:ev.isFinalHarm,kind:ev.kind
};
}
return out;
}
function buildAccompCacheKey(harmonies,notes,hDef){
var k=(hDef?(hDef.fifths||0):0)+ '|H';
for(var i=0;i<harmonies.length;i++){
var h=harmonies[i];
k +=h.harmIdx + ',' + h.seqPulse + ',' + h.durPulses + ',' +(h.fifths||0)+ ',' + h.bassMidi + ',' + h.tenorMidi + ',' + h.altoMidi + ',' + h.sopranoMidi + ',';
if(h.suspension){
k +=h.suspension.voice + ':' + h.suspension.fromMidi + ':' + h.suspension.toMidi + ':' + h.suspension.resolvePulse;
}
k +=';';
}
k +='|N';
var nLen=notes?notes.length:0;
for(var ni=0;ni<nLen;ni++){
var n=notes[ni];
k +=n.seqPulse + ',' + n.durPulses + ',' + n.midi + ';';
}
return k;
}
function buildPhraseAccompaniment(harmonies,notes,hDef){
if(!harmonies||!harmonies.length)return[];
var cacheKey=buildAccompCacheKey(harmonies,notes,hDef);
var cached=accompBuildCache.get(cacheKey);
if(cached!==undefined)return cloneAccompEvents(cached);
var events=[];
var lastPassingIdx=-2;
for(var i=0;i<harmonies.length;i++){
var h=harmonies[i];
var isFinalHarm=i===harmonies.length - 1;
var nextH=(!isFinalHarm)?harmonies[i + 1]:null;
var bassDur=h.durPulses,tenorDur=h.durPulses,altoDur=h.durPulses;
var bassMidiOnset=h.bassMidi,tenorMidiOnset=h.tenorMidi,altoMidiOnset=h.altoMidi;
if(h.suspension){
var susDur=Math.max(0.4,h.suspension.resolvePulse - h.seqPulse);
var resDur=Math.max(0.4,(h.seqPulse + h.durPulses)- h.suspension.resolvePulse);
if(h.suspension.voice==='alto'){altoMidiOnset=h.suspension.fromMidi;altoDur=susDur;}
else{tenorMidiOnset=h.suspension.fromMidi;tenorDur=susDur;}
events.push({
harmIdx:h.harmIdx,seqPulse:h.suspension.resolvePulse,durPulses:resDur,
voices:[{voice:h.suspension.voice,midi:h.suspension.toMidi}],
notes:[h.suspension.toMidi],isChordChange:false,isFinalHarm:false,kind:'suspension-resolve'
});
}
if(!isFinalHarm&&!h.suspension&&nextH&&i>0&&h.durPulses>=1.0&&(i - lastPassingIdx)>=2){
var passPulse=h.seqPulse + h.durPulses - 0.5;
var frac=((passPulse % 1)+ 1)% 1;
if(Math.abs(frac - 0.5)<0.08){
var diatonicPcs=getDiatonicPitchClasses(h.fifths||hDef.fifths||0);
var sopAtPass=h.sopranoMidi;
for(var k=0;k<notes.length;k++){
var n=notes[k];
if(n.seqPulse<=passPulse + 0.01&&(n.seqPulse + n.durPulses)>passPulse + 0.01){
sopAtPass=n.midi;
break;
}
}
var avoidPcs=new Set([((sopAtPass % 12)+ 12)% 12,((altoMidiOnset % 12)+ 12)% 12]);
var passBass=findDiatonicPassingMidi(h.bassMidi,nextH.bassMidi,diatonicPcs,35,tenorMidiOnset);
if(passBass!==null){
bassDur=Math.max(0.5,h.durPulses - 0.5);
lastPassingIdx=i;
events.push({
harmIdx:h.harmIdx,seqPulse:passPulse,durPulses:0.5,
voices:[{voice:'bass',midi:passBass}],notes:[passBass],
isChordChange:false,isFinalHarm:false,kind:'passing-tone'
});
}else{
var passTenor=findDiatonicPassingMidi(h.tenorMidi,nextH.tenorMidi,diatonicPcs,bassMidiOnset,altoMidiOnset,avoidPcs);
if(passTenor!==null){
tenorDur=Math.max(0.5,h.durPulses - 0.5);
lastPassingIdx=i;
events.push({
harmIdx:h.harmIdx,seqPulse:passPulse,durPulses:0.5,
voices:[{voice:'tenor',midi:passTenor}],notes:[passTenor],
isChordChange:false,isFinalHarm:false,kind:'passing-tone'
});
}
}
}
}
var onsetVoices=[
{voice:'bass',midi:bassMidiOnset,durPulses:bassDur},
{voice:'tenor',midi:tenorMidiOnset,durPulses:tenorDur},
{voice:'alto',midi:altoMidiOnset,durPulses:altoDur}
];
events.push({
harmIdx:h.harmIdx,seqPulse:h.seqPulse,durPulses:h.durPulses,
voices:onsetVoices,notes:[bassMidiOnset,tenorMidiOnset,altoMidiOnset],
isChordChange:true,isFinalHarm:isFinalHarm,kind:'chorale'
});
}
events.sort(function(a,b){return a.seqPulse - b.seqPulse;});
accompBuildCache.set(cacheKey,events);
return cloneAccompEvents(events);
}
function harmonyXml(sym){
var info=parseChordSymbol(sym);
if(!info)return '';
var x='<harmony><root><root-step>' + info.rootStep + '</root-step>';
if(info.rootAlter)x +='<root-alter>' + info.rootAlter + '</root-alter>';
x +='</root><kind text="' + escXml(info.suffix)+ '">' +(KIND_MAP[info.suffix]||'major')+ '</kind>';
if(info.bass){
var bs=info.bass[0].toUpperCase();
var bRest=info.bass.slice(1);
var ba=bRest.startsWith('#')?1:(bRest.startsWith('b')?-1:0);
x +='<bass><bass-step>' + bs + '</bass-step>' +(ba?'<bass-alter>' + ba + '</bass-alter>':'')+ '</bass>';
}
return x + '</harmony>';
}
function activeIdxs(hymnDef,sIdx){
var n=hymnDef.stanzaNums.length;
var out=[];
hymnDef.phrases.forEach(function(p,i){
var sw=p.showWhen||'all';
if(sw==='all'||(sw==='first'&&sIdx===0)||(sw==='notFirst'&&sIdx>0)||
(sw==='last'&&sIdx===n - 1)||(sw==='notLast'&&sIdx<n - 1)){
out.push(i);
}
});
return out;
}
var NOTE_FLAG_BITS={
ts:1,te:2,tb:4,up:8,down:16,
bb:32,bc:64,be:128,b2b:256,b2e:512,
ssa:1024,ssb:2048,se:4096,tupS:8192,tupE:16384,ferm:32768
};
function parseNoteFlags(flagsS){
if(!flagsS)return 0;
var mask=0;
var len=flagsS.length;
var i=0;
while(i<len){
while(i<len&&flagsS.charCodeAt(i)<=32)i++;
if(i>=len)break;
var start=i;
while(i<len&&flagsS.charCodeAt(i)>32)i++;
var bit=NOTE_FLAG_BITS[flagsS.slice(start,i)];
if(bit)mask|=bit;
}
return mask;
}
function cloneCompiledPhrase(c){
var notes=c.notes;
var cNotes=new Array(notes.length);
for(var i=0;i<notes.length;i++){
var n=notes[i];
cNotes[i]={
noteIdx:n.noteIdx,midi:n.midi,origMidi:n.origMidi,step:n.step,alter:n.alter,octave:n.octave,
noteType:n.noteType,seqPulse:n.seqPulse,beatInBar:n.beatInBar,isPickupBar:n.isPickupBar,
durPulses:n.durPulses,playDurPulses:n.playDurPulses,isTieStop:n.isTieStop,rawLyric:n.rawLyric,
isSlurCont:n.isSlurCont,sylTokenIdx:n.sylTokenIdx,
humanSharedMs:n.humanSharedMs,humanRollMs:n.humanRollMs,humanTotalMs:n.humanTotalMs,
humanDurFactor:n.humanDurFactor,humanVelDelta:n.humanVelDelta
};
}
var toks=c.sylTokens;
var cToks=new Array(toks.length);
for(var j=0;j<toks.length;j++){
var tk=toks[j];
cToks[j]={text:tk.text,joinPrev:tk.joinPrev,endsHyphen:tk.endsHyphen};
}
return{
cacheKey:c.cacheKey,
hymnKey:c.hymnKey,phraseIdx:c.phraseIdx,stanzaIdx:c.stanzaIdx,transposeSemitones:c.transposeSemitones,
keyFifths:c.keyFifths,keyName:c.keyName,
xml:c.xml,notes:cNotes,
harmonies:cloneSATBHarmonies(c.harmonies),
accompEvents:cloneAccompEvents(c.accompEvents),
lastSATB:cloneSATBCand(c.lastSATB),
sylTokens:cToks,
lineText:c.lineText,
totalPulses:c.totalPulses,
minMidi:c.minMidi,maxMidi:c.maxMidi
};
}
function copyKeyMap(km){
return{C:km.C,D:km.D,E:km.E,F:km.F,G:km.G,A:km.A,B:km.B};
}
function compilePhraseData(hymnDef,hymnKey,phraseIdx,stanzaIdx,prevPhraseSATB,transposeSemitones){
var tSemi=Math.max(-6,Math.min(6,Math.round(Number(transposeSemitones)||0)));
var defId=getHymnDefId(hymnDef);
var prevKey=(prevPhraseSATB&&prevPhraseSATB.voices)
?(prevPhraseSATB.voices[0]+ ',' + prevPhraseSATB.voices[1]+ ',' + prevPhraseSATB.voices[2]+ ',' + prevPhraseSATB.voices[3])
:'N';
var lruKey=defId>0?(defId + '|' + hymnKey + '|' + phraseIdx + '|' + stanzaIdx + '|t' + tSemi + '|p' + prevKey):null;
if(lruKey){
var cached=compilePhraseCache.get(lruKey);
if(cached!==undefined)return cloneCompiledPhrase(cached);
}
var ph=hymnDef.phrases[phraseIdx];
var lyrics=ph.lyrics[stanzaIdx]||[];
var hasAmen=Boolean(ph.amenMeasure&&stanzaIdx===hymnDef.stanzaNums.length - 1);
var measures=hasAmen
?ph.measures.map(function(m,idx){
return idx===ph.measures.length - 1?Object.assign({},m,{barline:m.barlineAmen||m.barline}):m;
}).concat([ph.amenMeasure])
:ph.measures;
var basePhFifths=(ph.fifths!==undefined)?ph.fifths:hymnDef.fifths;
var phBeats=(ph.beats!==undefined)?ph.beats:hymnDef.beats;
var phBeatType=(ph.beatType!==undefined)?ph.beatType:hymnDef.beatType;
var phTimeSym=(ph.timeSymbol!==undefined)?ph.timeSymbol:hymnDef.timeSymbol;
var phPulseScale=(ph.pulseScale!==undefined)?ph.pulseScale:(hymnDef.pulseScale||1);
var makeKeyMap=function(fifthsVal){
var km={C:0,D:0,E:0,F:0,G:0,A:0,B:0};
if(fifthsVal>=0){for(var i=0;i<fifthsVal;i++)km[KEY_SHARPS[i]]=1;}
else{for(var j=0;j<-fifthsVal;j++)km[KEY_FLATS[j]]=-1;}
return km;
};
var curOrigFifths=basePhFifths;
var curFifths=tSemi?transposeFifths(curOrigFifths,tSemi):curOrigFifths;
var curBeats=phBeats;
var curBeatType=phBeatType;
var curTimeSym=phTimeSym;
var origKmap=makeKeyMap(curOrigFifths);
var transKmap=makeKeyMap(curFifths);
var xml='<?xml version="1.0" encoding="UTF-8"?><score-partwise version="4.0"><part-list><score-part id="P1"><part-name print-object="no"/></score-part></part-list><part id="P1">';
var cursorPulses=0;
var lyrPtr=0;
var notes=[];
var rawHarmonies=[];
var openTieRec=null;
var satbNotesRaw=[];
var hasComposedSATB=false;
var openSatbTies={};
for(var mIdx=0;mIdx<measures.length;mIdx++){
var m=measures[mIdx];
var mOrigFifths=(m.fifths!==undefined)?m.fifths:curOrigFifths;
var mFifths=tSemi?transposeFifths(mOrigFifths,tSemi):mOrigFifths;
var mBeats=(m.beats!==undefined)?m.beats:curBeats;
var mBeatType=(m.beatType!==undefined)?m.beatType:curBeatType;
var mTimeSym=(m.timeSymbol!==undefined)?m.timeSymbol:curTimeSym;
var mPulseScale=(m.pulseScale!==undefined)?m.pulseScale:phPulseScale;
var keyChanged=mIdx>0&&mFifths!==curFifths;
var timeChanged=mIdx>0&&(mBeats!==curBeats||mBeatType!==curBeatType||mTimeSym!==curTimeSym||Boolean(m.showTime));
if(keyChanged||mOrigFifths!==curOrigFifths){
curOrigFifths=mOrigFifths;
curFifths=mFifths;
origKmap=makeKeyMap(curOrigFifths);
transKmap=makeKeyMap(curFifths);
}
curBeats=mBeats;
curBeatType=mBeatType;
curTimeSym=mTimeSym;
var origBarAlter=copyKeyMap(origKmap);
var transBarAlter=tSemi!==0?copyKeyMap(transKmap):null;
var barPulseCursor=0;
var isPickupBar=Boolean(m.implicit&&mIdx===0);
var mStartPulse=cursorPulses;
if(Array.isArray(m.satb)){
hasComposedSATB=true;
for(var svi=0;svi<m.satb.length;svi++){
var sv=m.satb[svi];
var vName=sv[0]===0?'bass':(sv[0]===1?'tenor':'alto');
var sPulse=mStartPulse + sv[1]*mPulseScale;
var dPulses=sv[2]*mPulseScale;
var midiS=sv[3]+ tSemi;
var tieMask=sv[4]||0;
var isTieStart=Boolean(tieMask&1);
var isTieStop=Boolean(tieMask&2);
if(isTieStop&&openSatbTies[vName]&&openSatbTies[vName].midi===midiS){
openSatbTies[vName].durPulses +=dPulses;
if(!isTieStart)openSatbTies[vName]=null;
}else{
var recS={voice:vName,seqPulse:sPulse,durPulses:dPulses,midi:midiS};
satbNotesRaw.push(recS);
openSatbTies[vName]=isTieStart?recS:null;
}
}
}
xml +='<measure number="' +(mIdx + 1)+ '"' +(m.implicit?' implicit="yes"':'')+ '>';
if(mIdx===0){
xml +='<attributes><divisions>12</divisions><key><fifths>' + mFifths + '</fifths></key>';
if(m.showTime){
xml +='<time' +(mTimeSym?' symbol="' + mTimeSym + '"':'')+ '><beats>' + mBeats + '</beats><beat-type>' + mBeatType + '</beat-type></time>';
}
xml +='<clef><sign>G</sign><line>2</line></clef></attributes>';
}else if(keyChanged||timeChanged){
xml +='<attributes>';
if(keyChanged)xml +='<key><fifths>' + mFifths + '</fifths></key>';
if(timeChanged)xml +='<time' +(mTimeSym?' symbol="' + mTimeSym + '"':'')+ '><beats>' + mBeats + '</beats><beat-type>' + mBeatType + '</beat-type></time>';
xml +='</attributes>';
}
if(m.words){
xml +='<direction placement="above"><direction-type><words font-style="italic" font-family="Times New Roman" font-size="11">' + escXml(m.words)+ '</words></direction-type></direction>';
}
for(var ni=0;ni<m.notes.length;ni++){
var ev=m.notes[ni];
var pitchS=ev[0],durS=ev[1],chordS=ev[2],flagsS=ev[3];
var fMask=parseNoteFlags(flagsS);
var durDiv=TYPE_TO_DIV[durS];
var durPulses=(durDiv / 12)*mPulseScale;
var startPulse=cursorPulses;
var beatInBar=barPulseCursor;
cursorPulses +=durPulses;
barPulseCursor +=durPulses;
var isTriplet=durS.charCodeAt(durS.length - 1)===51;
var hasDot=durS.charCodeAt(durS.length - 1)===46;
var baseType=isTriplet?durS.slice(0,-1):(hasDot?durS.slice(0,-1):durS);
var tmod=isTriplet?'<time-modification><actual-notes>3</actual-notes><normal-notes>2</normal-notes></time-modification>':'';
if(chordS){
var tChordS=tSemi?transposeChordSym(chordS,tSemi,curFifths<0):chordS;
xml +=harmonyXml(tChordS);
rawHarmonies.push({
harmIdx:rawHarmonies.length,seqPulse:startPulse,sym:tChordS,
fifths:curFifths,beatInBar:beatInBar,beatsPerBar:curBeats*(4 / curBeatType)*mPulseScale
});
}
if(pitchS==='R'){
xml +='<note><rest/><duration>' + durDiv + '</duration><voice>1</voice><type>' + baseType + '</type>' +(hasDot?'<dot/>':'')+ tmod + '</note>';
continue;
}
var origStep=pitchS[0];
var rest=pitchS.slice(1);
var origAlt=origBarAlter[origStep];
var origExplicit=null;
var ch1=rest.charCodeAt(0);
if(ch1===35){
origAlt=1;
if(origBarAlter[origStep]!==1)origExplicit='sharp';
origBarAlter[origStep]=1;
rest=rest.slice(1);
}else if(ch1===98){
origAlt=-1;
if(origBarAlter[origStep]!==-1)origExplicit='flat';
origBarAlter[origStep]=-1;
rest=rest.slice(1);
}else if(ch1===110){
origAlt=0;
if(origBarAlter[origStep]!==0)origExplicit='natural';
origBarAlter[origStep]=0;
rest=rest.slice(1);
}
var origOctave=Number(rest);
var origMidi=(origOctave + 1)*12 + STEP_SEMITONE[origStep]+ origAlt;
var midi=origMidi + tSemi;
var step=origStep,alter=origAlt,octave=origOctave,explicitAcc=origExplicit;
if(tSemi!==0){
var sp=spellMidiForKey(midi,curFifths);
step=sp.step;
alter=sp.alter;
octave=sp.octave;
explicitAcc=null;
if(transBarAlter[step]!==alter){
explicitAcc=alter===1?'sharp':(alter===-1?'flat':'natural');
transBarAlter[step]=alter;
}
}
var lyrRaw=lyrics[lyrPtr++]||'';
var tieStart=Boolean(fMask&5);
var tieStop=Boolean(fMask&6);
xml +='<note><pitch><step>' + step + '</step>' +(alter?'<alter>' + alter + '</alter>':'')+ '<octave>' + octave + '</octave></pitch>';
xml +='<duration>' + durDiv + '</duration>';
if(tieStop)xml +='<tie type="stop"/>';
if(tieStart)xml +='<tie type="start"/>';
xml +='<voice>1</voice><type>' + baseType + '</type>' +(hasDot?'<dot/>':'')+ tmod;
if(explicitAcc)xml +='<accidental>' + explicitAcc + '</accidental>';
if(fMask&8)xml +='<stem>up</stem>';
else if(fMask&16)xml +='<stem>down</stem>';
if(fMask&32)xml +='<beam number="1">begin</beam>';
else if(fMask&64)xml +='<beam number="1">continue</beam>';
else if(fMask&128)xml +='<beam number="1">end</beam>';
if(fMask&256)xml +='<beam number="2">begin</beam>';
else if(fMask&512)xml +='<beam number="2">end</beam>';
if(fMask&(7|1024|2048|4096|8192|16384|32768)){
xml +='<notations>';
if(tieStop)xml +='<tied type="stop"/>';
if(tieStart)xml +='<tied type="start"/>';
if(fMask&1024)xml +='<slur type="start" number="1" placement="above"/>';
if(fMask&2048)xml +='<slur type="start" number="1" placement="below"/>';
if(fMask&4096)xml +='<slur type="stop" number="1"/>';
if(fMask&8192)xml +='<tuplet type="start" bracket="yes"/>';
if(fMask&16384)xml +='<tuplet type="stop"/>';
if(fMask&32768)xml +='<fermata type="upright"/>';
xml +='</notations>';
}
if(lyrRaw){
var syllabic='single',txt=lyrRaw;
if(txt.startsWith('-')&&txt.endsWith('-')&&txt.length>2){syllabic='middle';txt=txt.slice(1,-1);}
else if(txt.endsWith('-')&&txt.length>1){syllabic='begin';txt=txt.slice(0,-1);}
else if(txt.startsWith('-')&&txt.length>1){syllabic='end';txt=txt.slice(1);}
xml +='<lyric number="1"><syllabic>' + syllabic + '</syllabic><text>' + escXml(txt)+ '</text></lyric>';
}
xml +='</note>';
var noteIdx=notes.length;
var rec={
noteIdx:noteIdx,midi:midi,origMidi:origMidi,step:step,alter:alter,octave:octave,
noteType:baseType,seqPulse:startPulse,beatInBar:beatInBar,isPickupBar:isPickupBar,
durPulses:durPulses,playDurPulses:durPulses,isTieStop:tieStop,rawLyric:lyrRaw,
isSlurCont:!lyrRaw&&!tieStop
};
notes.push(rec);
if(tieStop&&openTieRec&&openTieRec.midi===midi){
openTieRec.playDurPulses +=durPulses;
if(!tieStart)openTieRec=null;
}else if(tieStart){
openTieRec=rec;
}
}
if(m.barline){
xml +='<barline location="right"><bar-style>' + m.barline + '</bar-style></barline>';
}
xml +='</measure>';
}
xml +='</part></score-partwise>';
var sylTokens=[];
var currentOwner=-1;
for(var nsi=0;nsi<notes.length;nsi++){
var ns=notes[nsi];
if(ns.rawLyric){
var startsH=ns.rawLyric.startsWith('-');
var endsH=ns.rawLyric.endsWith('-');
var clean=ns.rawLyric.replace(/^-+|-+$/g,'').replace(/\u203f/g,' ');
currentOwner=sylTokens.length;
sylTokens.push({text:clean,joinPrev:startsH,endsHyphen:endsH});
}
ns.sylTokenIdx=currentOwner;
}
var harmonies=solvePhraseSATB(rawHarmonies,notes,cursorPulses,prevPhraseSATB);
var lastSATB=harmonies.length?harmonies[harmonies.length - 1].cand:prevPhraseSATB;
var accompEvents;
if(hasComposedSATB&&satbNotesRaw.length){
var sortedGroups=[];
var lastSG=null;
var sgCount=0;
for(var sni=0;sni<satbNotesRaw.length;sni++){
var sn=satbNotesRaw[sni];
var gKey=Math.round(sn.seqPulse*1000);
var g=(lastSG&&lastSG.k===gKey)?lastSG:null;
if(!g){
for(var sfi=sgCount - 1;sfi>=0;sfi--){
if(sortedGroups[sfi].k===gKey){g=sortedGroups[sfi];break;}
}
if(!g){
g={k:gKey,seqPulse:sn.seqPulse,voices:[]};
sortedGroups.push(g);
sgCount++;
}
lastSG=g;
}
g.voices.push({voice:sn.voice,midi:sn.midi,durPulses:sn.durPulses});
}
var sgNeedSort=false;
for(var ssi=1;ssi<sgCount;ssi++){
if(sortedGroups[ssi].seqPulse<sortedGroups[ssi - 1].seqPulse){sgNeedSort=true;break;}
}
if(sgNeedSort)sortedGroups.sort(function(a,b){return a.seqPulse - b.seqPulse;});
var voiceOrder={bass:0,tenor:1,alto:2};
var nextHIdx=0;
accompEvents=new Array(sortedGroups.length);
for(var gIdx=0;gIdx<sortedGroups.length;gIdx++){
var gr=sortedGroups[gIdx];
var gVs=gr.voices;
if(gVs.length>1){
gVs.sort(function(a,b){return(voiceOrder[a.voice]||0)-(voiceOrder[b.voice]||0);});
}
var isChordChange=false;
var hIdx=nextHIdx>0?nextHIdx - 1:0;
while(nextHIdx<harmonies.length&&harmonies[nextHIdx].seqPulse<=gr.seqPulse + 0.04){
hIdx=harmonies[nextHIdx].harmIdx;
isChordChange=true;
nextHIdx++;
}
var maxDur=0.25;
var gNotes=new Array(gVs.length);
for(var gv=0;gv<gVs.length;gv++){
if(gVs[gv].durPulses>maxDur)maxDur=gVs[gv].durPulses;
gNotes[gv]=gVs[gv].midi;
}
accompEvents[gIdx]={
harmIdx:hIdx,
seqPulse:gr.seqPulse,
durPulses:maxDur,
voices:gVs,
notes:gNotes,
isChordChange:isChordChange,
isFinalHarm:gIdx===sortedGroups.length - 1,
kind:'satb'
};
}
for(var hi=0;hi<harmonies.length;hi++){
var h=harmonies[hi];
var sounding={};
for(var snj=0;snj<satbNotesRaw.length;snj++){
var sn2=satbNotesRaw[snj];
if(sn2.seqPulse<=h.seqPulse + 0.04&&(sn2.seqPulse + sn2.durPulses)>h.seqPulse + 0.01){
sounding[sn2.voice]=sn2.midi;
}
}
if(Number.isFinite(sounding.bass))h.bassMidi=sounding.bass;
if(Number.isFinite(sounding.tenor))h.tenorMidi=sounding.tenor;
if(Number.isFinite(sounding.alto))h.altoMidi=sounding.alto;
var vList=[];
if(Number.isFinite(h.bassMidi))vList.push(h.bassMidi);
if(Number.isFinite(h.tenorMidi))vList.push(h.tenorMidi);
if(Number.isFinite(h.altoMidi))vList.push(h.altoMidi);
if(Number.isFinite(h.sopranoMidi))vList.push(h.sopranoMidi);
if(vList.length)h.voices=vList;
}
}else{
accompEvents=buildPhraseAccompaniment(harmonies,notes,hymnDef);
}
applyPhraseHumanization(notes,accompEvents,hymnDef,hymnKey,phraseIdx,stanzaIdx);
var minMidi=127,maxMidi=0;
for(var mi=0;mi<notes.length;mi++){
var nm=notes[mi].midi;
if(nm<minMidi)minMidi=nm;
if(nm>maxMidi)maxMidi=nm;
}
if(minMidi>maxMidi){minMidi=60;maxMidi=72;}
var transFifths=transposeFifths(basePhFifths,tSemi);
var compiled={
cacheKey:hymnKey + '|' + phraseIdx + '|' + stanzaIdx + '|t' + tSemi,
hymnKey:hymnKey,phraseIdx:phraseIdx,stanzaIdx:stanzaIdx,transposeSemitones:tSemi,
keyFifths:transFifths,
keyName:keyNameFromFifths(transFifths),
xml:xml,notes:notes,harmonies:harmonies,accompEvents:accompEvents,
lastSATB:lastSATB,sylTokens:sylTokens,
lineText:(ph.lines&&ph.lines[stanzaIdx])?ph.lines[stanzaIdx]:'',
totalPulses:cursorPulses,
minMidi:minMidi,maxMidi:maxMidi
};
if(lruKey){
compilePhraseCache.set(lruKey,cloneCompiledPhrase(compiled));
}
return compiled;
}
function midiVelToNorm(midiVel){
return Math.max(1,Math.min(127,Math.round(midiVel)))/ 127;
}
var HYMN_HUMANIZE={
timingMs:6.0,
jitterMs:2.0,
rubatoMs:10.0,
chordSpreadMs:12.0,
melodyLeadMs:8.0,
velocityAmount:8.0,
lengthPct:5.0
};
function hashSeedString(str){
var h=2166136261>>>0;
for(var i=0;i<str.length;i++){
h ^=str.charCodeAt(i);
h=imulFn(h,16777619);
}
return h>>>0;
}
function makeSeededRng(seedInt){
var s=(seedInt>>>0)||1;
var next=function(){
s=(s + 0x6D2B79F5)>>>0;
var t=imulFn(s ^(s>>>15),1|s);
t=(t + imulFn(t ^(t>>>7),61|t))^ t;
return((t ^(t>>>14))>>>0)/ 4294967296;
};
var gauss=function(mean,sd){
if(!sd)return mean;
var u1=Math.max(1e-9,next());
var u2=next();
return mean + sd*Math.sqrt(-2*Math.log(u1))*Math.cos(2*Math.PI*u2);
};
return{next:next,gauss:gauss};
}
function computeSmoothCurveValues(rng,periodBeats,sampleBeats,targetSd){
var n=sampleBeats.length;
var out=new Float64Array(n);
if(!n||targetSd<=0)return out;
var period=Math.max(0.25,periodBeats||4.0);
var minB=sampleBeats[0],maxB=sampleBeats[0];
for(var i=1;i<n;i++){
var sb=sampleBeats[i];
if(sb<minB)minB=sb;
if(sb>maxB)maxB=sb;
}
var lo=Math.floor(minB / period)- 1;
var hi=Math.ceil(maxB / period)+ 1;
var kCount=hi - lo + 1;
var knots=new Float64Array(kCount);
for(var k=0;k<kCount;k++)knots[k]=rng.gauss(0,1);
var sum=0;
var pi=Math.PI;
for(var j=0;j<n;j++){
var x=sampleBeats[j]/ period;
var k0=Math.floor(x);
var frac=x - k0;
var idx0=k0 - lo;
var a=(idx0>=0&&idx0<kCount)?knots[idx0]:0;
var b=(idx0 + 1>=0&&idx0 + 1<kCount)?knots[idx0 + 1]:a;
var w=0.5 - 0.5*Math.cos(pi*frac);
var v=a +(b - a)*w;
out[j]=v;
sum +=v;
}
var mean=sum / n;
var varSum=0;
for(var m=0;m<n;m++){
var dm=out[m]- mean;
varSum +=dm*dm;
}
var sd=Math.sqrt(varSum / n);
if(sd>1e-9){
var scale=targetSd / sd;
for(var s=0;s<n;s++)out[s]=(out[s]- mean)*scale;
}else{
for(var z=0;z<n;z++)out[z]=0;
}
return out;
}
function applyPhraseHumanization(notes,accompEvents,hymnDef,hymnKey,phraseIdx,stanzaIdx){
var st=HYMN_HUMANIZE;
var rSeed=(hashSeedString(String(hymnKey)+ ':' + phraseIdx + ':' + stanzaIdx)>>>0)||1;
var imul=imulFn;
var TWO_PI=Math.PI*2;
var nextRand=function(){
rSeed=(rSeed + 0x6D2B79F5)>>>0;
var t=imul(rSeed ^(rSeed>>>15),1|rSeed);
t=(t + imul(t ^(t>>>7),61|t))^ t;
return((t ^(t>>>14))>>>0)/ 4294967296;
};
var nextGauss=function(mean,sd){
if(!sd)return mean;
var u1=nextRand();
if(u1<1e-9)u1=1e-9;
var u2=nextRand();
return mean + sd*Math.sqrt(-2*Math.log(u1))*Math.cos(TWO_PI*u2);
};
var rngWrap={next:nextRand,gauss:nextGauss};
var groups=[];
var gCount=0;
var lastG=null;
var nLen=notes?notes.length:0;
for(var ni=0;ni<nLen;ni++){
var n=notes[ni];
if(n.isTieStop)continue;
var gk1=Math.round(n.seqPulse*1000);
var g1=(lastG&&lastG.k===gk1)?lastG:null;
if(!g1){
for(var fi1=gCount - 1;fi1>=0;fi1--){
if(groups[fi1].k===gk1){g1=groups[fi1];break;}
}
if(!g1){
g1={k:gk1,seqPulse:n.seqPulse,beatInBar:n.beatInBar||0,isPickupBar:Boolean(n.isPickupBar),items:[]};
groups.push(g1);
gCount++;
}
lastG=g1;
}
g1.items.push(n);
}
var aLen=accompEvents?accompEvents.length:0;
lastG=null;
var hintIdx=0;
for(var ei=0;ei<aLen;ei++){
var ev=accompEvents[ei];
var gk2=Math.round(ev.seqPulse*1000);
var g2=(lastG&&lastG.k===gk2)?lastG:null;
if(!g2){
if(hintIdx<gCount&&groups[hintIdx].k===gk2){
g2=groups[hintIdx++];
}else{
for(var fi2=0;fi2<gCount;fi2++){
if(groups[fi2].k===gk2){g2=groups[fi2];hintIdx=fi2 + 1;break;}
}
}
if(!g2){
g2={k:gk2,seqPulse:ev.seqPulse,beatInBar:0,isPickupBar:false,items:[]};
groups.push(g2);
gCount++;
}
lastG=g2;
}
var evVs=ev.voices;
if(evVs){
for(var vi=0;vi<evVs.length;vi++){
g2.items.push(evVs[vi]);
}
}
}
var nGrp=gCount;
if(!nGrp)return;
var needSort=false;
for(var si=1;si<nGrp;si++){
if(groups[si].seqPulse<groups[si - 1].seqPulse){needSort=true;break;}
}
if(needSort)groups.sort(function(a,b){return a.seqPulse - b.seqPulse;});
var sampleBeats=new Float64Array(nGrp);
for(var bi=0;bi<nGrp;bi++)sampleBeats[bi]=groups[bi].seqPulse;
var wanderVals=computeSmoothCurveValues(rngWrap,4.0,sampleBeats,st.timingMs*0.5);
var wanderSlowVals=computeSmoothCurveValues(rngWrap,16.0,sampleBeats,st.timingMs*0.28);
var velSwellVals=computeSmoothCurveValues(rngWrap,8.0,sampleBeats,st.velocityAmount*0.32);
var rubatoPhase=nextRand()*TWO_PI;
var barPulses=(hymnDef.beats||4)*(4 /(hymnDef.beatType||4))*(hymnDef.pulseScale||1);
var halfBar=barPulses*0.5;
var maxShift=Math.min(60,st.timingMs*1.6 + st.rubatoMs*0.8 + st.jitterMs*1.5 + 2.0);
var negMaxShift=-maxShift;
var lenSd=st.lengthPct / 100;
var lenBound=2.5*lenSd;
var velSd=st.velocityAmount*0.25;
var fingerSd=Math.min(1.2,(st.chordSpreadMs + st.melodyLeadMs)*0.08);
var denomGrp=nGrp>1?(nGrp - 1):1;
var rawOffsets=new Float64Array(16);
for(var gi=0;gi<nGrp;gi++){
var g=groups[gi];
var pos=nGrp>1?gi / denomGrp:0;
var arch=-0.35*st.rubatoMs*Math.sin(pos*Math.PI);
var settle=pos>0.85?st.rubatoMs*((pos - 0.85)/ 0.15):0;
var drift=0.25*st.rubatoMs*Math.sin(pos*Math.PI*3.0 + rubatoPhase);
var rubatoMs=arch + settle + drift;
var anchor=1.0;
if(!g.isPickupBar){
if(Math.abs(g.beatInBar)<0.06)anchor=0.55;
else if(barPulses>=3.5&&Math.abs(g.beatInBar - halfBar)<0.06)anchor=0.75;
else if(Math.abs(g.beatInBar - Math.round(g.beatInBar))<0.06)anchor=0.85;
}
var sharedMs=(wanderVals[gi]+ wanderSlowVals[gi])*anchor +
nextGauss(0,st.jitterMs)*anchor + rubatoMs;
var swellVel=velSwellVals[gi];
var items=g.items;
var iLen=items.length;
var clampedShared=sharedMs<negMaxShift?negMaxShift:(sharedMs>maxShift?maxShift:sharedMs);
if(iLen===1){
var ref0=items[0];
var dG0=nextGauss(0,lenSd);
var df0=1.0 +(dG0<-lenBound?-lenBound:(dG0>lenBound?lenBound:dG0));
ref0.humanSharedMs=clampedShared;
ref0.humanRollMs=0;
ref0.humanTotalMs=clampedShared;
ref0.humanDurFactor=df0;
ref0.humanVelDelta=swellVel + nextGauss(0,velSd);
}else{
if(iLen>rawOffsets.length)rawOffsets=new Float64Array(iLen*2);
var pMin=items[0].midi,pMax=items[0].midi;
for(var im=1;im<iLen;im++){
var mm=items[im].midi;
if(mm<pMin)pMin=mm;
if(mm>pMax)pMax=mm;
}
var pRange=pMax - pMin;
if(pRange<1)pRange=1;
var sumOff=0;
for(var io=0;io<iLen;io++){
var norm=(items[io].midi - pMin)/ pRange;
var ro=st.chordSpreadMs*(norm - 0.5)- st.melodyLeadMs*norm;
rawOffsets[io]=ro;
sumOff +=ro;
}
var meanOff=sumOff / iLen;
for(var idx=0;idx<iLen;idx++){
var rollMs=(rawOffsets[idx]- meanOff)+ nextGauss(0,fingerSd);
var tot=sharedMs + rollMs;
var clampedTotal=tot<negMaxShift?negMaxShift:(tot>maxShift?maxShift:tot);
var dG=nextGauss(0,lenSd);
var durFactor=1.0 +(dG<-lenBound?-lenBound:(dG>lenBound?lenBound:dG));
var ref=items[idx];
ref.humanSharedMs=clampedShared;
ref.humanRollMs=clampedTotal - clampedShared;
ref.humanTotalMs=clampedTotal;
ref.humanDurFactor=durFactor;
ref.humanVelDelta=swellVel + nextGauss(0,velSd);
}
}
}
}
function humanizeMelodyNote(n,idx,allNotes,hymnDef){
var total=Math.max(1,allNotes.length - 1);
var pos=idx / total;
var metric=0;
if(n.isPickupBar){
metric=-1.8;
}else if(Math.abs(n.beatInBar)<0.06){
metric=+2.6;
}else{
var barPulses=hymnDef.beats*(4 / hymnDef.beatType)*(hymnDef.pulseScale||1);
var halfBar=barPulses*0.5;
metric=Math.abs(n.beatInBar - halfBar)<0.06?+1.0:-1.5;
}
var arch=Math.sin(Math.pow(pos,0.86)*Math.PI);
var phraseShape=arch*3.0 -(idx===allNotes.length - 1?1.5:0.4);
var prevMidi=idx>0?allNotes[idx - 1].midi:n.midi;
var contour=Math.max(-4,Math.min(4,n.midi - prevMidi))*0.45;
var aftertouchBoost=(liveAftertouch - 0.38)*3.2;
var velDelta=n.humanVelDelta||0;
var sopMidiVel=Math.max(81,Math.min(97,Math.round(89.5 + metric + phraseShape + contour + aftertouchBoost + velDelta)));
var offsetMs=n.humanTotalMs||0;
return{
velocity:midiVelToNorm(sopMidiVel),
midiVel:sopMidiVel,
microOffsetSec:offsetMs / 1000,
durMult:n.humanDurFactor||1.0
};
}
function computeChoraleVoiceVelocity(voice,ev,vObj){
var atShift=(liveAftertouch - 0.38)*3.0;
var cadenceLift=ev.isFinalHarm?1.5:0;
var velDelta=(vObj&&vObj.humanVelDelta)?vObj.humanVelDelta:0;
if(voice==='bass'){
var base=ev.kind==='passing-tone'?73:75;
return midiVelToNorm(Math.max(68,Math.min(83,Math.round(base + cadenceLift + atShift + velDelta))));
}
if(voice==='alto'||voice==='tenor'){
var baseInner=63;
if(ev.kind==='passing-tone')baseInner=61;
else if(ev.kind==='suspension-resolve')baseInner=60;
return midiVelToNorm(Math.max(56,Math.min(70,Math.round(baseInner +(ev.isFinalHarm?1:0)+ atShift + velDelta))));
}
return midiVelToNorm(Math.max(81,Math.min(97,Math.round(89.5 + atShift + velDelta))));
}
function triggerAccompEvent(ev,baseAudioTime,secPerPulse,opts){
if(!audioCtx||!ev)return 0;
var o=opts||{};
var now=audioCtx.currentTime;
var eventStart=Math.max(now + 0.002,baseAudioTime);
var voices=(Array.isArray(ev.voices)&&ev.voices.length)
?ev.voices
:(ev.notes||[]).map(function(m,idx){
return{voice:idx===0?'bass':(idx===1?'tenor':'alto'),midi:m,durPulses:ev.durPulses||1.0};
});
var durMult=o.durMult!=null?o.durMult:0.995;
var pedaled=Boolean(o.pedaled);
if(ev.isChordChange&&!o.ignoreMix){
cycleSustainPedal(eventStart);
}
var maxDurSec=0.25;
voices.forEach(function(v){
var vPulses=v.durPulses!=null?v.durPulses:(ev.durPulses||1.0);
var vDurFactor=v.humanDurFactor||1.0;
var durSec=Math.max(0.18,vPulses*secPerPulse*durMult*vDurFactor);
if(durSec>maxDurSec)maxDurSec=durSec;
var vel=computeChoraleVoiceVelocity(v.voice,ev,v);
var hand=v.voice==='soprano'?'rh':'lh';
var offsetMs=(v.humanSharedMs||0)+(v.humanRollMs||0);
var vStart=Math.max(now + 0.002,eventStart + offsetMs / 1000);
var vPedaled=pedaled||(vPulses>=0.72&&!o.ignoreMix);
schedulePianoVoice(v.midi,vStart,durSec,vel,{
hand:hand,voice:v.voice,pedaled:vPedaled,ignoreMix:Boolean(o.ignoreMix)
});
});
return maxDurSec;
}
window.__HM_AUDIO__={
STEP_SEMITONE:STEP_SEMITONE,
ensureAudioContext:ensureAudioContext,
ensureReverbBufferReady:ensureReverbBufferReady,
unlockAudio:unlockAudio,
syncAudioSessionCategory:syncAudioSessionCategory,
prefetchSampleBytes:prefetchSampleBytes,
warmupSamples:warmupSamples,
ensurePianoReady:ensurePianoReady,
getSampleLoadState:function(){return sampleLoadState;},
onSampleStateChange:onSampleStateChange,
getAudioContext:function(){return audioCtx;},
getConvolverNode:function(){return reverbNode;},
getWetGain:function(){return wetGain;},
getVisualAudioTime:getVisualAudioTime,
applyLiveAftertouch:applyLiveAftertouch,
sendMidiCC64:sendMidiCC64,
setEngineSettings:setEngineSettings,
getEngineSettings:getEngineSettings,
transposeFifths:transposeFifths,
keyNameFromFifths:keyNameFromFifths,
midiToNoteLabel:midiToNoteLabel,
midiToFreq:midiToFreq,
activeIdxs:activeIdxs,
compilePhraseData:compilePhraseData,
solvePhraseSATB:solvePhraseSATB,
hasParallelFifthOrOctave:hasParallelFifthOrOctave,
buildChordVoicing:buildChordVoicing,
buildPhraseAccompaniment:buildPhraseAccompaniment,
humanizeMelodyNote:humanizeMelodyNote,
triggerAccompEvent:triggerAccompEvent,
schedulePianoVoice:schedulePianoVoice,
scheduleIntonationCadence:scheduleIntonationCadence,
releasePianoNaturally:releasePianoNaturally,
dampPianoQuickly:dampPianoQuickly,
auditionSingleNote:auditionSingleNote,
auditionChord:auditionChord,
getMidiLog:function(){return midiEventLog.slice();},
clearMidiLog:function(){midiEventLog.length=0;}
};
})();
(function(){
'use strict';
var TOLERANCES={easy:50,normal:30,choir:15};
var MIN_HZ=75;
var MAX_HZ=900;
var RMS_FLOOR=0.012;
var CLARITY_FLOOR=0.84;
var micStream=null;
var micSource=null;
var analyser=null;
var timeBuf=null;
var timeBufCache=null;
var micStartToken=0;
var micDeviceId='';
var micActive=false;
var medianBuf=[];
var emaMidi=null;
var pitchHistory=[];
var toleranceMode='normal';
var latencyOffsetMs=50;
function freqToMidi(f){
return 69 + 12*(Math.log(f / 440)/ Math.LN2);
}
function chromaDiffCents(detectedMidi,targetMidi){
var rawSemis=detectedMidi - targetMidi;
var wrapped=((((rawSemis + 6)% 12)+ 12)% 12)- 6;
return wrapped*100;
}
function wrapMidiNear(detectedMidi,refMidi){
if(!Number.isFinite(detectedMidi)||!Number.isFinite(refMidi))return detectedMidi;
var diff=chromaDiffCents(detectedMidi,refMidi)/ 100;
return refMidi + diff;
}
var nsdfScratch=null;
var peakTaus=new Int32Array(256);
var peakVals=new Float32Array(256);
var mpmResult={rms:0,freq:null,midi:null,clarity:0};
function detectPitchMPM(buf,sampleRate){
var n=buf.length;
var sumSq=0;
for(var i=0;i<n;i++)sumSq +=buf[i]*buf[i];
var rms=Math.sqrt(sumSq / n);
if(rms<RMS_FLOOR){
mpmResult.rms=rms;mpmResult.freq=null;mpmResult.midi=null;mpmResult.clarity=0;
return mpmResult;
}
var minLag=Math.max(8,Math.floor(sampleRate / MAX_HZ));
var maxLag=Math.min(Math.floor(n / 2),Math.ceil(sampleRate / MIN_HZ));
if(maxLag<=minLag + 4){
mpmResult.rms=rms;mpmResult.freq=null;mpmResult.midi=null;mpmResult.clarity=0;
return mpmResult;
}
if(!nsdfScratch||nsdfScratch.length<maxLag + 1){
nsdfScratch=new Float32Array(maxLag + 1);
}
var nsdf=nsdfScratch;
var step=sampleRate>=40000?2:1;
for(var tau=minLag;tau<=maxLag;tau++){
var acf=0;
var mNorm=0;
var limit=n - tau;
for(var j=0;j<limit;j +=step){
var a=buf[j];
var b=buf[j + tau];
acf +=a*b;
mNorm +=a*a + b*b;
}
nsdf[tau]=mNorm>0?(2*acf)/ mNorm:0;
}
var peakCount=0;
var inPos=false;
var curMaxTau=minLag;
var curMaxVal=-1;
var globalMax=0;
for(var t=minLag;t<=maxLag;t++){
var v=nsdf[t];
if(v>0){
if(!inPos){
inPos=true;
curMaxTau=t;
curMaxVal=v;
}else if(v>curMaxVal){
curMaxTau=t;
curMaxVal=v;
}
}else if(inPos){
if(curMaxVal>0.25){
if(peakCount>=peakTaus.length){
var nt=new Int32Array(peakTaus.length*2);
var nv=new Float32Array(peakVals.length*2);
nt.set(peakTaus);nv.set(peakVals);
peakTaus=nt;peakVals=nv;
}
peakTaus[peakCount]=curMaxTau;
peakVals[peakCount]=curMaxVal;
peakCount++;
if(curMaxVal>globalMax)globalMax=curMaxVal;
}
inPos=false;
}
}
if(inPos&&curMaxVal>0.25){
if(peakCount>=peakTaus.length){
var nt2=new Int32Array(peakTaus.length*2);
var nv2=new Float32Array(peakVals.length*2);
nt2.set(peakTaus);nv2.set(peakVals);
peakTaus=nt2;peakVals=nv2;
}
peakTaus[peakCount]=curMaxTau;
peakVals[peakCount]=curMaxVal;
peakCount++;
if(curMaxVal>globalMax)globalMax=curMaxVal;
}
if(!peakCount||globalMax<CLARITY_FLOOR){
mpmResult.rms=rms;mpmResult.freq=null;mpmResult.midi=null;mpmResult.clarity=globalMax;
return mpmResult;
}
var threshold=globalMax*0.90;
var chosenTau=peakTaus[0];
var chosenVal=peakVals[0];
for(var k=0;k<peakCount;k++){
if(peakVals[k]>=threshold){chosenTau=peakTaus[k];chosenVal=peakVals[k];break;}
}
var bestTau=chosenTau;
if(bestTau>minLag&&bestTau<maxLag){
var yL=nsdf[bestTau - 1];
var yC=nsdf[bestTau];
var yR=nsdf[bestTau + 1];
var denom=2*(2*yC - yL - yR);
if(Math.abs(denom)>1e-6){
bestTau +=(yL - yR)/ denom;
}
}
var freq=sampleRate / bestTau;
if(freq<MIN_HZ||freq>MAX_HZ||!isFinite(freq)){
mpmResult.rms=rms;mpmResult.freq=null;mpmResult.midi=null;mpmResult.clarity=chosenVal;
return mpmResult;
}
mpmResult.rms=rms;mpmResult.freq=freq;mpmResult.midi=freqToMidi(freq);mpmResult.clarity=chosenVal;
return mpmResult;
}
function smoothMidi(rawMidi){
if(!Number.isFinite(rawMidi)){
medianBuf.length=0;
emaMidi=null;
return null;
}
medianBuf.push(rawMidi);
if(medianBuf.length>3)medianBuf.shift();
var med;
var len=medianBuf.length;
if(len===1){
med=medianBuf[0];
}else if(len===2){
med=medianBuf[0]<=medianBuf[1]?medianBuf[1]:medianBuf[0];
}else{
var a=medianBuf[0],b=medianBuf[1],c=medianBuf[2];
if(a>b){var t1=a;a=b;b=t1;}
if(b>c){b=c;}
med=a>b?a:b;
}
if(emaMidi===null||Math.abs(med - emaMidi)>9){
emaMidi=med;
}else{
emaMidi=emaMidi*0.65 + med*0.35;
}
return emaMidi;
}
function startMic(deviceId){
if(micActive&&(!deviceId||deviceId===micDeviceId))return Promise.resolve(true);
if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){
return Promise.reject(new Error('Tu navegador no permite acceso al micr\u00f3fono.'));
}
stopMic();
var myToken=++micStartToken;
var audioEngine=window.__HM_AUDIO__;
if(audioEngine&&typeof audioEngine.syncAudioSessionCategory==='function'){
audioEngine.syncAudioSessionCategory(true);
}
var ctx=audioEngine?audioEngine.ensureAudioContext():null;
if(!ctx)return Promise.reject(new Error('AudioContext no disponible.'));
if(ctx.state!=='running'){
try{var rp=ctx.resume();if(rp&&rp.catch)rp.catch(function(){});}catch(_){}
}
var constraints={
audio:{
echoCancellation:true,
noiseSuppression:false,
autoGainControl:false
}
};
if(deviceId)constraints.audio.deviceId={exact:deviceId};
return navigator.mediaDevices.getUserMedia(constraints).then(function(stream){
if(myToken!==micStartToken){
try{stream.getTracks().forEach(function(t){t.stop();});}catch(_){}
return false;
}
var liveCtx=audioEngine?audioEngine.ensureAudioContext():ctx;
if(!liveCtx||liveCtx.state==='closed'){
try{stream.getTracks().forEach(function(t){t.stop();});}catch(_){}
throw new Error('AudioContext cerrado.');
}
micStream=stream;
micDeviceId=deviceId||'';
var tracks=stream.getTracks?stream.getTracks():[];
for(var ti=0;ti<tracks.length;ti++){
try{
tracks[ti].onended=function(){
if(micStream===stream)stopMic();
};
}catch(_){}
}
micSource=liveCtx.createMediaStreamSource(stream);
analyser=liveCtx.createAnalyser();
analyser.fftSize=2048;
micSource.connect(analyser);
if(!timeBufCache||timeBufCache.length!==analyser.fftSize){
timeBufCache=new Float32Array(analyser.fftSize);
}
timeBuf=timeBufCache;
micActive=true;
medianBuf.length=0;
emaMidi=null;
return true;
}).catch(function(err){
if(myToken===micStartToken&&audioEngine&&typeof audioEngine.syncAudioSessionCategory==='function'){
audioEngine.syncAudioSessionCategory(false);
}
throw err;
});
}
function stopMic(){
micStartToken++;
var wasActive=micActive||Boolean(micStream);
micActive=false;
if(micSource){try{micSource.disconnect();}catch(_){}micSource=null;}
if(analyser){try{analyser.disconnect();}catch(_){}analyser=null;}
timeBuf=null;
if(micStream){
try{
var tracks=micStream.getTracks?micStream.getTracks():[];
for(var ti=0;ti<tracks.length;ti++){
try{tracks[ti].onended=null;}catch(_){}
try{tracks[ti].stop();}catch(_){}
}
}catch(_){}
micStream=null;
}
medianBuf.length=0;
emaMidi=null;
if(wasActive&&window.__HM_AUDIO__&&typeof window.__HM_AUDIO__.syncAudioSessionCategory==='function'){
window.__HM_AUDIO__.syncAudioSessionCategory(false);
}
}
function listMicDevices(){
if(!navigator.mediaDevices||!navigator.mediaDevices.enumerateDevices){
return Promise.resolve([]);
}
return navigator.mediaDevices.enumerateDevices().then(function(devs){
return devs.filter(function(d){return d.kind==='audioinput';});
}).catch(function(){return[];});
}
function sampleCurrentPitch(){
if(!micActive||!analyser||!timeBuf)return null;
var audioEngine=window.__HM_AUDIO__;
var ctx=audioEngine?audioEngine.getAudioContext():null;
var sr=ctx?ctx.sampleRate:48000;
analyser.getFloatTimeDomainData(timeBuf);
var res=detectPitchMPM(timeBuf,sr);
var sm=smoothMidi(res.midi);
return{
rms:res.rms,
clarity:res.clarity,
freq:res.freq,
rawMidi:res.midi,
midi:sm
};
}
function clearHistory(){
pitchHistory.length=0;
}
function recordPitchSample(pulse,detectedMidi,targetMidi){
if(!Number.isFinite(detectedMidi))return null;
var cents=Number.isFinite(targetMidi)?chromaDiffCents(detectedMidi,targetMidi):0;
var tol=TOLERANCES[toleranceMode]||30;
var ok=Number.isFinite(targetMidi)?(Math.abs(cents)<=tol):true;
pitchHistory.push({
pulse:pulse,
midi:detectedMidi,
wrappedMidi:Number.isFinite(targetMidi)?wrapMidiNear(detectedMidi,targetMidi):detectedMidi,
cents:cents,
ok:ok
});
if(pitchHistory.length>420)pitchHistory.shift();
return{cents:cents,ok:ok,tol:tol};
}
function summarizeEchoAttempt(){
if(pitchHistory.length<4){
return{status:'quiet',message:'No se detect\u00f3 voz suficiente \u2014 ac\u00e9rcate un poco al micr\u00f3fono.'};
}
var okCount=0;
var sumCents=0;
for(var i=0;i<pitchHistory.length;i++){
if(pitchHistory[i].ok)okCount++;
sumCents +=pitchHistory[i].cents;
}
var ratio=okCount / pitchHistory.length;
var avgCents=sumCents / pitchHistory.length;
if(ratio>=0.68){
return{status:'good',ratio:ratio,avgCents:avgCents,message:'\u00a1Muy bien en afinaci\u00f3n! (' + Math.round(ratio*100)+ '%)'};
}
if(avgCents<-35){
return{status:'flat',ratio:ratio,avgCents:avgCents,message:'Un poco grave \u2014 \u00bfmuy alto? Prueba bajar 2 semitonos.'};
}
if(avgCents>35){
return{status:'sharp',ratio:ratio,avgCents:avgCents,message:'Ligeramente agudo \u2014 relaja la respiraci\u00f3n y repite.'};
}
return{status:'retry',ratio:ratio,avgCents:avgCents,message:'Buen avance (' + Math.round(ratio*100)+ '%) \u2014 repite la frase.'};
}
function renderPitchRibbon(canvas,compiled,currentPulse,isActivePlay,opts){
if(!canvas||!compiled||!compiled.notes||!compiled.notes.length)return;
var o=opts||{};
var rect=canvas.getBoundingClientRect();
var cssW=Math.max(240,Math.round(rect.width||canvas.clientWidth||600));
var cssH=Math.max(66,Math.round(rect.height||canvas.clientHeight||76));
var dpr=Math.min(2,window.devicePixelRatio||1);
if(canvas.width!==cssW*dpr||canvas.height!==cssH*dpr){
canvas.width=cssW*dpr;
canvas.height=cssH*dpr;
}
var ctx=canvas.getContext('2d');
if(!ctx)return;
ctx.save();
ctx.scale(dpr,dpr);
ctx.clearRect(0,0,cssW,cssH);
var isDark=Boolean(o.darkMode);
ctx.fillStyle=isDark?'rgba(30, 24, 18, 0.92)':'rgba(255, 250, 238, 0.92)';
ctx.fillRect(0,0,cssW,cssH);
var minM=(compiled.minMidi||60)- 2.5;
var maxM=(compiled.maxMidi||72)+ 2.5;
if(maxM - minM<8){
var mid=(minM + maxM)*0.5;
minM=mid - 4;
maxM=mid + 4;
}
var padL=10,padR=10,padT=10,padB=18;
var plotW=Math.max(10,cssW - padL - padR);
var plotH=Math.max(10,cssH - padT - padB);
var totalP=Math.max(0.5,compiled.totalPulses||4);
function xForPulse(p){return padL +(Math.max(0,Math.min(totalP,p))/ totalP)*plotW;}
function yForMidi(m){
var frac=(m - minM)/(maxM - minM);
return padT +(1 - Math.max(0,Math.min(1,frac)))*plotH;
}
ctx.strokeStyle=isDark?'rgba(235, 208, 127, 0.14)':'rgba(169, 129, 52, 0.16)';
ctx.lineWidth=1;
for(var g=Math.ceil(minM);g<=Math.floor(maxM);g +=2){
var gy=Math.round(yForMidi(g))+ 0.5;
ctx.beginPath();
ctx.moveTo(padL,gy);
ctx.lineTo(cssW - padR,gy);
ctx.stroke();
}
var notes=compiled.notes;
var tokens=compiled.sylTokens||[];
ctx.strokeStyle=isDark?'rgba(235, 208, 127, 0.35)':'rgba(155, 28, 49, 0.28)';
ctx.lineWidth=2;
for(var i=0;i<notes.length - 1;i++){
if(notes[i + 1].isSlurCont||notes[i + 1].isTieStop){
ctx.beginPath();
ctx.moveTo(xForPulse(notes[i].seqPulse + notes[i].durPulses*0.9),yForMidi(notes[i].midi));
ctx.lineTo(xForPulse(notes[i + 1].seqPulse + 0.05),yForMidi(notes[i + 1].midi));
ctx.stroke();
}
}
ctx.font='600 10px Inter, system-ui, sans-serif';
ctx.textAlign='left';
for(var j=0;j<notes.length;j++){
var n=notes[j];
var x0=xForPulse(n.seqPulse);
var x1=Math.max(x0 + 5,xForPulse(n.seqPulse + n.durPulses)- 2);
var y=yForMidi(n.midi);
var isPast=isActivePlay&&(n.seqPulse + n.durPulses<=currentPulse);
var isCur=isActivePlay&&(n.seqPulse<=currentPulse + 0.02)&&(n.seqPulse + n.durPulses>currentPulse);
var barColor=isCur
?(o.curPitchOk?'#15803d':'#9b1c31')
:isPast
?(isDark?'rgba(235, 208, 127, 0.55)':'rgba(155, 28, 49, 0.42)')
:(isDark?'rgba(235, 208, 127, 0.30)':'rgba(169, 129, 52, 0.34)');
ctx.fillStyle=barColor;
var bh=isCur?8:6;
ctx.beginPath();
if(typeof ctx.roundRect==='function'){
ctx.roundRect(x0,y - bh*0.5,x1 - x0,bh,3);
}else{
ctx.rect(x0,y - bh*0.5,x1 - x0,bh);
}
ctx.fill();
if(n.rawLyric&&n.sylTokenIdx>=0&&tokens[n.sylTokenIdx]){
ctx.fillStyle=isCur
?(isDark?'#fde68a':'#7a1222')
:(isDark?'rgba(245, 236, 214, 0.72)':'rgba(60, 42, 26, 0.72)');
ctx.fillText(tokens[n.sylTokenIdx].text,x0,cssH - 4,Math.max(18,x1 - x0 + 6));
}
}
var px=xForPulse(currentPulse||0);
ctx.strokeStyle=isDark?'rgba(250, 204, 21, 0.85)':'rgba(181, 141, 61, 0.92)';
ctx.lineWidth=2;
ctx.beginPath();
ctx.moveTo(px,3);
ctx.lineTo(px,cssH - 14);
ctx.stroke();
if(pitchHistory.length>1){
for(var p=1;p<pitchHistory.length;p++){
var h0=pitchHistory[p - 1];
var h1=pitchHistory[p];
if(Math.abs(h1.pulse - h0.pulse)>0.6)continue;
ctx.strokeStyle=h1.ok?'#16a34a':'#d97706';
ctx.lineWidth=2.6;
ctx.beginPath();
ctx.moveTo(xForPulse(h0.pulse),yForMidi(h0.wrappedMidi));
ctx.lineTo(xForPulse(h1.pulse),yForMidi(h1.wrappedMidi));
ctx.stroke();
}
var last=pitchHistory[pitchHistory.length - 1];
ctx.fillStyle=last.ok?'#16a34a':'#d97706';
ctx.beginPath();
ctx.arc(xForPulse(last.pulse),yForMidi(last.wrappedMidi),4.2,0,Math.PI*2);
ctx.fill();
}
ctx.restore();
}
function suggestTransposition(hymnMinMidi,hymnMaxMidi,userRange){
if(!Number.isFinite(hymnMinMidi)||!Number.isFinite(hymnMaxMidi)||
!userRange||!Number.isFinite(userRange.minMidi)||!Number.isFinite(userRange.maxMidi)){
return null;
}
var uMin=userRange.minMidi;
var uMax=userRange.maxMidi;
function overflowCost(shift){
var best=Infinity;
[-12,0,12].forEach(function(oct){
var lo=hymnMinMidi + shift + oct;
var hi=hymnMaxMidi + shift + oct;
var overLow=Math.max(0,uMin - lo);
var overHigh=Math.max(0,hi - uMax);
var cost=overLow*overLow + overHigh*overHigh;
if(cost<best)best=cost;
});
return best;
}
var origCost=overflowCost(0);
if(origCost<=1.0){
return{status:'ok',semitones:0,label:'C\u00f3modo en tono original'};
}
var bestShift=0;
var bestCost=origCost;
for(var s=-6;s<=6;s++){
if(s===0)continue;
var c=overflowCost(s)+ Math.abs(s)*0.04;
if(c<bestCost){
bestCost=c;
bestShift=s;
}
}
if(bestShift===0){
return{status:'ok',semitones:0,label:'C\u00f3modo en tono original'};
}
var sign=bestShift>0?'+':'';
return{
status:'shift',
semitones:bestShift,
label:'Sugerencia para tu voz: ' + sign + bestShift + ' st'
};
}
window.__HM_COACH__={
startMic:startMic,
stopMic:stopMic,
isMicActive:function(){return micActive;},
getMicDeviceId:function(){return micDeviceId;},
listMicDevices:listMicDevices,
sampleCurrentPitch:sampleCurrentPitch,
clearHistory:clearHistory,
recordPitchSample:recordPitchSample,
summarizeEchoAttempt:summarizeEchoAttempt,
renderPitchRibbon:renderPitchRibbon,
chromaDiffCents:chromaDiffCents,
getToleranceCents:function(){return TOLERANCES[toleranceMode]||30;},
setToleranceMode:function(m){if(TOLERANCES[m])toleranceMode=m;},
getToleranceMode:function(){return toleranceMode;},
setLatencyOffsetMs:function(ms){latencyOffsetMs=Math.max(-50,Math.min(200,Number(ms)||0));},
getLatencyOffsetMs:function(){return latencyOffsetMs;},
suggestTransposition:suggestTransposition
};
})();
(function(){
'use strict';
var STEP_SEMITONE={C:0,D:2,E:4,F:5,G:7,A:9,B:11};
var CHORD_INTERVALS={
major:[0,4,7],'':[0,4,7],
minor:[0,3,7],m:[0,3,7],
dominant:[0,4,7,10],'7':[0,4,7,10],
'minor-seventh':[0,3,7,10],m7:[0,3,7,10],
'major-sixth':[0,4,7,9],'6':[0,4,7,9],
'minor-sixth':[0,3,7,9],m6:[0,3,7,9],
'suspended-fourth':[0,5,7],sus4:[0,5,7],
diminished:[0,3,6],dim:[0,3,6],
augmented:[0,4,8],aug:[0,4,8],
'major-seventh':[0,4,7,11],maj7:[0,4,7,11]
};
var STRUM_GAP_SEC=0.022;
var activeTimers=new Set();
var holdRefreshTimer=null;
var activeStopCallback=null;
var isPlayingScore=false;
var playToken=0;
var holdToken=0;
function hm(){return window.__HM_AUDIO__;}
function buildChordVoicing(rootPc,kindKey,bassPc){
var intervals=CHORD_INTERVALS[kindKey]||CHORD_INTERVALS.major;
var lowPc=bassPc!=null?bassPc:rootPc;
var bassMidi=48 +((lowPc % 12 + 12)% 12);
var upper=intervals.map(function(iv){return 60 +((rootPc + iv)% 12 + 12)% 12;});
for(var i=1;i<upper.length;i++){
while(upper[i]<=upper[0])upper[i]+=12;
}
var dedup=[bassMidi];
for(var j=0;j<upper.length;j++){
if(dedup.indexOf(upper[j])===-1)dedup.push(upper[j]);
}
return dedup;
}
function pitchToMidi(step,alter,octave){
var base=STEP_SEMITONE[String(step||'').toUpperCase()];
if(base==null)return null;
var oct=Number(octave);
if(!Number.isFinite(oct))return null;
return(oct + 1)*12 + base +(Number(alter)||0);
}
function parseHarmonyNode(node,cursorBeats,harmIndex){
var rootStep='',rootAlter=0,kindText='',kindVal='major',bassStep='',bassAlter=0;
var hasRootStep=false,hasRootAlter=false,hasKind=false,hasBassStep=false,hasBassAlter=false;
var kids=node.childNodes;
if(kids){
for(var i=0;i<kids.length;i++){
var ch=kids[i];
if(!ch||ch.nodeType!==1)continue;
var nm=(ch.localName||ch.tagName||'').toLowerCase();
if(nm==='root'){
var rk=ch.childNodes;
if(rk){
for(var ri=0;ri<rk.length;ri++){
var rch=rk[ri];
if(!rch||rch.nodeType!==1)continue;
var rnm=(rch.localName||rch.tagName||'').toLowerCase();
if(!hasRootStep&&rnm==='root-step'){
hasRootStep=true;
rootStep=rch.textContent?rch.textContent.trim():'';
}else if(!hasRootAlter&&rnm==='root-alter'){
hasRootAlter=true;
rootAlter=Number(rch.textContent)||0;
}
}
}
}else if(!hasKind&&nm==='kind'){
hasKind=true;
kindText=(ch.getAttribute('text')||'').trim();
kindVal=(ch.textContent||'').trim();
}else if(nm==='bass'){
var bk=ch.childNodes;
if(bk){
for(var bi=0;bi<bk.length;bi++){
var bch=bk[bi];
if(!bch||bch.nodeType!==1)continue;
var bnm=(bch.localName||bch.tagName||'').toLowerCase();
if(!hasBassStep&&bnm==='bass-step'){
hasBassStep=true;
bassStep=bch.textContent?bch.textContent.trim():'';
}else if(!hasBassAlter&&bnm==='bass-alter'){
hasBassAlter=true;
bassAlter=Number(bch.textContent)||0;
}
}
}
}
}
}
var rootBase=STEP_SEMITONE[String(rootStep||'').toUpperCase()];
if(rootBase==null)return null;
var rootPc=((rootBase + rootAlter)% 12 + 12)% 12;
var bassBase=bassStep?STEP_SEMITONE[bassStep.toUpperCase()]:null;
var bassPc=bassBase!=null?((bassBase + bassAlter)% 12 + 12)% 12:null;
var kLookup=(kindText&&CHORD_INTERVALS[kindText])?kindText:(CHORD_INTERVALS[kindVal]?kindVal:'major');
var sharpLabel=rootAlter===1?'#':(rootAlter===-1?'b':'');
var bassLabel=bassStep?('/' + bassStep +(bassAlter===1?'#':(bassAlter===-1?'b':''))):'';
return{
index:harmIndex,
label:rootStep + sharpLabel + kindText + bassLabel,
midiNotes:buildChordVoicing(rootPc,kLookup,bassPc),
startBeat:cursorBeats
};
}
function createXmlLRU(maxSize){
var cap=maxSize||256;
var map=new Map();
return{
get:function(key){
if(!map.has(key))return undefined;
var val=map.get(key);
map.delete(key);
map.set(key,val);
return val;
},
set:function(key,val){
if(map.has(key))map.delete(key);
else if(map.size>=cap){
var firstKey=map.keys().next().value;
map.delete(firstKey);
}
map.set(key,val);
return val;
}
};
}
var scoreXmlCache=createXmlLRU(256);
var psalmXmlCache=createXmlLRU(256);
function cloneParsedScore(s){
var cNotes=new Array(s.notes.length);
for(var i=0;i<s.notes.length;i++){
var n=s.notes[i];
cNotes[i]={
index:n.index,midi:n.midi,step:n.step,alter:n.alter,octave:n.octave,
noteType:n.noteType,startBeat:n.startBeat,durBeats:n.durBeats,playDurBeats:n.playDurBeats,
isTieStop:n.isTieStop,isChordNote:n.isChordNote,sylIdx:n.sylIdx,lyricText:n.lyricText
};
}
var cHarms=new Array(s.harmonies.length);
for(var j=0;j<s.harmonies.length;j++){
var h=s.harmonies[j];
cHarms[j]={index:h.index,label:h.label,midiNotes:h.midiNotes.slice(),startBeat:h.startBeat};
}
var cToks=new Array(s.sylTokens.length);
for(var k=0;k<s.sylTokens.length;k++){
var tk=s.sylTokens[k];
cToks[k]={text:tk.text,joinPrev:tk.joinPrev,firstNoteIdx:tk.firstNoteIdx};
}
return{notes:cNotes,harmonies:cHarms,sylTokens:cToks,isPsalmTone:s.isPsalmTone,totalBeats:s.totalBeats};
}
function clonePsalmMeasures(list){
var out=new Array(list.length);
for(var i=0;i<list.length;i++){
var m=list[i];
var hd=m.hold;
var rl=m.release;
var rNotes=new Array(rl.notes.length);
for(var j=0;j<rl.notes.length;j++){
var n=rl.notes[j];
rNotes[j]={
noteIndex:n.noteIndex,midi:n.midi,step:n.step,alter:n.alter,
octave:n.octave,noteType:n.noteType,
startBeat:n.startBeat,durBeats:n.durBeats,playDurBeats:n.playDurBeats
};
}
var rHarms=new Array(rl.harmonies.length);
for(var k=0;k<rl.harmonies.length;k++){
var h=rl.harmonies[k];
rHarms[k]={harmIndex:h.harmIndex,label:h.label,midiNotes:h.midiNotes.slice(),startBeat:h.startBeat};
}
out[i]={
measureIndex:m.measureIndex,
hold:{
midi:hd.midi,step:hd.step,alter:hd.alter,octave:hd.octave,
noteType:hd.noteType,noteIndex:hd.noteIndex,
chordMidiNotes:hd.chordMidiNotes.slice(),
chordLabel:hd.chordLabel,
harmIndex:hd.harmIndex
},
release:{notes:rNotes,harmonies:rHarms,totalBeats:rl.totalBeats}
};
}
return out;
}
function getDirectChildElementsByTag(parent,tagName){
if(!parent||!parent.childNodes)return[];
var want=String(tagName||'').toLowerCase();
var res=[];
var kids=parent.childNodes;
for(var i=0;i<kids.length;i++){
var n=kids[i];
if(n&&n.nodeType===1){
var nm=n.localName||n.tagName;
if(nm&&nm.toLowerCase()===want)res.push(n);
}
}
return res;
}
function getAllChildElements(parent){
if(!parent||!parent.childNodes)return[];
var res=[];
var kids=parent.childNodes;
for(var i=0;i<kids.length;i++){
if(kids[i]&&kids[i].nodeType===1)res.push(kids[i]);
}
return res;
}
function safePosDur(rawText,fallback){
var val=Number(rawText);
return(Number.isFinite(val)&&val>0)?val:fallback;
}
function safeNonNegDur(rawText){
var val=Number(rawText);
return(Number.isFinite(val)&&val>0)?val:0;
}
function readNoteChildren(noteNode,wantLyric){
var isRest=false,isChord=false;
var durText=null,hasDur=false;
var step='',alter=0,octave='',noteType='';
var hasStep=false,hasAlter=false,hasOctave=false,hasType=false;
var tieStart=false,tieStop=false;
var lyricText='',syllabic='single',hasLyric=false;
var kids=noteNode.childNodes;
if(kids){
for(var i=0;i<kids.length;i++){
var ch=kids[i];
if(!ch||ch.nodeType!==1)continue;
var nm=(ch.localName||ch.tagName||'').toLowerCase();
if(nm==='rest'){isRest=true;}
else if(nm==='chord'){isChord=true;}
else if(!hasDur&&nm==='duration'){hasDur=true;durText=ch.textContent;}
else if(nm==='pitch'){
var pk=ch.childNodes;
if(pk){
for(var pi=0;pi<pk.length;pi++){
var pch=pk[pi];
if(!pch||pch.nodeType!==1)continue;
var pnm=(pch.localName||pch.tagName||'').toLowerCase();
if(!hasStep&&pnm==='step'){hasStep=true;step=pch.textContent?pch.textContent.trim():'';}
else if(!hasAlter&&pnm==='alter'){hasAlter=true;alter=Number(pch.textContent)||0;}
else if(!hasOctave&&pnm==='octave'){hasOctave=true;octave=pch.textContent?pch.textContent.trim():'';}
}
}
}else if(!hasType&&nm==='type'){
hasType=true;
noteType=ch.textContent?ch.textContent.trim():'';
}else if(wantLyric&&nm==='tie'){
var tType=ch.getAttribute('type');
if(tType==='start')tieStart=true;
else if(tType==='stop')tieStop=true;
}else if(wantLyric&&!hasLyric&&nm==='lyric'){
hasLyric=true;
var lk=ch.childNodes;
var hasLt=false,hasSy=false;
if(lk){
for(var li=0;li<lk.length;li++){
var lch=lk[li];
if(!lch||lch.nodeType!==1)continue;
var lnm=(lch.localName||lch.tagName||'').toLowerCase();
if(!hasLt&&lnm==='text'){hasLt=true;lyricText=(lch.textContent||'').trim();}
else if(!hasSy&&lnm==='syllabic'){hasSy=true;syllabic=(lch.textContent||'single').trim();}
}
}
}
}
}
return{
isRest:isRest,isChord:isChord,hasDur:hasDur,durText:durText,
step:step,alter:alter,octave:octave,noteType:noteType,
tieStart:tieStart,tieStop:tieStop,lyricText:lyricText,syllabic:syllabic
};
}
function findFirstChildTag(parent,wantTag){
var kids=parent&&parent.childNodes;
if(!kids)return null;
for(var i=0;i<kids.length;i++){
var ch=kids[i];
if(ch&&ch.nodeType===1){
var nm=(ch.localName||ch.tagName||'').toLowerCase();
if(nm===wantTag)return ch;
}
}
return null;
}
function parseMusicXmlScore(xmlStr){
if(!xmlStr||typeof xmlStr!=='string'||typeof DOMParser==='undefined'){
return{notes:[],harmonies:[],sylTokens:[],isPsalmTone:false,totalBeats:0};
}
var canCache=xmlStr.length<=65536;
if(canCache){
var cached=scoreXmlCache.get(xmlStr);
if(cached!==undefined)return cloneParsedScore(cached);
}
var parser=new DOMParser();
var doc=parser.parseFromString(xmlStr,'application/xml');
var part=doc?doc.querySelector('part'):null;
if(!part)return{notes:[],harmonies:[],sylTokens:[],isPsalmTone:false,totalBeats:0};
var pKids=part.childNodes;
var divisions=4;
var cursorBeats=0;
var hasTimeSig=false;
var notes=[];
var harmonies=[];
var sylTokens=[];
var openTies=new Map();
var lastSylIdx=-1;
for(var mi=0;mi<pKids.length;mi++){
var m=pKids[mi];
if(!m||m.nodeType!==1)continue;
var mnm=(m.localName||m.tagName||'').toLowerCase();
if(mnm!=='measure')continue;
var mKids=m.childNodes;
var lastNonChordStartBeat=cursorBeats;
for(var ci=0;ci<mKids.length;ci++){
var node=mKids[ci];
if(!node||node.nodeType!==1)continue;
var nm=node.localName||node.tagName;
var tag=nm?nm.toLowerCase():'';
if(tag==='attributes'){
var divEl=findFirstChildTag(node,'divisions');
if(divEl){
var dVal=Number(divEl.textContent);
if(Number.isFinite(dVal)&&dVal>0)divisions=dVal;
}
if(!hasTimeSig&&findFirstChildTag(node,'time'))hasTimeSig=true;
continue;
}
if(tag==='backup'){
var bEl=findFirstChildTag(node,'duration');
var bDur=bEl?safeNonNegDur(bEl.textContent):0;
cursorBeats=Math.max(0,cursorBeats - bDur / divisions);
continue;
}
if(tag==='forward'){
var fEl=findFirstChildTag(node,'duration');
var fDur=fEl?safeNonNegDur(fEl.textContent):0;
cursorBeats +=fDur / divisions;
continue;
}
if(tag==='harmony'){
var hRec=parseHarmonyNode(node,cursorBeats,harmonies.length);
if(hRec)harmonies.push(hRec);
continue;
}
if(tag==='note'){
var nd=readNoteChildren(node,true);
var rawDur=nd.hasDur?safePosDur(nd.durText,divisions):divisions;
var durBeats=Math.max(0.125,rawDur / divisions);
var startBeat=nd.isChord?lastNonChordStartBeat:cursorBeats;
if(!nd.isChord){
lastNonChordStartBeat=cursorBeats;
cursorBeats +=durBeats;
}
if(nd.isRest)continue;
var noteType=nd.noteType||'quarter';
var midi=pitchToMidi(nd.step,nd.alter,nd.octave);
if(midi==null)continue;
var nIdx=notes.length;
if(nd.lyricText){
sylTokens.push({
text:nd.lyricText.replace(/_/g,' ').replace(/\u203f/g,' '),
joinPrev:nd.syllabic==='middle'||nd.syllabic==='end',
firstNoteIdx:nIdx
});
lastSylIdx=sylTokens.length - 1;
}
var noteRec={
index:nIdx,midi:midi,step:nd.step,alter:nd.alter,octave:Number(nd.octave),
noteType:noteType,startBeat:startBeat,durBeats:durBeats,playDurBeats:durBeats,
isTieStop:nd.tieStop,isChordNote:nd.isChord,sylIdx:lastSylIdx,lyricText:nd.lyricText
};
notes.push(noteRec);
if(nd.tieStop&&openTies.has(midi)){
var rootIdx=openTies.get(midi);
notes[rootIdx].playDurBeats +=durBeats;
if(!nd.tieStart)openTies.delete(midi);
}else if(nd.tieStart){
openTies.set(midi,nIdx);
}
}
}
}
var result={notes:notes,harmonies:harmonies,sylTokens:sylTokens,isPsalmTone:!hasTimeSig,totalBeats:cursorBeats};
if(canCache){
scoreXmlCache.set(xmlStr,cloneParsedScore(result));
}
return result;
}
function parsePsalmToneMeasures(xmlStr){
if(!xmlStr||typeof xmlStr!=='string'||typeof DOMParser==='undefined')return[];
var canCache=xmlStr.length<=65536;
if(canCache){
var cached=psalmXmlCache.get(xmlStr);
if(cached!==undefined)return clonePsalmMeasures(cached);
}
var parser=new DOMParser();
var doc=parser.parseFromString(xmlStr,'application/xml');
var part=doc?doc.querySelector('part'):null;
if(!part)return[];
var pKids=part.childNodes;
var divisions=4;
var globalNoteIdx=0;
var globalHarmIdx=0;
var mIdx=0;
var out=[];
for(var pmi=0;pmi<pKids.length;pmi++){
var m=pKids[pmi];
if(!m||m.nodeType!==1)continue;
var mnm=(m.localName||m.tagName||'').toLowerCase();
if(mnm!=='measure')continue;
var curMIdx=mIdx++;
var mKids=m.childNodes;
var mCursor=0;
var lastNonChord=0;
var mNotes=[];
var mHarms=[];
for(var ci=0;ci<mKids.length;ci++){
var node=mKids[ci];
if(!node||node.nodeType!==1)continue;
var nm=node.localName||node.tagName;
var tag=nm?nm.toLowerCase():'';
if(tag==='attributes'){
var divEl=findFirstChildTag(node,'divisions');
if(divEl){
var dVal=Number(divEl.textContent);
if(Number.isFinite(dVal)&&dVal>0)divisions=dVal;
}
continue;
}
if(tag==='backup'){
var bEl=findFirstChildTag(node,'duration');
mCursor=Math.max(0,mCursor -(bEl?safeNonNegDur(bEl.textContent):0)/ divisions);
continue;
}
if(tag==='forward'){
var fEl=findFirstChildTag(node,'duration');
mCursor +=(fEl?safeNonNegDur(fEl.textContent):0)/ divisions;
continue;
}
if(tag==='harmony'){
var hRec=parseHarmonyNode(node,mCursor,globalHarmIdx++);
if(hRec)mHarms.push(hRec);
continue;
}
if(tag==='note'){
var nd=readNoteChildren(node,false);
var rawDur=nd.hasDur?safePosDur(nd.durText,divisions):divisions;
var durBeats=Math.max(0.125,rawDur / divisions);
var startBeat=nd.isChord?lastNonChord:mCursor;
if(!nd.isChord){
lastNonChord=mCursor;
mCursor +=durBeats;
}
if(nd.isRest)continue;
var midi=pitchToMidi(nd.step,nd.alter,nd.octave);
if(midi==null)continue;
mNotes.push({
noteIndex:globalNoteIdx++,midi:midi,step:nd.step,alter:nd.alter,
octave:Number(nd.octave),noteType:nd.noteType,startBeat:startBeat,
durBeats:durBeats,playDurBeats:durBeats
});
}
}
if(!mNotes.length)continue;
var holdNote=mNotes[0];
var holdCutoff=holdNote.startBeat + holdNote.durBeats;
var openingHarm=null;
var relHarms=[];
for(var hi=0;hi<mHarms.length;hi++){
var h=mHarms[hi];
if(!openingHarm&&h.startBeat<=holdNote.startBeat + 0.05){
openingHarm=h;
}else{
relHarms.push({
harmIndex:h.index,label:h.label,midiNotes:h.midiNotes,
startBeat:Math.max(0,h.startBeat - holdCutoff)
});
}
}
var relNotes=new Array(mNotes.length - 1);
for(var rni=1;rni<mNotes.length;rni++){
var rn=mNotes[rni];
relNotes[rni - 1]={
noteIndex:rn.noteIndex,midi:rn.midi,step:rn.step,alter:rn.alter,
octave:rn.octave,noteType:rn.noteType||'quarter',
startBeat:Math.max(0,rn.startBeat - holdCutoff),
durBeats:rn.durBeats,playDurBeats:rn.playDurBeats
};
}
var relTotal=Math.max(0.5,mCursor - holdCutoff);
out.push({
measureIndex:curMIdx,
hold:{
midi:holdNote.midi,step:holdNote.step,alter:holdNote.alter,octave:holdNote.octave,
noteType:holdNote.noteType||'whole',noteIndex:holdNote.noteIndex,
chordMidiNotes:openingHarm?openingHarm.midiNotes:[],
chordLabel:openingHarm?openingHarm.label:'',
harmIndex:openingHarm?openingHarm.index:-1
},
release:{notes:relNotes,harmonies:relHarms,totalBeats:relTotal}
});
}
if(canCache){
psalmXmlCache.set(xmlStr,clonePsalmMeasures(out));
}
return out;
}
function clearScoreTimers(){
activeTimers.forEach(function(t){clearTimeout(t);});
activeTimers.clear();
if(holdRefreshTimer){
clearTimeout(holdRefreshTimer);
holdRefreshTimer=null;
}
}
function scheduleSharedVoice(midi,startTime,durationSec,velocity,voiceTag){
var a=hm();
if(!a)return;
a.schedulePianoVoice(midi,startTime,durationSec,velocity,{
hand:voiceTag==='soprano'?'rh':'lh',
voice:voiceTag||'soprano',
pedaled:false,
ignoreMix:true
});
}
function stopScore(){
playToken++;
holdToken++;
clearScoreTimers();
var a=hm();
if(a)a.dampPianoQuickly();
isPlayingScore=false;
if(typeof activeStopCallback==='function'){
var cb=activeStopCallback;
activeStopCallback=null;
try{cb();}catch(_){}
}
}
function playNote(midi,durationSec,velocity){
var a=hm();
if(!a)return;
a.ensurePianoReady(1500).then(function(ctx){
if(!ctx)return;
scheduleSharedVoice(midi,ctx.currentTime + 0.028,durationSec||0.78,velocity||0.82,'soprano');
});
}
function playChord(midiNotes,durationSec,velocity,strumMs){
if(!Array.isArray(midiNotes)||!midiNotes.length)return;
var a=hm();
if(!a)return;
a.ensurePianoReady(1500).then(function(ctx){
if(!ctx)return;
var gapSec=strumMs!=null?(strumMs / 1000):STRUM_GAP_SEC;
var baseTime=ctx.currentTime + 0.030;
var sorted=midiNotes.slice().sort(function(x,y){return x - y;});
var vTags=['bass','tenor','alto','ch4','ch5'];
sorted.forEach(function(m,idx){
var v=idx===0?(velocity||0.62)*0.92:(velocity||0.62)*0.78;
scheduleSharedVoice(m,baseTime + idx*gapSec,durationSec||1.45,v,vTags[idx]||('ch' + idx));
});
});
}
function triggerHoldSound(holdData,includeChords,velScale){
var a=hm();
if(!a||!holdData)return;
var ctx=a.getAudioContext();
if(!ctx)return;
var vs=velScale!=null?velScale:1.0;
var baseAudioTime=ctx.currentTime + 0.032;
var holdDurSec=7.5;
if(includeChords&&Array.isArray(holdData.chordMidiNotes)&&holdData.chordMidiNotes.length){
var sorted=holdData.chordMidiNotes.slice().sort(function(x,y){return x - y;});
var vTags=['bass','tenor','alto','ch4'];
sorted.forEach(function(m,j){
scheduleSharedVoice(m,baseAudioTime + j*STRUM_GAP_SEC,holdDurSec,(j===0?0.54:0.44)*vs,vTags[j]||('ch' + j));
});
}
if(Number.isFinite(holdData.midi)){
scheduleSharedVoice(holdData.midi,baseAudioTime,holdDurSec,0.86*vs,'soprano');
}
}
function beginHoldNow(measureData,options,myHoldToken){
var includeChords=options.includeChords!==false;
triggerHoldSound(measureData.hold,includeChords,1.0);
var scheduleRefresh=function(){
holdRefreshTimer=setTimeout(function(){
holdRefreshTimer=null;
if(myHoldToken!==holdToken)return;
var a=hm();
if(a)a.releasePianoNaturally();
triggerHoldSound(measureData.hold,includeChords,0.72);
scheduleRefresh();
},6200);
};
scheduleRefresh();
if(typeof options.onNoteStart==='function'&&measureData.hold.noteIndex>=0){
options.onNoteStart(measureData.hold.noteIndex,{
midi:measureData.hold.midi,step:measureData.hold.step,alter:measureData.hold.alter,
octave:measureData.hold.octave,noteType:measureData.hold.noteType||'whole',isHold:true
});
}
if(typeof options.onHarmStart==='function'&&measureData.hold.harmIndex>=0){
options.onHarmStart(measureData.hold.harmIndex);
}
}
function startChantHold(measureData,options){
var opts=options||{};
if(!measureData||!measureData.hold)return;
var a=hm();
if(!a)return;
var myHoldToken=++holdToken;
clearScoreTimers();
a.dampPianoQuickly();
isPlayingScore=false;
activeStopCallback=null;
a.ensurePianoReady(2400).then(function(ctx){
if(myHoldToken!==holdToken||!ctx)return;
beginHoldNow(measureData,opts,myHoldToken);
});
}
function releaseChantHold(measureData,options){
var opts=options||{};
var myReleaseToken=++holdToken;
if(!measureData||!measureData.release){
if(typeof opts.onDone==='function')opts.onDone();
return 0;
}
var a=hm();
var ctx=a?a.unlockAudio():null;
if(!ctx){
if(typeof opts.onDone==='function')opts.onDone();
return 0;
}
if(typeof a.ensureReverbBufferReady==='function')a.ensureReverbBufferReady();
clearScoreTimers();
a.dampPianoQuickly();
var includeChords=opts.includeChords!==false;
var tempoBpm=Number(opts.bpm)>0?Number(opts.bpm):96;
var secPerBeat=60 / tempoBpm;
var baseAudioTime=ctx.currentTime + 0.028;
var rel=measureData.release;
var maxEndMs=0;
rel.notes.forEach(function(n,idx){
var isLast=idx===rel.notes.length - 1;
var startSec=n.startBeat*secPerBeat;
var visDurSec=Math.max(0.18,n.durBeats*secPerBeat);
var soundDurSec=visDurSec +(isLast?0.55:0.08);
var startMs=Math.round(startSec*1000);
var endMs=Math.round((startSec + visDurSec)*1000);
if(endMs>maxEndMs)maxEndMs=endMs;
var noteMeta={
midi:n.midi,step:n.step,alter:n.alter,octave:n.octave,
noteType:n.noteType||'quarter',isHold:false,
relIdx:idx,relCount:rel.notes.length,visDurMs:Math.round(visDurSec*1000)
};
scheduleSharedVoice(n.midi,baseAudioTime + startSec,soundDurSec,0.85,'soprano');
if(typeof opts.onNoteStart==='function'){
var tOn=setTimeout(function(){activeTimers.delete(tOn);if(myReleaseToken===holdToken)opts.onNoteStart(n.noteIndex,noteMeta);},startMs);
activeTimers.add(tOn);
}
if(typeof opts.onNoteEnd==='function'){
var tOff=setTimeout(function(){activeTimers.delete(tOff);if(myReleaseToken===holdToken)opts.onNoteEnd(n.noteIndex,noteMeta);},Math.max(startMs + 80,endMs - 15));
activeTimers.add(tOff);
}
});
if(includeChords&&Array.isArray(rel.harmonies)){
var vTags=['bass','tenor','alto','ch4'];
rel.harmonies.forEach(function(h,hIdx){
var isLastH=hIdx===rel.harmonies.length - 1;
var nextH=rel.harmonies[hIdx + 1];
var chordEndBeat=nextH?nextH.startBeat:rel.totalBeats;
var visDurSec=Math.max(0.35,(chordEndBeat - h.startBeat)*secPerBeat);
var soundDurSec=isLastH?Math.max(1.35,visDurSec + 0.55):visDurSec;
var startSec=h.startBeat*secPerBeat;
var startMs=Math.round(startSec*1000);
var endMs=Math.round((startSec + visDurSec)*1000);
if(endMs>maxEndMs)maxEndMs=endMs;
var sorted=h.midiNotes.slice().sort(function(x,y){return x - y;});
sorted.forEach(function(m,j){
scheduleSharedVoice(m,baseAudioTime + startSec + j*STRUM_GAP_SEC,soundDurSec,j===0?0.56:0.46,vTags[j]||('ch' + j));
});
if(typeof opts.onHarmStart==='function'&&h.harmIndex>=0){
var thOn=setTimeout(function(){activeTimers.delete(thOn);if(myReleaseToken===holdToken)opts.onHarmStart(h.harmIndex);},startMs);
activeTimers.add(thOn);
}
if(typeof opts.onHarmEnd==='function'&&h.harmIndex>=0){
var thOff=setTimeout(function(){activeTimers.delete(thOff);if(myReleaseToken===holdToken)opts.onHarmEnd(h.harmIndex);},Math.max(startMs + 100,endMs - 15));
activeTimers.add(thOff);
}
});
}
var doneDelay=Math.max(320,maxEndMs + 180);
var tDone=setTimeout(function(){
activeTimers.delete(tDone);
if(myReleaseToken===holdToken&&typeof opts.onDone==='function')opts.onDone();
},doneDelay);
activeTimers.add(tDone);
return doneDelay;
}
function playScore(scoreData,options){
var opts=options||{};
stopScore();
if(!scoreData||!scoreData.notes||!scoreData.notes.length)return Promise.resolve();
var a=hm();
if(!a)return Promise.resolve();
var myPlayToken=++playToken;
activeStopCallback=opts.onStop||null;
return a.ensurePianoReady(1800).then(function(ctx){
if(myPlayToken!==playToken||!ctx)return;
var includeChords=opts.includeChords!==false;
var tempoFactor=Number(opts.tempoFactor)>0?Number(opts.tempoFactor):1;
var tempoBpm=(opts.bpm||(scoreData.isPsalmTone?88:104))*tempoFactor;
var secPerBeat=60 / tempoBpm;
isPlayingScore=true;
var baseAudioTime=ctx.currentTime + 0.060;
var maxEndMs=0;
scoreData.notes.forEach(function(n,idx){
var startSec=n.startBeat*secPerBeat;
var playDurSec=Math.max(0.18,n.playDurBeats*secPerBeat);
var visDurSec=Math.max(0.16,n.durBeats*secPerBeat);
var startMs=Math.round(startSec*1000);
var endMs=Math.round((startSec + visDurSec)*1000);
if(endMs>maxEndMs)maxEndMs=endMs;
if(!n.isTieStop){
scheduleSharedVoice(n.midi,baseAudioTime + startSec,playDurSec*1.05,0.84,'soprano');
}
var noteMeta={
midi:n.midi,step:n.step,alter:n.alter||0,octave:n.octave,
noteType:n.noteType||'quarter',isHold:false,isAntiphon:true,
noteIdx:idx,totalNotes:scoreData.notes.length,visDurMs:Math.round(visDurSec*1000)
};
if(typeof opts.onNoteStart==='function'){
var tOn=setTimeout(function(){activeTimers.delete(tOn);if(isPlayingScore&&myPlayToken===playToken)opts.onNoteStart(idx,noteMeta);},startMs);
activeTimers.add(tOn);
}
if(typeof opts.onNoteEnd==='function'){
var tOff=setTimeout(function(){activeTimers.delete(tOff);if(isPlayingScore&&myPlayToken===playToken)opts.onNoteEnd(idx,noteMeta);},Math.max(startMs + 80,endMs - 20));
activeTimers.add(tOff);
}
});
if(includeChords&&Array.isArray(scoreData.harmonies)&&scoreData.harmonies.length){
var vTags=['bass','tenor','alto','ch4'];
scoreData.harmonies.forEach(function(h,hIdx){
var nextH=scoreData.harmonies[hIdx + 1];
var chordEndBeat=nextH?nextH.startBeat:scoreData.totalBeats;
var chordDurSec=Math.max(0.45,(chordEndBeat - h.startBeat)*secPerBeat);
var startSec=h.startBeat*secPerBeat;
var startMs=Math.round(startSec*1000);
var endMs=Math.round((startSec + chordDurSec)*1000);
if(endMs>maxEndMs)maxEndMs=endMs;
var sorted=h.midiNotes.slice().sort(function(x,y){return x - y;});
sorted.forEach(function(m,j){
scheduleSharedVoice(m,baseAudioTime + startSec + j*STRUM_GAP_SEC,chordDurSec*0.96,j===0?0.56:0.46,vTags[j]||('ch' + j));
});
if(typeof opts.onHarmStart==='function'){
var thOn=setTimeout(function(){activeTimers.delete(thOn);if(isPlayingScore&&myPlayToken===playToken)opts.onHarmStart(hIdx);},startMs);
activeTimers.add(thOn);
}
if(typeof opts.onHarmEnd==='function'){
var thOff=setTimeout(function(){activeTimers.delete(thOff);if(isPlayingScore&&myPlayToken===playToken)opts.onHarmEnd(hIdx);},Math.max(startMs + 120,endMs - 20));
activeTimers.add(thOff);
}
});
}
var totalDurationMs=maxEndMs + 260;
var timingInfo={
startAudioTime:baseAudioTime,secPerBeat:secPerBeat,
totalBeats:scoreData.totalBeats,tempoBpm:tempoBpm,totalMs:totalDurationMs
};
if(typeof opts.onStart==='function'){
try{opts.onStart(totalDurationMs,timingInfo);}catch(_){}
}
var tDone=setTimeout(function(){
activeTimers.delete(tDone);
if(myPlayToken===playToken&&typeof opts.onComplete==='function'){
try{opts.onComplete();}catch(_){}
}
if(myPlayToken===playToken)stopScore();
},totalDurationMs);
activeTimers.add(tDone);
});
}
function scheduleHoldNote(midi,startAt,durSec,velocity){
var a=hm();
if(!a||!Number.isFinite(midi))return;
var ctx=a.getAudioContext()||a.unlockAudio();
if(!ctx)return;
scheduleSharedVoice(midi,Math.max(ctx.currentTime + 0.002,Number(startAt)||ctx.currentTime),Math.max(0.18,Number(durSec)||0.4),velocity||0.84,'soprano');
}
function scheduleHoldChord(midiNotes,startAt,durSec,velocity){
if(!Array.isArray(midiNotes)||!midiNotes.length)return;
var a=hm();
if(!a)return;
var ctx=a.getAudioContext()||a.unlockAudio();
if(!ctx)return;
var baseAt=Math.max(ctx.currentTime + 0.002,Number(startAt)||ctx.currentTime);
var sorted=midiNotes.slice().sort(function(x,y){return x - y;});
var vel=velocity||0.54;
var vTags=['bass','tenor','alto','ch4'];
sorted.forEach(function(m,j){
var v=j===0?vel*1.04:(j===sorted.length - 1?vel*0.90:vel*0.76);
scheduleSharedVoice(m,baseAt + j*STRUM_GAP_SEC,Math.max(0.35,Number(durSec)||0.8),v,vTags[j]||('ch' + j));
});
}
function releaseAntiphonVoices(fadeSec){
var a=hm();
if(!a)return;
if((fadeSec||0.95)<=0.25)a.dampPianoQuickly();
else a.releasePianoNaturally();
}
window.ODPianoPlayer={
setInstrument:function(){},
getInstrument:function(){return(hm()&&hm().getEngineSettings().timbre)||'piano';},
getStatus:function(){return(hm()&&hm().getSampleLoadState())||'idle';},
isPlaying:function(){return isPlayingScore;},
getAudioTime:function(){
var ctx=hm()&&hm().getAudioContext();
return ctx?ctx.currentTime:0;
},
getVisualAudioTime:function(){
var a=hm();
var ctx=a&&a.getAudioContext();
return(a&&ctx)?a.getVisualAudioTime(ctx):0;
},
prefetchRawSamples:function(){return hm()?hm().prefetchSampleBytes(false):Promise.resolve();},
warmupSamples:function(){return hm()?hm().warmupSamples():Promise.resolve();},
unlockAudio:function(){return hm()?hm().unlockAudio():null;},
ensureSamplesReady:function(t){return hm()?hm().ensurePianoReady(t||1800):Promise.resolve();},
playNote:playNote,
playChord:playChord,
scheduleHoldNote:scheduleHoldNote,
scheduleHoldChord:scheduleHoldChord,
releaseAntiphonVoices:releaseAntiphonVoices,
parseMusicXmlScore:parseMusicXmlScore,
parsePsalmToneMeasures:parsePsalmToneMeasures,
startChantHold:startChantHold,
releaseChantHold:releaseChantHold,
playScore:playScore,
stopScore:stopScore
};
})();
}
(function(){
'use strict';
var DEFAULT_BIBLIA_KEY='9cd0b67dc47951024768f9572d8e68b6';
var VEROVIO_URL='https://www.verovio.org/javascript/latest/verovio-toolkit-wasm.js';
var CACHE_PREFIX='od_bible_v1:';
var CACHE_MAX_ENTRIES=40;
var PREF_KEY='od_prefs_v1';
var IS_APPLE_TOUCH=(typeof navigator!=='undefined')&&(
/iPad|iPhone|iPod/i.test(navigator.userAgent||'')||
(/Macintosh/i.test(navigator.userAgent||'')&&Number(navigator.maxTouchPoints)>1)
);
var IS_COMPACT_DEVICE=IS_APPLE_TOUCH||(typeof navigator!=='undefined'&&(
/Android/i.test(navigator.userAgent||'')||
(Number(navigator.deviceMemory)>0&&Number(navigator.deviceMemory)<=4)
));
function closestEl(rawTarget,selector){
var el=rawTarget;
if(!el)return null;
if(el.nodeType===3)el=el.parentElement||el.parentNode;
if(el&&!el.closest&&el.correspondingUseElement)el=el.correspondingUseElement;
if(!el)return null;
if(typeof el.closest==='function'){
try{return el.closest(selector);}catch(_){return null;}
}
var matchFn=el.matches||el.webkitMatchesSelector||el.msMatchesSelector;
while(el&&el.nodeType===1){
try{
if(matchFn&&matchFn.call(el,selector))return el;
}catch(_){return null;}
el=el.parentElement||el.parentNode;
if(el)matchFn=el.matches||el.webkitMatchesSelector||el.msMatchesSelector;
}
return null;
}
function promiseAllSettled(promises){
return Promise.all((promises||[]).map(function(p){
return Promise.resolve(p).then(
function(val){return{status:'fulfilled',value:val};},
function(err){return{status:'rejected',reason:err};}
);
}));
}
function clearSvgChildren(el){
if(!el)return;
while(el.firstChild)el.removeChild(el.firstChild);
}
function createSvgEl(tag,attrs,text){
var el=document.createElementNS('http://www.w3.org/2000/svg',tag);
if(attrs){
var keys=Object.keys(attrs);
for(var i=0;i<keys.length;i++){
el.setAttribute(keys[i],String(attrs[keys[i]]));
}
}
if(text!=null)el.textContent=String(text);
return el;
}
function safeScrollIntoView(el){
if(!el||typeof el.scrollIntoView!=='function')return;
try{
el.scrollIntoView({behavior:'smooth',block:'start'});
}catch(_){
try{el.scrollIntoView(true);}catch(__){}
}
}
function fetchJsonWithTimeout(url,timeoutMs,retries){
var triesLeft=Math.max(0,Number(retries)||0);
function attempt(){
var ctrl=typeof AbortController!=='undefined'?new AbortController():null;
var timer=ctrl?setTimeout(function(){try{ctrl.abort();}catch(_){}},timeoutMs||12000):null;
return fetch(url,ctrl?{signal:ctrl.signal}:undefined)
.then(function(r){
if(!r||!r.ok)throw new Error('HTTP ' +(r?r.status:0));
return r.json();
})
.finally(function(){
if(timer)clearTimeout(timer);
})
.catch(function(err){
if(triesLeft>0){
triesLeft--;
return new Promise(function(res){setTimeout(res,350);}).then(attempt);
}
throw err;
});
}
return attempt();
}
var LIVING_COLOR_HEX={
purple:{main:'#59204e',soft:'rgba(89, 32, 78, 0.11)'},
blue:{main:'#1e3a8a',soft:'rgba(30, 58, 138, 0.11)'},
rose:{main:'#94375f',soft:'rgba(148, 55, 95, 0.12)'},
green:{main:'#2e6135',soft:'rgba(46, 97, 53, 0.10)'},
red:{main:'#8e171b',soft:'rgba(142, 23, 27, 0.11)'},
scarlet:{main:'#7d1522',soft:'rgba(125, 21, 34, 0.11)'},
black:{main:'#33302c',soft:'rgba(51, 48, 44, 0.10)'},
white:{main:'#a98134',soft:'rgba(169, 129, 52, 0.13)'}
};
function readExternalAdventColor(){
try{
var search=(typeof window!=='undefined'&&window.location&&window.location.search)||'';
if(search){
var params=new URLSearchParams(search);
var qAdv=params.get('advent');
if(qAdv==='blue'||qAdv==='purple')return qAdv;
}
}catch(_){}
if(typeof window!=='undefined'&&(window.__lsbAdventColor==='blue'||window.__lsbAdventColor==='purple')){
return window.__lsbAdventColor;
}
try{
if(typeof document!=='undefined'&&document.documentElement&&document.documentElement.getAttribute){
var attrBlue=document.documentElement.getAttribute('data-lsb-advent-blue');
if(attrBlue==='true')return 'blue';
if(attrBlue==='false')return 'purple';
var attrColor=document.documentElement.getAttribute('data-lsb-advent-color');
if(attrColor==='blue'||attrColor==='purple')return attrColor;
}
}catch(_){}
try{
if(typeof localStorage!=='undefined'){
var direct=localStorage.getItem('lsb_advent_color_v1');
if(direct==='blue'||direct==='purple')return direct;
var clRaw=localStorage.getItem('cl_prefs_v2');
if(clRaw){
var clObj=JSON.parse(clRaw);
if(clObj&&(clObj.adventColor==='blue'||clObj.adventColor==='purple')){
return clObj.adventColor;
}
}
}
}catch(_){}
return 'purple';
}
var activeAdventColor=readExternalAdventColor();
function getAdventColorKey(){
return activeAdventColor==='blue'?'blue':'purple';
}
var SEASON_META={
adviento:{label:'Tiempo de Adviento',color:'#1e3a8a'},
navidad:{label:'Tiempo de Navidad',color:'#b45309'},
epifania:{label:'Tiempo de Epifan\u00eda',color:'#15803d'},
cuaresma:{label:'Tiempo de Cuaresma',color:'#5b21b6'},
semana_santa:{label:'Semana Santa',color:'#9b1c31'},
pascua:{label:'Tiempo de Pascua',color:'#b45309'},
pentecostes:{label:'Tiempo de Pentecost\u00e9s',color:'#9b1c31'},
trinidad:{label:'Tiempo de la Iglesia',color:'#15803d'}
};
var MODE_LABELS={
'modo-01-c':'Modo 1 (Do)',
'modo-02-em':'Modo 2 (Mi m)',
'modo-03-g':'Modo 3 (Sol)',
'modo-04-am':'Modo 4 (La m)',
'modo-05-a':'Modo 5 (La)',
'modo-06-d':'Modo 6 (Re)',
'modo-07-dm':'Modo 7 (Re m)',
'modo-08-e':'Modo 8 (Mi)',
'modo-09-am':'Modo 9 (La m)',
'modo-10-e':'Modo 10 (Mi)'
};
var CHANT_TEMPOS={
slow:{label:'Lento',bpm:78},
normal:{label:'Normal',bpm:94},
brisk:{label:'\u00c1gil',bpm:110}
};
var PART_NUMERALS=['I','II','III','IV'];
var DAY_INTERCESSIONS=[
{day:'Domingo',text:'Por la alegr\u00eda de la resurrecci\u00f3n entre nosotros; por el fruto de la fe alimentada por la Palabra y los Sacramentos.'},
{day:'Lunes',text:'Por la fe viva en las promesas del Santo Bautismo; por el llamado de uno mismo y por el trabajo diario; por los que no tienen trabajo; por la salvaci\u00f3n y el bienestar de nuestros vecinos; por las escuelas, colegios, institutos b\u00edblicos y seminarios; por un buen gobierno y por la paz.'},
{day:'Martes',text:'Por la liberaci\u00f3n de la tentaci\u00f3n y el mal; por los adictos y desesperados, los torturados y oprimidos; por aquellos que luchan con el pecado.'},
{day:'Mi\u00e9rcoles',text:'Por el matrimonio y la familia, que los esposos y esposas, padres e hijos vivan en armon\u00eda y de acuerdo a la Palabra de Dios; por los padres que tienen que criar solos a sus hijos; por nuestras comunidades y barrios.'},
{day:'Jueves',text:'Por la iglesia y sus pastores; por los profesores, di\u00e1conos y diaconisas, y otros trabajadores de la iglesia; por los misioneros y por todos los que sirven a la iglesia; por un uso fruct\u00edfero y saludable del sant\u00edsimo sacramento del Cuerpo y la Sangre de Cristo.'},
{day:'Viernes',text:'Por la predicaci\u00f3n de la santa cruz de nuestro Se\u00f1or Jesucristo y por la difusi\u00f3n de su conocimiento en el mundo entero; por los perseguidos y oprimidos; por los enfermos y moribundos.'},
{day:'S\u00e1bado',text:'Por fidelidad hasta el final; por la renovaci\u00f3n de aquellos que se est\u00e1n marchitando en la fe o se han alejado; por corazones y mentes receptivos a la Palabra de Dios en el d\u00eda del Se\u00f1or; por los pastores y personas que se preparan para administrar y recibir los dones sagrados de Cristo.'}
];
var OFFICES=[
{id:'morning',label:'Ma\u00f1ana',title:'MA\u00d1ANA'},
{id:'midday',label:'Mediod\u00eda',title:'MEDIOD\u00cdA'},
{id:'evening',label:'Tarde',title:'TARDE'},
{id:'night',label:'Noche',title:'NOCHE'}
];
var TRANSLATIONS={
RVR60:{id:'RVR60',short:'RVR60',label:'Reina-Valera 1960',name:'Reina-Valera 1960',provider:'biblia',apiId:'RVR60',bgCode:'RVR1960'},
ESV:{id:'ESV',short:'ESV',label:'ESV (English)',name:'English Standard Version',provider:'bolls',apiId:'ESV',bgCode:'ESV'},
NASB:{id:'NASB',short:'NASB',label:'NASB (English)',name:'New American Standard Bible',provider:'bolls',apiId:'NASB',bgCode:'NASB1995'},
NKJV:{id:'NKJV',short:'NKJV',label:'NKJV (English)',name:'New King James Version',provider:'bolls',apiId:'NKJV',bgCode:'NKJV'}
};
function isEnglishTranslation(trId){
return trId==='ESV'||trId==='NASB'||trId==='NKJV';
}
var SPANISH_BOOK_ID={
'genesis':1,'exodo':2,'levitico':3,'numeros':4,'deuteronomio':5,
'josue':6,'jueces':7,'rut':8,'1 samuel':9,'2 samuel':10,
'1 reyes':11,'2 reyes':12,'1 cronicas':13,'2 cronicas':14,'esdras':15,
'nehemias':16,'ester':17,'job':18,'salmo':19,'salmos':19,
'proverbios':20,'eclesiastes':21,'cantares':22,'isaias':23,'jeremias':24,
'lamentaciones':25,'ezequiel':26,'daniel':27,'oseas':28,'joel':29,
'amos':30,'abdias':31,'jonas':32,'miqueas':33,'nahum':34,
'habacuc':35,'sofonias':36,'hageo':37,'zacarias':38,'malaquias':39,
'mateo':40,'marcos':41,'lucas':42,'juan':43,'hechos':44,
'romanos':45,'1 corintios':46,'2 corintios':47,'galatas':48,'efesios':49,
'filipenses':50,'colosenses':51,'1 tesalonicenses':52,'2 tesalonicenses':53,
'1 timoteo':54,'2 timoteo':55,'tito':56,'filemon':57,'hebreos':58,
'santiago':59,'1 pedro':60,'2 pedro':61,'1 juan':62,'2 juan':63,
'3 juan':64,'judas':65,'apocalipsis':66
};
var SINGLE_CHAPTER_BOOKS={31:true,57:true,63:true,64:true,65:true};
var GLORIA_PATRI_POINTED=
'Gloria sea al Padre y al | Hijo *\n' +
'y al Esp\u00edritu | Santo;\n' +
'como era al principio, es ahora, y ser\u00e1 | siempre, *\n' +
'por los siglos de los siglos. | Am\u00e9n.';
function svgBoxLetter(letter,filled,title){
var rect=filled
?'<rect x="0.75" y="0.75" width="18.5" height="18.5" rx="1.8" fill="currentColor"/>'
:'<rect x="1.25" y="1.25" width="17.5" height="17.5" rx="1.8" fill="none" stroke="currentColor" stroke-width="1.45"/>';
var fill=filled?'var(--od-bg, #ffffff)':'currentColor';
return(
'<svg class="od-svg-sym" aria-label="' + title + '" viewBox="0 0 20 20" width="15" height="15" focusable="false">' +
rect +
'<text x="10" y="14.6" text-anchor="middle" fill="' + fill + '" font-family="\'Sabon Next LT\',\'EB Garamond\',\'Palatino Linotype\',Georgia,serif" font-size="13.5" font-weight="700">' + letter + '</text>' +
'</svg>'
);
}
function leaderSvg(){return svgBoxLetter('L',false,'L\u00edder');}
function responseSvg(){return svgBoxLetter('R',true,'Respuesta');}
function congregationSvg(){return svgBoxLetter('C',true,'Todos juntos');}
function crossSvg(size){
var sz=size||14;
return(
'<svg class="od-svg-sym od-svg-cross" aria-hidden="true" viewBox="0 0 24 24" width="' + sz + '" height="' + sz + '" focusable="false">' +
'<path fill="currentColor" d="M8.1 2.2C9.6 3.5 11 4.1 12 4.1C13 4.1 14.4 3.5 15.9 2.2L13.5 9.6L14.4 10.5L21.8 8.1C20.5 9.6 19.9 11 19.9 12C19.9 13 20.5 14.4 21.8 15.9L14.4 13.5L13.5 14.4L15.9 21.8C14.4 20.5 13 19.9 12 19.9C11 19.9 9.6 20.5 8.1 21.8L10.5 14.4L9.6 13.5L2.2 15.9C3.5 14.4 4.1 13 4.1 12C4.1 11 3.5 9.6 2.2 8.1L9.6 10.5L10.5 9.6Z"/>' +
'</svg>'
);
}
function doxologySvg(){
return(
'<svg class="od-svg-sym od-svg-doxology" aria-label="Estrofa trinitaria / doxol\u00f3gica" viewBox="0 0 16 16" width="12" height="12" focusable="false">' +
'<polygon points="8,2.1 14.2,13.5 1.8,13.5" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linejoin="round"/>' +
'</svg>'
);
}
var _hasMap=typeof Map!=='undefined';
function BoundedCache(maxSize){
this.max=maxSize||256;
if(_hasMap){
this.map=new Map();
}else{
this.map=Object.create(null);
this.keys=[];
this.head=0;
}
}
BoundedCache.prototype.get=function(k){
if(_hasMap)return this.map.get(k);
return this.map[k];
};
BoundedCache.prototype.has=function(k){
if(_hasMap)return this.map.has(k);
return Object.prototype.hasOwnProperty.call(this.map,k);
};
BoundedCache.prototype.set=function(k,v){
if(_hasMap){
var m=this.map;
if(!m.has(k)&&m.size>=this.max){
var oldK=m.keys().next().value;
if(oldK!==undefined)m.delete(oldK);
}
m.set(k,v);
return v;
}
if(!Object.prototype.hasOwnProperty.call(this.map,k)){
this.keys.push(k);
if(this.keys.length - this.head>this.max){
var oldKey=this.keys[this.head++];
delete this.map[oldKey];
if(this.head>256&&this.head*2>=this.keys.length){
this.keys=this.keys.slice(this.head);
this.head=0;
}
}
}
this.map[k]=v;
return v;
};
BoundedCache.prototype.clear=function(){
if(_hasMap){
this.map.clear();
}else{
this.map=Object.create(null);
this.keys.length=0;
this.head=0;
}
};
function dateIntKey(d){
return d.getFullYear()*10000 +(d.getMonth()+ 1)*100 + d.getDate();
}
function getWeakBucket(wm,obj,fallback,maxSize){
if(obj&&typeof obj==='object'&&wm){
var b=wm.get(obj);
if(!b){
b=new BoundedCache(maxSize||512);
wm.set(obj,b);
}
return b;
}
return fallback;
}
var _easterCache=new BoundedCache(128);
var _advent1Cache=new BoundedCache(128);
var _dailySeasonCache=new BoundedCache(512);
var _dailyLectWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _dailyLectFallback=new BoundedCache(256);
var _dailyPsalmsWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _dailyPsalmsFallback=new BoundedCache(256);
function computeEaster(year){
var y=Number(year);
var cachedMs=_easterCache.get(y);
if(cachedMs!==undefined)return new Date(cachedMs);
var a=y % 19;
var b=Math.floor(y / 100);
var c=y % 100;
var d=Math.floor(b / 4);
var e=b % 4;
var f=Math.floor((b + 8)/ 25);
var g=Math.floor((b - f + 1)/ 3);
var h=(19*a + b - d - g + 15)% 30;
var i=Math.floor(c / 4);
var k=c % 4;
var l=(32 + 2*e + 2*i - h - k)% 7;
var m=Math.floor((a + 11*h + 22*l)/ 451);
var month=Math.floor((h + l - 7*m + 114)/ 31);
var day=((h + l - 7*m + 114)% 31)+ 1;
var dt=new Date(y,month - 1,day);
_easterCache.set(y,dt.getTime());
return dt;
}
function addDays(dateObj,n){
return new Date(dateObj.getFullYear(),dateObj.getMonth(),dateObj.getDate()+ n);
}
function diffDays(a,b){
var utcA=Date.UTC(a.getFullYear(),a.getMonth(),a.getDate());
var utcB=Date.UTC(b.getFullYear(),b.getMonth(),b.getDate());
return Math.round((utcA - utcB)/ 86400000);
}
function getAdvent1(year){
var y=Number(year);
var cachedMs=_advent1Cache.get(y);
if(cachedMs!==undefined)return new Date(cachedMs);
var xmas=new Date(y,11,25);
var dow=xmas.getDay();
var sundayBefore=dow===0?addDays(xmas,-7):addDays(xmas,-dow);
var dt=addDays(sundayBefore,-21);
_advent1Cache.set(y,dt.getTime());
return dt;
}
function pad2(n){
return n<10?'0' + n:String(n);
}
function formatDateISO(d){
return d.getFullYear()+ '-' + pad2(d.getMonth()+ 1)+ '-' + pad2(d.getDate());
}
function formatMmDd(d){
return pad2(d.getMonth()+ 1)+ '-' + pad2(d.getDate());
}
function parseISODateLocal(isoStr){
var m=/^(\d{4})-(\d{2})-(\d{2})$/.exec(isoStr||'');
if(!m)return new Date();
var y=Number(m[1]);
var mo=Number(m[2]);
var dy=Number(m[3]);
if(y<1900||y>2200||mo<1||mo>12||dy<1||dy>31)return new Date();
var dt=new Date(y,mo - 1,dy);
if(dt.getFullYear()!==y||dt.getMonth()!==mo - 1||dt.getDate()!==dy)return new Date();
return dt;
}
function formatSpanishDate(d){
try{
var s=d.toLocaleDateString('es-ES',{weekday:'long',year:'numeric',month:'long',day:'numeric'});
return s.charAt(0).toUpperCase()+ s.slice(1);
}catch(_){
return formatDateISO(d);
}
}
function getOfficeForHour(hour){
if(hour>=4&&hour<11)return 'morning';
if(hour>=11&&hour<13)return 'midday';
if(hour>=13&&hour<21)return 'evening';
return 'night';
}
function resolveDailyLectionary(dateObj,calendar){
if(!dateObj||!calendar||!calendar.lectionary)return null;
var bucket=getWeakBucket(_dailyLectWM,calendar,_dailyLectFallback,512);
var dKey=dateIntKey(dateObj);
var cached=bucket.get(dKey);
if(cached!==undefined)return cached;
var y=dateObj.getFullYear();
var easter=computeEaster(y);
var dEaster=diffDays(dateObj,easter);
var out=null;
if(dEaster>=-46&&dEaster<=56){
var mov=calendar.lectionary.movable&&calendar.lectionary.movable[String(dEaster)];
if(mov)out={source:'movable',dEaster:dEaster,entry:mov};
}
if(!out){
var mmdd=formatMmDd(dateObj);
var fix=calendar.lectionary.fixed&&calendar.lectionary.fixed[mmdd];
if(fix)out={source:'fixed',dEaster:dEaster,mmdd:mmdd,entry:fix};
}
bucket.set(dKey,out);
return out;
}
function dateAdvKey(d){
return(d.getFullYear()*10000 +(d.getMonth()+ 1)*100 + d.getDate())*2 +(activeAdventColor==='blue'?1:0);
}
function officeIntCode(office){
if(office==='morning')return 0;
if(office==='midday')return 1;
if(office==='evening')return 2;
if(office==='night')return 3;
return 4;
}
function resolveDailySeason(dateObj){
var cacheKey=dateAdvKey(dateObj);
var cached=_dailySeasonCache.get(cacheKey);
if(cached!==undefined)return cached;
var y=dateObj.getFullYear();
var m=dateObj.getMonth()+ 1;
var d=dateObj.getDate();
var easter=computeEaster(y);
var dEaster=diffDays(dateObj,easter);
var advent1=getAdvent1(y);
var out;
if((m===12&&d>=24)||(m===1&&d<=6)){
out={id:'navidad',psalmTable:'navidad',label:(m===1&&d===6)?'Epifan\u00eda de nuestro Se\u00f1or':'Tiempo de Navidad',color:SEASON_META.navidad.color};
}else if(dateObj>=advent1&&(m===11||(m===12&&d<=23))){
out={id:'adviento',psalmTable:'adviento',label:SEASON_META.adviento.label,color:SEASON_META.adviento.color};
}else if(dEaster>=-46&&dEaster<=-8){
out={id:'cuaresma',psalmTable:'cuaresma',label:SEASON_META.cuaresma.label,color:SEASON_META.cuaresma.color};
}else if(dEaster>=-7&&dEaster<=-1){
out={id:'semana_santa',psalmTable:'cuaresma',label:SEASON_META.semana_santa.label,color:SEASON_META.semana_santa.color};
}else if(dEaster>=0&&dEaster<=48){
out={id:'pascua',psalmTable:'pascua',label:SEASON_META.pascua.label,color:SEASON_META.pascua.color};
}else if(dEaster>=49&&dEaster<=55){
out={id:'pentecostes',psalmTable:'pascua',label:SEASON_META.pentecostes.label,color:SEASON_META.pentecostes.color};
}else if(dEaster===56){
out={id:'trinidad',psalmTable:'general',generalWeek:0,label:'Sant\u00edsima Trinidad',color:SEASON_META.trinidad.color};
}else if(dEaster>56){
var trinWeek=Math.floor((dEaster - 56)/ 7)% 4;
out={id:'trinidad',psalmTable:'general',generalWeek:trinWeek,label:SEASON_META.trinidad.label,color:SEASON_META.trinidad.color};
}else{
var epStart=new Date(y,0,7);
var epWeek=Math.max(0,Math.floor(diffDays(dateObj,epStart)/ 7))% 4;
out={id:'epifania',psalmTable:'general',generalWeek:epWeek,label:SEASON_META.epifania.label,color:SEASON_META.epifania.color};
}
_dailySeasonCache.set(cacheKey,out);
return out;
}
function resolveDailyPsalms(dateObj,office,calendar){
var bucket=getWeakBucket(_dailyPsalmsWM,calendar,_dailyPsalmsFallback,2048);
var pKey=dateIntKey(dateObj)*16 + officeIntCode(office)*2 +(activeAdventColor==='blue'?1:0);
var cached=bucket.get(pKey);
if(cached!==undefined)return cached;
var season=resolveDailySeason(dateObj);
var dow=dateObj.getDay();
var ps=calendar.psalms;
var row=null;
if(season.psalmTable==='navidad'){
row=ps.navidad[formatMmDd(dateObj)]||ps.general[0][dow];
}else if(season.psalmTable==='adviento'){
row=ps.adviento[dow];
}else if(season.psalmTable==='cuaresma'){
row=ps.cuaresma[dow];
}else if(season.psalmTable==='pascua'){
row=ps.pascua[dow];
}else{
row=ps.general[season.generalWeek||0][dow];
}
var primary=row.m;
var alt=null;
if(office==='evening'){
primary=row.v[0];
alt=row.v[1];
}else if(office==='night'){
primary=row.v[1];
}
var out={primary:primary,alt:alt,all:row,season:season};
bucket.set(pKey,out);
return out;
}
var ABBREV_TO_BOOK={
'gn':'G\u00e9nesis','ex':'\u00c9xodo','lv':'Lev\u00edtico','nm':'N\u00fameros','dt':'Deuteronomio',
'jos':'Josu\u00e9','jue':'Jueces','rt':'Rut','1 s':'1 Samuel','2 s':'2 Samuel',
'1 r':'1 Reyes','2 r':'2 Reyes','1 cr':'1 Cr\u00f3nicas','2 cr':'2 Cr\u00f3nicas',
'esd':'Esdras','neh':'Nehem\u00edas','est':'Ester','job':'Job','sal':'Salmos',
'pr':'Proverbios','ec':'Eclesiast\u00e9s','cnt':'Cantares','is':'Isa\u00edas',
'jer':'Jerem\u00edas','lm':'Lamentaciones','ez':'Ezequiel','dn':'Daniel',
'os':'Oseas','jl':'Joel','am':'Am\u00f3s','abd':'Abd\u00edas','jon':'Jon\u00e1s',
'miq':'Miqueas','nah':'Nah\u00fam','hab':'Habacuc','sof':'Sofon\u00edas',
'hag':'Hageo','zac':'Zacar\u00edas','mal':'Malaqu\u00edas',
'mt':'Mateo','mc':'Marcos','lc':'Lucas','jn':'Juan','hch':'Hechos',
'ro':'Romanos','1 co':'1 Corintios','2 co':'2 Corintios','ga':'G\u00e1latas',
'ef':'Efesios','flp':'Filipenses','col':'Colosenses',
'1 ts':'1 Tesalonicenses','2 ts':'2 Tesalonicenses',
'1 tm':'1 Timoteo','2 tm':'2 Timoteo','1 ti':'1 Timoteo','2 ti':'2 Timoteo',
'tit':'Tito','flm':'Filem\u00f3n','heb':'Hebreos','stg':'Santiago',
'1 p':'1 Pedro','2 p':'2 Pedro','1 jn':'1 Juan','2 jn':'2 Juan','3 jn':'3 Juan',
'jud':'Judas','ap':'Apocalipsis'
};
function normalizeRefForApi(refStr){
if(!refStr)return[];
var clean=String(refStr).split(/\s+o\s+/i)[0].replace(/[\u2013\u2014]/g,'-').replace(/\s+/g,' ').trim();
var semiParts=clean.split(/\s*;\s*/).filter(Boolean);
var queries=[];
var currentBook='';
for(var i=0;i<semiParts.length;i++){
var part=semiParts[i].trim();
var bookMatch=/^((?:[123]\s+)?[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+(?:\s+de\s+[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+)?)\s+(.+)$/.exec(part);
var rest=part;
if(bookMatch){
var abKey=stripAccentsLower(bookMatch[1]);
currentBook=ABBREV_TO_BOOK[abKey]||bookMatch[1];
rest=bookMatch[2];
}
if(!currentBook)continue;
rest=rest
.replace(/(\d+)[abc]\b/gi,'$1')
.replace(/:\s*\(([^)]+)\)\s*(\d+)/g,':$1, $2')
.replace(/\(([^)]+)\)/g,', $1')
.replace(/(\d+:)\s*,\s*/g,'$1')
.replace(/(\d)\s+(?=\d)/g,'$1, ')
.replace(/^\s*,\s*/,'')
.trim();
var commaParts=rest.split(/\s*,\s*/).filter(Boolean);
var currentChap='';
for(var j=0;j<commaParts.length;j++){
var seg=commaParts[j].trim().replace(/(\d+)[abc]\b/gi,'$1');
var chapMatch=/^(\d+):(.+)$/.exec(seg);
if(chapMatch){
currentChap=chapMatch[1];
queries.push(currentBook + ' ' + seg);
var endChap=/^\d+-(\d+):\d+/.exec(chapMatch[2]);
if(endChap)currentChap=endChap[1];
}else if(currentChap&&/^\d+(?:-\d+(?::\d+)?)?$/.test(seg)){
var rangeCross=/^\d+-(\d+):/.exec(seg);
queries.push(currentBook + ' ' + currentChap + ':' + seg);
if(rangeCross)currentChap=rangeCross[1];
}else{
queries.push(currentBook + ' ' + seg);
}
}
}
return queries;
}
var CY_MONTH_NAMES=['ENE','FEB','MAR','ABR','MAY','JUN','JUL','AGO','SEP','OCT','NOV','DIC'];
var CY_SEASON_INFO={
adviento:{label:'Adviento',color:getAdventColorKey()},
navidad:{label:'Navidad',color:'white'},
epifania:{label:'Epifan\u00eda',color:'green'},
pre_cuaresma:{label:'Pre-Cuaresma',color:'green'},
cuaresma:{label:'Cuaresma',color:'purple'},
semana_santa:{label:'Semana Santa',color:'scarlet'},
pascua:{label:'Pascua',color:'white'},
pentecostes:{label:'Pentecost\u00e9s',color:'red'},
trinidad:{label:'Tiempo de Trinidad',color:'green'}
};
function syncAdventColorMaps(mode){
activeAdventColor=mode==='blue'?'blue':'purple';
var cKey=getAdventColorKey();
if(CY_SEASON_INFO&&CY_SEASON_INFO.adviento)CY_SEASON_INFO.adviento.color=cKey;
if(SEASON_META&&SEASON_META.adviento)SEASON_META.adviento.color=cKey==='blue'?'#1e3a8a':'#59204e';
_dailySeasonCache.clear();
}
syncAdventColorMaps(activeAdventColor);
var CY_SEASON_DISPLAY={
adviento:'Tiempo de Adviento',
navidad:'Tiempo de Navidad',
epifania:'Tiempo de Epifan\u00eda',
pre_cuaresma:'Pre-Cuaresma',
cuaresma:'Tiempo de Cuaresma',
semana_santa:'Semana Santa',
pascua:'Tiempo de Pascua',
pentecostes:'Tiempo de Pentecost\u00e9s',
trinidad:'Tiempo de Trinidad'
};
var CY_COLOR_NAMES={
purple:'Morado',
blue:'Azul',
rose:'Rosado',
white:'Blanco',
green:'Verde',
red:'Rojo',
scarlet:'Escarlata',
black:'Negro'
};
var CY_SEASON_FOCUS={
adviento:'Preparaci\u00f3n y espera de la venida de Cristo',
navidad:'Celebraci\u00f3n de la encarnaci\u00f3n y nacimiento de Jes\u00fas',
epifania:'Manifestaci\u00f3n de Cristo como luz y Salvador del mundo',
pre_cuaresma:'Transici\u00f3n hacia el arrepentimiento y la gracia',
cuaresma:'Arrepentimiento, ayuno y camino hacia la cruz',
semana_santa:'Pasi\u00f3n, muerte y sepultura de nuestro Se\u00f1or',
pascua:'Gozo de la resurrecci\u00f3n y victoria de Cristo',
pentecostes:'Venida del Esp\u00edritu Santo y nacimiento de la Iglesia',
trinidad:'Crecimiento en la fe y vida cristiana'
};
function officeIconSvg(id){
if(id==='morning'){
return '<svg class="od-office-svg" viewBox="0 0 24 24" focusable="false" aria-hidden="true">' +
'<path d="M3 17h18" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/>' +
'<path d="M7 17a5 5 0 0 1 10 0" fill="currentColor" fill-opacity="0.22" stroke="currentColor" stroke-width="1.8"/>' +
'<path d="M12 8v2.5M6.3 10.7l1.7 1.7M17.7 10.7l-1.7 1.7" stroke="currentColor" stroke-width="1.7" stroke-linecap="round"/>' +
'</svg>';
}
if(id==='midday'){
return '<svg class="od-office-svg" viewBox="0 0 24 24" focusable="false" aria-hidden="true">' +
'<circle cx="12" cy="12" r="4.5" fill="currentColor" fill-opacity="0.22" stroke="currentColor" stroke-width="1.8"/>' +
'<path d="M12 3v2.2M12 18.8V21M3 12h2.2M18.8 12H21M5.6 5.6l1.6 1.6M16.8 16.8l1.6 1.6M18.4 5.6l-1.6 1.6M7.2 16.8l-1.6 1.6" stroke="currentColor" stroke-width="1.7" stroke-linecap="round"/>' +
'</svg>';
}
if(id==='evening'){
return '<svg class="od-office-svg" viewBox="0 0 24 24" focusable="false" aria-hidden="true">' +
'<path d="M3 15.5h18" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/>' +
'<path d="M7.5 15.5a4.5 4.5 0 0 1 9 0" fill="currentColor" fill-opacity="0.22" stroke="currentColor" stroke-width="1.8"/>' +
'<path d="M6.5 18.8h11" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" opacity="0.65"/>' +
'</svg>';
}
return '<svg class="od-office-svg" viewBox="0 0 24 24" focusable="false" aria-hidden="true">' +
'<path d="M15.2 15.8A6.5 6.5 0 0 1 8.8 5.2a6.6 6.6 0 1 0 9.6 8.8 6.4 6.4 0 0 1-3.2 1.8z" fill="currentColor" fill-opacity="0.22" stroke="currentColor" stroke-width="1.75" stroke-linejoin="round"/>' +
'<path d="M17.5 5.5v2.6M16.2 6.8h2.6M19.8 9.8v1.8M18.9 10.7h1.8" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/>' +
'</svg>';
}
function churchYearBannerSvg(colorKey){
var isWhite=colorKey==='white';
var patId=isWhite?'od-ban-damask-light':'od-ban-damask';
var patStroke=isWhite?'rgba(154,115,40,0.28)':'rgba(255,255,255,0.22)';
var patDot=isWhite?'rgba(154,115,40,0.22)':'rgba(255,255,255,0.18)';
return(
'<svg viewBox="0 0 40 80" focusable="false" aria-hidden="true">' +
'<defs>' +
'<pattern id="' + patId + '" width="12" height="12" patternUnits="userSpaceOnUse">' +
'<path d="M6,0.6 L11.4,6 L6,11.4 L0.6,6 Z" fill="none" stroke="' + patStroke + '" stroke-width="0.6"/>' +
'<circle cx="6" cy="6" r="1.2" fill="' + patDot + '"/>' +
'</pattern>' +
'</defs>' +
'<path class="od-cy-banner-fill" d="M2,0 H38 V66 L20,78 L2,66 Z"/>' +
'<path d="M2,0 H38 V66 L20,78 L2,66 Z" fill="url(#' + patId + ')"/>' +
'<path class="od-cy-banner-trim" d="M6,0 V63.5 L20,73.5 L34,63.5 V0"/>' +
'<path class="od-cy-banner-cross" d="M18.3,20 H21.7 V26 H27.5 V29.4 H21.7 V38.5 H18.3 V29.4 H12.5 V26 H18.3 Z"/>' +
'</svg>'
);
}
function getChurchYearInfo(dateObj){
var d=new Date(dateObj.getFullYear(),dateObj.getMonth(),dateObj.getDate());
var y=d.getFullYear();
var advThisYear=getAdvent1(y);
var startYear=(d>=advThisYear)?y:(y - 1);
var endYear=startYear + 1;
return{
startYear:startYear,
endYear:endYear,
series:'anual',
advent1:getAdvent1(startYear),
nextAdvent1:getAdvent1(endYear)
};
}
function makeCyShortTitle(dayId){
if(dayId==='adv-1')return '1.\u00ba Adviento \u00b7 Ad Te Levavi';
if(dayId==='adv-2')return '2.\u00ba Adviento \u00b7 Populus Sion';
if(dayId==='adv-3')return '3.\u00ba Adviento \u00b7 Gaudete';
if(dayId==='adv-4')return '4.\u00ba Adviento \u00b7 Rorate Coeli';
if(dayId==='nav-dia')return 'Navidad';
if(dayId==='nav-1')return '1.\u00ba Navidad';
if(dayId==='nav-2')return '2.\u00ba Navidad';
if(dayId==='epi-0')return 'Epifan\u00eda';
if(dayId.indexOf('epi-')===0)return dayId.slice(4)+ '.\u00ba Epifan\u00eda';
if(dayId==='transfig')return 'Transfiguraci\u00f3n';
if(dayId==='septuagesima')return 'Septuag\u00e9sima';
if(dayId==='sexagesima')return 'Sexag\u00e9sima';
if(dayId==='quincuagesima')return 'Quincuag\u00e9sima';
if(dayId==='ceniza')return 'Mi\u00e9rcoles de Ceniza';
if(dayId==='cua-1')return '1.\u00ba Cuaresma \u00b7 Invocabit';
if(dayId==='cua-2')return '2.\u00ba Cuaresma \u00b7 Reminiscere';
if(dayId==='cua-3')return '3.\u00ba Cuaresma \u00b7 Oculi';
if(dayId==='cua-4')return '4.\u00ba Cuaresma \u00b7 Laetare';
if(dayId==='cua-5')return '5.\u00ba Cuaresma \u00b7 Judica';
if(dayId==='ramos')return 'Ramos \u00b7 Palmarum';
if(dayId==='jueves-santo')return 'Jueves Santo';
if(dayId==='viernes-santo')return 'Viernes Santo';
if(dayId==='pas-1')return 'Pascua de Resurrecci\u00f3n';
if(dayId==='pas-2')return 'Quasi Modo Geniti';
if(dayId==='pas-3')return 'Misericordias Domini';
if(dayId==='pas-4')return 'Jubilate';
if(dayId==='pas-5')return 'Cantate';
if(dayId==='pas-6')return 'Rogate';
if(dayId==='ascension')return 'Ascensi\u00f3n';
if(dayId==='pas-7')return 'Exaudi';
if(dayId==='pentecostes')return 'Pentecost\u00e9s';
if(dayId==='trinidad')return 'Sant\u00edsima Trinidad';
if(dayId==='ultimo')return '\u00daltimo Domingo';
if(dayId.indexOf('trin-')===0)return dayId.slice(5)+ '.\u00ba Trinidad';
return dayId;
}
var _cyTimelineCache=typeof WeakMap!=='undefined'?new WeakMap():null;
var _cyNullDataCache=new BoundedCache(32);
var _cyTimelineByIsoWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _cySurroundWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _cySurroundFallback=new BoundedCache(256);
var _cyBannerWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _cyBannerFallback=new BoundedCache(256);
var _cyCommemWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _cyCommemFallback=new BoundedCache(256);
function findTimelineItemByIso(tl,targetIso){
if(!tl)return null;
if(_cyTimelineByIsoWM){
var idxMap=_cyTimelineByIsoWM.get(tl);
if(idxMap)return idxMap[targetIso]||null;
}
var items=tl.items||[];
for(var i=0;i<items.length;i++){
if(items[i].iso===targetIso)return items[i];
}
return null;
}
function buildChurchYearTimeline(startYear,cyData){
var cacheKey=startYear + '|' + getAdventColorKey();
var bucket=getWeakBucket(_cyTimelineCache,cyData,_cyNullDataCache,32);
var cachedTl=bucket.get(cacheKey);
if(cachedTl)return cachedTl;
var endYear=startYear + 1;
var advent1=getAdvent1(startYear);
var nextAdvent1=getAdvent1(endYear);
var easter=computeEaster(endYear);
var ashWed=addDays(easter,-46);
var totalDays=diffDays(nextAdvent1,advent1);
var titles=(cyData&&cyData.titles)||{};
var anualReadings=(cyData&&cyData.readings)||{};
var byIso={};
function putItem(rec){
rec.iso=formatDateISO(rec.date);
rec.dayNum=rec.date.getDate();
rec.monthIdx=rec.date.getMonth();
rec.dayOffset=diffDays(rec.date,advent1);
byIso[rec.iso]=rec;
}
function addObservance(dateObj,dayId,opts){
var o=opts||{};
var meta=titles[dayId]||{};
var rawArr=anualReadings[dayId]||[];
putItem({
uid:formatDateISO(dateObj)+ ':' + dayId,
dayId:dayId,
date:dateObj,
title:o.title||meta.t||dayId,
shortTitle:o.shortTitle||makeCyShortTitle(dayId),
latin:meta.lat||null,
seasonId:o.seasonId,
seasonLabel:(CY_SEASON_INFO[o.seasonId]||{}).label||o.seasonId,
color:o.color,
isSunday:Boolean(o.isSunday),
isMajor:Boolean(o.isMajor),
series:'Anual',
readings:{r1:rawArr[0]||'',ps:rawArr[1]||'',r2:rawArr[2]||'',g:rawArr[3]||''},
coFeast:null
});
}
var xmasSunCount=0;
var epiSunCount=0;
var xmasDay=new Date(startYear,11,25);
var epiDay=new Date(endYear,0,6);
for(var s=new Date(advent1.getTime());s<nextAdvent1;s=addDays(s,7)){
var dAdv=diffDays(s,advent1);
var dEaster=diffDays(s,easter);
if(dAdv===0){
addObservance(s,'adv-1',{seasonId:'adviento',color:getAdventColorKey(),isSunday:true,isMajor:true});
}else if(dAdv===7){
addObservance(s,'adv-2',{seasonId:'adviento',color:getAdventColorKey(),isSunday:true,isMajor:true});
}else if(dAdv===14){
addObservance(s,'adv-3',{seasonId:'adviento',color:'rose',isSunday:true,isMajor:true});
}else if(dAdv===21){
addObservance(s,'adv-4',{seasonId:'adviento',color:getAdventColorKey(),isSunday:true,isMajor:true});
}else if(diffDays(s,xmasDay)===0){
addObservance(s,'nav-dia',{seasonId:'navidad',color:'white',isSunday:true,isMajor:true});
}else if(s>xmasDay&&s<epiDay){
xmasSunCount++;
var navId=xmasSunCount<=1?'nav-1':'nav-2';
addObservance(s,navId,{seasonId:'navidad',color:'white',isSunday:true,isMajor:true});
}else if(diffDays(s,epiDay)===0){
addObservance(s,'epi-0',{seasonId:'epifania',color:'white',isSunday:true,isMajor:true});
}else if(s>epiDay&&s<ashWed){
if(dEaster===-63){
addObservance(s,'septuagesima',{seasonId:'pre_cuaresma',color:'green',isSunday:true,isMajor:true});
}else if(dEaster===-56){
addObservance(s,'sexagesima',{seasonId:'pre_cuaresma',color:'green',isSunday:true,isMajor:true});
}else if(dEaster===-49){
addObservance(s,'quincuagesima',{seasonId:'pre_cuaresma',color:'green',isSunday:true,isMajor:true});
}else if(dEaster===-70){
addObservance(s,'transfig',{seasonId:'epifania',color:'white',isSunday:true,isMajor:true});
}else{
epiSunCount++;
var epiId='epi-' + Math.min(5,epiSunCount);
addObservance(s,epiId,{
seasonId:'epifania',
color:epiSunCount===1?'white':'green',
isSunday:true,
isMajor:true
});
}
}else if(dEaster>=-42&&dEaster<=-14){
var cuaNum=Math.round((dEaster + 49)/ 7);
addObservance(s,'cua-' + cuaNum,{seasonId:'cuaresma',color:'purple',isSunday:true,isMajor:true});
}else if(dEaster===-7){
addObservance(s,'ramos',{seasonId:'semana_santa',color:'scarlet',isSunday:true,isMajor:true});
}else if(dEaster===0){
addObservance(s,'pas-1',{seasonId:'pascua',color:'white',isSunday:true,isMajor:true});
}else if(dEaster>=7&&dEaster<=42){
var pasNum=Math.round(dEaster / 7)+ 1;
addObservance(s,'pas-' + pasNum,{seasonId:'pascua',color:'white',isSunday:true,isMajor:true});
}else if(dEaster===49){
addObservance(s,'pentecostes',{seasonId:'pentecostes',color:'red',isSunday:true,isMajor:true});
}else if(dEaster===56){
addObservance(s,'trinidad',{seasonId:'trinidad',color:'white',isSunday:true,isMajor:true});
}else if(dEaster>56){
if(diffDays(nextAdvent1,s)===7){
addObservance(s,'ultimo',{seasonId:'trinidad',color:'green',isSunday:true,isMajor:true});
}else{
var trinNum=Math.max(1,Math.min(26,Math.round((dEaster - 56)/ 7)));
addObservance(s,'trin-' + trinNum,{seasonId:'trinidad',color:'green',isSunday:true,isMajor:true});
}
}
}
if(!byIso[formatDateISO(xmasDay)])addObservance(xmasDay,'nav-dia',{seasonId:'navidad',color:'white',isMajor:true});
if(!byIso[formatDateISO(epiDay)])addObservance(epiDay,'epi-0',{seasonId:'epifania',color:'white',isMajor:true});
addObservance(ashWed,'ceniza',{seasonId:'cuaresma',color:'black',isMajor:true});
addObservance(addDays(easter,-3),'jueves-santo',{seasonId:'semana_santa',color:'white',isMajor:true});
addObservance(addDays(easter,-2),'viernes-santo',{seasonId:'semana_santa',color:'black',isMajor:true});
addObservance(addDays(easter,39),'ascension',{seasonId:'pascua',color:'white',isMajor:true});
function makeFixedRec(f,fd,isCommem){
var fIso=formatDateISO(fd);
var fdEaster=diffDays(fd,easter);
var sea=resolveDailySeason(fd);
var seaId=(fdEaster>=-69&&fdEaster<=-47)?'pre_cuaresma'
:((sea.id==='epifania'||sea.id==='navidad'||sea.id==='adviento'||sea.id==='cuaresma'||sea.id==='semana_santa'||sea.id==='pascua'||sea.id==='pentecostes')?sea.id:'trinidad');
var shortT=f.t
.replace(/,\s*(ap\u00f3stol(?:es)?|m\u00e1rtir(?:es)?|evangelista|pastor(?:es)? y confesor(?:es)?|pastor y misionero|confesor y m\u00e1rtir|doctor y confesor|di\u00e1cono y m\u00e1rtir|gobernante cristiano(?: y confesor)?|traductor de las Sagradas Escrituras|himn\u00f3grafo(?:s)?(?: y te\u00f3logo)?|te\u00f3logo e himn\u00f3grafo|pastor e himn\u00f3grafo|portadoras de mirra|mujeres fieles|confesor de Lutero|madre de Agust\u00edn)$/i,'')
.replace(/^Presentaci\u00f3n de la Confesi\u00f3n de Augsburgo$/,'Confesi\u00f3n de Augsburgo')
.replace(/^Primer Concilio Ecum\u00e9nico de Nicea.*$/,'Concilio de Nicea (325)')
.replace(/^Philipp Nicolai, Johann Heermann y Paul Gerhardt.*$/,'Nicolai, Heermann y Gerhardt');
return{
uid:fIso + ':' + f.id,
dayId:f.id,
date:fd,
title:f.t,
shortTitle:shortT,
latin:null,
seasonId:seaId,
seasonLabel:(CY_SEASON_INFO[seaId]||{}).label||seaId,
color:f.c||(isCommem?'white':'red'),
isSunday:false,
isCommemoration:Boolean(isCommem),
isMajor:!isCommem
?(f.id==='reforma'||f.id==='todos-los-santos'||f.id==='circuncision'||f.id==='vispera-ano-nuevo'||f.id==='san-miguel'||f.id==='anunciacion')
:(f.id==='confesion-augsburgo'),
series:'Anual',
readings:isCommem?{}:{r1:(f.r&&f.r[0])||'',ps:(f.r&&f.r[1])||'',r2:(f.r&&f.r[2])||'',g:(f.r&&f.r[3])||''},
coFeast:null
};
}
var feasts=(cyData&&cyData.feasts)||[];
for(var fi=0;fi<feasts.length;fi++){
var f=feasts[fi];
var mm=Number(f.mmdd.slice(0,2));
var dd=Number(f.mmdd.slice(3,5));
var candidates=(mm>=11)
?[new Date(startYear,mm - 1,dd),new Date(endYear,mm - 1,dd)]
:[new Date(endYear,mm - 1,dd)];
for(var ci=0;ci<candidates.length;ci++){
var fd=candidates[ci];
if(fd<advent1||fd>=nextAdvent1)continue;
var fIso=formatDateISO(fd);
var fRec=makeFixedRec(f,fd,false);
var existing=byIso[fIso];
if(existing){
if(f.id==='reforma'||f.id==='todos-los-santos'){
fRec.isSunday=existing.isSunday;
fRec.isMajor=true;
fRec.shortTitle=fRec.shortTitle + ' \u00b7 ' + existing.shortTitle;
fRec.title=f.t + ' (' + existing.title + ')';
fRec.coFeast=existing;
putItem(fRec);
}else{
existing.coFeast=fRec;
}
}else{
putItem(fRec);
}
}
}
var commems=(cyData&&cyData.commemorations)||[];
for(var cmi=0;cmi<commems.length;cmi++){
var cm=commems[cmi];
var cmm=Number(cm.mmdd.slice(0,2));
var cdd=Number(cm.mmdd.slice(3,5));
var cCands=(cmm>=11)
?[new Date(startYear,cmm - 1,cdd),new Date(endYear,cmm - 1,cdd)]
:[new Date(endYear,cmm - 1,cdd)];
for(var cci=0;cci<cCands.length;cci++){
var cfd=cCands[cci];
if(cfd<advent1||cfd>=nextAdvent1)continue;
var cfIso=formatDateISO(cfd);
var cRec=makeFixedRec(cm,cfd,true);
if(byIso[cfIso]){
if(!byIso[cfIso].coFeast)byIso[cfIso].coFeast=cRec;
}else{
putItem(cRec);
}
}
}
var items=Object.keys(byIso).sort().map(function(k){return byIso[k];});
var built={
startYear:startYear,
endYear:endYear,
series:'anual',
advent1:advent1,
nextAdvent1:nextAdvent1,
totalDays:totalDays,
items:items
};
if(_cyTimelineByIsoWM)_cyTimelineByIsoWM.set(built,byIso);
bucket.set(cacheKey,built);
return built;
}
function getSurroundingSundays(dateObj,cyData){
var sCacheKey=dateAdvKey(dateObj);
var sBucket=getWeakBucket(_cySurroundWM,cyData,_cySurroundFallback,512);
var sCached=sBucket.get(sCacheKey);
if(sCached!==undefined)return sCached;
var d=new Date(dateObj.getFullYear(),dateObj.getMonth(),dateObj.getDate());
var info=getChurchYearInfo(d);
var dow=d.getDay();
var prevSunDate=dow===0?addDays(d,-7):addDays(d,-dow);
var nextSunDate=dow===0?addDays(d,7):addDays(d,7 - dow);
var mainTl=buildChurchYearTimeline(info.startYear,cyData);
var prevTl=(prevSunDate<mainTl.advent1)?buildChurchYearTimeline(info.startYear - 1,cyData):mainTl;
var nextTl=(nextSunDate>=mainTl.nextAdvent1)?buildChurchYearTimeline(info.startYear + 1,cyData):mainTl;
var out={
churchYear:info,
timeline:mainTl,
prevSunday:findTimelineItemByIso(prevTl,formatDateISO(prevSunDate)),
currentSunday:dow===0?findTimelineItemByIso(mainTl,formatDateISO(d)):null,
nextSunday:findTimelineItemByIso(nextTl,formatDateISO(nextSunDate))
};
sBucket.set(sCacheKey,out);
return out;
}
function getChurchYearBannerInfo(dateObj,cyData){
var bCacheKey=dateAdvKey(dateObj);
var bBucket=getWeakBucket(_cyBannerWM,cyData,_cyBannerFallback,512);
var bCached=bBucket.get(bCacheKey);
if(bCached!==undefined)return bCached;
var d=new Date(dateObj.getFullYear(),dateObj.getMonth(),dateObj.getDate());
var sur=getSurroundingSundays(d,cyData);
var todayItem=findTimelineItemByIso(sur.timeline,formatDateISO(d));
var weekSunday=sur.currentSunday||sur.prevSunday;
var dailySeason=resolveDailySeason(d);
var dEaster=diffDays(d,computeEaster(d.getFullYear()));
var activeSeasonId;
var activeColorKey;
if(todayItem&&!todayItem.isCommemoration){
activeSeasonId=todayItem.seasonId;
activeColorKey=todayItem.color||'green';
}else if(todayItem&&todayItem.isCommemoration){
activeSeasonId=todayItem.seasonId;
activeColorKey=(CY_SEASON_INFO[todayItem.seasonId]||{}).color||'green';
}else if(dEaster>=-45&&dEaster<=-43){
activeSeasonId='cuaresma';
activeColorKey='purple';
}else if(dailySeason.id==='navidad'){
activeSeasonId='navidad';
activeColorKey='white';
}else if(weekSunday){
activeSeasonId=weekSunday.seasonId;
activeColorKey=(CY_SEASON_INFO[weekSunday.seasonId]||{}).color||weekSunday.color||'green';
}else{
activeSeasonId=dailySeason.id;
activeColorKey=(CY_SEASON_INFO[dailySeason.id]||{}).color||'green';
}
var weekTitle='';
if(todayItem&&(todayItem.isSunday||todayItem.isMajor)){
weekTitle=todayItem.title;
}else if(weekSunday){
var wid=weekSunday.dayId;
if(wid==='ramos')weekTitle='Semana Santa';
else if(wid==='pas-1')weekTitle='Semana de Pascua';
else if(wid==='pentecostes')weekTitle='Semana de Pentecost\u00e9s';
else if(wid==='trinidad')weekTitle='Semana de la Sant\u00edsima Trinidad';
else if(wid==='transfig')weekTitle='Semana de la Transfiguraci\u00f3n';
else if(wid==='septuagesima'||wid==='sexagesima'||wid==='quincuagesima'){
weekTitle='Semana de ' + weekSunday.title;
}else{
weekTitle='Semana del ' + weekSunday.title.charAt(0).toLowerCase()+ weekSunday.title.slice(1);
}
}else{
weekTitle=CY_SEASON_DISPLAY[activeSeasonId]||'A\u00f1o Lit\u00fargico';
}
var feastNote='';
if(todayItem){
if(todayItem.isCommemoration){
feastNote='Conmemoraci\u00f3n: ' + todayItem.title;
}else if(!todayItem.isSunday&&!todayItem.isMajor){
feastNote=todayItem.title;
}else if(todayItem.coFeast){
feastNote=(todayItem.coFeast.isCommemoration?'Conmemoraci\u00f3n: ':'')+ todayItem.coFeast.title;
}
}
var seasonDisplay=CY_SEASON_DISPLAY[activeSeasonId]||(CY_SEASON_INFO[activeSeasonId]||{}).label||'';
var seasonFocus=CY_SEASON_FOCUS[activeSeasonId]||'';
var colorName=(activeSeasonId==='adviento'&&activeColorKey==='purple')
?'Morado o Azul'
:(CY_COLOR_NAMES[activeColorKey]||'Verde');
var out={
weekTitle:weekTitle,
seasonId:activeSeasonId,
seasonDisplay:seasonDisplay,
seasonFocus:seasonFocus,
colorKey:activeColorKey,
colorName:colorName,
feastNote:feastNote
};
bBucket.set(bCacheKey,out);
return out;
}
function resolveTodayCommemoration(d,cyData){
if(!d||!cyData||!cyData.bios)return null;
var bios=cyData.bios;
var cKey=dateAdvKey(d);
var cBucket=getWeakBucket(_cyCommemWM,cyData,_cyCommemFallback,512);
var cCached=cBucket.get(cKey);
if(cCached!==undefined)return cCached;
var sur=getSurroundingSundays(d,cyData);
var todayItem=findTimelineItemByIso(sur.timeline,formatDateISO(d));
var matchId=null;
if(todayItem){
if(todayItem.dayId&&bios[todayItem.dayId]){
matchId=todayItem.dayId;
}else if(todayItem.coFeast&&todayItem.coFeast.dayId&&bios[todayItem.coFeast.dayId]){
matchId=todayItem.coFeast.dayId;
}
}
if(!matchId){
var mmdd=pad2(d.getMonth()+ 1)+ '-' + pad2(d.getDate());
if(mmdd==='12-24'&&bios.nochebuena){
matchId='nochebuena';
}else if(diffDays(d,computeEaster(d.getFullYear()))===-1&&bios['sabado-santo']){
matchId='sabado-santo';
}
}
if(!matchId||!bios[matchId]){
cBucket.set(cKey,null);
return null;
}
var entry=bios[matchId];
var out={
id:matchId,
t:entry.t||'',
h:entry.h||'',
b:Array.isArray(entry.b)?entry.b:[],
p:entry.p||'',
k:entry.k||'c'
};
cBucket.set(cKey,out);
return out;
}
function polarToXY(cx,cy,r,deg){
var rad=(deg - 90)*Math.PI / 180;
return{
x:+(cx + r*Math.cos(rad)).toFixed(2),
y:+(cy + r*Math.sin(rad)).toFixed(2)
};
}
function annularSectorPath(cx,cy,rIn,rOut,a0,a1){
var large=(a1 - a0)>180?1:0;
var p1=polarToXY(cx,cy,rOut,a0);
var p2=polarToXY(cx,cy,rOut,a1);
var p3=polarToXY(cx,cy,rIn,a1);
var p4=polarToXY(cx,cy,rIn,a0);
return 'M' + p1.x + ' ' + p1.y +
' A' + rOut + ' ' + rOut + ' 0 ' + large + ' 1 ' + p2.x + ' ' + p2.y +
' L' + p3.x + ' ' + p3.y +
' A' + rIn + ' ' + rIn + ' 0 ' + large + ' 0 ' + p4.x + ' ' + p4.y + 'Z';
}
function arcTextPath(cx,cy,r,a0,a1){
var large=(a1 - a0)>180?1:0;
var p1=polarToXY(cx,cy,r,a0);
var p2=polarToXY(cx,cy,r,a1);
return 'M' + p1.x + ' ' + p1.y + ' A' + r + ' ' + r + ' 0 ' + large + ' 1 ' + p2.x + ' ' + p2.y;
}
var _escHtmlCheckRe=/[&<>"]/;
function escapeHtml(str){
var s=str==null?'':(typeof str==='string'?str:String(str));
if(!_escHtmlCheckRe.test(s))return s;
return s
.replace(/&/g,'&amp;')
.replace(/</g,'&lt;')
.replace(/>/g,'&gt;')
.replace(/"/g,'&quot;');
}
var _formatPointedTrue=new BoundedCache(2048);
var _formatPointedFalse=new BoundedCache(2048);
var _splitHalfTrue=new BoundedCache(2048);
var _splitHalfFalse=new BoundedCache(2048);
var _psalmSlugWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _psalmSlugFallback=new BoundedCache(256);
var _psalterSearchIdxWM=typeof WeakMap!=='undefined'?new WeakMap():null;
function formatPointed(str,showPointing){
if(!str)return '';
var cache=showPointing?_formatPointedTrue:_formatPointedFalse;
var cached=cache.get(str);
if(cached!==undefined)return cached;
var out;
if(!showPointing){
var unpointed=str.indexOf('-')!==-1||str.indexOf('|')!==-1||str.indexOf('*')!==-1
?str.replace(/-\s*\|\s*/g,'').replace(/[|*]/g,'').replace(/[ \t]+/g,' ').replace(/ \n/g,'\n')
:str;
out=escapeHtml(unpointed);
}else{
var esc=escapeHtml(str);
out=(esc.indexOf('|')!==-1||esc.indexOf('*')!==-1)
?esc.replace(/(\||\*)/g,'<span class="od-pmark">$1</span>')
:esc;
}
cache.set(str,out);
return out;
}
function splitPointedHalfVerse(lineStr,showPointing){
var raw=lineStr||'';
var cache=showPointing?_splitHalfTrue:_splitHalfFalse;
var cached=cache.get(raw);
if(cached!==undefined)return cached;
var line=(typeof raw==='string'?raw:String(raw)).trim();
var barIdx=line.indexOf('|');
var before,after,out;
if(barIdx>=0){
before=line.slice(0,barIdx);
after=line.slice(barIdx + 1);
if(showPointing){
out={
holdHtml:escapeHtml(before),
releaseHtml:'<span class="od-pmark">|</span>' + formatPointed(after,true)
};
}else{
var cleanBefore=before.replace(/[ \t]+$/,'');
var cleanAfter=after.replace(/^\s+/,'').replace(/\*/g,'').replace(/[ \t]+/g,' ');
if(cleanBefore.charCodeAt(cleanBefore.length - 1)===45){
cleanBefore=cleanBefore.slice(0,-1);
}else if(cleanBefore&&cleanAfter){
cleanBefore +=' ';
}
out={
holdHtml:escapeHtml(cleanBefore),
releaseHtml:escapeHtml(cleanAfter)
};
}
}else{
var stripped=showPointing?line:line.replace(/\*/g,'').replace(/[ \t]+/g,' ');
var words=stripped.split(/\s+/);
if(words.length>=3){
var pivot=words.length - 2;
out={
holdHtml:escapeHtml(words.slice(0,pivot).join(' ')+ ' '),
releaseHtml:formatPointed(words.slice(pivot).join(' '),showPointing)
};
}else{
out={
holdHtml:formatPointed(stripped,showPointing),
releaseHtml:''
};
}
}
cache.set(raw,out);
return out;
}
function parseVerseSet(verseRangeStr){
if(!verseRangeStr)return null;
var colonIdx=verseRangeStr.indexOf(':');
if(colonIdx<0)return null;
var after=verseRangeStr.slice(colonIdx + 1).replace(/[()]/g,',');
var set={};
var any=false;
after.replace(/(\d+)\s*[\u2013-]\s*(\d+)|(\d+)/g,function(_,a,b,s){
if(a&&b){
var start=Number(a);
var end=Number(b);
if(end>=start&&end - start<=176){
for(var v=start;v<=end;v++)set[v]=true;
any=true;
}
}else if(s){
set[Number(s)]=true;
any=true;
}
return '';
});
return any?set:null;
}
function resolvePsalmSlug(psalmRef,psalterIndex){
var str=String(psalmRef||'').trim();
var bucket=getWeakBucket(_psalmSlugWM,psalterIndex,_psalmSlugFallback,256);
var cached=bucket.get(str);
if(cached!==undefined)return cached;
var m=/^(\d+)(?::(.+))?$/.exec(str);
var out=null;
if(m){
var num=Number(m[1]);
var rangePart=m[2]||'';
if(num===119){
var vStartMatch=/^(\d+)/.exec(rangePart);
var vStart=vStartMatch?Number(vStartMatch[1]):1;
if(vStart<=8)out='salmo-119-001';
else if(vStart<=16)out='salmo-119-009';
else if(vStart>=33&&vStart<=40)out='salmo-119';
else if(vStart>=105&&vStart<=112)out='salmo-119-105';
else if(vStart>=129&&vStart<=136)out='salmo-119-129';
else if(vStart>=145&&vStart<=152)out='salmo-119-145';
}else{
var pad=num<10?'00' + num:(num<100?'0' + num:String(num));
var slug='salmo-' + pad;
out=(psalterIndex&&psalterIndex[slug])?slug:null;
}
}
bucket.set(str,out);
return out;
}
function psalmCoversRequestedRange(psalmDoc,requestedRef){
var requestedSet=parseVerseSet(requestedRef);
var avail={};
var minV=Infinity;
var maxV=0;
var blocks=psalmDoc.b||[];
for(var i=0;i<blocks.length;i++){
var blk=blocks[i];
if(blk[0]!=='a'&&blk[0]!=null){
var vn=Number(blk[0]);
avail[vn]=true;
if(vn<minV)minV=vn;
if(vn>maxV)maxV=vn;
}
}
if(requestedSet){
var keys=Object.keys(requestedSet);
for(var k=0;k<keys.length;k++){
if(!avail[keys[k]])return{coversAll:false,partialSalterio:minV>1||maxV>0,minV:minV,maxV:maxV};
}
return{coversAll:true,partialSalterio:false,minV:minV,maxV:maxV};
}
if(minV>1&&isFinite(minV)){
return{coversAll:false,partialSalterio:true,minV:minV,maxV:maxV};
}
return{coversAll:true,partialSalterio:false,minV:minV,maxV:maxV};
}
var CLASSIC_PSALM_SLUGS=[
'salmo-001','salmo-019','salmo-023','salmo-027',
'salmo-046','salmo-051','salmo-084','salmo-090',
'salmo-091','salmo-100','salmo-103','salmo-118',
'salmo-121','salmo-130','salmo-139','salmo-150'
];
var CLASSIC_PSALM_SET={};
for(var csi=0;csi<CLASSIC_PSALM_SLUGS.length;csi++){
CLASSIC_PSALM_SET[CLASSIC_PSALM_SLUGS[csi]]=true;
}
function getPsalmSortTuple(slug){
var m=/^salmo-(\d+)(?:-(\d+))?$/.exec(String(slug||''));
if(!m)return[9999,0];
var num=Number(m[1]);
var sub=m[2]?Number(m[2]):(slug==='salmo-119'?33:1);
return[num,sub];
}
function sortPsalmSlugs(slugs){
return(slugs||[]).slice().sort(function(a,b){
var ta=getPsalmSortTuple(a);
var tb=getPsalmSortTuple(b);
if(ta[0]!==tb[0])return ta[0]- tb[0];
if(ta[1]!==tb[1])return ta[1]- tb[1];
return a<b?-1:(a>b?1:0);
});
}
function extractPsalmIncipit(doc){
var blocks=(doc&&(doc.b||doc.blocks))||[];
for(var i=0;i<blocks.length;i++){
var blk=blocks[i];
if(Array.isArray(blk)&&blk.length>=2&&blk[0]!=='a'){
var firstLn=String(blk[1]||'').split('\n')[0];
var clean=firstLn.replace(/-\s*\|\s*/g,'').replace(/[|*]/g,'').replace(/\s+/g,' ').trim();
if(clean.length>72)clean=clean.slice(0,69).replace(/\s+$/,'')+ '...';
return clean;
}
}
return '';
}
function getPsalmTileLabel(slug){
var t=getPsalmSortTuple(slug);
return{
main:String(t[0]||''),
sub:t[0]===119?String(t[1]):''
};
}
function getPsalterSearchIndex(psalterIndex){
if(_psalterSearchIdxWM){
var cached=_psalterSearchIdxWM.get(psalterIndex);
if(cached)return cached;
}
var sortedSlugs=sortPsalmSlugs(Object.keys(psalterIndex));
var entries=new Array(sortedSlugs.length);
for(var i=0;i<sortedSlugs.length;i++){
var slug=sortedSlugs[i];
var meta=psalterIndex[slug];
if(!meta){entries[i]=null;continue;}
var tuple=getPsalmSortTuple(slug);
var modeStr=MODE_LABELS[meta.m]||meta.m||'';
entries[i]={
slug:slug,
num:tuple[0],
hasAnt:Boolean(meta.a),
isClassic:Boolean(CLASSIC_PSALM_SET[slug]),
mode:meta.m||'',
hay:stripAccentsLower(
tuple[0]+ ' ' +(meta.t||'')+ ' ' +(meta.inc||'')+ ' ' +(meta.at||'')+ ' ' + modeStr
)
};
}
if(_psalterSearchIdxWM)_psalterSearchIdxWM.set(psalterIndex,entries);
return entries;
}
function filterPsalms(psalterIndex,opts){
if(!psalterIndex)return[];
var o=opts||{};
var tab=o.tab||'all';
var modeFilter=o.modeFilter||'';
var qNorm=stripAccentsLower(o.query||'');
var qNum=/^\d+$/.test(qNorm)?Number(qNorm):null;
var favs=o.favoritesSet||{};
var today=o.todaySlugs||{};
var entries=getPsalterSearchIndex(psalterIndex);
var out=[];
for(var i=0;i<entries.length;i++){
var e=entries[i];
if(!e)continue;
if(tab==='antiphon'&&!e.hasAnt)continue;
if(tab==='favorites'&&!favs[e.slug])continue;
if(tab==='classics'&&!e.isClassic)continue;
if(tab==='today'&&!today[e.slug])continue;
if(tab==='modes'&&modeFilter&&e.mode!==modeFilter)continue;
if(qNorm){
if(qNum!==null){
if(e.num!==qNum&&e.hay.indexOf(qNorm)===-1)continue;
}else if(e.hay.indexOf(qNorm)===-1){
continue;
}
}
out.push(e.slug);
}
return out;
}
async function decodeGzipBase64Json(b64){
if(!b64)return null;
if(typeof DecompressionStream==='undefined')return null;
var bin=atob(b64);
var bytes=new Uint8Array(bin.length);
for(var i=0;i<bin.length;i++)bytes[i]=bin.charCodeAt(i);
var ds=new DecompressionStream('gzip');
var stream=new Blob([bytes]).stream().pipeThrough(ds);
var text=await new Response(stream).text();
return JSON.parse(text);
}
function getCachedBible(passageKey){
try{
var raw=localStorage.getItem(CACHE_PREFIX + passageKey);
if(!raw)return null;
var parsed=JSON.parse(raw);
return parsed&&typeof parsed.html==='string'?parsed.html:null;
}catch(_){
return null;
}
}
function setCachedBible(passageKey,html){
try{
var fullKey=CACHE_PREFIX + passageKey;
var payload=JSON.stringify({ts:Date.now(),html:html});
var keys=[];
for(var i=0;i<localStorage.length;i++){
var k=localStorage.key(i);
if(k&&k.indexOf(CACHE_PREFIX)===0&&k!==fullKey)keys.push(k);
}
var parsedItems=null;
function loadSortedOldest(){
if(parsedItems)return parsedItems;
parsedItems=[];
for(var j=0;j<keys.length;j++){
var ts=0;
try{
var item=JSON.parse(localStorage.getItem(keys[j]));
ts=(item&&Number(item.ts))||0;
}catch(_){
ts=-1;
}
parsedItems.push({key:keys[j],ts:ts});
}
parsedItems.sort(function(a,b){return a.ts - b.ts;});
return parsedItems;
}
if(keys.length>=CACHE_MAX_ENTRIES){
var oldList=loadSortedOldest();
while(oldList.length>=CACHE_MAX_ENTRIES){
var drop=oldList.shift();
try{localStorage.removeItem(drop.key);}catch(_){}
}
}
try{
localStorage.setItem(fullKey,payload);
}catch(writeErr){
var retryList=loadSortedOldest();
var evicted=0;
while(retryList.length>0&&evicted<6){
var dropR=retryList.shift();
try{localStorage.removeItem(dropR.key);}catch(_){}
evicted++;
try{
localStorage.setItem(fullKey,payload);
return;
}catch(_){}
}
}
}catch(_){}
}
function sanitizeBibleHtml(rawHtml){
var doc=new DOMParser().parseFromString(rawHtml||'','text/html');
var bad=doc.querySelectorAll('script, style, iframe, object, embed, link');
for(var i=0;i<bad.length;i++)bad[i].remove();
var all=doc.body.querySelectorAll('*');
for(var j=0;j<all.length;j++){
all[j].removeAttribute('style');
all[j].removeAttribute('class');
var attrs=all[j].attributes;
for(var a=attrs.length - 1;a>=0;a--){
if(attrs[a].name.indexOf('on')===0)all[j].removeAttribute(attrs[a].name);
}
}
return doc.body.innerHTML.replace(/<\/sup>\s+/gi,'</sup>');
}
var _latin1RangeRe=/[\u00c0-\u00ff]/g;
var _latinFoldLut=new Array(256);
(function(){
var map={
192:'a',193:'a',194:'a',195:'a',196:'a',197:'a',
200:'e',201:'e',202:'e',203:'e',
204:'i',205:'i',206:'i',207:'i',
209:'n',
210:'o',211:'o',212:'o',213:'o',214:'o',
217:'u',218:'u',219:'u',220:'u',
221:'y',199:'c',
224:'a',225:'a',226:'a',227:'a',228:'a',229:'a',
232:'e',233:'e',234:'e',235:'e',
236:'i',237:'i',238:'i',239:'i',
241:'n',
242:'o',243:'o',244:'o',245:'o',246:'o',
249:'u',250:'u',251:'u',252:'u',
253:'y',255:'y',231:'c'
};
for(var i=0;i<256;i++){
_latinFoldLut[i]=map[i]||String.fromCharCode(i).toLowerCase();
}
})();
function _foldLatinChar(c){
return _latinFoldLut[c.charCodeAt(0)];
}
function fastFoldHaystack(str){
if(!str)return '';
var s=typeof str==='string'?str:String(str);
return s.toLowerCase().replace(_latin1RangeRe,_foldLatinChar);
}
var _multiSpaceRe=/\s{2,}/;
function stripAccentsLower(str){
if(!str)return '';
var s=typeof str==='string'?str:String(str);
if(!s)return '';
var low=s.toLowerCase().replace(_latin1RangeRe,_foldLatinChar);
if(!_multiSpaceRe.test(low)&&low.indexOf('\t')===-1&&low.indexOf('\n')===-1){
return low.trim();
}
return low.replace(/\s+/g,' ').trim();
}
function parseQueryForBolls(query){
var m=/^((?:[123]\s+)?[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+(?:\s+de\s+[A-Za-z\u00c1\u00c9\u00cd\u00d3\u00da\u00dc\u00d1\u00e1\u00e9\u00ed\u00f3\u00fa\u00fc\u00f1]+)?)\s+(.+)$/.exec(String(query||'').trim());
if(!m)return null;
var bookId=SPANISH_BOOK_ID[stripAccentsLower(m[1])];
if(!bookId)return null;
var rest=m[2].replace(/[\u2013\u2014]/g,'-').trim();
var cStart,vStart,cEnd,vEnd;
var rMatch=/^(\d+):(\d+)-(\d+):(\d+)$/.exec(rest);
if(rMatch){
cStart=Number(rMatch[1]);vStart=Number(rMatch[2]);
cEnd=Number(rMatch[3]);vEnd=Number(rMatch[4]);
}else if((rMatch=/^(\d+):(\d+)-(\d+)$/.exec(rest))){
cStart=Number(rMatch[1]);vStart=Number(rMatch[2]);
cEnd=cStart;vEnd=Number(rMatch[3]);
}else if((rMatch=/^(\d+):(\d+)$/.exec(rest))){
cStart=Number(rMatch[1]);vStart=Number(rMatch[2]);
cEnd=cStart;vEnd=vStart;
}else if((rMatch=/^(\d+)-(\d+)$/.exec(rest))){
if(SINGLE_CHAPTER_BOOKS[bookId]){
cStart=1;vStart=Number(rMatch[1]);
cEnd=1;vEnd=Number(rMatch[2]);
}else{
cStart=Number(rMatch[1]);vStart=1;
cEnd=Number(rMatch[2]);vEnd=999;
}
}else if((rMatch=/^(\d+)$/.exec(rest))){
cStart=Number(rMatch[1]);vStart=1;
cEnd=cStart;vEnd=999;
}else{
return null;
}
var slices=[];
for(var ch=cStart;ch<=cEnd;ch++){
slices.push({
bookId:bookId,
chapter:ch,
startVerse:ch===cStart?vStart:1,
endVerse:ch===cEnd?vEnd:999
});
}
return slices;
}
function extractAudioUrlFromSqsJson(data){
var body=(data&&data.item&&data.item.body)||(data&&data.body)||'';
if(!body||typeof body!=='string')return null;
var m=/data-asset-url=["']([^"']+)["']/i.exec(body)
||/<audio[^>]+src=["']([^"']+)["']/i.exec(body)
||/(https:\/\/static1\.squarespace\.com\/[^"'\s<>]+\.(?:mp3|m4a|ogg|wav)(?:\?[^"'\s<>]*)?)/i.exec(body);
return m&&m[1]?m[1].replace(/&amp;/g,'&').trim():null;
}
var _expandHymnWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _suggByKeyWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _hymnCatListWM=typeof WeakMap!=='undefined'?new WeakMap():null;
function expandHymnLibrary(raw){
if(!raw||!Array.isArray(raw.hymns))return null;
if(_expandHymnWM){
var cachedLib=_expandHymnWM.get(raw);
if(cachedLib)return cachedLib;
}
var cats=Array.isArray(raw.cats)?raw.cats:[];
var hod=raw.hod||{};
var list=[];
var byKey={};
var byHlNum={};
for(var i=0;i<raw.hymns.length;i++){
var r=raw.hymns[i];
var isHl=r.h===1||r.h===true;
var numStr=r.n!=null?String(r.n):'';
var key=(isHl?'hl-':'pr-')+ r.n;
var catNames=[];
var rCats=r.c||[];
for(var ci=0;ci<rCats.length;ci++){
var cn=cats[rCats[ci]];
if(cn)catNames.push(cn);
}
var stanzas=r.s||[];
var lyricParts=[];
for(var si=0;si<stanzas.length;si++){
if(stanzas[si]&&stanzas[si][1])lyricParts.push(stanzas[si][1]);
}
var item={
key:key,
n:r.n,
slug:r.sl||numStr,
h:isHl?1:0,
t:r.t||'',
catNames:catNames,
r:r.r||[],
s:stanzas,
sr:r.sr||'',
tc:r.tc||'',
mc:r.mc||'',
au:r.au||'',
cp:r.cp||'',
_numStr:numStr,
_titleNorm:stripAccentsLower(r.t||''),
_searchNorm:fastFoldHaystack(
numStr + ' ' +(r.t||'')+ ' ' + catNames.join(' ')+ ' ' +(r.sr||'')+ ' ' + lyricParts.join(' ')
)
};
list.push(item);
byKey[key]=item;
if(isHl&&r.n!=null)byHlNum[r.n]=item;
}
var categories=cats.slice().sort(function(a,b){
return a.localeCompare(b,'es');
});
var lib={
cats:cats,
hod:hod,
categories:categories,
list:list,
byKey:byKey,
byHlNum:byHlNum
};
if(_expandHymnWM)_expandHymnWM.set(raw,lib);
return lib;
}
var _refSlicesCache=new BoundedCache(256);
function extractRefSlices(rawRef){
if(!rawRef)return[];
var k=String(rawRef);
var cached=_refSlicesCache.get(k);
if(cached!==undefined)return cached;
var altParts=k.split(/\s+o\s+/i);
var out=[];
for(var i=0;i<altParts.length;i++){
var queries=normalizeRefForApi(altParts[i]);
for(var qi=0;qi<queries.length;qi++){
var slices=parseQueryForBolls(queries[qi]);
if(slices&&slices.length){
for(var si=0;si<slices.length;si++)out.push(slices[si]);
}
}
}
_refSlicesCache.set(k,out);
return out;
}
function hymnRefOverlap(slice,hRef){
if(!slice||!hRef||slice.bookId!==hRef[0]||slice.chapter!==hRef[1])return null;
if(!hRef[2]||(slice.startVerse===1&&slice.endVerse===999))return 'chapter';
var hEnd=hRef[3]||hRef[2];
return(slice.startVerse<=hEnd&&hRef[2]<=slice.endVerse)?'verse':'chapter';
}
function inferDailyHymnCategories(seasonId,churchItem){
var cats={};
var dayStr=stripAccentsLower((churchItem?(churchItem.dayId + ' ' + churchItem.title):'')+ ' ' +(seasonId||''));
if(seasonId==='adviento'||dayStr.indexOf('adviento')!==-1)cats['Adviento']=true;
if(seasonId==='navidad'||dayStr.indexOf('navidad')!==-1||dayStr.indexOf('circuncision')!==-1)cats['Navidad']=true;
if(seasonId==='epifania'||dayStr.indexOf('epifania')!==-1||dayStr.indexOf('transfig')!==-1)cats['Epifan\u00eda']=true;
if(dayStr.indexOf('bautismo')!==-1||dayStr.indexOf('epi-1')!==-1){
cats['Bautismo']=true;
cats['Vida Bautismal']=true;
}
if(seasonId==='cuaresma'||dayStr.indexOf('cuaresma')!==-1||dayStr.indexOf('ceniza')!==-1){
cats['Cuaresma']=true;
cats['Confesi\u00f3n']=true;
}
if(seasonId==='semana_santa'||dayStr.indexOf('ramos')!==-1||dayStr.indexOf('jueves santo')!==-1||dayStr.indexOf('viernes santo')!==-1){
cats['Semana Santa']=true;
cats['Cuaresma']=true;
}
if(dayStr.indexOf('jueves santo')!==-1||dayStr.indexOf('jueves-santo')!==-1){
cats['Santa Cena']=true;
}
if(seasonId==='pascua'||dayStr.indexOf('pascua')!==-1||dayStr.indexOf('resurreccion')!==-1)cats['Pascua']=true;
if(dayStr.indexOf('ascension')!==-1)cats['Ascensi\u00f3n']=true;
if(seasonId==='pentecostes'||dayStr.indexOf('pentecostes')!==-1)cats['Pentecost\u00e9s']=true;
if(dayStr.indexOf('santisima trinidad')!==-1||(churchItem&&churchItem.dayId==='trinidad')){
cats['Sant\u00edsima Trinidad']=true;
}
if(dayStr.indexOf('reforma')!==-1){
cats['Reforma']=true;
cats['Justificaci\u00f3n']=true;
cats['Palabra de Dios']=true;
}
if(dayStr.indexOf('todos los santos')!==-1||(churchItem&&(churchItem.dayId==='ultimo'||churchItem.dayId==='trin-25'||churchItem.dayId==='trin-26'))){
cats['Segunda Venida']=true;
cats['Fiestas Del Se\u00f1or']=true;
cats['Iglesia']=true;
}
if(Object.keys(cats).length===0){
cats['Iglesia']=true;
cats['Fe y Confianza']=true;
cats['Palabra de Dios']=true;
}
return cats;
}
var _hymnSuggIdxWM=typeof WeakMap!=='undefined'?new WeakMap():null;
function getHymnSuggestIndex(hymnLib){
if(_hymnSuggIdxWM){
var cached=_hymnSuggIdxWM.get(hymnLib);
if(cached)return cached;
}
var byRef=new Map();
var byCat=Object.create(null);
var list=hymnLib.list;
var len=list.length;
for(var i=0;i<len;i++){
var h=list[i];
if(h.h!==1)continue;
var hRefs=h.r||[];
for(var ri=0;ri<hRefs.length;ri++){
var hr=hRefs[ri];
if(!hr)continue;
var rk=hr[0]*1000 + hr[1];
var rArr=byRef.get(rk);
if(!rArr){rArr=[];byRef.set(rk,rArr);}
if(rArr[rArr.length - 1]!==i)rArr.push(i);
}
var cn=h.catNames;
for(var ci=0;ci<cn.length;ci++){
var cname=cn[ci];
if(!byCat[cname])byCat[cname]=[];
byCat[cname].push(i);
}
}
var byHlIdx=Object.create(null);
for(var bi=0;bi<len;bi++){
var bh=list[bi];
if(bh.h===1&&bh.n!=null)byHlIdx[bh.n]=bi;
}
var idx={
byRef:byRef,
byCat:byCat,
byHlIdx:byHlIdx,
marks:new Int32Array(len),
markGen:0,
cands:[]
};
if(_hymnSuggIdxWM)_hymnSuggIdxWM.set(hymnLib,idx);
return idx;
}
function suggestDailyHymns(hymnLib,ctx){
if(!hymnLib||!hymnLib.list||!hymnLib.list.length)return[];
ctx=ctx||{};
var hodMap=hymnLib.hod||{};
var exactItem=ctx.exactChurchItem||null;
var activeSun=ctx.activeSunday||null;
var seasonId=ctx.seasonId||'trinidad';
var officeId=ctx.officeId||'morning';
var hodEntry=null;
var isExactDay=false;
if(exactItem&&hodMap[exactItem.dayId]){
hodEntry=hodMap[exactItem.dayId];
isExactDay=true;
}else if(exactItem&&exactItem.coFeast&&hodMap[exactItem.coFeast.id]){
hodEntry=hodMap[exactItem.coFeast.id];
isExactDay=true;
}else if(activeSun&&hodMap[activeSun.dayId]){
hodEntry=hodMap[activeSun.dayId];
isExactDay=false;
}
var lectEntry=(ctx.lectResult&&ctx.lectResult.entry)?ctx.lectResult.entry:{};
var specs=[];
if(lectEntry.r2)specs.push({lbl:'2.\u00aa Lectura',raw:lectEntry.r2,slices:extractRefSlices(lectEntry.r2),wV:50,wC:24});
if(lectEntry.r1)specs.push({lbl:'1.\u00aa Lectura',raw:lectEntry.r1,slices:extractRefSlices(lectEntry.r1),wV:46,wC:22});
if(ctx.psalmRef){
var psQ='Sal ' + String(ctx.psalmRef).replace(/^Salmos?\s+/i,'');
specs.push({lbl:'Salmo',raw:psQ,slices:extractRefSlices(psQ),wV:34,wC:18});
}
if(exactItem&&exactItem.readings&&exactItem.readings.g){
specs.push({lbl:'Evangelio',raw:exactItem.readings.g,slices:extractRefSlices(exactItem.readings.g),wV:40,wC:18});
}
var seasonCats=inferDailyHymnCategories(seasonId,exactItem||activeSun);
var hodAlts=null;
if(hodEntry&&hodEntry.a&&hodEntry.a.length){
hodAlts=Object.create(null);
for(var ai=0;ai<hodEntry.a.length;ai++)hodAlts[hodEntry.a[ai]]=true;
}
var list=hymnLib.list;
var sIdx=getHymnSuggestIndex(hymnLib);
if(sIdx.marks.length!==list.length){
sIdx.marks=new Int32Array(list.length);
sIdx.markGen=0;
}
var gen=++sIdx.markGen;
if(gen>=2147483640){
sIdx.marks.fill(0);
gen=sIdx.markGen=1;
}
var marks=sIdx.marks;
var cands=sIdx.cands;
cands.length=0;
function pushCand(idxVal){
if(idxVal!==undefined&&marks[idxVal]!==gen){
marks[idxVal]=gen;
cands.push(idxVal);
}
}
if(hodEntry){
if(hodEntry.p!=null)pushCand(sIdx.byHlIdx[hodEntry.p]);
if(hodEntry.a){
for(var hai=0;hai<hodEntry.a.length;hai++)pushCand(sIdx.byHlIdx[hodEntry.a[hai]]);
}
}
for(var sp0=0;sp0<specs.length;sp0++){
var sl0=specs[sp0].slices;
for(var d0=0;d0<sl0.length;d0++){
var rList=sIdx.byRef.get(sl0[d0].bookId*1000 + sl0[d0].chapter);
if(rList){
for(var rl=0;rl<rList.length;rl++)pushCand(rList[rl]);
}
}
}
var scKeys=Object.keys(seasonCats);
for(var sk=0;sk<scKeys.length;sk++){
var cList=sIdx.byCat[scKeys[sk]];
if(cList){
for(var cl=0;cl<cList.length;cl++)pushCand(cList[cl]);
}
}
if(seasonCats['Reforma']||seasonCats['Fe y Confianza'])pushCand(sIdx.byHlIdx[546]);
if(officeId==='morning'&&sIdx.byCat['Ma\u00f1ana']){
var mList=sIdx.byCat['Ma\u00f1ana'];
for(var ml=0;ml<mList.length;ml++)pushCand(mList[ml]);
}else if((officeId==='evening'||officeId==='night')&&sIdx.byCat['Noche']){
var nList=sIdx.byCat['Noche'];
for(var nl=0;nl<nList.length;nl++)pushCand(nList[nl]);
}
var results=[];
var specsLen=specs.length;
var hasRefOrTrust=Boolean(seasonCats['Reforma']||seasonCats['Fe y Confianza']);
var isMorning=officeId==='morning';
var isEveOrNight=officeId==='evening'||officeId==='night';
for(var ci0=0;ci0<cands.length;ci0++){
var h=list[cands[ci0]];
if(h.h!==1)continue;
var score=0;
var reasons=[];
if(hodEntry&&hodEntry.p===h.n){
if(isExactDay){
score +=200;
reasons.push({kind:'hod',text:hodEntry.tr?'\u2605 Himno del D\u00eda':'\u2605 Principal sugerido'});
}else{
score +=140;
reasons.push({kind:'hod',text:'\u2605 Himno de la semana'});
}
}else if(hodAlts&&hodAlts[h.n]){
if(isExactDay){
score +=95;
reasons.push({kind:'hod',text:'\u2605 Alterno del D\u00eda'});
}else{
score +=60;
reasons.push({kind:'hod',text:'\u2605 Alterno de la semana'});
}
}
var hRefs=h.r;
var hRefsLen=hRefs?hRefs.length:0;
var slotMatches=0;
if(hRefsLen>0){
for(var si=0;si<specsLen;si++){
var sp=specs[si];
var spSlices=sp.slices;
var hitKind=null;
for(var dIdx=0;dIdx<spSlices.length;dIdx++){
var slCur=spSlices[dIdx];
for(var hIdx=0;hIdx<hRefsLen;hIdx++){
var ov=hymnRefOverlap(slCur,hRefs[hIdx]);
if(ov==='verse'){hitKind='verse';break;}
if(ov==='chapter'&&!hitKind)hitKind='chapter';
}
if(hitKind==='verse')break;
}
if(hitKind==='verse'){
score +=sp.wV;
slotMatches++;
reasons.push({kind:'scripture',text:sp.lbl + ': ' + sp.raw});
}else if(hitKind==='chapter'){
score +=sp.wC;
slotMatches++;
reasons.push({kind:'scripture',text:sp.lbl + ' (cap.)'});
}
}
if(slotMatches>=2)score +=10*(slotMatches - 1);
}
var matchedCat='';
var hCats=h.catNames;
for(var ci=0;ci<hCats.length;ci++){
if(seasonCats[hCats[ci]]){matchedCat=hCats[ci];break;}
}
if(!matchedCat&&h.n===546&&hasRefOrTrust){
matchedCat=seasonCats['Reforma']?'Reforma':'Fe y Confianza';
}
if(matchedCat){
score +=22;
reasons.push({kind:'season',text:matchedCat});
}
if(isMorning&&hCats.indexOf('Ma\u00f1ana')!==-1){
score +=12;
if(!matchedCat)reasons.push({kind:'season',text:'Ma\u00f1ana'});
}else if(isEveOrNight&&hCats.indexOf('Noche')!==-1){
score +=12;
if(!matchedCat)reasons.push({kind:'season',text:'Noche'});
}
if(score>0){
results.push({hymn:h,score:score,reasons:reasons});
}
}
results.sort(function(a,b){
if(b.score!==a.score)return b.score - a.score;
return(a.hymn.n||9999)-(b.hymn.n||9999);
});
return results;
}
function getSuggByKeyMap(sugg){
if(!sugg||!sugg.length)return Object.create(null);
if(_suggByKeyWM){
var cached=_suggByKeyWM.get(sugg);
if(cached)return cached;
}
var map=Object.create(null);
for(var si=0;si<sugg.length;si++){
var e=sugg[si];
if(e&&e.hymn)map[e.hymn.key]=e;
}
if(_suggByKeyWM)_suggByKeyWM.set(sugg,map);
return map;
}
function getHymnCatPool(hymnLib,cat){
if(!cat)return hymnLib.list;
var catMap=null;
if(_hymnCatListWM){
catMap=_hymnCatListWM.get(hymnLib);
if(!catMap){
catMap=Object.create(null);
for(var i=0;i<hymnLib.list.length;i++){
var h=hymnLib.list[i];
var cn=h.catNames;
for(var c=0;c<cn.length;c++){
var name=cn[c];
if(!catMap[name])catMap[name]=[];
catMap[name].push(h);
}
}
_hymnCatListWM.set(hymnLib,catMap);
}
return catMap[cat]||[];
}
var out=[];
for(var j=0;j<hymnLib.list.length;j++){
if(hymnLib.list[j].catNames.indexOf(cat)!==-1)out.push(hymnLib.list[j]);
}
return out;
}
var _hymnSearchQueryWM=typeof WeakMap!=='undefined'?new WeakMap():null;
function getHymnQueryCache(hymnLib,sugg){
if(!_hymnSearchQueryWM)return null;
var inner=_hymnSearchQueryWM.get(hymnLib);
if(!inner){
inner=new WeakMap();
_hymnSearchQueryWM.set(hymnLib,inner);
}
var qc=inner.get(sugg);
if(!qc){
qc=new BoundedCache(64);
inner.set(sugg,qc);
}
return qc;
}
function searchHymns(hymnLib,query,category,suggestedList,tabMode){
if(!hymnLib||!hymnLib.list)return[];
var sugg=Array.isArray(suggestedList)?suggestedList:[];
var qRaw=String(query||'').trim();
var cat=String(category||'');
var mode=tabMode||'suggested';
if(!qRaw&&!cat&&mode==='suggested'){
return sugg.slice(0,40);
}
var qNorm=stripAccentsLower(qRaw);
var qc=getHymnQueryCache(hymnLib,sugg);
var qCacheKey=cat + '\u0000' + mode + '\u0000' + qNorm;
if(qc){
var cached=qc.get(qCacheKey);
if(cached!==undefined)return cached.slice();
}
var suggByKey=getSuggByKeyMap(sugg);
var qStripped=qNorm?qNorm.replace(/^(?:#|hl\s*|no\.?\s*)/i,'').trim():'';
var tokens=[];
if(qNorm){
var rawToks=qNorm.split(' ');
for(var rt=0;rt<rawToks.length;rt++){
if(rawToks[rt])tokens.push(rawToks[rt]);
}
}
var tLen=tokens.length;
var qDigits=(qStripped&&/^\d+$/.test(qStripped))?qStripped:'';
var qNum=qDigits?Number(qDigits):null;
var checkFirstDigits=(tLen>0&&qDigits&&tokens[0]===qNorm);
var pool=getHymnCatPool(hymnLib,cat);
var entries=[];
for(var i=0;i<pool.length;i++){
var h=pool[i];
var numStr=h._numStr!==undefined?h._numStr:String(h.n||'');
if(tLen){
var allMatch=true;
var hay=h._searchNorm;
for(var ti=0;ti<tLen;ti++){
var tk=tokens[ti];
if(ti===0&&checkFirstDigits){
if(numStr.indexOf(qDigits)===-1&&hay.indexOf(tk)===-1){
allMatch=false;break;
}
}else if(hay.indexOf(tk)===-1){
allMatch=false;break;
}
}
if(!allMatch)continue;
}
var sEntry=suggByKey[h.key];
var rank=0;
if(qNorm){
if(qNum!==null){
if(h.n===qNum)rank=4;
else if(numStr.indexOf(qDigits)===0)rank=2;
}
if(h._titleNorm.indexOf(qNorm)!==-1)rank|=1;
}
entries.push({
hymn:h,
score:sEntry?sEntry.score:0,
reasons:sEntry?sEntry.reasons:[],
_rank:rank
});
}
if(qNorm){
entries.sort(function(a,b){
var ar=a._rank;
var br=b._rank;
if(ar!==br)return br - ar;
if(a.score!==b.score)return b.score - a.score;
if(a.hymn.h!==b.hymn.h)return b.hymn.h - a.hymn.h;
return(a.hymn.n||9999)-(b.hymn.n||9999);
});
for(var ei=0;ei<entries.length;ei++)delete entries[ei]._rank;
}
if(qc)qc.set(qCacheKey,entries);
return entries.slice();
}
function getCatechismDayIndex(dateObj){
var d=dateObj||new Date();
var utcDays=Math.floor(Date.UTC(d.getFullYear(),d.getMonth(),d.getDate())/ 86400000);
var epochAnchor=20454;
return(((utcDays - epochAnchor)% 30)+ 30)% 30 + 1;
}
function getConcordDayOfYear(dateObj){
var d=dateObj||new Date();
var utcCur=Date.UTC(d.getFullYear(),d.getMonth(),d.getDate());
var utcJan1=Date.UTC(d.getFullYear(),0,1);
var doy=Math.floor((utcCur - utcJan1)/ 86400000)+ 1;
return Math.max(1,Math.min(365,doy));
}
var _expandPrayerWM=typeof WeakMap!=='undefined'?new WeakMap():null;
var _prayerIdxWM=typeof WeakMap!=='undefined'?new WeakMap():null;
function expandPrayerLibrary(raw){
if(!raw||!Array.isArray(raw.items))return null;
if(_expandPrayerWM){
var cached=_expandPrayerWM.get(raw);
if(cached)return cached;
}
var cats=Array.isArray(raw.cats)?raw.cats:[];
var catNorms=new Array(cats.length);
for(var ci=0;ci<cats.length;ci++)catNorms[ci]=stripAccentsLower(cats[ci]);
var items=[];
var byId={};
for(var i=0;i<raw.items.length;i++){
var r=raw.items[i];
var cat=cats[r.c]||'';
var item={
id:r.id,
title:r.t||'',
category:cat,
source:r.s||'',
text:r.tx||'',
_titleNorm:null,
_catNorm:catNorms[r.c]||'',
_searchNorm:null
};
items.push(item);
byId[item.id]=item;
}
var lib={cats:cats,items:items,byId:byId};
if(_expandPrayerWM)_expandPrayerWM.set(raw,lib);
return lib;
}
function ensurePrayerSearchNorm(p){
if(p._searchNorm===null){
p._titleNorm=stripAccentsLower(p.title||'');
p._searchNorm=fastFoldHaystack((p.title||'')+ ' ' +(p.category||'')+ ' ' +(p.source||'')+ ' ' +(p.text||''));
}
}
function getPrayerSearchIndex(prayerLib){
if(_prayerIdxWM){
var cached=_prayerIdxWM.get(prayerLib);
if(cached&&cached.len===prayerLib.items.length)return cached;
}
var items=prayerLib.items;
var len=items.length;
var titleNorms=new Array(len);
var searchNorms=new Array(len);
var catNorms=new Array(len);
var catMap=Object.create(null);
var exactCats=Object.create(null);
if(prayerLib.cats){
for(var ci=0;ci<prayerLib.cats.length;ci++){
exactCats[stripAccentsLower(prayerLib.cats[ci])]=true;
}
}
for(var i=0;i<len;i++){
var p=items[i];
ensurePrayerSearchNorm(p);
titleNorms[i]=p._titleNorm;
searchNorms[i]=p._searchNorm;
var cn=p._catNorm||'';
catNorms[i]=cn;
if(cn){
if(!catMap[cn])catMap[cn]=[];
catMap[cn].push(i);
}
}
var idx={
len:len,
items:items,
titleNorms:titleNorms,
searchNorms:searchNorms,
catNorms:catNorms,
catMap:catMap,
exactCats:exactCats,
queryCache:new BoundedCache(64)
};
if(_prayerIdxWM)_prayerIdxWM.set(prayerLib,idx);
return idx;
}
function searchPrayers(prayerLib,query,category){
if(!prayerLib||!prayerLib.items)return[];
var qNorm=stripAccentsLower(query||'');
var catFilter=stripAccentsLower(category||'');
var idx=getPrayerSearchIndex(prayerLib);
var qKey=catFilter + '\u0000' + qNorm;
var cachedRes=idx.queryCache.get(qKey);
if(cachedRes!==undefined)return cachedRes.slice();
var tokens=[];
if(qNorm){
var rawToks=qNorm.split(' ');
for(var rt=0;rt<rawToks.length;rt++){
if(rawToks[rt])tokens.push(rawToks[rt]);
}
}
var tLen=tokens.length;
var items=idx.items;
var titleNorms=idx.titleNorms;
var searchNorms=idx.searchNorms;
var catNorms=idx.catNorms;
var hasExactCat=Boolean(catFilter&&idx.exactCats[catFilter]);
var candidateIdxs=hasExactCat?(idx.catMap[catFilter]||[]):null;
var count=candidateIdxs?candidateIdxs.length:items.length;
var titleHits=[];
var otherHits=[];
for(var k=0;k<count;k++){
var i=candidateIdxs?candidateIdxs[k]:k;
if(catFilter&&!hasExactCat&&catNorms[i].indexOf(catFilter)===-1)continue;
if(tLen){
var hay=searchNorms[i];
var ok=true;
for(var ti=0;ti<tLen;ti++){
if(hay.indexOf(tokens[ti])===-1){ok=false;break;}
}
if(!ok)continue;
}
if(qNorm&&titleNorms[i].indexOf(qNorm)!==-1)titleHits.push(items[i]);
else otherHits.push(items[i]);
}
var result=titleHits.length?titleHits.concat(otherHits):otherHits;
idx.queryCache.set(qKey,result);
return result.slice();
}
var bollsChapterCache={};
async function fetchBollsChapter(apiId,bookId,chapter){
var ck=apiId + ':' + bookId + ':' + chapter;
if(bollsChapterCache[ck])return bollsChapterCache[ck];
var url='https://bolls.life/get-chapter/' + encodeURIComponent(apiId)+ '/' + bookId + '/' + chapter + '/';
var ctrl=typeof AbortController!=='undefined'?new AbortController():null;
var timer=ctrl?setTimeout(function(){ctrl.abort();},10000):null;
var p=fetch(url,ctrl?{signal:ctrl.signal}:undefined)
.then(function(res){
if(!res.ok)throw new Error('HTTP ' + res.status);
return res.json();
})
.finally(function(){
if(timer)clearTimeout(timer);
});
bollsChapterCache[ck]=p;
try{
return await p;
}catch(err){
delete bollsChapterCache[ck];
throw err;
}
}
async function fetchBollsQuery(query,apiId){
var slices=parseQueryForBolls(query);
if(!slices||!slices.length)throw new Error('Referencia no soportada: ' + query);
var chapters=await Promise.all(slices.map(function(sl){
return fetchBollsChapter(apiId,sl.bookId,sl.chapter);
}));
var htmlParts=[];
for(var i=0;i<slices.length;i++){
var sl=slices[i];
var verses=Array.isArray(chapters[i])?chapters[i]:[];
var segText=[];
for(var v=0;v<verses.length;v++){
var row=verses[v];
if(!row||row.verse<sl.startVerse||row.verse>sl.endVerse)continue;
var cleanTxt=String(row.text||'')
.replace(/<S>\d+<\/S>/gi,'')
.replace(/<br\s*\/?>/gi,' ')
.replace(/\s+/g,' ')
.trim();
if(cleanTxt){
segText.push('<sup>' + row.verse + '</sup>' + cleanTxt);
}
}
if(segText.length){
htmlParts.push('<p>' + sanitizeBibleHtml(segText.join(' '))+ '</p>');
}
}
if(!htmlParts.length)throw new Error('Respuesta vac\u00eda');
return htmlParts.join('');
}
async function fetchSingleBibleQuery(query,translationId,proxyUrl,apiKey){
var tr=TRANSLATIONS[translationId]||TRANSLATIONS.RVR60;
var cacheKey=tr.id + ':' + query;
var cached=getCachedBible(cacheKey);
if(cached!==null)return cached;
if(tr.provider==='bolls'){
var bollsHtml=await fetchBollsQuery(query,tr.apiId);
setCachedBible(cacheKey,bollsHtml);
return bollsHtml;
}
var url;
if(proxyUrl){
url=proxyUrl +(proxyUrl.indexOf('?')>=0?'&':'?')+
'passage=' + encodeURIComponent(query)+ '&bible=' + encodeURIComponent(tr.apiId);
}else{
var eachVerse=encodeURIComponent('<sup>[VerseNum]</sup>[VerseText]');
url='https://api.biblia.com/v1/bible/content/' + encodeURIComponent(tr.apiId)+ '.html?passage=' +
encodeURIComponent(query)+ '&culture=es-PR&eachVerse=' + eachVerse + '&key=' + encodeURIComponent(apiKey||DEFAULT_BIBLIA_KEY);
}
var ctrl=typeof AbortController!=='undefined'?new AbortController():null;
var timer=ctrl?setTimeout(function(){ctrl.abort();},10000):null;
try{
var res=await fetch(url,ctrl?{signal:ctrl.signal}:undefined);
if(!res.ok)throw new Error('HTTP ' + res.status);
var rawText=await res.text();
if(!rawText||rawText.trim().length<5)throw new Error('Respuesta vac\u00eda');
var cleanHtml=sanitizeBibleHtml(rawText);
setCachedBible(cacheKey,cleanHtml);
return cleanHtml;
}finally{
if(timer)clearTimeout(timer);
}
}
async function fetchPassageHtml(refStr,translationId,proxyUrl,apiKey){
var queries=normalizeRefForApi(refStr);
if(!queries.length)throw new Error('Referencia inv\u00e1lida');
var results=await promiseAllSettled(queries.map(function(q){
return fetchSingleBibleQuery(q,translationId,proxyUrl,apiKey);
}));
var parts=[];
var errors=[];
for(var i=0;i<results.length;i++){
if(results[i].status==='fulfilled'){
parts.push(results[i].value);
}else{
errors.push(results[i].reason);
}
}
if(!parts.length){
throw errors[0]||new Error('No se pudo cargar la lectura');
}
return parts.join('');
}
var verovioState={
promise:null,
tk:null,
svgCache:{},
parsedScoreCache:{}
};
function getPianoPlayer(){
return window.ODPianoPlayer||window.LSBPianoPlayer||null;
}
function ensureVerovio(){
if(verovioState.tk)return Promise.resolve(verovioState.tk);
if(verovioState.promise)return verovioState.promise;
verovioState.promise=new Promise(function(resolve,reject){
var settled=false;
function tryReadyToolkit(){
try{
if(window.verovio&&window.verovio.toolkit){
var candidate=new window.verovio.toolkit();
if(typeof candidate.getVersion==='function'&&candidate.getVersion()){
return candidate;
}
}
}catch(_){}
return null;
}
var pollTimer=null;
function clearPoll(){
if(pollTimer!==null){
clearInterval(pollTimer);
pollTimer=null;
}
}
function finishResolve(tk){
if(settled)return;
settled=true;
clearPoll();
verovioState.tk=tk;
resolve(tk);
}
var createdScript=null;
function finishReject(err){
if(settled)return;
settled=true;
clearPoll();
verovioState.promise=null;
if(createdScript&&createdScript.parentNode){
try{createdScript.parentNode.removeChild(createdScript);}catch(_){}
}
reject(err);
}
function waitForRuntime(){
var readyTk=tryReadyToolkit();
if(readyTk){
finishResolve(readyTk);
return;
}
var mod=window.verovio&&window.verovio.module;
if(mod){
var prevCb=mod.onRuntimeInitialized;
mod.onRuntimeInitialized=function(){
if(typeof prevCb==='function'){
try{prevCb();}catch(_){}
}
var tkNow=tryReadyToolkit();
if(tkNow)finishResolve(tkNow);
else finishReject(new Error('Verovio WASM no respondi\u00f3'));
};
}
var attempts=0;
clearPoll();
pollTimer=setInterval(function(){
if(settled){clearPoll();return;}
var tkPoll=tryReadyToolkit();
if(tkPoll){
clearPoll();
finishResolve(tkPoll);
return;
}
if(++attempts>160){
clearPoll();
finishReject(new Error('Tiempo de espera agotado al iniciar Verovio'));
}
},75);
}
var immediateTk=tryReadyToolkit();
if(immediateTk){
finishResolve(immediateTk);
return;
}
var existing=document.querySelector('script[data-od-verovio="1"], script[data-hm-verovio="1"]');
if(existing){
if(window.verovio){
waitForRuntime();
}else{
existing.addEventListener('load',waitForRuntime);
existing.addEventListener('error',function(){
if(existing.parentNode){
try{existing.parentNode.removeChild(existing);}catch(_){}
}
finishReject(new Error('No se pudo cargar Verovio'));
});
}
return;
}
var s=document.createElement('script');
createdScript=s;
s.src=VEROVIO_URL;
s.async=true;
s.setAttribute('data-od-verovio','1');
s.onload=waitForRuntime;
s.onerror=function(){
finishReject(new Error('No se pudo cargar Verovio'));
};
document.head.appendChild(s);
});
return verovioState.promise;
}
function normalizeHarmAlterGlyphs(svgStr){
return svgStr
.replace(/[\uEA66\u266F]/g,'<tspan style="font-size:42%">#</tspan>')
.replace(/[\uEA64\u266D]/g,'<tspan style="font-size:44%">b</tspan>')
.replace(/\uEA65/g,'');
}
function renderMusicXmlToSvg(tk,cacheKey,xmlStr,containerWidth){
var widthBucket=Math.max(850,Math.min(1350,Math.round((containerWidth||620)*1.9 / 50)*50));
var fullKey=cacheKey + '|' + widthBucket;
if(verovioState.svgCache[fullKey])return verovioState.svgCache[fullKey];
var isTone=cacheKey.indexOf('modo-')===0;
tk.setOptions({
pageWidth:widthBucket,
pageHeight:4000,
scale:isTone?42:40,
pageMarginLeft:0,
pageMarginRight:0,
pageMarginTop:8,
pageMarginBottom:8,
adjustPageHeight:true,
breaks:'auto',
header:'none',
footer:'none',
spacingLinear:isTone?0.30:0.38,
spacingNonLinear:0.62,
lyricSize:3.5,
lyricTopMinMargin:1.5,
measureMinWidth:isTone?16:20
});
tk.loadData(xmlStr);
var pages=[];
var noteMidiById={};
var n=tk.getPageCount();
var noteIdRe=/class="[^"]*\bnote\b[^"]*"[^>]*\bid="([^"]+)"|\bid="([^"]+)"[^>]*class="[^"]*\bnote\b/g;
for(var i=1;i<=n;i++){
var svgStr=tk.renderToSVG(i);
if(typeof tk.getMIDIValuesForElement==='function'){
var m;
noteIdRe.lastIndex=0;
while((m=noteIdRe.exec(svgStr))!==null){
var noteId=m[1]||m[2];
if(noteId&&!noteMidiById[noteId]){
try{
var vals=tk.getMIDIValuesForElement(noteId);
if(vals&&isFinite(vals.pitch))noteMidiById[noteId]=vals;
}catch(_){}
}
}
}
svgStr=normalizeHarmAlterGlyphs(svgStr
.replace(/\b(fill|stroke|color)=(["'])(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))\2/gi,'$1="currentColor"')
.replace(/\b(fill|stroke|color)\s*:\s*(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))/gi,'$1:currentColor'));
pages.push(svgStr);
}
var res={svgHtml:pages.join(''),noteMidiById:noteMidiById};
var svgKeys=Object.keys(verovioState.svgCache);
if(svgKeys.length>=40)delete verovioState.svgCache[svgKeys[0]];
verovioState.svgCache[fullKey]=res;
return res;
}
function renderAntiphonRibbonSvg(tk,cacheKey,xmlStr){
var fullKey='ribbon|' + cacheKey;
if(verovioState.svgCache[fullKey])return verovioState.svgCache[fullKey];
tk.setOptions({
pageWidth:16000,
pageHeight:2000,
scale:40,
pageMarginLeft:12,
pageMarginRight:18,
pageMarginTop:8,
pageMarginBottom:8,
adjustPageWidth:true,
adjustPageHeight:true,
breaks:'none',
header:'none',
footer:'none',
spacingLinear:0.42,
spacingNonLinear:0.65,
lyricSize:3.6,
lyricTopMinMargin:1.8,
measureMinWidth:24
});
tk.loadData(xmlStr);
var pages=[];
var noteMidiById={};
var n=tk.getPageCount();
var noteIdRe=/class="[^"]*\bnote\b[^"]*"[^>]*\bid="([^"]+)"|\bid="([^"]+)"[^>]*class="[^"]*\bnote\b/g;
for(var i=1;i<=n;i++){
var svgStr=tk.renderToSVG(i);
if(typeof tk.getMIDIValuesForElement==='function'){
var m;
noteIdRe.lastIndex=0;
while((m=noteIdRe.exec(svgStr))!==null){
var noteId=m[1]||m[2];
if(noteId&&!noteMidiById[noteId]){
try{
var vals=tk.getMIDIValuesForElement(noteId);
if(vals&&isFinite(vals.pitch))noteMidiById[noteId]=vals;
}catch(_){}
}
}
}
svgStr=normalizeHarmAlterGlyphs(svgStr
.replace(/\b(fill|stroke|color)=(["'])(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))\2/gi,'$1="currentColor"')
.replace(/\b(fill|stroke|color)\s*:\s*(?:#000000|#000|black|rgb\(\s*0\s*,\s*0\s*,\s*0\s*\))/gi,'$1:currentColor'));
pages.push(svgStr);
}
var res={svgHtml:pages.join(''),noteMidiById:noteMidiById};
var svgKeys=Object.keys(verovioState.svgCache);
if(svgKeys.length>=40)delete verovioState.svgCache[svgKeys[0]];
verovioState.svgCache[fullKey]=res;
return res;
}
function litRow(who,bodyHtml,cite){
var icon=who==='L'?leaderSvg():(who==='R'?responseSvg():congregationSvg());
var isBold=(who==='R'||who==='C')?' is-bold':'';
var citeHtml=cite?' <span class="od-cite">' + escapeHtml(cite)+ '</span>':'';
return(
'<div class="od-lit-row' + isBold + '">' +
'<span class="od-lit-icon">' + icon + '</span>' +
'<div class="od-lit-body">' + bodyHtml + citeHtml + '</div>' +
'</div>'
);
}
function renderOpeningLiturgy(officeId){
var officeMeta=OFFICES.find(function(o){return o.id===officeId;})||OFFICES[0];
var cross=crossSvg(15);
var html=[];
html.push('<h2 class="od-office-title">' + cross + '<span>' + officeMeta.title + '</span>' + cross + '</h2>');
html.push('<p class="od-rubric is-centered">Todos pueden hacer la se\u00f1al de la cruz ' + crossSvg(13)+ ' en conmemoraci\u00f3n de su Bautismo.</p>');
html.push(litRow('L','En el nombre del Padre, y del ' + crossSvg(13)+ ' Hijo, y del Esp\u00edritu Santo.'));
html.push(litRow('R','Am\u00e9n.'));
if(officeId==='morning'){
html.push(litRow('L','\u00a1Oh, Se\u00f1or!, por la ma\u00f1ana escuchar\u00e1s mi voz;'));
html.push(litRow('R','por la ma\u00f1ana me presentar\u00e9 ante Ti, y esperar\u00e9.','Salmo 5:3'));
html.push(litRow('L','Mis labios rebosan con tu alabanza,'));
html.push(litRow('R','y proclaman tu gloria todo el d\u00eda.','Salmo 71:8'));
html.push(litRow('L','Se\u00f1or, abre mis labios,'));
html.push(litRow('R','y mi boca proclamar\u00e1 tu alabanza.','Salmo 51:15'));
html.push(litRow('C',doxologySvg()+ 'Gloria sea al Padre, y al Hijo y al Esp\u00edritu Santo;<br>como era al principio, es ahora, y ser\u00e1 siempre, por los siglos de los siglos. Am\u00e9n.'));
}else if(officeId==='midday'){
html.push(litRow('L','Dios m\u00edo, \u00a1escucha mi oraci\u00f3n! No te escondas; \u00a1atiende mi s\u00faplica!'));
html.push(litRow('R','Pr\u00e9stame atenci\u00f3n; \u00a1resp\u00f3ndeme!'));
html.push(litRow('L','En la tarde, en la ma\u00f1ana, al mediod\u00eda,'));
html.push(litRow('R','clamar\u00e9 a Dios en mi angustia, y \u00e9l oir\u00e1 mi voz.'));
html.push(litRow('L','T\u00fa, deja tus pesares en las manos del Se\u00f1or, y el Se\u00f1or te mantendr\u00e1 firme;'));
html.push(litRow('R','el Se\u00f1or no deja a sus fieles ca\u00eddos para siempre.','Salmo 55:1-2a, 17, 22'));
html.push(litRow('C',doxologySvg()+ 'Gloria sea al Padre, y al Hijo y al Esp\u00edritu Santo;<br>como era al principio, es ahora, y ser\u00e1 siempre, por los siglos de los siglos. Am\u00e9n.'));
}else if(officeId==='evening'){
html.push('<p class="od-rubric is-centered">Se puede encender una vela.</p>');
html.push(litRow('L','\u00a1Recibe mi oraci\u00f3n como ofrenda de incienso,'));
html.push(litRow('R','y mis manos levantadas como ofrenda de la tarde!','Salmo 141:2'));
html.push(litRow('C','Luz radiante,<br>Luz de alegr\u00eda,<br>Luz de gloria, Cristo Jes\u00fas.<br>Luz de gloria, Cristo Jes\u00fas.'));
}else{
html.push(litRow('L','Que el Se\u00f1or todopoderoso nos conceda una noche tranquila y paz al final de nuestros d\u00edas.'));
html.push(litRow('R','Am\u00e9n.'));
html.push(litRow('L','Es bueno dar gracias al Se\u00f1or,'));
html.push(litRow('R','y cantar alabanzas a tu nombre, \u00a1oh, Alt\u00edsimo!;'));
html.push(litRow('L','Anunciar tu misericordia por la ma\u00f1ana,'));
html.push(litRow('R','y tu fidelidad todas las noches.','Salmo 92:1-2'));
}
return html.join('');
}
function renderClosingLiturgy(officeId,dateObj){
var html=[];
var dow=dateObj.getDay();
var intercession=DAY_INTERCESSIONS[dow];
if(officeId==='morning'||officeId==='night'){
html.push('<h3 class="od-section-title">Credo Apost\u00f3lico</h3>');
html.push('<p class="od-rubric is-centered">Se confiesa el Credo Apost\u00f3lico.</p>');
html.push(litRow('C',
'Creo en Dios, Padre todopoderoso,<br>' +
'Creador del cielo y de la tierra.<br><br>' +
'Y en Jesucristo, su \u00fanico Hijo, nuestro Se\u00f1or,<br>' +
'que fue concebido por obra del Esp\u00edritu Santo,<br>' +
'naci\u00f3 de la Virgen Mar\u00eda,<br>' +
'padeci\u00f3 bajo el poder de Poncio Pilato,<br>' +
'fue crucificado, muerto y sepultado,<br>' +
'descendi\u00f3 a los infiernos,<br>' +
'al tercer d\u00eda resucit\u00f3 de entre los muertos,<br>' +
'subi\u00f3 a los cielos<br>' +
'y est\u00e1 sentado a la diestra de Dios, Padre todopoderoso.<br>' +
'Desde all\u00ed ha de venir a juzgar a los vivos y los muertos.<br><br>' +
'Creo en el Esp\u00edritu Santo,<br>' +
'la santa Iglesia cristiana,<br>' +
'la comuni\u00f3n de los santos,<br>' +
'el perd\u00f3n de los pecados,<br>' +
'la resurrecci\u00f3n de la carne<br>' +
'y la vida ' + crossSvg(13)+ ' perdurable.<br>' +
'Am\u00e9n.'
));
}
if(officeId==='midday'){
html.push('<h3 class="od-section-title">Kyrie</h3>');
html.push(litRow('L','\u00a1Oh, Se\u00f1or!,'));
html.push(litRow('R','ten piedad de nosotros.'));
html.push(litRow('L','\u00a1Oh, Cristo!,'));
html.push(litRow('R','ten piedad de nosotros.'));
html.push(litRow('L','\u00a1Oh, Se\u00f1or!,'));
html.push(litRow('R','ten piedad de nosotros.','Marcos 10:47'));
}
if(officeId==='night'){
html.push('<h3 class="od-section-title">Nunc Dimittis</h3>');
html.push(litRow('C',
'Ahora, Se\u00f1or, despides a tu siervo en paz,<br>' +
'conforme a tu Palabra;<br>' +
'porque han visto mis ojos tu salvaci\u00f3n,<br>' +
'la cual has preparado en presencia de todos los pueblos.<br>' +
'Luz para revelaci\u00f3n a los gentiles<br>' +
'y gloria de tu pueblo Israel.',
'Lucas 2:29-32'
));
html.push(litRow('C',doxologySvg()+ 'Gloria sea al Padre, y al Hijo y al Esp\u00edritu Santo;<br>como era al principio, es ahora, y ser\u00e1 siempre, por los siglos de los siglos. Am\u00e9n.'));
}
html.push('<h3 class="od-section-title">Padrenuestro</h3>');
html.push(litRow('C',
'Padre Nuestro que est\u00e1s en los cielos,<br>' +
'santificado sea tu nombre;<br>' +
'venga a nos tu reino;<br>' +
'h\u00e1gase tu voluntad, as\u00ed en la tierra como en el cielo;<br>' +
'el pan nuestro de cada d\u00eda, d\u00e1noslo hoy;<br>' +
'y perd\u00f3nanos nuestras deudas, as\u00ed como nosotros perdonamos a nuestros deudores;<br>' +
'y no nos dejes caer en la tentaci\u00f3n;<br>' +
'mas l\u00edbranos del mal. ' + crossSvg(13)+ '<br>' +
'Porque tuyo es el reino, el poder y la gloria por los siglos de los siglos.<br>' +
'Am\u00e9n.'
));
html.push('<p class="od-rubric is-centered">Oraciones por los dem\u00e1s y por nosotros mismos.</p>');
if(intercession){
html.push('<div class="od-intercession-box"><strong>Intenci\u00f3n del ' + escapeHtml(intercession.day)+ ':</strong> ' + escapeHtml(intercession.text)+ '</div>');
}
html.push('<div class="od-personal-prayers" data-od="personal-prayers"></div>');
html.push('<h3 class="od-section-title">Oraciones finales</h3>');
if(officeId==='morning'){
html.push(litRow('C','Dios Todopoderoso, Padre misericordioso, que creaste y completaste todas las cosas, en este d\u00eda cuando el trabajo de nuestro llamado comienza nuevamente, te imploramos que T\u00fa crees su inicio, lo dirijas, y bendigas su final, de tal manera que nuestro hacer y nuestros hechos puedan ser preservados del pecado, nuestra vida santificada, y nuestro trabajo en este d\u00eda sea agradable a Ti; a trav\u00e9s de Jesucristo nuestro Se\u00f1or. Am\u00e9n.'));
html.push('<h3 class="od-section-title">Oraci\u00f3n de la Ma\u00f1ana</h3>');
html.push(litRow('C','Te doy gracias, Padre celestial, mediante Jesucristo, tu amado Hijo, porque me has protegido en la noche pasada de todo mal y peligro, y te ruego que tambi\u00e9n en este d\u00eda me guardes de pecado y todo mal, para que te agraden mi vida y todas mis obras. En tus manos encomiendo mi cuerpo, mi alma y todo cuanto soy y tengo. Tu santo \u00e1ngel sea conmigo, para que el maligno no tenga ning\u00fan poder sobre m\u00ed. Am\u00e9n.','Catecismo Menor'));
}else if(officeId==='midday'){
html.push(litRow('C','Bendito Se\u00f1or Jesucristo, en esta hora T\u00fa estabas en la cruz, extendiendo tus brazos amorosos para abrazar al mundo en tu muerte. Concede que todos los pueblos de la tierra miren hacia Ti y vean tu salvaci\u00f3n; oramos por el amor de tu misericordia. Am\u00e9n.'));
html.push(litRow('C','Padre celestial, env\u00eda tu Esp\u00edritu Santo a nuestros corazones para dirigirnos y gobernarnos de acuerdo a tu voluntad, para consolarnos en todas nuestras aflicciones, para defendernos de todo error, y para guiarnos a toda verdad; a trav\u00e9s de Jesucristo nuestro Se\u00f1or. Am\u00e9n.'));
}else if(officeId==='evening'){
html.push(litRow('C','Se\u00f1or Jes\u00fas, qu\u00e9date con nosotros, porque la noche se acerca y ya ha pasado el d\u00eda. En medio del camino, y con tu santa presencia, enciende nuestros corazones, y despierta la esperanza en medio de nosotros, para que te veamos tal como te revelas en las Escrituras y en el partimiento del pan. Conc\u00e9denos esto por amor de tu nombre. Am\u00e9n.'));
}else{
html.push(litRow('L','Visita nuestro hogar, \u00a1oh, Se\u00f1or!, y en tu misericordia prot\u00e9genos de todos los peligros en esta noche; por el amor de tu \u00fanico Hijo, nuestro Salvador Jesucristo.'));
html.push(litRow('R','Am\u00e9n.'));
html.push('<h3 class="od-section-title">Oraci\u00f3n de la Noche</h3>');
html.push(litRow('C','Te doy gracias, Padre celestial, mediante Jesucristo, tu amado Hijo, porque me has protegido con tu gracia durante el d\u00eda. Te ruego que me perdones todos mis pecados que he cometido y con los cuales he hecho mal, y me guardes con tu gracia en esta noche. En tus manos encomiendo mi cuerpo, mi alma y todo cuanto soy y tengo. Tu santo \u00e1ngel sea conmigo, para que el maligno no tenga ning\u00fan poder sobre m\u00ed. Am\u00e9n.','Catecismo Menor'));
}
html.push(litRow('L','Bendigamos al Se\u00f1or.'));
html.push(litRow('R','Demos gracias a Dios.','Salmo 103:1'));
if(officeId==='morning'){
html.push('<p class="od-rubric is-centered">A continuaci\u00f3n, dir\u00edgete con alegr\u00eda a tu trabajo.</p>');
}else if(officeId==='night'){
html.push('<p class="od-rubric is-centered">Luego descansa confiadamente.</p>');
}
html.push(
'<details class="od-details">' +
'<summary>Oraciones antes y despu\u00e9s de las comidas (Catecismo Menor)</summary>' +
'<p class="od-rubric">Bendici\u00f3n</p>' +
litRow('C','\u00a1Oh, Se\u00f1or Dios!, Padre celestial, bend\u00edcenos y bendice estos tus dones, que recibimos de tu gran bondad, por Jesucristo nuestro Se\u00f1or. Am\u00e9n.','Catecismo Menor')+
'<p class="od-rubric">Acci\u00f3n de Gracias</p>' +
litRow('C','Gracias te damos, Se\u00f1or Dios Padre celestial, mediante Jesucristo nuestro Se\u00f1or, por todos tus beneficios: a Ti, que vives y reinas por los siglos de los siglos. Am\u00e9n.','Catecismo Menor')+
'</details>'
);
return html.join('');
}
function loadPrefs(){
try{
var raw=localStorage.getItem(PREF_KEY);
return raw?JSON.parse(raw):{};
}catch(_){
return{};
}
}
function savePrefs(prefs){
try{
localStorage.setItem(PREF_KEY,JSON.stringify(prefs));
}catch(_){}
}
async function initApp(root){
if(!root||root.getAttribute('data-od-init')==='1')return;
root.setAttribute('data-od-init','1');
var alreadyBound=root.getAttribute('data-od-bound')==='1';
var baseUrl=(root.getAttribute('data-base-url')||'').replace(/\/+$/,'');
var cantataUrl=(root.getAttribute('data-cantata-url')||(typeof window!=='undefined'&&window.__LSB_LINKS__&&window.__LSB_LINKS__.cantata)||'').trim();
var calendarioUrl=(root.getAttribute('data-calendario-url')||(typeof window!=='undefined'&&window.__LSB_LINKS__&&window.__LSB_LINKS__.calendario)||'').trim();
var liturgiaUrl=(root.getAttribute('data-liturgia-url')||(typeof window!=='undefined'&&window.__LSB_LINKS__&&window.__LSB_LINKS__.liturgia)||'').trim();
var proxyUrl=(root.getAttribute('data-biblia-proxy')||'').trim();
var apiKey=(root.getAttribute('data-biblia-key')||DEFAULT_BIBLIA_KEY).trim();
var DEFAULT_FONT_SCALE=1.2;
var FONT_SCALE_VER=3;
var saved=loadPrefs();
var initTr=TRANSLATIONS[saved.translation]?saved.translation:'RVR60';
var initFontScale=(saved.fontScaleVer===FONT_SCALE_VER&&Number(saved.fontScale)>=0.8&&Number(saved.fontScale)<=2.0)
?Number(saved.fontScale)
:DEFAULT_FONT_SCALE;
var initSurface=(saved.surface==='paper'||saved.surface==='night')?saved.surface:'light';
var bootNow=new Date();
var bootClockDayIso=formatDateISO(bootNow);
var bootClockOffice=getOfficeForHour(bootNow.getHours());
var urlInitDate=bootNow;
var urlInitOffice=bootClockOffice;
var hasUrlDate=false;
var hasUrlOffice=false;
try{
if(typeof window!=='undefined'&&window.location&&window.location.search){
var usp=new URLSearchParams(window.location.search);
var qDate=usp.get('date');
if(qDate&&/^\d{4}-\d{2}-\d{2}$/.test(qDate)){
urlInitDate=parseISODateLocal(qDate);
hasUrlDate=true;
}
var qOff=usp.get('office');
if(qOff==='morning'||qOff==='midday'||qOff==='evening'||qOff==='night'){
urlInitOffice=qOff;
hasUrlOffice=true;
}
}
}catch(_){}
var state={
date:urlInitDate,
office:urlInitOffice,
hasExplicitUrlParams:hasUrlDate||hasUrlOffice,
clockDayIso:bootClockDayIso,
clockOffice:bootClockOffice,
autoFollowDate:!hasUrlDate,
autoFollowOffice:!hasUrlOffice,
manualOfficeClockSlot:null,
fontScale:initFontScale,
translation:initTr,
surface:initSurface,
soloMode:Boolean(saved.soloMode),
autoOpenPsalm:Boolean(saved.autoOpenPsalm),
autoOpenReadings:Boolean(saved.autoOpenReadings),
instrumentMode:saved.instrumentMode!==false,
chantTipSeen:Boolean(saved.chantTipSeen),
chantInputMode:saved.chantInputMode==='tap'?'tap':'hold',
chantTempo:CHANT_TEMPOS[saved.chantTempo]?saved.chantTempo:'normal',
chantChords:saved.chantChords!==false,
showPointing:saved.showPointing!==false,
showMusic:saved.showMusic!==false,
showAntiphon:saved.showAntiphon!==false,
selectedModeOverride:null,
churchYearOpen:false,
settingsOpen:false,
commemOpen:false,
commemPrayerOpen:false,
psalmOpen:Boolean(saved.autoOpenPsalm),
readingsOpen:saved.autoOpenReadings?{0:true,1:true}:{},
hymnOpen:false,
hymnSingMode:saved.hymnSingMode!==false,
selectedHymnKey:null,
activeDockFocus:'psalm',
catechismOpen:false,
catechismDayOverride:null,
catCompletedDays:Array.isArray(saved.catCompletedDays)?saved.catCompletedDays:[],
catPaceMode:saved.catPaceMode==='pace'?'pace':'calendar',
catPaceDay:(Number(saved.catPaceDay)>=1&&Number(saved.catPaceDay)<=30)?Number(saved.catPaceDay):1,
concordOpen:false,
concordDayOverride:null,
concCompletedDays:Array.isArray(saved.concCompletedDays)?saved.concCompletedDays:[],
concPaceMode:saved.concPaceMode==='pace'?'pace':'calendar',
concPaceDay:(Number(saved.concPaceDay)>=1&&Number(saved.concPaceDay)<=365)?Number(saved.concPaceDay):1,
savedPrayerIds:Array.isArray(saved.savedPrayerIds)?saved.savedPrayerIds:[],
customPrayers:Array.isArray(saved.customPrayers)?saved.customPrayers:[],
customPrayerFormOpen:false,
prayerPickerOpen:false,
prayerSearch:'',
prayerCategory:'',
selectedPsalmSlug:null,
vespersPick:0,
forceFullChapter:false,
pickerOpen:false,
pickerTab:'all',
pickerModeFilter:'',
pickerQuery:'',
pickerView:saved.pickerView==='list'?'list':'grid',
favoritePsalms:Array.isArray(saved.favoritePsalms)?saved.favoritePsalms:[],
calendar:null,
calendarExtrasLoaded:false,
churchYear:null,
churchYearDetailsLoaded:false,
hodMap:null,
hymnMeta:{},
hymnsIndex:[],
hymnSearch:'',
officeHymns:null,
karaokeHymns:{},
catechism:null,
catechismEn:null,
concordPlan:null,
concordPlanEn:null,
concordDaysCache:{},
concordDaysCacheEn:{},
concordAllDays:null,
concordAllDaysEn:null,
prayerLib:null,
psalterIndex:null,
psalterDocs:{},
tonesXml:null,
antiphonsXml:null
};
var hymnUi={
primaryNum:null,
dayAlternates:[],
activeNum:null,
activeMeta:null,
activeReasons:[],
isExactDay:false
};
var hmState={
hymnKey:'',
activeHymnDef:null,
stanzaIdx:0,
phraseIdx:0,
compiled:null,
queuedNext:null,
bpmByHymn:saved.bpmByHymn||{},
transposeByHymn:saved.transposeByHymn||{},
vocalRange:saved.vocalRange||null,
timbre:'piano',
melodyLevel:saved.melodyLevel!=null?Number(saved.melodyLevel):1.0,
accompLevel:saved.accompLevel!=null?Number(saved.accompLevel):1.0,
melodyFade:Boolean(saved.melodyFade),
countInEnabled:Boolean(saved.countInEnabled),
includeChords:true,
loopPhrase:false,
tempoRamp:false,
tempoRampPass:0,
studioOpen:false,
dockMinimized:false,
hymnInView:false,
pitchRibbonOpen:false,
echoMode:false,
echoPhase:'idle',
waitMode:false,
waitHoldMs:0,
waitHoldLastTs:0,
isHolding:false,
isAutoPlaying:false,
isCountingIn:false,
isLoadingSamples:false,
launchToken:0,
cancelCountIn:null,
activePointerId:null,
pressOriginY:null,
manualAftertouchOffset:0,
spaceHeld:false,
lastNoteAttackAudioTime:0,
lastStruckNoteDurSec:0.4,
cursorPulse:0,
anchorAudioTime:0,
anchorPulse:0,
nextNotePtr:0,
nextHarmPtr:0,
nextAccompPtr:0,
activeNoteIdx:-1,
activeHarmIdx:-1,
activeSylIdx:-1,
lastSATB:null,
rafId:null,
tickIntervalId:null,
cueTimer:null,
_nextLineImm:false,
_lastAtMs:0,
dockBuilt:false
};
var cyUi={
selectedUid:null,
activeReader:null,
wheelRotDeg:0,
todayAngleDeg:0,
lastTimelineKey:null,
items:[],
dragMoved:false,
animRaf:null
};
var chantState={
stepIdx:0,
phase:'idle',
steps:[],
modeKey:null,
antKey:null,
antText:'',
antParsed:null,
toneMeasures:null,
toneSvgHtml:'',
toneSvgModeKey:null,
toneScoreDomId:null,
antScoreDomId:null,
tipOpen:false,
optsOpen:false,
dockMinimized:false,
psalmInView:false,
activePointerId:null,
spaceHeld:false,
bellowsAir:1,
bellowsRaf:null,
bellowsStartTs:0,
bellowsStartAir:1,
bellowsDurMs:1100,
antProgRaf:null,
antStartTs:0,
antDurMs:0,
antBallRaf:null,
antBallStartPerf:0,
antBallTiming:null,
antBallActiveSyl:-1,
antHolding:false,
antCursorBeat:0,
antNextNotePtr:0,
antNextHarmPtr:0,
antLastTickTime:0,
antAnchorAudioTime:0,
antAnchorBeat:0,
antLastVisNoteIdx:-1,
antTickInterval:null,
antCueTimer:null,
antPendingHarmTimers:[],
inlineAntBallRig:null,
dockAntBallRig:null,
dockAntKeyRendered:null,
lastPtrHandledTs:0
};
root.removeAttribute('data-theme');
function applySurfaceAndRoleMode(){
if(state.surface==='paper'||state.surface==='night'){
root.setAttribute('data-od-surface',state.surface);
}else{
root.removeAttribute('data-od-surface');
}
root.classList.toggle('is-solo-mode',Boolean(state.soloMode));
root.classList.toggle('is-inst-mode',Boolean(state.instrumentMode));
root.style.setProperty('--od-font-scale',String(state.fontScale));
}
applySurfaceAndRoleMode();
root.innerHTML=
'<section class="od-cy-card" data-od="church-year" aria-label="L\u00ednea de tiempo del A\u00f1o Lit\u00fargico"></section>' +
'<div class="od-settings-drawer" data-od="settings-drawer" hidden></div>' +
'<section class="od-commem-card" data-od="commemoration-section" aria-label="Conmemoraci\u00f3n del d\u00eda" hidden></section>' +
'<header class="od-header">' +
'<div class="od-daily-summary" data-od="daily-summary" aria-label="Resumen de lecturas del d\u00eda"></div>' +
'</header>' +
'<div data-od="liturgy-top"></div>' +
'<section class="od-psalm-card" data-od="psalm-section" aria-label="Salmo del d\u00eda"></section>' +
'<section class="od-readings-section" data-od="readings-section" aria-label="Lecturas"></section>' +
'<section class="od-devotional-readings" data-od="devotional-readings" aria-label="Lecturas devocionales opcionales"></section>' +
'<section class="od-hymn-card" data-od="hymn-section" aria-label="Himno del d\u00eda"></section>' +
'<div data-od="liturgy-bottom"></div>' +
'<footer class="od-footer-meta">Orden de Oraci\u00f3n Diaria, Leccionario Diario y Salterio del <i>Himnario Luterano</i> \u00b7 Texto b\u00edblico <span data-od="footer-trans"></span><span data-od="footer-links"></span></footer>' +
'<div class="od-chant-dock" data-od="chant-dock" aria-live="polite"></div>' +
'<aside class="od-hymn-dock" data-od="hymn-dock" aria-label="Reproductor de Himno del D\u00eda"></aside>' +
'<div class="sl-picker-layer" data-od="picker-layer" hidden></div>' +
'<div class="hm-modal-backdrop" data-od="hm-range-modal" hidden></div>' +
'<div class="od-toast" data-od="toast" role="status" aria-live="polite" hidden></div>' +
'<div class="od-sr-only" data-od="live-announcer" aria-live="polite"></div>';
var els={
dailySummary:root.querySelector('[data-od="daily-summary"]'),
churchYear:root.querySelector('[data-od="church-year"]'),
settingsDrawer:root.querySelector('[data-od="settings-drawer"]'),
commemSection:root.querySelector('[data-od="commemoration-section"]'),
footerTrans:root.querySelector('[data-od="footer-trans"]'),
footerLinks:root.querySelector('[data-od="footer-links"]'),
liturgyTop:root.querySelector('[data-od="liturgy-top"]'),
psalmSection:root.querySelector('[data-od="psalm-section"]'),
readingsSec:root.querySelector('[data-od="readings-section"]'),
devotionalReadings:root.querySelector('[data-od="devotional-readings"]'),
hymnSection:root.querySelector('[data-od="hymn-section"]'),
liturgyBottom:root.querySelector('[data-od="liturgy-bottom"]'),
chantDock:root.querySelector('[data-od="chant-dock"]'),
hymnDock:root.querySelector('[data-od="hymn-dock"]'),
pickerLayer:root.querySelector('[data-od="picker-layer"]'),
hmRangeModal:root.querySelector('[data-od="hm-range-modal"]'),
toast:root.querySelector('[data-od="toast"]'),
liveAnnouncer:root.querySelector('[data-od="live-announcer"]')
};
var toastTimer=null;
function showToast(msg){
if(!els.toast)return;
els.toast.textContent=msg;
els.toast.hidden=false;
clearTimeout(toastTimer);
toastTimer=setTimeout(function(){
if(els.toast)els.toast.hidden=true;
},2600);
}
function announceLive(msg){
if(els.liveAnnouncer)els.liveAnnouncer.textContent=msg||'';
}
function syncUrlParams(){
try{
if(typeof window==='undefined'||!window.history||!window.history.replaceState||!window.location)return;
var proto=String(window.location.protocol||'');
if(proto!=='http:'&&proto!=='https:')return;
var u=new URL(window.location.href);
u.searchParams.set('date',formatDateISO(state.date));
u.searchParams.set('office',state.office);
window.history.replaceState(null,'',u.pathname + u.search + u.hash);
}catch(_){}
}
function clearUrlParams(){
try{
if(typeof window==='undefined'||!window.history||!window.history.replaceState||!window.location)return;
var proto=String(window.location.protocol||'');
if(proto!=='http:'&&proto!=='https:')return;
var u=new URL(window.location.href);
if(!u.searchParams.has('date')&&!u.searchParams.has('office'))return;
u.searchParams.delete('date');
u.searchParams.delete('office');
window.history.replaceState(null,'',u.pathname + u.search + u.hash);
}catch(_){}
}
function updateFooterTrans(){
var tr=TRANSLATIONS[state.translation]||TRANSLATIONS.RVR60;
if(els.footerTrans)els.footerTrans.textContent=tr.name + ' (' + tr.short + ')';
if(els.footerLinks){
var lnks=[];
if(cantataUrl)lnks.push('<a class="od-ext-link" href="' + escapeHtml(cantataUrl)+ '">Cantata \u00b7 Himnario y Salterio \u2197</a>');
if(calendarioUrl)lnks.push('<a class="od-ext-link" href="' + escapeHtml(calendarioUrl)+ '">Calendario Lit\u00fargico \u2197</a>');
if(liturgiaUrl)lnks.push('<a class="od-ext-link" href="' + escapeHtml(liturgiaUrl)+ '">Gu\u00eda de Liturgia \u2197</a>');
els.footerLinks.innerHTML=lnks.length?(' \u00b7 ' + lnks.join(' \u00b7 ')):'';
}
}
updateFooterTrans();
if(els.dailySummary){
els.dailySummary.innerHTML='<div class="od-summary-chips"><span class="od-summary-title">Cargando oficio del d\u00eda\u2026</span></div>';
}
function persistPrefs(){
savePrefs({
fontScale:state.fontScale,
fontScaleVer:FONT_SCALE_VER,
translation:state.translation,
surface:state.surface,
soloMode:state.soloMode,
autoOpenPsalm:state.autoOpenPsalm,
autoOpenReadings:state.autoOpenReadings,
instrumentMode:state.instrumentMode,
hymnSingMode:state.hymnSingMode,
chantTipSeen:state.chantTipSeen,
chantInputMode:state.chantInputMode,
chantTempo:state.chantTempo,
chantChords:state.chantChords,
showPointing:state.showPointing,
showMusic:state.showMusic,
showAntiphon:state.showAntiphon,
favoritePsalms:state.favoritePsalms,
pickerView:state.pickerView,
bpmByHymn:hmState.bpmByHymn,
transposeByHymn:hmState.transposeByHymn,
vocalRange:hmState.vocalRange,
timbre:hmState.timbre,
melodyLevel:hmState.melodyLevel,
accompLevel:hmState.accompLevel,
melodyFade:hmState.melodyFade,
countInEnabled:hmState.countInEnabled,
catCompletedDays:state.catCompletedDays,
catPaceMode:state.catPaceMode,
catPaceDay:state.catPaceDay,
concCompletedDays:state.concCompletedDays,
concPaceMode:state.concPaceMode,
concPaceDay:state.concPaceDay,
savedPrayerIds:state.savedPrayerIds,
customPrayers:state.customPrayers
});
}
var wakeLockSentinel=null;
async function syncWakeLock(){
try{
if(typeof navigator==='undefined'||!navigator.wakeLock||typeof navigator.wakeLock.request!=='function')return;
var hmPlaying=Boolean(hmState.isHolding||hmState.isAutoPlaying);
var psActive=Boolean(state.instrumentMode&&state.psalmOpen&&chantState.psalmInView);
var shouldLock=Boolean(psActive||hmPlaying);
if(shouldLock&&!wakeLockSentinel){
wakeLockSentinel=await navigator.wakeLock.request('screen').catch(function(){return null;});
if(wakeLockSentinel&&typeof wakeLockSentinel.addEventListener==='function'){
wakeLockSentinel.addEventListener('release',function(){wakeLockSentinel=null;});
}
}else if(!shouldLock&&wakeLockSentinel){
var s=wakeLockSentinel;
wakeLockSentinel=null;
s.release().catch(function(){});
}
}catch(_){}
}
var domIdSeq=0;
function nextDomId(prefix){
domIdSeq +=1;
return prefix + domIdSeq;
}
var renderKeys={
liturgyTop:null,
liturgyBottom:null,
settingsDrawer:null,
dailySummary:null,
commemSection:null,
psalmCollapsed:null,
hymnCollapsed:null,
devotional:null,
cyCollapsed:null,
cyWheelStatic:null,
cySelectedUid:undefined
};
var searchTimers={
picker:null,
hymn:null,
prayer:null
};
function scheduleDebouncedSearch(slot,fn,delayMs){
if(searchTimers[slot])clearTimeout(searchTimers[slot]);
searchTimers[slot]=setTimeout(function(){
searchTimers[slot]=null;
fn();
},delayMs||45);
}
function clearDebouncedSearch(slot){
if(searchTimers[slot]){
clearTimeout(searchTimers[slot]);
searchTimers[slot]=null;
}
}
function mergeObj(baseObj,extraObj){
var out={};
var k;
if(baseObj&&typeof baseObj==='object'){
for(k in baseObj){
if(Object.prototype.hasOwnProperty.call(baseObj,k))out[k]=baseObj[k];
}
}
if(extraObj&&typeof extraObj==='object'){
for(k in extraObj){
if(Object.prototype.hasOwnProperty.call(extraObj,k))out[k]=extraObj[k];
}
}
return out;
}
function syncCalendarDerivedFields(){
if(!state.calendar)return;
if(state.calendar.psalmsIndex)state.psalterIndex=state.calendar.psalmsIndex;
if(state.calendar.hod)state.hodMap=state.calendar.hod;
if(state.calendar.hymnMeta)state.hymnMeta=state.calendar.hymnMeta;
if(Array.isArray(state.calendar.hymnsIndex))state.hymnsIndex=state.calendar.hymnsIndex;
if(state.calendar.officeHymns)state.officeHymns=state.calendar.officeHymns;
state.calendarExtrasLoaded=Boolean(
state.calendar.psalmsIndex&&state.calendar.hymnMeta&&Array.isArray(state.calendar.hymnsIndex)
);
}
function syncChurchYearFlags(){
state.churchYearDetailsLoaded=Boolean(
state.churchYear&&(state.churchYear.bios||state.churchYear.art||state.churchYear.summaries)
);
}
async function loadCoreData(){
var inline=window.__OD_INLINE_DATA__;
if(inline){
var coreRes=await Promise.all([
inline.calendar?Promise.resolve(inline.calendar):decodeGzipBase64Json(inline.calendarGz).catch(function(){return null;}),
decodeGzipBase64Json(inline.churchYearGz).catch(function(){return null;})
]);
state.calendar=coreRes[0];
if(coreRes[1])state.churchYear=coreRes[1];
}else{
var prefix=baseUrl?baseUrl + '/':'';
var responses=await Promise.all([
fetchJsonWithTimeout(prefix + 'data/daily-calendar-core.json',12000,0).catch(function(){
return fetchJsonWithTimeout(prefix + 'data/daily-calendar.json',12000,1);
}),
fetchJsonWithTimeout(prefix + 'data/church-year-core.json',12000,0).catch(function(){
return fetchJsonWithTimeout(prefix + 'data/church-year-lectionary.json',12000,1).catch(function(){return null;});
})
]);
state.calendar=responses[0];
state.churchYear=responses[1];
}
if(!state.calendar||!state.calendar.lectionary||!state.calendar.psalms){
if(inline&&typeof DecompressionStream==='undefined'){
throw new Error('Este navegador iOS/Safari no soporta descompresi\u00f3n integrada (requiere iOS/iPadOS 16.4 o la versi\u00f3n web alojada).');
}
throw new Error('No se pudieron cargar los datos del calendario diario. Verifica tu conexi\u00f3n.');
}
syncCalendarDerivedFields();
syncChurchYearFlags();
}
var _calendarExtrasLoadP=null;
function ensureCalendarExtrasLoaded(){
if(!state.calendar)return Promise.resolve(null);
if(state.calendarExtrasLoaded||window.__OD_INLINE_DATA__){
return Promise.resolve(state.calendar);
}
if(_calendarExtrasLoadP)return _calendarExtrasLoadP;
var prefix=baseUrl?baseUrl + '/':'';
_calendarExtrasLoadP=fetchJsonWithTimeout(prefix + 'data/daily-calendar-extras.json',12000,0)
.catch(function(){
return fetchJsonWithTimeout(prefix + 'data/daily-calendar.json',12000,1);
})
.then(function(extras){
if(!extras||typeof extras!=='object'){
_calendarExtrasLoadP=null;
return state.calendar;
}
var merged=mergeObj(state.calendar,{
psalmsIndex:extras.psalmsIndex||state.calendar.psalmsIndex,
hymnMeta:extras.hymnMeta||state.calendar.hymnMeta,
hymnsIndex:Array.isArray(extras.hymnsIndex)?extras.hymnsIndex:state.calendar.hymnsIndex
});
state.calendar=merged;
syncCalendarDerivedFields();
return state.calendar;
})
.catch(function(){
_calendarExtrasLoadP=null;
return state.calendar;
});
return _calendarExtrasLoadP;
}
var _cyDetailsLoadP=null;
function ensureChurchYearDetailsLoaded(){
if(!state.churchYear)return Promise.resolve(null);
if(state.churchYearDetailsLoaded||window.__OD_INLINE_DATA__){
return Promise.resolve(state.churchYear);
}
if(_cyDetailsLoadP)return _cyDetailsLoadP;
var prefix=baseUrl?baseUrl + '/':'';
_cyDetailsLoadP=fetchJsonWithTimeout(prefix + 'data/church-year-details.json',12000,0)
.catch(function(){
return fetchJsonWithTimeout(prefix + 'data/church-year-lectionary.json',12000,1);
})
.then(function(details){
if(!details||typeof details!=='object'){
_cyDetailsLoadP=null;
return state.churchYear;
}
var merged=mergeObj(state.churchYear,{
bios:details.bios||state.churchYear.bios,
art:details.art||state.churchYear.art,
summaries:details.summaries||state.churchYear.summaries
});
state.churchYear=merged;
syncChurchYearFlags();
return state.churchYear;
})
.catch(function(){
_cyDetailsLoadP=null;
return state.churchYear;
});
return _cyDetailsLoadP;
}
var _psalterLoadP=null;
function ensurePsalterAndMusicLoaded(){
var hasMusic=Boolean(state.tonesXml&&Object.keys(state.tonesXml).length>0);
var hasPsalms=Boolean(state.psalterIndex&&Object.keys(state.psalterIndex).length>0);
if(hasMusic&&hasPsalms&&(!window.__OD_INLINE_DATA__||Object.keys(state.psalterDocs).length>0)){
return Promise.resolve();
}
if(_psalterLoadP)return _psalterLoadP;
var inline=window.__OD_INLINE_DATA__;
if(inline){
_psalterLoadP=Promise.all([
inline.psalterGz?decodeGzipBase64Json(inline.psalterGz).catch(function(){return null;}):Promise.resolve(null),
inline.musicGz?decodeGzipBase64Json(inline.musicGz).catch(function(){return null;}):Promise.resolve(null)
]).then(function(res){
if(res[0]){
state.psalterDocs=res[0];
if(!state.psalterIndex){
state.psalterIndex={};
Object.keys(res[0]).forEach(function(slug){
var d=res[0][slug];
var tuple=getPsalmSortTuple(slug);
state.psalterIndex[slug]={
t:d.t,m:d.m,a:!!d.a,n:tuple[0],v:tuple[1],inc:extractPsalmIncipit(d),at:d.a||''
};
});
}
}
if(res[1]){
state.tonesXml=res[1].tones||{};
state.antiphonsXml=res[1].antiphons||{};
}
if(!state.tonesXml||!Object.keys(state.tonesXml).length)_psalterLoadP=null;
}).catch(function(){
_psalterLoadP=null;
});
return _psalterLoadP;
}
var prefix=baseUrl?baseUrl + '/':'';
_psalterLoadP=Promise.all([
state.psalterIndex?Promise.resolve(state.psalterIndex):fetchJsonWithTimeout(prefix + 'data/psalms-index.json',12000,1).catch(function(){return null;}),
fetchJsonWithTimeout(prefix + 'data/music/tones.json',12000,1).catch(function(){return null;}),
fetchJsonWithTimeout(prefix + 'data/music/antiphons.json',12000,1).catch(function(){return null;})
]).then(function(res){
if(res[0])state.psalterIndex=res[0];
if(res[1])state.tonesXml=res[1];
if(res[2])state.antiphonsXml=res[2];
if(!res[1]||!res[2])_psalterLoadP=null;
}).catch(function(){
_psalterLoadP=null;
});
return _psalterLoadP;
}
var _hymnsInlineLoadP=null;
function fetchPerHymnJson(k){
var urls=[
(baseUrl?baseUrl + '/':'')+ 'data/hymns/' + encodeURIComponent(k)+ '.json',
'data/hymns/' + encodeURIComponent(k)+ '.json',
'oracion-diaria/dist/data/hymns/' + encodeURIComponent(k)+ '.json'
];
var seen={};
urls=urls.filter(function(u){if(seen[u])return false;seen[u]=true;return true;});
function attempt(i){
if(i>=urls.length)return Promise.resolve(null);
return fetchJsonWithTimeout(urls[i],10000,0)
.then(function(doc){
state.karaokeHymns[k]=doc;
return doc;
})
.catch(function(){return attempt(i + 1);});
}
return attempt(0);
}
function ensureDailyHymnLoaded(hymnNum){
var k=String(hymnNum||'');
if(!k)return Promise.resolve(null);
if(state.karaokeHymns[k])return Promise.resolve(state.karaokeHymns[k]);
var inline=window.__OD_INLINE_DATA__;
if(inline&&inline.hymnsGz){
if(!_hymnsInlineLoadP){
_hymnsInlineLoadP=decodeGzipBase64Json(inline.hymnsGz).then(function(map){
if(map&&typeof map==='object'){
Object.keys(map).forEach(function(hk){state.karaokeHymns[String(hk)]=map[hk];});
}else{
_hymnsInlineLoadP=null;
}
}).catch(function(){
_hymnsInlineLoadP=null;
});
}
return _hymnsInlineLoadP.then(function(){
return state.karaokeHymns[k]?state.karaokeHymns[k]:fetchPerHymnJson(k);
});
}
return fetchPerHymnJson(k);
}
var _devotEsLoadP=null;
var _devotEnLoadP=null;
function ensureDevotionalDataLoaded(useEn){
var inline=window.__OD_INLINE_DATA__;
var prefix=baseUrl?baseUrl + '/':'';
if(useEn){
if(state.catechismEn&&state.concordPlanEn)return Promise.resolve();
if(_devotEnLoadP)return _devotEnLoadP;
_devotEnLoadP=(inline
?Promise.all([
inline.catechismEnGz?decodeGzipBase64Json(inline.catechismEnGz).catch(function(){return null;}):Promise.resolve(null),
inline.concordPlanEnGz?decodeGzipBase64Json(inline.concordPlanEnGz).catch(function(){return null;}):Promise.resolve(null),
!state.catechism&&inline.catechismGz?decodeGzipBase64Json(inline.catechismGz).catch(function(){return null;}):Promise.resolve(state.catechism),
!state.concordPlan&&inline.concordPlanGz?decodeGzipBase64Json(inline.concordPlanGz).catch(function(){return null;}):Promise.resolve(state.concordPlan)
])
:Promise.all([
fetchJsonWithTimeout(prefix + 'data/catechism-en.json',12000,1).catch(function(){return null;}),
fetchJsonWithTimeout(prefix + 'data/concord-en/plan.json',12000,1).catch(function(){return null;}),
state.catechism?Promise.resolve(state.catechism):fetchJsonWithTimeout(prefix + 'data/catechism.json',12000,1).catch(function(){return null;}),
state.concordPlan?Promise.resolve(state.concordPlan):fetchJsonWithTimeout(prefix + 'data/concord/plan.json',12000,1).catch(function(){return null;})
])
).then(function(res){
if(res[0])state.catechismEn=res[0];
if(res[1])state.concordPlanEn=res[1];
if(res[2])state.catechism=res[2];
if(res[3])state.concordPlan=res[3];
if(!state.catechismEn||!state.concordPlanEn)_devotEnLoadP=null;
}).catch(function(){
_devotEnLoadP=null;
});
return _devotEnLoadP;
}
if(state.catechism&&state.concordPlan)return Promise.resolve();
if(_devotEsLoadP)return _devotEsLoadP;
_devotEsLoadP=(inline
?Promise.all([
inline.catechismGz?decodeGzipBase64Json(inline.catechismGz).catch(function(){return null;}):Promise.resolve(null),
inline.concordPlanGz?decodeGzipBase64Json(inline.concordPlanGz).catch(function(){return null;}):Promise.resolve(null)
])
:Promise.all([
fetchJsonWithTimeout(prefix + 'data/catechism.json',12000,1).catch(function(){return null;}),
fetchJsonWithTimeout(prefix + 'data/concord/plan.json',12000,1).catch(function(){return null;})
])
).then(function(res){
if(res[0])state.catechism=res[0];
if(res[1])state.concordPlan=res[1];
if(!state.catechism||!state.concordPlan)_devotEsLoadP=null;
}).catch(function(){
_devotEsLoadP=null;
});
return _devotEsLoadP;
}
var _prayersLoadP=null;
function ensurePrayersLoaded(){
if(state.prayerLib)return Promise.resolve(state.prayerLib);
if(_prayersLoadP)return _prayersLoadP;
var inline=window.__OD_INLINE_DATA__;
var prefix=baseUrl?baseUrl + '/':'';
_prayersLoadP=(inline&&inline.prayersGz
?decodeGzipBase64Json(inline.prayersGz).catch(function(){return null;})
:fetchJsonWithTimeout(prefix + 'data/prayers.json',12000,1).catch(function(){return null;})
).then(function(raw){
if(raw)state.prayerLib=expandPrayerLibrary(raw);
else _prayersLoadP=null;
return state.prayerLib;
}).catch(function(){
_prayersLoadP=null;
return null;
});
return _prayersLoadP;
}
function scheduleIdleHydration(){
var idleFn=(typeof window!=='undefined'&&window.requestIdleCallback)
?function(cb){window.requestIdleCallback(cb,{timeout:1800});}
:function(cb){setTimeout(cb,550);};
if(state.savedPrayerIds.length>0){
ensurePrayersLoaded().then(function(){renderPersonalPrayersSection();});
}
idleFn(function(){
if(!state.calendarExtrasLoaded){
ensureCalendarExtrasLoaded().then(function(){
if(!state.calendar)return;
var lect=resolveDailyLectionary(state.date,state.calendar);
var psInfo=resolveDailyPsalms(state.date,state.office,state.calendar);
computeDailyHymns(lect,psInfo);
renderDailySummary(lect,psInfo);
if(!state.hymnOpen)renderHymnSection();
if(!state.psalmOpen)renderPsalmSection(psInfo);
else if(state.pickerOpen)renderPsalmPicker();
});
}
if(!state.churchYearDetailsLoaded&&state.churchYear){
ensureChurchYearDetailsLoaded().then(function(){
renderCommemorationSection();
renderPersonalPrayersSection();
if(state.churchYearOpen)renderChurchYear(true);
});
}
ensureDevotionalDataLoaded(isEnglishTranslation(state.translation)).then(function(){
renderDevotionalReadings();
});
});
}
function prefetchTodayReadings(){
try{
if(typeof navigator!=='undefined'&&navigator.onLine===false)return;
if(!state.calendar)return;
var lect=resolveDailyLectionary(state.date,state.calendar);
if(!lect||!lect.entry)return;
var refs=[lect.entry.r1,lect.entry.r2];
for(var i=0;i<refs.length;i++){
if(refs[i])fetchPassageHtml(refs[i],state.translation,proxyUrl,apiKey).catch(function(){});
}
}catch(_){}
}
async function getConcordDayBlocks(dayNum,useEn){
var n=Math.max(1,Math.min(365,Number(dayNum)||1));
var isEn=Boolean(useEn);
var cache=isEn?state.concordDaysCacheEn:state.concordDaysCache;
if(cache[n])return cache[n];
var inline=window.__OD_INLINE_DATA__;
var gzKey=isEn?'concordDaysEnGz':'concordDaysGz';
var allKey=isEn?'concordAllDaysEn':'concordAllDays';
if(inline&&inline[gzKey]){
if(!state[allKey]){
state[allKey]=await decodeGzipBase64Json(inline[gzKey]);
}
var blks=state[allKey]&&state[allKey][n - 1]?state[allKey][n - 1]:[];
cache[n]=blks;
return blks;
}
var prefix=baseUrl?baseUrl + '/':'';
var pad=(n<10?'00':(n<100?'0':''))+ String(n);
var dir=isEn?'concord-en':'concord';
var fetched=await fetchJsonWithTimeout(prefix + 'data/' + dir + '/day-' + pad + '.json',10000,1);
cache[n]=fetched||[];
return cache[n];
}
async function getPsalmDoc(slug){
if(!slug)return null;
if(state.psalterDocs[slug])return state.psalterDocs[slug];
if(window.__OD_INLINE_DATA__&&window.__OD_INLINE_DATA__.psalterGz){
await ensurePsalterAndMusicLoaded();
if(state.psalterDocs[slug])return state.psalterDocs[slug];
}
var prefix=baseUrl?baseUrl + '/':'';
var doc=await fetchJsonWithTimeout(prefix + 'data/psalms/' + encodeURIComponent(slug)+ '.json',10000,1);
state.psalterDocs[slug]=doc;
return doc;
}
async function getMusicAssets(){
if(state.tonesXml&&state.antiphonsXml){
return{tones:state.tonesXml,antiphons:state.antiphonsXml};
}
await ensurePsalterAndMusicLoaded();
return{tones:state.tonesXml||{},antiphons:state.antiphonsXml||{}};
}
function bindScoreClicks(containerEl,parsed,noteMidiById){
var player=getPianoPlayer();
if(!player)return{noteEls:[],harmEls:[]};
var noteEls=Array.prototype.slice.call(containerEl.querySelectorAll('svg g.note'));
var harmEls=Array.prototype.slice.call(containerEl.querySelectorAll('svg g.harm'));
containerEl._odScoreData={parsed:parsed,noteMidiById:noteMidiById,noteEls:noteEls,harmEls:harmEls};
if(!containerEl._odScoreDelegated){
containerEl._odScoreDelegated=true;
containerEl.addEventListener('click',function(e){
var sd=containerEl._odScoreData;
if(!sd)return;
var nEl=closestEl(e.target,'g.note');
if(nEl){
e.stopPropagation();
warmupPianoOnce();
var nIdx=sd.noteEls.indexOf(nEl);
var attrMidi=nEl.getAttribute?nEl.getAttribute('data-midi'):null;
var fromVerovio=nEl.id&&sd.noteMidiById?sd.noteMidiById[nEl.id]:null;
var fromXml=(nIdx>=0&&sd.parsed&&sd.parsed.notes)?sd.parsed.notes[nIdx]:null;
var midi=(attrMidi!=null&&attrMidi!==''&&isFinite(Number(attrMidi)))?Number(attrMidi)
:((fromVerovio&&isFinite(fromVerovio.pitch))?fromVerovio.pitch:(fromXml?fromXml.midi:null));
if(midi!=null){
player.playNote(midi,0.78,0.85);
nEl.classList.add('od-note-playing','is-playing');
clearTimeout(nEl._odFlashTimer);
nEl._odFlashTimer=setTimeout(function(){
nEl.classList.remove('od-note-playing','is-playing');
},460);
}
return;
}
var hEl=closestEl(e.target,'g.harm');
if(hEl){
e.stopPropagation();
warmupPianoOnce();
var hIdx=sd.harmEls.indexOf(hEl);
var harm=(hIdx>=0&&sd.parsed&&sd.parsed.harmonies)?sd.parsed.harmonies[hIdx]:null;
if(harm&&harm.midiNotes&&harm.midiNotes.length){
player.playChord(harm.midiNotes,1.45,0.64,24);
hEl.classList.add('od-harm-playing');
clearTimeout(hEl._odFlashTimer);
hEl._odFlashTimer=setTimeout(function(){hEl.classList.remove('od-harm-playing');},900);
}
}
});
}
return{noteEls:noteEls,harmEls:harmEls};
}
function bindInteractiveScore(containerEl,xml,cacheKey,noteMidiById,opts){
var player=getPianoPlayer();
if(!player)return;
var parsed=verovioState.parsedScoreCache[cacheKey];
if(!parsed){
parsed=player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[cacheKey]=parsed;
}
var bound=bindScoreClicks(containerEl,parsed,noteMidiById);
var noteEls=bound.noteEls;
var harmEls=bound.harmEls;
var isAntiphon=Boolean(opts&&opts.isAntiphon);
var playBtn=containerEl.querySelector('.od-mp-play');
var chordsChk=containerEl.querySelector('.od-mp-chords-chk');
function clearAllHighlights(){
var playingBtns=root.querySelectorAll('.od-mp-play.is-playing');
for(var b=0;b<playingBtns.length;b++){
playingBtns[b].classList.remove('is-playing');
playingBtns[b].textContent='\u25b6 Escuchar';
}
var activeNotes=root.querySelectorAll('.od-note-playing');
for(var ni=0;ni<activeNotes.length;ni++)activeNotes[ni].classList.remove('od-note-playing');
var activeHarms=root.querySelectorAll('.od-harm-playing');
for(var hi=0;hi<activeHarms.length;hi++)activeHarms[hi].classList.remove('od-harm-playing');
}
if(playBtn&&parsed&&parsed.notes&&parsed.notes.length){
playBtn.addEventListener('click',function(){
stopHmPlayback(true);
state.activeDockFocus='psalm';
syncAllDocksVisibility();
warmupPianoOnce();
if(playBtn.classList.contains('is-playing')){
player.stopScore();
return;
}
player.stopScore();
if(isAntiphon){
stopAntiphonHold(true);
resetAntiphonCursor();
}
clearAllHighlights();
playBtn.classList.add('is-playing');
playBtn.textContent='\u25a0 Detener';
var antFactor=isAntiphon?(state.chantTempo==='slow'?0.88:(state.chantTempo==='brisk'?1.12:1)):1;
player.playScore(parsed,{
includeChords:chordsChk?chordsChk.checked:true,
tempoFactor:antFactor,
onStart:function(totalMs,timingInfo){
if(isAntiphon&&timingInfo){
startAntiphonBallLoop(parsed,timingInfo);
}
},
onNoteStart:function(idx){
if(!isAntiphon&&noteEls[idx])noteEls[idx].classList.add('od-note-playing');
},
onNoteEnd:function(idx){
if(!isAntiphon&&noteEls[idx])noteEls[idx].classList.remove('od-note-playing');
},
onHarmStart:function(idx){
if(harmEls[idx])harmEls[idx].classList.add('od-harm-playing');
},
onHarmEnd:function(idx){
if(harmEls[idx])harmEls[idx].classList.remove('od-harm-playing');
},
onStop:function(){
if(isAntiphon)stopAntiphonBallLoop(true);
clearAllHighlights();
}
});
});
}
}
var scoreRenderToken=0;
async function mountScores(slots){
var player=getPianoPlayer();
if(player)player.stopScore();
stopAntiphonBallLoop(false);
chantState.inlineAntBallRig=null;
if(!slots.length||!state.showMusic)return;
var myToken=++scoreRenderToken;
try{
var barHtml=player?(
'<div class="od-music-player-bar">' +
'<button type="button" class="od-mp-btn od-mp-play">\u25b6 Escuchar</button>' +
'<label class="od-mp-chords-lbl" title="Incluir acompa\u00f1amiento de acordes">' +
'<input type="checkbox" class="od-mp-chords-chk" checked>' +
'<span>Acordes</span>' +
'</label>' +
'<span class="od-mp-hint">Toca cualquier nota o acorde</span>' +
'</div>'
):'';
var results=await Promise.all([
ensureVerovio(),
getMusicAssets()
]);
if(myToken!==scoreRenderToken)return;
var tk=results[0];
var assets=results[1];
for(var i=0;i<slots.length;i++){
var slot=slots[i];
var el=document.getElementById(slot.domId);
if(!el)continue;
var xml=slot.kind==='tone'?assets.tones[slot.key]:assets.antiphons[slot.key];
if(!xml){
el.innerHTML='';
continue;
}
var rendered=renderMusicXmlToSvg(tk,slot.key,xml,el.clientWidth||620);
var svgOut=rendered.svgHtml;
var midiMap=rendered.noteMidiById;
if(slot.kind==='tone'&&slot.key===chantState.modeKey){
chantState.toneSvgHtml=svgOut;
chantState.toneSvgModeKey=slot.key;
}
el.innerHTML=barHtml + '<div class="od-score-svg">' + svgOut + '</div>';
var antRig=null;
if(slot.kind==='antiphon'&&player){
var antParsed=verovioState.parsedScoreCache[slot.key];
if(!antParsed){
antParsed=player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[slot.key]=antParsed;
}
var svgWrap=el.querySelector('.od-score-svg');
if(svgWrap&&antParsed&&antParsed.notes&&antParsed.notes.length){
antRig=enhanceAntiphonScoreWithBall(svgWrap,antParsed,'inline',false);
chantState.inlineAntBallRig=antRig;
}
}
if(player){
bindInteractiveScore(el,xml,slot.key,midiMap,{
isAntiphon:slot.kind==='antiphon',
rig:antRig
});
}
}
}catch(_){
if(myToken!==scoreRenderToken)return;
for(var j=0;j<slots.length;j++){
var elErr=document.getElementById(slots[j].domId);
if(elErr&&elErr.innerHTML.indexOf('<svg')===-1){
elErr.innerHTML='<div class="od-score-loading">Partitura no disponible sin conexi\u00f3n.</div>';
}
}
}
}
function getToneScoreHosts(domId){
var hosts=[];
if(domId&&domId!=='dock-tone'){
var el=document.getElementById(domId);
if(el)hosts.push(el);
}else if(!domId){
hosts.push(root);
}
return hosts;
}
function clearScoreHighlights(domId){
var hosts=getToneScoreHosts(domId);
for(var h=0;h<hosts.length;h++){
var ns=hosts[h].querySelectorAll('.od-note-playing');
for(var i=0;i<ns.length;i++)ns[i].classList.remove('od-note-playing');
var hs=hosts[h].querySelectorAll('.od-harm-playing');
for(var j=0;j<hs.length;j++)hs[j].classList.remove('od-harm-playing');
}
}
function setScoreHighlight(domId,kind,idx,active){
if(idx==null||idx<0||!domId)return;
var hosts=getToneScoreHosts(domId);
var sel=kind==='note'?'svg g.note':'svg g.harm';
var cls=kind==='note'?'od-note-playing':'od-harm-playing';
for(var h=0;h<hosts.length;h++){
var list=hosts[h].querySelectorAll(sel);
if(list[idx])list[idx].classList.toggle(cls,Boolean(active));
}
}
function scrollElementAboveDock(el,dockEl,isMinimized,forceScroll){
if(!el||typeof el.getBoundingClientRect!=='function'||typeof window==='undefined')return;
var rect=el.getBoundingClientRect();
if(rect.width===0&&rect.height===0)return;
var vh=window.innerHeight||800;
var vw=window.innerWidth||1024;
var isMob=vw<=680;
var dockVisible=Boolean(dockEl&&dockEl.classList&&dockEl.classList.contains('is-visible'));
var dockH=dockVisible
?(isMinimized?Math.max(44,dockEl.offsetHeight||48):Math.max(isMob?170:190,dockEl.offsetHeight||(isMob?230:250)))
:0;
var topSafe=isMob?64:84;
var bottomSafe=Math.max(topSafe + 72,vh - dockH - 14);
var visibleBand=Math.max(72,bottomSafe - topSafe);
var anchorY=topSafe + Math.min(isMob?34:76,Math.round(visibleBand*0.22));
var outOfView=rect.top<topSafe + 4||rect.bottom>bottomSafe;
if(forceScroll||outOfView){
var curY=window.scrollY!=null?window.scrollY:(window.pageYOffset||0);
var targetY=Math.max(0,Math.round(curY + rect.top - anchorY));
if(Math.abs(targetY - curY)>=12){
try{
window.scrollTo({top:targetY,behavior:'smooth'});
}catch(_){
window.scrollTo(0,targetY);
}
}
}
}
function scrollLineIntoComfortZone(lineEl,forceScroll){
scrollElementAboveDock(lineEl,els.chantDock,Boolean(chantState.dockMinimized),Boolean(forceScroll));
}
function scrollHymnLineIntoComfortZone(lineEl,forceScroll){
scrollElementAboveDock(lineEl,els.hymnDock,Boolean(hmState.dockMinimized),Boolean(forceScroll));
}
function updateHalfLineVisuals(){
var lines=els.psalmSection.querySelectorAll('[data-od-step]');
for(var i=0;i<lines.length;i++){
lines[i].classList.remove('is-step-ready','is-holding','is-releasing','is-antiphon-playing');
}
var phraseBar=els.chantDock?els.chantDock.querySelector('[data-od="dock-phrase"]'):null;
if(phraseBar){
phraseBar.classList.remove('is-holding','is-releasing','is-antiphon-playing');
}
if(!state.instrumentMode||!chantState.steps.length)return;
var activeEl=els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
if(activeEl){
if(chantState.phase==='holding')activeEl.classList.add('is-holding');
else if(chantState.phase==='releasing')activeEl.classList.add('is-releasing');
else if(chantState.phase==='antiphon-playing')activeEl.classList.add('is-antiphon-playing');
else if(chantState.phase==='idle')activeEl.classList.add('is-step-ready');
}
if(phraseBar){
if(chantState.phase==='holding')phraseBar.classList.add('is-holding');
else if(chantState.phase==='releasing')phraseBar.classList.add('is-releasing');
else if(chantState.phase==='antiphon-playing')phraseBar.classList.add('is-antiphon-playing');
}
}
function isAntiphonLocked(){
return Boolean(chantState.antHolding);
}
function stopAntiphonProgress(){
if(chantState.antProgRaf!=null&&typeof cancelAnimationFrame==='function'){
cancelAnimationFrame(chantState.antProgRaf);
}
chantState.antProgRaf=null;
}
function prefersReducedMotion(){
try{
return Boolean(typeof window!=='undefined'&&window.matchMedia&&window.matchMedia('(prefers-reduced-motion: reduce)').matches);
}catch(_){
return false;
}
}
var CHANT_HAPTICS={
pressIn:14,
popOut:9
};
function triggerChantHaptic(pattern){
try{
if(typeof navigator!=='undefined'&&typeof navigator.vibrate==='function'){
navigator.vibrate(pattern);
}
}catch(_){}
}
function stopBellowsAnim(){
if(chantState.bellowsRaf!=null&&typeof cancelAnimationFrame==='function'){
cancelAnimationFrame(chantState.bellowsRaf);
}
chantState.bellowsRaf=null;
}
function getCantorBarText(isDone,isAntStep){
var isTap=state.chantInputMode==='tap';
if(isDone)return '\u21BA  REINICIAR SALMO';
if(isAntStep){
if(chantState.antHolding||chantState.phase==='antiphon-playing'){
return '\u2720  CANTANDO ANT\u00CDFONA\u2026';
}
return isTap?'\u2720  TOCAR PARA CANTAR ANT\u00CDFONA':'\u2720  MANTENER PARA CANTAR ANT\u00CDFONA';
}
if(chantState.phase==='holding'){
return isTap?'\u2720  RECITANDO \u00B7 TOCAR EN CADENCIA':'\u2720  RECITANDO \u00B7 SOLTAR EN CADENCIA';
}
if(chantState.phase==='releasing'){
return '\u2720  CADENCIA\u2026';
}
return isTap?'\u2720  TOCAR PARA RECITAR':'\u2720  MANTENER PARA RECITAR';
}
function getOrbAriaLabel(isDone,isAntStep){
if(isDone)return 'Repetir Salmo desde el inicio';
if(isAntStep){
if(chantState.antHolding){
return state.chantInputMode==='tap'
?'Cantando ant\u00edfona; tocar para pausar'
:'Cantando ant\u00edfona; soltar para pausar';
}
return state.chantInputMode==='tap'
?'Tocar para cantar la ant\u00edfona (o barra espaciadora)'
:'Mantener presionado para cantar la ant\u00edfona (o barra espaciadora)';
}
if(chantState.phase==='holding'){
return state.chantInputMode==='tap'
?'Recitando; tocar para escuchar la cadencia'
:'Recitando; soltar para escuchar la cadencia';
}
if(chantState.phase==='releasing')return 'Resolviendo cadencia';
return state.chantInputMode==='tap'
?'Tocar para recitar (o barra espaciadora)'
:'Mantener para recitar y soltar en la cadencia';
}
var DIATONIC_IDX={C:0,D:1,E:2,F:3,G:4,A:5,B:6};
var SVG_NS='http://www.w3.org/2000/svg';
function noteDiatonicPos(step,octave,midi){
var s=step?DIATONIC_IDX[String(step).toUpperCase()]:null;
if(s!=null&&Number.isFinite(Number(octave)))return Number(octave)*7 + s;
return Math.round((Number(midi||69)- 12)*(7 / 12));
}
var TREBLE_CLEF_PATH_D='M441 -245c-23 -4 -48 -6 -76 -6c-59 0 -102 7 -130 20c-88 42 -150 93 -187 154c-26 44 -43 103 -48 176c0 6 -1 13 -1 19c0 54 15 111 45 170c29 57 65 106 110 148s96 85 153 127c-3 16 -8 46 -13 92c-4 43 -5 73 -5 89c0 117 16 172 69 257c34 54 64 82 89 82 c21 0 43 -30 69 -92s39 -115 41 -159v-15c0 -109 -21 -162 -67 -241c-13 -20 -63 -90 -98 -118c-13 -9 -25 -19 -37 -29l31 -181c8 1 18 2 28 2c58 0 102 -12 133 -35c59 -43 92 -104 98 -184c1 -7 1 -15 1 -22c0 -123 -87 -209 -181 -248c8 -57 17 -110 25 -162 c5 -31 6 -58 6 -80c0 -30 -5 -53 -14 -70c-35 -64 -88 -99 -158 -103c-5 0 -11 -1 -16 -1c-37 0 -72 10 -108 27c-50 24 -77 59 -80 105v11c0 29 7 55 20 76c18 28 45 42 79 44h6c49 0 93 -42 97 -87v-9c0 -51 -34 -86 -105 -106c17 -24 51 -36 102 -36c62 0 116 43 140 85 c9 16 13 41 13 74c0 20 -1 42 -5 67c-8 53 -18 106 -26 159zM461 939c-95 0 -135 -175 -135 -286c0 -24 2 -48 5 -71c50 39 92 82 127 128c40 53 60 100 60 140v8c-4 53 -22 81 -55 81h-2zM406 119l54 -326c73 25 110 78 110 161c0 7 0 15 -1 23c-7 95 -57 142 -151 142h-12 zM382 117c-72 -2 -128 -47 -128 -120v-7c2 -46 43 -99 75 -115c-3 -2 -7 -5 -10 -10c-70 33 -116 88 -123 172v11c0 68 44 126 88 159c23 17 49 29 78 36l-29 170c-21 -13 -52 -37 -92 -73c-50 -44 -86 -84 -109 -119c-45 -69 -67 -130 -67 -182v-13c5 -68 35 -127 93 -176 s125 -73 203 -73c25 0 50 3 75 9c-19 111 -36 221 -54 331z';
var TREBLE_CLEF_SVG=
'<svg class="od-staff-clef" viewBox="0 0 28 62" aria-hidden="true">' +
'<path d="' + TREBLE_CLEF_PATH_D + '" fill="currentColor" transform="translate(5.5, 30) scale(0.024, -0.024)"/>' +
'</svg>';
function notePitchToY(step,octave,midi){
var dp=noteDiatonicPos(step,octave,midi);
var y=24 -(dp - 34)*3;
return Math.max(6,Math.min(54,y));
}
function getLedgerYs(dp){
var ys=[];
if(dp<=28){
for(var ld=28;ld>=dp;ld -=2)ys.push(24 -(ld - 34)*3);
}else if(dp>=40){
for(var lu=40;lu<=dp;lu +=2)ys.push(24 -(lu - 34)*3);
}
return ys;
}
function buildNeumePath(cx,cy,hw,hh){
var tilt=0.65;
var bow=hh*0.28;
var xL=(cx - hw).toFixed(1),xR=(cx + hw).toFixed(1);
var yTL=(cy - hh + tilt).toFixed(1),yTR=(cy - hh - tilt).toFixed(1);
var yBR=(cy + hh - tilt).toFixed(1),yBL=(cy + hh + tilt).toFixed(1);
var yTC=(cy - hh + bow).toFixed(1),yBC=(cy + hh - bow).toFixed(1);
var xC=cx.toFixed(1);
return 'M ' + xL + ' ' + yTL +
' Q ' + xC + ' ' + yTC + ', ' + xR + ' ' + yTR +
' L ' + xR + ' ' + yBR +
' Q ' + xC + ' ' + yBC + ', ' + xL + ' ' + yBL + ' Z';
}
function buildNoteStageMarkup(){
return '<div class="od-chant-note-stage" data-od="dock-note-stage" aria-hidden="true">' +
'<div class="od-staff-lines">' +
'<span style="top:12px"></span><span style="top:18px"></span><span style="top:24px"></span><span style="top:30px"></span><span style="top:36px"></span>' +
'</div>' +
TREBLE_CLEF_SVG +
'<svg class="od-note-ribbon-svg" viewBox="0 0 300 62" preserveAspectRatio="xMidYMid meet">' +
'<g class="od-note-ghost-layer" data-od="note-ghost"></g>' +
'<g class="od-note-live-layer" data-od="note-live"></g>' +
'</svg>' +
'</div>';
}
function updateGhostCueNote(){
if(!els.chantDock)return;
var layer=els.chantDock.querySelector('[data-od="note-ghost"]');
if(!layer)return;
clearSvgChildren(layer);
var total=chantState.steps.length;
var isDone=chantState.phase==='done'||chantState.stepIdx>=total;
if(isDone||!total||!chantState.toneMeasures||!chantState.toneMeasures.length){
return;
}
var curStep=chantState.steps[Math.min(chantState.stepIdx,total - 1)];
if(curStep&&curStep.kind==='antiphon'){
var firstAntNote=chantState.antParsed&&chantState.antParsed.notes&&chantState.antParsed.notes[0];
if(!firstAntNote)return;
var antDp=noteDiatonicPos(firstAntNote.step,firstAntNote.octave,firstAntNote.midi);
var antY=notePitchToY(firstAntNote.step,firstAntNote.octave,firstAntNote.midi);
var antLedgers=getLedgerYs(antDp);
for(var ai=0;ai<antLedgers.length;ai++){
layer.appendChild(createSvgEl('line',{class:'od-note-ghost-ledger',x1:'57',y1:antLedgers[ai],x2:'79',y2:antLedgers[ai]}));
}
layer.appendChild(createSvgEl('path',{class:'od-note-ghost',d:buildNeumePath(68,antY,5.4,3.7)}));
return;
}
var m=chantState.toneMeasures[curStep.measureIdx % chantState.toneMeasures.length];
if(!m||!m.hold)return;
var dp=noteDiatonicPos(m.hold.step,m.hold.octave,m.hold.midi);
var y=notePitchToY(m.hold.step,m.hold.octave,m.hold.midi);
var ledgers=getLedgerYs(dp);
for(var li=0;li<ledgers.length;li++){
layer.appendChild(createSvgEl('line',{class:'od-note-ghost-ledger',x1:'63',y1:ledgers[li],x2:'85',y2:ledgers[li]}));
}
layer.appendChild(createSvgEl('line',{class:'od-note-ghost-bar',x1:'65.5',y1:(y - 5.5).toFixed(1),x2:'65.5',y2:(y + 5.5).toFixed(1)}));
layer.appendChild(createSvgEl('line',{class:'od-note-ghost-bar',x1:'82.5',y1:(y - 5.5).toFixed(1),x2:'82.5',y2:(y + 5.5).toFixed(1)}));
layer.appendChild(createSvgEl('path',{class:'od-note-ghost',d:buildNeumePath(74,y,6.0,3.9)}));
}
function removeSvgElAfterFade(el){
el.classList.remove('is-sounding');
el.classList.add('is-fading');
setTimeout(function(){
if(el&&el.parentNode)el.parentNode.removeChild(el);
},540);
}
function fadeLiveChantNote(noteIndex,isHoldOnly){
if(!els.chantDock)return;
var layer=els.chantDock.querySelector('[data-od="note-live"]');
if(!layer)return;
var items=layer.querySelectorAll('.od-live-note');
for(var i=0;i<items.length;i++){
var it=items[i];
if(isHoldOnly&&!it.classList.contains('is-hold'))continue;
if(!isHoldOnly&&noteIndex!=null&&it.getAttribute('data-note-id')!==String(noteIndex))continue;
if(!it.classList.contains('is-fading'))removeSvgElAfterFade(it);
}
}
function clearLiveChantNotes(immediate){
if(!els.chantDock)return;
var layer=els.chantDock.querySelector('[data-od="note-live"]');
if(!layer)return;
if(immediate){
clearSvgChildren(layer);
return;
}
var items=layer.querySelectorAll('.od-live-note');
for(var i=0;i<items.length;i++){
if(!items[i].classList.contains('is-fading'))removeSvgElAfterFade(items[i]);
}
}
function showLiveChantNote(noteIndex,noteInfo){
if(!els.chantDock||!noteInfo)return;
var layer=els.chantDock.querySelector('[data-od="note-live"]');
if(!layer||typeof document.createElementNS!=='function')return;
var isHold=Boolean(noteInfo.isHold);
if(isHold){
fadeLiveChantNote(null,true);
}
var noteType=isHold?'whole':(noteInfo.noteType||'quarter');
var isWhole=noteType==='whole';
var isHalf=noteType==='half';
var isEighth=noteType==='eighth'||noteType==='16th';
var dp=noteDiatonicPos(noteInfo.step,noteInfo.octave,noteInfo.midi);
var y=notePitchToY(noteInfo.step,noteInfo.octave,noteInfo.midi);
var x=74;
if(noteInfo.isAntiphon){
var slot=(Number(noteInfo.noteIdx)||0)% 8;
x=68 +(slot / 7)*184;
}else if(!isHold){
var cnt=Math.max(1,Number(noteInfo.relCount)||1);
var rIdx=Math.max(0,Math.min(cnt - 1,Number(noteInfo.relIdx)||0));
x=cnt===1?202:(152 +(rIdx /(cnt - 1))*96);
}
var g=document.createElementNS(SVG_NS,'g');
g.setAttribute('class','od-live-note ' +(isHold?'is-hold':'is-cadence'));
if(noteIndex!=null)g.setAttribute('data-note-id',String(noteIndex));
g.style.transformOrigin=x.toFixed(1)+ 'px ' + y.toFixed(1)+ 'px';
var halo=document.createElementNS(SVG_NS,'circle');
halo.setAttribute('class','od-live-halo');
halo.setAttribute('cx',x.toFixed(1));
halo.setAttribute('cy',y.toFixed(1));
halo.setAttribute('r',isHold?'15.5':'13.5');
g.appendChild(halo);
var ledYs=getLedgerYs(dp);
for(var li=0;li<ledYs.length;li++){
var ledger=document.createElementNS(SVG_NS,'line');
ledger.setAttribute('class','od-live-ledger');
ledger.setAttribute('x1',(x - 11).toFixed(1));
ledger.setAttribute('y1',String(ledYs[li]));
ledger.setAttribute('x2',(x + 11).toFixed(1));
ledger.setAttribute('y2',String(ledYs[li]));
g.appendChild(ledger);
}
var alter=Number(noteInfo.alter)||0;
if(alter!==0){
var acc=document.createElementNS(SVG_NS,'text');
acc.setAttribute('class','od-live-acc');
acc.setAttribute('x',(x - 14.5).toFixed(1));
acc.setAttribute('y',(y + 4).toFixed(1));
acc.textContent=alter>0?'\u266f':'\u266d';
g.appendChild(acc);
}
var hw=isWhole?(isHold?6.6:5.8):(isHalf?5.4:(isEighth?5.1:5.3));
var hh=isWhole?(isHold?4.3:3.8):(isEighth?3.6:3.7);
if(isWhole){
var bxL=(x - hw - 2.3).toFixed(1);
var bxR=(x + hw + 2.3).toFixed(1);
var by1=(y - hh - 2.2).toFixed(1);
var by2=(y + hh + 2.2).toFixed(1);
[bxL,bxR].forEach(function(bx){
var bar=document.createElementNS(SVG_NS,'line');
bar.setAttribute('class','od-neume-bar');
bar.setAttribute('x1',bx);
bar.setAttribute('y1',by1);
bar.setAttribute('x2',bx);
bar.setAttribute('y2',by2);
g.appendChild(bar);
});
}
var head=document.createElementNS(SVG_NS,'path');
head.setAttribute('d',buildNeumePath(x,y,hw,hh));
if(isWhole){
head.setAttribute('class','od-live-head-hold');
}else if(isHalf){
head.setAttribute('class','od-live-head-half');
}else{
head.setAttribute('class','od-live-head');
}
g.appendChild(head);
if(!isHold&&!isWhole){
var stemDown=y<=24;
var sx=stemDown?(x - hw + 0.6):(x + hw - 0.6);
var sy2=stemDown?Math.min(58,y + 20):Math.max(4,y - 20);
var stem=document.createElementNS(SVG_NS,'line');
stem.setAttribute('class','od-live-stem');
stem.setAttribute('x1',sx.toFixed(1));
stem.setAttribute('y1',y.toFixed(1));
stem.setAttribute('x2',sx.toFixed(1));
stem.setAttribute('y2',sy2.toFixed(1));
g.appendChild(stem);
if(isEighth){
var flag=document.createElementNS(SVG_NS,'path');
flag.setAttribute('class','od-live-flag');
flag.setAttribute(
'd',
stemDown
?('M ' + sx.toFixed(1)+ ' ' + sy2.toFixed(1)+ ' C ' +(sx + 5.5).toFixed(1)+ ' ' +(sy2 - 3.5).toFixed(1)+ ', ' +(sx + 6.5).toFixed(1)+ ' ' +(sy2 - 9.5).toFixed(1)+ ', ' +(sx + 2.5).toFixed(1)+ ' ' +(sy2 - 13.5).toFixed(1))
:('M ' + sx.toFixed(1)+ ' ' + sy2.toFixed(1)+ ' C ' +(sx + 5.5).toFixed(1)+ ' ' +(sy2 + 3.5).toFixed(1)+ ', ' +(sx + 6.5).toFixed(1)+ ' ' +(sy2 + 9.5).toFixed(1)+ ', ' +(sx + 2.5).toFixed(1)+ ' ' +(sy2 + 13.5).toFixed(1))
);
g.appendChild(flag);
}
}
layer.appendChild(g);
if(typeof requestAnimationFrame==='function'){
requestAnimationFrame(function(){
g.classList.add('is-sounding');
});
}else{
g.classList.add('is-sounding');
}
}
function enhanceAntiphonScoreWithBall(containerEl,parsed,uidPrefix,isSingleLine){
if(!containerEl||!parsed||!parsed.notes||!parsed.notes.length)return null;
var outerSvg=containerEl.querySelector('svg');
if(!outerSvg)return null;
var coordSvg=outerSvg.querySelector('svg.definition-scale')||outerSvg;
var staffNodes=coordSvg.querySelectorAll('g.staff > path');
var barNodes=coordSvg.querySelectorAll('g.barLine > path');
var harmNodes=coordSvg.querySelectorAll('g.harm');
var sysEls=Array.prototype.slice.call(coordSvg.querySelectorAll('g.system'));
var staffEls=Array.prototype.slice.call(coordSvg.querySelectorAll('g.staff'));
var noteEls=Array.prototype.slice.call(coordSvg.querySelectorAll('g.note'));
var staffTopByIdx=staffEls.map(function(stEl){
try{return stEl.getBBox().y;}catch(_){return 900;}
});
var measured=noteEls.map(function(nEl,idx){
var nh=nEl.querySelector('g.notehead')||nEl;
var rec=parsed.notes[idx];
var stEl=closestEl(nEl,'g.staff');
var staffIdx=stEl?Math.max(0,staffEls.indexOf(stEl)):0;
var sysEl=closestEl(nEl,'g.system');
var systemIdx=sysEl?Math.max(0,sysEls.indexOf(sysEl)):0;
var staffTopY=staffTopByIdx[staffIdx]!=null?staffTopByIdx[staffIdx]:900;
try{
var bb=nh.getBBox();
if(!bb||(bb.width===0&&bb.height===0))return{nh:nh,nEl:nEl,rec:rec,ok:false,staffTopY:staffTopY,systemIdx:systemIdx};
return{nh:nh,nEl:nEl,rec:rec,ok:true,x:bb.x,y:bb.y,w:bb.width,h:bb.height,staffTopY:staffTopY,systemIdx:systemIdx};
}catch(_){
return{nh:nh,nEl:nEl,rec:rec,ok:false,staffTopY:staffTopY,systemIdx:systemIdx};
}
});
for(var si=0;si<staffNodes.length;si++)staffNodes[si].classList.add('sl-ant-staff-line');
for(var bi=0;bi<barNodes.length;bi++)barNodes[bi].classList.add('sl-ant-bar-line');
var harmOffset=isSingleLine?-340:-210;
for(var hi=0;hi<harmNodes.length;hi++)harmNodes[hi].setAttribute('transform','translate(0, ' + harmOffset + ')');
var vbX=0,vbW=1000;
var vbAttr=coordSvg.getAttribute('viewBox');
if(vbAttr){
var nums=vbAttr.trim().split(/[\s,]+/).map(Number);
if(nums.length===4&&nums.every(isFinite)){
var extraTop=isSingleLine?480:360;
vbX=nums[0];
vbW=nums[2];
coordSvg.setAttribute('viewBox',nums[0]+ ' ' +(nums[1]- extraTop)+ ' ' + nums[2]+ ' ' +(nums[3]+ extraTop));
var hAttr=outerSvg.getAttribute('height');
if(hAttr&&hAttr.slice(-2)==='px'){
var oldH=parseFloat(hAttr);
if(oldH>0)outerSvg.setAttribute('height',Math.round(oldH*((nums[3]+ extraTop)/ nums[3]))+ 'px');
}
}
}
var ballCoords=measured.map(function(m){
if(!m.ok)return{cx:500,restY:m.staffTopY - 140,nhCy:m.staffTopY,systemIdx:m.systemIdx};
var cx=m.x + m.w*0.5;
var nhCy=m.y + m.h*0.5;
var isHollow=Boolean(m.rec&&(m.rec.noteType==='whole'||m.rec.noteType==='half'));
if(m.nh!==m.nEl){
var rx=Math.max(105,m.w*0.46);
var ry=Math.max(76,m.h*0.38);
var ell=document.createElementNS(SVG_NS,'ellipse');
ell.setAttribute('cx',cx.toFixed(1));
ell.setAttribute('cy',nhCy.toFixed(1));
ell.setAttribute('rx',rx.toFixed(1));
ell.setAttribute('ry',ry.toFixed(1));
ell.setAttribute('transform','rotate(-18 ' + cx.toFixed(1)+ ' ' + nhCy.toFixed(1)+ ')');
if(isHollow){
ell.setAttribute('fill','none');
ell.setAttribute('stroke','currentColor');
ell.setAttribute('stroke-width','34');
ell.setAttribute('class','kp-neume-head is-hollow');
}else{
ell.setAttribute('fill','currentColor');
ell.setAttribute('class','kp-neume-head');
}
m.nh.textContent='';
m.nh.appendChild(ell);
}
var restY=isSingleLine
?Math.min(m.staffTopY - 145,m.y - 170)
:Math.min(m.staffTopY - 110,m.y - 135);
return{cx:cx,restY:restY,nhCy:nhCy,systemIdx:m.systemIdx};
});
var layer=document.createElementNS(SVG_NS,'g');
layer.setAttribute('class','sl-ball-layer');
layer.style.pointerEvents='none';
var flightArc=document.createElementNS(SVG_NS,'path');
flightArc.setAttribute('fill','none');
flightArc.setAttribute('stroke','rgba(179, 16, 56, 0.30)');
flightArc.setAttribute('stroke-width','16');
flightArc.setAttribute('stroke-dasharray','34 28');
flightArc.setAttribute('stroke-linecap','round');
layer.appendChild(flightArc);
var guideLine=document.createElementNS(SVG_NS,'line');
guideLine.setAttribute('stroke','rgba(179, 16, 56, 0.42)');
guideLine.setAttribute('stroke-width','16');
guideLine.setAttribute('stroke-dasharray','38 28');
guideLine.setAttribute('stroke-linecap','round');
layer.appendChild(guideLine);
var ballOrb=document.createElementNS(SVG_NS,'g');
ballOrb.appendChild(createSvgEl('path',{d:'M -85 -70 L 85 -70 L 0 55 Z',fill:'#b31038'}));
ballOrb.appendChild(createSvgEl('rect',{x:'-85',y:'-102',width:'170',height:'18',fill:'#231f20'}));
layer.appendChild(ballOrb);
coordSvg.appendChild(layer);
outerSvg.setAttribute('data-hl-mode','hl');
var rig={
parsed:parsed,
noteEls:noteEls,
ballCoords:ballCoords,
ballOrb:ballOrb,
guideLine:guideLine,
flightArc:flightArc,
vbX:vbX,
vbW:vbW,
isSingleLine:Boolean(isSingleLine),
scrollHost:isSingleLine?containerEl:null
};
positionAntiphonBall(rig,0,false);
return rig;
}
function positionAntiphonBall(rig,cursorBeat,isPlaying,nextNotePtr){
if(!rig||!rig.ballCoords.length||!rig.ballOrb||!rig.parsed)return;
var pts=rig.ballCoords;
var notes=rig.parsed.notes;
var noteEls=rig.noteEls;
var k=0;
if(isPlaying){
for(var i=0;i<notes.length;i++){
if(notes[i].startBeat<=cursorBeat + 0.001)k=i;
else break;
}
}
var ptr=nextNotePtr!=null?Math.min(pts.length,Math.max(0,Number(nextNotePtr)||0)):0;
for(var ni=0;ni<noteEls.length;ni++){
var el=noteEls[ni];
if(!el)continue;
if(isPlaying){
el.classList.toggle('is-sung',ni<k);
el.classList.toggle('is-playing',ni===k);
}else{
el.classList.toggle('is-sung',ni<ptr);
el.classList.remove('is-playing');
}
}
var bx=pts[0].cx,by=pts[0].restY,targetNhY=pts[0].nhCy;
var sx=1,sy=1,tiltDeg=0;
var reduced=prefersReducedMotion();
if(!isPlaying||reduced){
var restIdx=isPlaying?k:Math.min(pts.length - 1,ptr);
bx=pts[restIdx].cx;
by=pts[restIdx].restY;
targetNhY=pts[restIdx].nhCy;
if(rig.flightArc)rig.flightArc.setAttribute('d','');
}else{
var pt0=pts[k];
if(k<notes.length - 1){
var pt1=pts[k + 1];
var sameSystem=rig.isSingleLine||(pt0.systemIdx===pt1.systemIdx&&pt1.cx>=pt0.cx - 40);
var p0=notes[k].startBeat;
var p1=notes[k + 1].startBeat;
var span=Math.max(0.05,p1 - p0);
var u=Math.max(0,Math.min(1,(cursorBeat - p0)/ span));
if(sameSystem){
bx=pt0.cx +(pt1.cx - pt0.cx)*u;
var baseLineY=pt0.restY +(pt1.restY - pt0.restY)*u;
var isTieGlide=Boolean(notes[k + 1].isTieStop);
var arcHeight=rig.isSingleLine
?(isTieGlide?85:Math.max(195,Math.min(345,180 + 75*span)))
:(isTieGlide?65:Math.max(145,Math.min(245,135 + 55*span)));
by=baseLineY - 4*arcHeight*u*(1 - u);
targetNhY=u<0.5?pt0.nhCy:pt1.nhCy;
tiltDeg=isTieGlide?0:((0.5 - u)*-14);
if(rig.flightArc){
var ctrlX=(pt0.cx + pt1.cx)*0.5;
var ctrlY=(pt0.restY + pt1.restY)*0.5 - 2*arcHeight;
rig.flightArc.setAttribute('d','M ' + pt0.cx.toFixed(1)+ ' ' + pt0.restY.toFixed(1)+ ' Q ' + ctrlX.toFixed(1)+ ' ' + ctrlY.toFixed(1)+ ', ' + pt1.cx.toFixed(1)+ ' ' + pt1.restY.toFixed(1));
}
if(!isTieGlide&&u<0.15){
var imp=1 - u / 0.15;
sx=1 + 0.14*imp;
sy=1 - 0.12*imp;
}
}else{
bx=pt0.cx;
by=pt0.restY;
targetNhY=pt0.nhCy;
if(rig.flightArc)rig.flightArc.setAttribute('d','');
}
}else{
var lastP0=notes[k].startBeat;
var lastSpan=Math.max(0.25,(rig.parsed.totalBeats||(lastP0 + 1))- lastP0);
var lastU=Math.max(0,Math.min(1,(cursorBeat - lastP0)/ lastSpan));
var hopU=Math.min(1,lastU*2.2);
bx=pt0.cx;
by=pt0.restY - 4*125*hopU*(1 - hopU);
targetNhY=pt0.nhCy;
if(rig.flightArc)rig.flightArc.setAttribute('d','');
}
}
rig.ballOrb.setAttribute('transform','translate(' + bx.toFixed(1)+ ', ' + by.toFixed(1)+ ') rotate(' + tiltDeg.toFixed(1)+ ') scale(' + sx.toFixed(3)+ ', ' + sy.toFixed(3)+ ')');
if(rig.guideLine){
rig.guideLine.setAttribute('x1',bx.toFixed(1));
rig.guideLine.setAttribute('y1',(by + 138).toFixed(1));
rig.guideLine.setAttribute('x2',bx.toFixed(1));
rig.guideLine.setAttribute('y2',(targetNhY - 82).toFixed(1));
}
if(rig.isSingleLine&&rig.scrollHost&&rig.vbW>0){
var host=rig.scrollHost;
var maxScroll=host.scrollWidth - host.clientWidth;
if(maxScroll>8){
if(!isPlaying&&ptr===0&&cursorBeat<=0.02){
host.scrollLeft=0;
}else{
var fracX=Math.max(0,Math.min(1,(bx - rig.vbX)/ rig.vbW));
var px=fracX*host.scrollWidth;
var desired=Math.max(0,Math.min(maxScroll,px - host.clientWidth*0.42));
host.scrollLeft +=(desired - host.scrollLeft)*0.18;
}
}
}
}
function renderAntiphonKaraokePhrase(parsed,activeSylIdx){
if(!parsed||!parsed.sylTokens||!parsed.sylTokens.length)return '';
var tokens=parsed.sylTokens;
var out=[];
for(var i=0;i<tokens.length;i++){
var tok=tokens[i];
var prefix=(i>0&&!tok.joinPrev)?' ':'';
var cls='kp-syl';
if(activeSylIdx>=0){
if(i<activeSylIdx)cls +=' is-sung';
else if(i===activeSylIdx)cls +=' is-current';
}
out.push(prefix + '<span class="' + cls + '">' + escapeHtml(tok.text)+ '</span>');
}
return out.join('');
}
function syncAntiphonKaraokeSyl(activeSylIdx){
if(activeSylIdx===chantState.antBallActiveSyl)return;
chantState.antBallActiveSyl=activeSylIdx;
var phraseEl=els.chantDock?els.chantDock.querySelector('[data-od="dock-phrase"]'):null;
if(!phraseEl)return;
var sylEls=phraseEl.querySelectorAll('.kp-syl');
if(!sylEls.length)return;
for(var i=0;i<sylEls.length;i++){
sylEls[i].classList.toggle('is-sung',activeSylIdx>=0&&i<activeSylIdx);
sylEls[i].classList.toggle('is-current',activeSylIdx>=0&&i===activeSylIdx);
}
}
function stopAntiphonBallLoop(resetToStart){
if(chantState.antBallRaf!=null&&typeof cancelAnimationFrame==='function'){
cancelAnimationFrame(chantState.antBallRaf);
}
chantState.antBallRaf=null;
chantState.antBallTiming=null;
if(resetToStart){
syncAntiphonKaraokeSyl(-1);
if(chantState.dockAntBallRig)positionAntiphonBall(chantState.dockAntBallRig,0,false);
if(chantState.inlineAntBallRig)positionAntiphonBall(chantState.inlineAntBallRig,0,false);
}
}
function startAntiphonBallLoop(parsed,timingInfo){
stopAntiphonBallLoop(false);
if(!parsed||!parsed.notes||!parsed.notes.length||!timingInfo)return;
var nowFn=(typeof performance!=='undefined'&&performance.now)?function(){return performance.now();}:function(){return Date.now();};
chantState.antBallStartPerf=nowFn();
chantState.antBallTiming=timingInfo;
chantState.antBallActiveSyl=-1;
syncAntiphonKaraokeSyl(-1);
function tick(){
var tInfo=chantState.antBallTiming;
if(!tInfo){chantState.antBallRaf=null;return;}
var player=getPianoPlayer();
var audioNow=(player&&typeof player.getVisualAudioTime==='function')
?player.getVisualAudioTime()
:((player&&typeof player.getAudioTime==='function')?player.getAudioTime():0);
var elapsedSec=(audioNow>0&&tInfo.startAudioTime>0)
?(audioNow - tInfo.startAudioTime)
:((nowFn()- chantState.antBallStartPerf)/ 1000 - 0.04);
var cursorBeat=Math.max(0,elapsedSec /(tInfo.secPerBeat||0.57));
var k=0;
for(var i=0;i<parsed.notes.length;i++){
if(parsed.notes[i].startBeat<=cursorBeat + 0.001)k=i;
else break;
}
var activeSyl=(parsed.notes[k]&&parsed.notes[k].sylIdx>=0)?parsed.notes[k].sylIdx:-1;
syncAntiphonKaraokeSyl(activeSyl);
if(chantState.dockAntBallRig)positionAntiphonBall(chantState.dockAntBallRig,cursorBeat,true);
if(chantState.inlineAntBallRig)positionAntiphonBall(chantState.inlineAntBallRig,cursorBeat,true);
if(cursorBeat<=(parsed.totalBeats||16)+ 0.6&&typeof requestAnimationFrame==='function'){
chantState.antBallRaf=requestAnimationFrame(tick);
}else{
chantState.antBallRaf=null;
}
}
if(typeof requestAnimationFrame==='function'){
chantState.antBallRaf=requestAnimationFrame(tick);
}
}
async function mountDockAntiphonScore(){
var antKey=chantState.antKey;
if(!antKey||!els.chantDock)return;
var scrollEl=els.chantDock.querySelector('[data-od="ant-dock-scroll"]');
if(!scrollEl)return;
try{
var res=await Promise.all([
ensureVerovio(),
getMusicAssets(),
ensureChantAntiphonParsed()
]);
var tk=res[0];
var assets=res[1];
var parsed=res[2];
var liveScrollEl=els.chantDock?els.chantDock.querySelector('[data-od="ant-dock-scroll"]'):null;
if(!liveScrollEl||chantState.antKey!==antKey)return;
var xml=assets&&assets.antiphons&&assets.antiphons[antKey];
if(!xml||!parsed||!parsed.notes||!parsed.notes.length){
liveScrollEl.innerHTML='';
return;
}
var rendered=renderAntiphonRibbonSvg(tk,antKey,xml);
liveScrollEl.innerHTML=rendered.svgHtml;
chantState.dockAntKeyRendered=antKey;
chantState.dockAntBallRig=enhanceAntiphonScoreWithBall(liveScrollEl,parsed,'dock',true);
bindScoreClicks(liveScrollEl,parsed,rendered.noteMidiById);
var phraseTxtEl=els.chantDock?els.chantDock.querySelector('[data-od="dock-phrase"] .od-chant-phrase-txt'):null;
if(phraseTxtEl&&parsed.sylTokens&&parsed.sylTokens.length){
phraseTxtEl.innerHTML=renderAntiphonKaraokePhrase(parsed,chantState.antBallActiveSyl);
}
if(chantState.antHolding&&chantState.dockAntBallRig){
positionAntiphonBall(chantState.dockAntBallRig,chantState.antCursorBeat,true,chantState.antNextNotePtr);
}else if(chantState.dockAntBallRig){
positionAntiphonBall(chantState.dockAntBallRig,chantState.antCursorBeat,false,chantState.antNextNotePtr);
}
}catch(_){
var errEl=els.chantDock?els.chantDock.querySelector('[data-od="ant-dock-scroll"]'):null;
if(errEl&&errEl.innerHTML.indexOf('<svg')===-1){
errEl.innerHTML='<div class="od-score-loading">Ant\u00edfona lista para escuchar.</div>';
}
}
}
function syncChantDockInPlace(){
if(!els.chantDock||!chantState.steps.length){
renderChantDock();
return;
}
var total=chantState.steps.length;
var isDone=chantState.phase==='done'||chantState.stepIdx>=total;
var holdBtn=els.chantDock.querySelector('[data-od-chant="hold-btn"]');
var curIdx=Math.min(chantState.stepIdx,total - 1);
var curStep=chantState.steps[curIdx];
var isAntStep=Boolean(!isDone&&curStep&&curStep.kind==='antiphon');
var isAntPlaying=isAntStep&&Boolean(chantState.antHolding);
if(!holdBtn||isDone!==holdBtn.classList.contains('is-done')||isAntStep!==holdBtn.classList.contains('is-antiphon')||isAntPlaying!==holdBtn.classList.contains('is-antiphon-playing')||(isAntStep&&chantState.dockAntKeyRendered!==chantState.antKey)){
renderChantDock();
return;
}
var modeTitle=MODE_LABELS[chantState.modeKey]||chantState.modeKey;
var partRoman=isAntStep?'A':(PART_NUMERALS[curStep.measureIdx % 4]||String(curStep.measureIdx + 1));
var partLabel=isAntStep
?('Ant\u00edfona \u00b7 ' +(chantState.stepIdx + 1)+ '/' + total)
:('Parte ' + partRoman + ' \u00b7 ' +(chantState.stepIdx + 1)+ '/' + total);
var pct=Math.min(100,Math.round((chantState.stepIdx / total)*100));
var pFill=els.chantDock.querySelector('.od-chant-progress-fill');
if(pFill)pFill.style.width=pct + '%';
var statusEl=els.chantDock.querySelector('.od-chant-status');
if(statusEl){
statusEl.innerHTML=escapeHtml(partLabel)+ '<span class="od-chant-meta">\u00b7 ' + escapeHtml(modeTitle)+ '</span>';
}
var phraseEl=els.chantDock.querySelector('[data-od="dock-phrase"]');
if(phraseEl){
phraseEl.classList.remove('is-done','is-holding','is-releasing','is-antiphon-playing');
if(isAntStep&&chantState.antParsed&&chantState.antParsed.sylTokens&&chantState.antParsed.sylTokens.length){
phraseEl.innerHTML='<span class="od-part-badge">A</span>' +
'<span class="od-chant-phrase-txt">' + renderAntiphonKaraokePhrase(chantState.antParsed,-1)+ '</span>';
}else{
phraseEl.innerHTML='<span class="od-part-badge">' + escapeHtml(partRoman)+ '</span>' +
'<span class="od-chant-phrase-txt"><span class="od-seg-hold">' +(curStep.holdHtml||'')+ '</span><span class="od-seg-release">' +(curStep.releaseHtml||'')+ '</span></span>';
}
}
holdBtn.classList.remove('is-holding','is-releasing','is-note-pulse','is-antiphon-playing');
holdBtn.setAttribute('aria-label',getOrbAriaLabel(false,isAntStep));
holdBtn.setAttribute('data-cantor-label',getCantorBarText(false,isAntStep));
clearLiveChantNotes(true);
if(isAntStep){
if(chantState.dockAntBallRig)positionAntiphonBall(chantState.dockAntBallRig,chantState.antCursorBeat,false,chantState.antNextNotePtr);
else mountDockAntiphonScore();
}else{
updateGhostCueNote();
}
syncAllDocksVisibility();
updateHalfLineVisuals();
}
function renderChantDock(){
if(!els.chantDock)return;
var hasSteps=chantState.steps.length>0&&Boolean(chantState.modeKey);
if(!state.instrumentMode||!hasSteps||!state.psalmOpen){
stopBellowsAnim();
stopAntiphonProgress();
stopAntiphonBallLoop(false);
stopAntiphonHold(true);
chantState.dockAntBallRig=null;
chantState.dockAntKeyRendered=null;
chantState.bellowsAir=1;
els.chantDock.classList.remove('is-visible');
els.chantDock.innerHTML='';
syncAllDocksVisibility();
return;
}
var total=chantState.steps.length;
var isDone=chantState.phase==='done'||chantState.stepIdx>=total;
var curIdx=Math.min(chantState.stepIdx,total - 1);
var curStep=chantState.steps[curIdx];
var isAntStep=Boolean(!isDone&&curStep&&curStep.kind==='antiphon');
var isAntPlaying=isAntStep&&Boolean(chantState.antHolding);
var locked=isAntiphonLocked();
var modeTitle=MODE_LABELS[chantState.modeKey]||chantState.modeKey;
var partRoman=isAntStep?'A':(PART_NUMERALS[curStep.measureIdx % 4]||String(curStep.measureIdx + 1));
var partLabel=isDone
?'Salmo completado (' + total + '/' + total + ')'
:(isAntStep
?('Ant\u00edfona \u00b7 ' +(chantState.stepIdx + 1)+ '/' + total)
:('Parte ' + partRoman + ' \u00b7 ' +(chantState.stepIdx + 1)+ '/' + total));
var pct=Math.min(100,Math.round(((isDone?total:chantState.stepIdx)/ total)*100));
var orbClass='od-chant-orb';
if(isDone)orbClass +=' is-done';
else if(isAntStep){
orbClass +=' is-antiphon';
if(isAntPlaying)orbClass +=' is-antiphon-playing';
}else if(chantState.phase==='holding')orbClass +=' is-holding';
else if(chantState.phase==='releasing')orbClass +=' is-releasing';
var hasAnt=Boolean(chantState.antKey&&chantState.antText);
var tipHtml=chantState.tipOpen
?'<div class="od-chant-tip">' +
'<span>' +
(isAntStep
?(state.chantInputMode==='tap'
?'Toca la barra del cantor para cantar la ant\u00edfona; el puntero saltar\u00e1 sobre cada nota junto con las s\u00edlabas.'
:'Mant\u00e9n la barra presionada (o Espacio) mientras cantas la ant\u00edfona; su\u00e9ltala para pausar en cualquier nota.')
:(state.chantInputMode==='tap'
?'Toca la barra para sostener el tono hasta la marca <b>|</b> y vuelve a tocar para escuchar la cadencia y avanzar.'
:'Mant\u00e9n la barra presionada mientras cantas hasta <b>|</b>; su\u00e9ltala para escuchar la cadencia y avanzar.'))+
'</span>' +
'<button type="button" class="od-pill-btn" data-od-chant="dismiss-tip">Entendido</button>' +
'</div>'
:'';
var curTempo=CHANT_TEMPOS[state.chantTempo]||CHANT_TEMPOS.normal;
var optsTrayHtml=chantState.optsOpen
?'<div class="od-chant-opts-tray">' +
'<button type="button" class="od-chant-chip' +(state.chantInputMode==='tap'?' is-active':'')+ '" data-od-chant="toggle-input" title="Alternar entre mantener presionado o tocar para avanzar">' +
(state.chantInputMode==='tap'?'Tocar':'Mantener')+
'</button>' +
'<button type="button" class="od-chant-chip" data-od-chant="cycle-tempo" title="Velocidad de la cadencia">' +
'\u2669 ' + escapeHtml(curTempo.label)+
'</button>' +
'<button type="button" class="od-chant-chip' +(state.chantChords?' is-active':'')+ '" data-od-chant="toggle-chords" title="Activar o desactivar acordes">Acordes</button>' +
'<button type="button" class="od-chant-chip" data-od-chant="reset-step" title="Volver al inicio del Salmo">\u21ba Reiniciar</button>' +
'<button type="button" class="od-chant-chip' +(chantState.tipOpen?' is-active':'')+ '" data-od-chant="toggle-tip" title="C\u00f3mo usar">?</button>' +
'</div>'
:'';
var phraseInner=(isAntStep&&chantState.antParsed&&chantState.antParsed.sylTokens&&chantState.antParsed.sylTokens.length)
?renderAntiphonKaraokePhrase(chantState.antParsed,chantState.antBallActiveSyl)
:('<span class="od-seg-hold">' +(curStep.holdHtml||'')+ '</span><span class="od-seg-release">' +(curStep.releaseHtml||'')+ '</span>');
var phraseHtml=isDone
?'<div class="od-chant-phrase-bar is-done" data-od="dock-phrase"><span class="od-part-badge">\u2713</span><span>Salmo y Gloria Patri completados</span></div>'
:'<div class="od-chant-phrase-bar' +(isAntStep?' is-antiphon':'')+ '" data-od="dock-phrase">' +
'<span class="od-part-badge">' + escapeHtml(partRoman)+ '</span>' +
'<span class="od-chant-phrase-txt">' + phraseInner + '</span>' +
'</div>';
var useAntStage=Boolean(isAntStep&&hasAnt);
var stageHtml=useAntStage
?'<div class="od-ant-dock-stage" data-od="ant-dock-stage">' +
'<div class="od-ant-dock-scroll" data-od="ant-dock-scroll"><div class="od-score-loading">Cargando partitura de la ant\u00edfona...</div></div>' +
'</div>'
:buildNoteStageMarkup();
var antPlayingBtn=Boolean(locked||els.chantDock.querySelector('[data-od-chant="play-ant"].is-playing')||(els.psalmSection&&els.psalmSection.querySelector('.od-ant-inline-play.is-playing')));
var slidersSvg='<svg viewBox="0 0 24 24" width="15" height="15" aria-hidden="true" focusable="false"><path d="M4 7h10M18 7h2M4 12h4M12 12h8M4 17h12M20 17h0" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/><circle cx="16" cy="7" r="2" fill="none" stroke="currentColor" stroke-width="1.8"/><circle cx="10" cy="12" r="2" fill="none" stroke="currentColor" stroke-width="1.8"/><circle cx="18" cy="17" r="2" fill="none" stroke="currentColor" stroke-width="1.8"/></svg>';
els.chantDock.innerHTML=
'<div class="od-chant-progress" aria-hidden="true"><div class="od-chant-progress-fill" style="width:' + pct + '%"></div></div>' +
'<div class="od-chant-dock-top">' +
'<div class="od-chant-status">' + escapeHtml(partLabel)+ '<span class="od-chant-meta">\u00b7 ' + escapeHtml(modeTitle)+ '</span></div>' +
'<div class="od-chant-mini-tools">' +
'<button type="button" class="od-icon-btn' +(locked?' is-locked':'')+ '" data-od-chant="prev-step" title="Verso anterior" aria-label="Verso anterior"' +(locked?' aria-disabled="true"':'')+ '>\u2039</button>' +
'<button type="button" class="od-icon-btn' +(locked?' is-locked':'')+ '" data-od-chant="next-step" title="Siguiente verso" aria-label="Siguiente verso"' +(locked?' aria-disabled="true"':'')+ '>\u203a</button>' +
'<span class="od-chant-tools-sep" aria-hidden="true"></span>' +
(hasAnt?'<button type="button" class="od-icon-btn' +(antPlayingBtn?' is-playing':'')+(locked?' is-locked':'')+ '" data-od-chant="play-ant" title="' +(antPlayingBtn?'Ant\u00edfona sonando':'Escuchar Ant\u00edfona')+ '" aria-label="' +(antPlayingBtn?'Ant\u00edfona sonando':'Escuchar Ant\u00edfona')+ '"' +(locked?' aria-disabled="true"':'')+ '>' +(antPlayingBtn?'\u25a0':'\u266a')+ '</button>':'')+
'<button type="button" class="od-icon-btn' +(chantState.optsOpen?' is-active':'')+ '" data-od-chant="toggle-opts" title="Opciones del instrumento" aria-label="Opciones del instrumento">' + slidersSvg + '</button>' +
'<button type="button" class="od-icon-btn" data-od-chant="minimize" title="Minimizar o mostrar reproductor" aria-label="Minimizar o mostrar reproductor">' +(chantState.dockMinimized?'\u25b4':'\u25be')+ '</button>' +
'<button type="button" class="od-icon-btn" data-od-chant="close-mode" title="Salir del Modo Instrumento" aria-label="Salir del Modo Instrumento">\u00d7</button>' +
'</div>' +
'</div>' +
'<div class="od-chant-dock-body">' +
optsTrayHtml +
tipHtml +
stageHtml +
phraseHtml +
'<div class="od-chant-stage">' +
'<button type="button" class="' + orbClass + '" data-od-chant="hold-btn" data-cantor-label="' + escapeHtml(getCantorBarText(isDone,isAntStep))+ '" aria-label="' + escapeHtml(getOrbAriaLabel(isDone,isAntStep))+ '"></button>' +
'</div>' +
'</div>';
if(!isAntStep){
chantState.dockAntBallRig=null;
chantState.dockAntKeyRendered=null;
}
syncAllDocksVisibility();
updateHalfLineVisuals();
if(useAntStage){
mountDockAntiphonScore();
}else if(!isAntStep){
if(chantState.toneMeasures)updateGhostCueNote();
else if(chantState.modeKey)ensureChantToneMeasures().then(function(){updateGhostCueNote();}).catch(function(){});
}
}
function checkElementInViewport(el){
if(!el)return false;
var rect=el.getBoundingClientRect();
if(rect.width===0&&rect.height===0)return false;
var vh=window.innerHeight||800;
return rect.bottom>90&&rect.top<vh - 50;
}
function checkPsalmInViewport(){
return Boolean(state.psalmOpen&&checkElementInViewport(els.psalmSection));
}
function checkHymnInViewport(){
return Boolean(state.hymnOpen&&checkElementInViewport(els.hymnSection));
}
function syncAllDocksVisibility(){
var hasSteps=chantState.steps.length>0&&Boolean(chantState.modeKey);
var wantPsalm=Boolean(state.psalmOpen&&state.instrumentMode&&hasSteps&&chantState.psalmInView);
var wantHymn=Boolean(state.hymnOpen&&state.hymnSingMode&&hmState.activeHymnDef&&hmState.hymnInView);
if(wantPsalm&&wantHymn){
if(state.activeDockFocus==='hymn')wantPsalm=false;
else wantHymn=false;
}
if(els.chantDock){
els.chantDock.classList.toggle('is-visible',wantPsalm);
els.chantDock.classList.toggle('is-minimized',Boolean(chantState.dockMinimized));
var pMinBtn=els.chantDock.querySelector('[data-od-chant="minimize"]');
if(pMinBtn)pMinBtn.textContent=chantState.dockMinimized?'\u25b4':'\u25be';
}
root.classList.toggle('has-chant-dock',wantPsalm&&!chantState.dockMinimized);
if(els.hymnDock){
els.hymnDock.classList.toggle('is-visible',wantHymn);
els.hymnDock.classList.toggle('is-minimized',Boolean(hmState.dockMinimized));
var minBtn=els.hymnDock.querySelector('[data-od-hmdock="minimize"]');
if(minBtn)minBtn.textContent=hmState.dockMinimized?'\u25b4':'\u25be';
if(wantHymn&&!hmState.dockMinimized&&hmActivePhraseDom.needsRemount&&hmState.compiled&&verovioState.tk){
hmActivePhraseDom.needsRemount=false;
requestAnimationFrame(function(){
if(hmState.compiled&&verovioState.tk&&!hmState.dockMinimized){
mountPhraseScoreIntoDock(hmState.compiled);
}
});
}
}
root.classList.toggle('has-hymn-dock',wantHymn&&!hmState.dockMinimized);
var activeDockEl=(wantPsalm&&!chantState.dockMinimized)?els.chantDock:((wantHymn&&!hmState.dockMinimized)?els.hymnDock:null);
if(activeDockEl){
var measuredH=activeDockEl.offsetHeight||260;
root.style.setProperty('--od-active-dock-h',measuredH + 'px');
}else{
root.style.removeProperty('--od-active-dock-h');
}
syncWakeLock();
if(!wantPsalm){
var player=getPianoPlayer();
if(chantState.antHolding){
stopAntiphonHold(true);
}else if(chantState.phase==='holding'||chantState.phase==='antiphon-playing'){
chantState.phase='idle';
chantState.activePointerId=null;
stopBellowsAnim();
stopAntiphonProgress();
stopAntiphonBallLoop(true);
triggerChantHaptic(0);
chantState.bellowsAir=1;
clearLiveChantNotes(true);
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId||'dock-tone');
clearScoreHighlights(chantState.antScoreDomId);
syncAntiphonButtons(false);
updateHalfLineVisuals();
}
}
if(!wantHymn&&(hmState.isHolding||hmState.isAutoPlaying||hmState.isCountingIn||hmState.isLoadingSamples)){
stopHmPlayback(true);
}
}
function syncDockVisibility(){
syncAllDocksVisibility();
}
async function ensureChantToneMeasures(){
if(chantState.toneMeasures)return chantState.toneMeasures;
var player=getPianoPlayer();
if(!player||!chantState.modeKey)return null;
var assets=await getMusicAssets();
var xml=assets.tones&&assets.tones[chantState.modeKey];
if(!xml)return null;
chantState.toneMeasures=player.parsePsalmToneMeasures(xml);
return chantState.toneMeasures;
}
async function ensureChantAntiphonParsed(){
if(chantState.antParsed)return chantState.antParsed;
var player=getPianoPlayer();
if(!player||!chantState.antKey)return null;
var cached=verovioState.parsedScoreCache&&verovioState.parsedScoreCache[chantState.antKey];
if(cached){
chantState.antParsed=cached;
return cached;
}
var assets=await getMusicAssets();
var xml=assets.antiphons&&assets.antiphons[chantState.antKey];
if(!xml)return null;
var parsed=player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[chantState.antKey]=parsed;
chantState.antParsed=parsed;
return parsed;
}
function clearPendingAntHarmTimers(){
var list=chantState.antPendingHarmTimers||[];
for(var i=0;i<list.length;i++)clearTimeout(list[i]);
chantState.antPendingHarmTimers=[];
}
function settleAntiphonVisuals(){
clearPendingAntHarmTimers();
var rigs=[chantState.dockAntBallRig,chantState.inlineAntBallRig];
for(var r=0;r<rigs.length;r++){
var rig=rigs[r];
if(!rig)continue;
for(var i=0;i<rig.noteEls.length;i++){
var nEl=rig.noteEls[i];
if(nEl&&nEl.classList.contains('is-playing')){
nEl.classList.remove('is-playing');
nEl.classList.add('is-sung');
}
}
if(rig.flightArc)rig.flightArc.setAttribute('d','');
}
clearScoreHighlights(chantState.antScoreDomId);
}
function resetAntiphonCursor(){
if(chantState.antCueTimer){
clearTimeout(chantState.antCueTimer);
chantState.antCueTimer=null;
}
if(chantState.antTickInterval){
clearInterval(chantState.antTickInterval);
chantState.antTickInterval=null;
}
if(chantState.antBallRaf!=null&&typeof cancelAnimationFrame==='function'){
cancelAnimationFrame(chantState.antBallRaf);
chantState.antBallRaf=null;
}
clearPendingAntHarmTimers();
chantState.antHolding=false;
chantState.antCursorBeat=0;
chantState.antNextNotePtr=0;
chantState.antNextHarmPtr=0;
chantState.antBallActiveSyl=-1;
syncAntiphonKaraokeSyl(-1);
if(chantState.dockAntBallRig)positionAntiphonBall(chantState.dockAntBallRig,0,false,0);
if(chantState.inlineAntBallRig)positionAntiphonBall(chantState.inlineAntBallRig,0,false,0);
}
function finishAntiphonAndAdvance(){
var player=getPianoPlayer();
if(chantState.antCueTimer){clearTimeout(chantState.antCueTimer);chantState.antCueTimer=null;}
if(chantState.antTickInterval){clearInterval(chantState.antTickInterval);chantState.antTickInterval=null;}
if(chantState.antBallRaf!=null&&typeof cancelAnimationFrame==='function'){
cancelAnimationFrame(chantState.antBallRaf);
chantState.antBallRaf=null;
}
chantState.antHolding=false;
if(player&&typeof player.releaseAntiphonVoices==='function'){
player.releaseAntiphonVoices(1.1);
}
settleAntiphonVisuals();
resetAntiphonCursor();
syncAntiphonButtons(false);
if(chantState.stepIdx + 1<chantState.steps.length){
chantState.stepIdx +=1;
chantState.phase='idle';
var nextEl=els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(nextEl);
}else{
chantState.stepIdx=chantState.steps.length;
chantState.phase='done';
}
renderChantDock();
}
function getAntiphonBpm(){
var antFactor=state.chantTempo==='slow'?0.88:(state.chantTempo==='brisk'?1.12:1);
return 104*antFactor;
}
function scheduleAntiphonHoldAudio(){
if(!chantState.antHolding)return;
var player=getPianoPlayer();
var parsed=chantState.antParsed;
if(!player||!parsed||!parsed.notes||!parsed.notes.length)return;
var hmAudio=getHmAudio();
var aCtx=hmAudio&&typeof hmAudio.getAudioContext==='function'?hmAudio.getAudioContext():null;
var nowSec=aCtx?aCtx.currentTime:(Date.now()/ 1000);
var bpm=getAntiphonBpm();
var beatsPerSec=bpm / 60;
var secPerBeat=60 / bpm;
var anchorAudio=chantState.antAnchorAudioTime||nowSec;
var anchorBeat=chantState.antAnchorBeat||0;
var lookaheadSec=0.080;
var schedHorizonBeat=anchorBeat +((nowSec + lookaheadSec)- anchorAudio)*beatsPerSec;
var antHarms=[];
if(chantState.antScoreDomId){
if(chantState._antCachedDomId!==chantState.antScoreDomId||!chantState._antCachedHarms){
var antHost=document.getElementById(chantState.antScoreDomId);
chantState._antCachedDomId=chantState.antScoreDomId;
chantState._antCachedHarms=antHost?antHost.querySelectorAll('svg g.harm'):[];
}
antHarms=chantState._antCachedHarms;
}
if(state.chantChords&&Array.isArray(parsed.harmonies)){
while(chantState.antNextHarmPtr<parsed.harmonies.length){
var hIdx=chantState.antNextHarmPtr;
var hRec=parsed.harmonies[hIdx];
if(hRec.startBeat>schedHorizonBeat)break;
chantState.antNextHarmPtr +=1;
var nextH=parsed.harmonies[hIdx + 1];
var hEndBeat=nextH?nextH.startBeat:parsed.totalBeats;
var hDurSec=Math.max(0.42,(hEndBeat - hRec.startBeat)*secPerBeat);
var hStartAt=Math.max(nowSec + 0.002,anchorAudio +(hRec.startBeat - anchorBeat)*secPerBeat);
if(hRec.midiNotes&&hRec.midiNotes.length){
player.scheduleHoldChord(hRec.midiNotes,hStartAt,hDurSec*0.96,0.54);
}
if(antHarms[hIdx]){
(function(hEl,ms){
hEl.classList.add('od-harm-playing');
chantState.antPendingHarmTimers.push(setTimeout(function(){
hEl.classList.remove('od-harm-playing');
},ms));
})(antHarms[hIdx],Math.round(hDurSec*920));
}
}
}
while(chantState.antNextNotePtr<parsed.notes.length){
var nIdx=chantState.antNextNotePtr;
var n=parsed.notes[nIdx];
if(n.startBeat>schedHorizonBeat)break;
chantState.antNextNotePtr +=1;
var isLastNote=nIdx===parsed.notes.length - 1;
var playDurSec=Math.max(0.20,(n.playDurBeats||n.durBeats||0.5)*secPerBeat*(isLastNote?1.15:1.05));
var nStartAt=Math.max(nowSec + 0.002,anchorAudio +(n.startBeat - anchorBeat)*secPerBeat);
if(!n.isTieStop){
player.scheduleHoldNote(n.midi,nStartAt,playDurSec,0.84);
}
}
}
function renderAntiphonHoldFrame(){
if(!chantState.antHolding)return;
var player=getPianoPlayer();
var parsed=chantState.antParsed;
if(!player||!parsed||!parsed.notes||!parsed.notes.length)return;
var visTime=(typeof player.getVisualAudioTime==='function')
?player.getVisualAudioTime()
:((typeof player.getAudioTime==='function')?player.getAudioTime():(Date.now()/ 1000));
var bpm=getAntiphonBpm();
var beatsPerSec=bpm / 60;
var anchorAudio=chantState.antAnchorAudioTime||visTime;
var anchorBeat=chantState.antAnchorBeat||0;
var visBeat=Math.max(0,anchorBeat +(visTime - anchorAudio)*beatsPerSec);
chantState.antCursorBeat=visBeat;
var k=-1;
for(var i=0;i<parsed.notes.length;i++){
if(parsed.notes[i].startBeat<=visBeat + 0.002)k=i;
else break;
}
var activeSyl=(k>=0&&parsed.notes[k]&&parsed.notes[k].sylIdx>=0)?parsed.notes[k].sylIdx:-1;
syncAntiphonKaraokeSyl(activeSyl);
if(chantState.dockAntBallRig){
positionAntiphonBall(chantState.dockAntBallRig,visBeat,true,k>=0?k:0);
}
if(chantState.inlineAntBallRig){
positionAntiphonBall(chantState.inlineAntBallRig,visBeat,true,k>=0?k:0);
}
if(visBeat>=parsed.totalBeats){
finishAntiphonAndAdvance();
return;
}
if(chantState.antBallRaf==null&&typeof requestAnimationFrame==='function'){
chantState.antBallRaf=requestAnimationFrame(function(){
chantState.antBallRaf=null;
renderAntiphonHoldFrame();
});
}
}
var chantActionToken=0;
async function beginAntiphonHold(source){
if(chantState.antHolding)return;
var myToken=++chantActionToken;
stopHmPlayback(true);
state.activeDockFocus='psalm';
var player=getPianoPlayer();
if(!player||!state.instrumentMode||!chantState.steps.length)return;
var step=chantState.steps[chantState.stepIdx];
if(!step||step.kind!=='antiphon')return;
if(chantState.antCueTimer){clearTimeout(chantState.antCueTimer);chantState.antCueTimer=null;}
warmupPianoOnce();
player.stopScore();
var parsed=chantState.antParsed||await ensureChantAntiphonParsed();
if(myToken!==chantActionToken)return;
if((source==='space'&&state.chantInputMode==='hold'&&!chantState.spaceHeld)||(source==='pointer'&&chantState.activePointerId==null)){
return;
}
if(!parsed||!parsed.notes||!parsed.notes.length){
finishAntiphonAndAdvance();
return;
}
if(typeof player.ensureSamplesReady==='function'){
await player.ensureSamplesReady(1800);
if(myToken!==chantActionToken)return;
if((source==='space'&&state.chantInputMode==='hold'&&!chantState.spaceHeld)||(source==='pointer'&&chantState.activePointerId==null)){
return;
}
}
if(chantState.antNextNotePtr>=parsed.notes.length){
finishAntiphonAndAdvance();
return;
}
if(chantState.antNextNotePtr>0){
var resumeBeat=parsed.notes[chantState.antNextNotePtr].startBeat;
chantState.antCursorBeat=resumeBeat;
while(chantState.antNextHarmPtr<(parsed.harmonies?parsed.harmonies.length:0)&&
parsed.harmonies[chantState.antNextHarmPtr].startBeat<resumeBeat - 0.05){
chantState.antNextHarmPtr +=1;
}
}
chantState.antHolding=true;
chantState.phase='antiphon-playing';
var hmAudio=getHmAudio();
var aCtx=hmAudio&&typeof hmAudio.getAudioContext==='function'?hmAudio.getAudioContext():null;
var baseSec=aCtx?aCtx.currentTime:(Date.now()/ 1000);
chantState.antLastTickTime=baseSec;
chantState.antAnchorAudioTime=baseSec + 0.055;
chantState.antAnchorBeat=chantState.antCursorBeat||0;
chantState.antLastVisNoteIdx=-1;
var activeEl=els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(activeEl);
updateHalfLineVisuals();
syncAntiphonButtons(true);
var holdBtn=els.chantDock&&els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if(holdBtn){
holdBtn.classList.add('is-antiphon-playing');
holdBtn.setAttribute('aria-label',getOrbAriaLabel(false,true));
holdBtn.setAttribute('data-cantor-label',getCantorBarText(false,true));
}
triggerChantHaptic(CHANT_HAPTICS.pressIn);
announceLive('Cantando Ant\u00edfona');
if(chantState.antTickInterval)clearInterval(chantState.antTickInterval);
chantState.antTickInterval=setInterval(function(){
if(chantState.antHolding)scheduleAntiphonHoldAudio();
},20);
scheduleAntiphonHoldAudio();
renderAntiphonHoldFrame();
}
function stopAntiphonHold(quickDamp){
chantActionToken++;
var wasHolding=chantState.antHolding;
chantState.antHolding=false;
if(chantState.antTickInterval){clearInterval(chantState.antTickInterval);chantState.antTickInterval=null;}
if(chantState.antBallRaf!=null&&typeof cancelAnimationFrame==='function'){
cancelAnimationFrame(chantState.antBallRaf);
chantState.antBallRaf=null;
}
if(chantState.antParsed&&Array.isArray(chantState.antParsed.notes)){
var parsedAnt=chantState.antParsed;
var rn=0;
while(rn<parsedAnt.notes.length&&parsedAnt.notes[rn].startBeat<=chantState.antCursorBeat + 0.01)rn +=1;
chantState.antNextNotePtr=rn;
if(Array.isArray(parsedAnt.harmonies)){
var rh=0;
while(rh<parsedAnt.harmonies.length&&parsedAnt.harmonies[rh].startBeat<=chantState.antCursorBeat + 0.01)rh +=1;
chantState.antNextHarmPtr=rh;
}
}
if(chantState.phase==='antiphon-playing')chantState.phase='idle';
var holdBtn=els.chantDock&&els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if(holdBtn){
holdBtn.classList.remove('is-antiphon-playing','is-note-pulse');
holdBtn.setAttribute('aria-label',getOrbAriaLabel(false,true));
holdBtn.setAttribute('data-cantor-label',getCantorBarText(false,true));
}
settleAntiphonVisuals();
updateHalfLineVisuals();
syncAntiphonButtons(false);
var player=getPianoPlayer();
if(player&&typeof player.releaseAntiphonVoices==='function'){
player.releaseAntiphonVoices(quickDamp?0.12:1.05);
}
if(chantState.dockAntBallRig){
positionAntiphonBall(chantState.dockAntBallRig,chantState.antCursorBeat,false,chantState.antNextNotePtr);
}
if(chantState.inlineAntBallRig){
positionAntiphonBall(chantState.inlineAntBallRig,chantState.antCursorBeat,false,chantState.antNextNotePtr);
}
if(!quickDamp&&wasHolding){
triggerChantHaptic(CHANT_HAPTICS.popOut);
if(chantState.antParsed&&chantState.antNextNotePtr>=chantState.antParsed.notes.length){
if(chantState.antCueTimer)clearTimeout(chantState.antCueTimer);
chantState.antCueTimer=setTimeout(function(){
chantState.antCueTimer=null;
if(!chantState.antHolding)finishAntiphonAndAdvance();
},420);
}
}
}
async function beginHoldStep(source){
if(isAntiphonLocked())return;
var myToken=++chantActionToken;
stopHmPlayback(true);
state.activeDockFocus='psalm';
var player=getPianoPlayer();
if(!player||!state.instrumentMode||!chantState.steps.length)return;
warmupPianoOnce();
if(chantState.phase==='done'||chantState.stepIdx>=chantState.steps.length){
chantState.stepIdx=0;
chantState.phase='idle';
renderChantDock();
}else if(chantState.phase==='releasing'){
chantState.stepIdx=Math.min(chantState.steps.length - 1,chantState.stepIdx + 1);
chantState.phase='idle';
syncChantDockInPlace();
}
var step=chantState.steps[chantState.stepIdx];
if(!step)return;
if(step.kind==='antiphon'){
beginAntiphonHold(source);
return;
}
var measures=chantState.toneMeasures||await ensureChantToneMeasures();
if(myToken!==chantActionToken)return;
if((source==='space'&&state.chantInputMode==='hold'&&!chantState.spaceHeld)||(source==='pointer'&&chantState.activePointerId==null)){
return;
}
if(!measures||!measures.length)return;
var measureData=measures[step.measureIdx % measures.length];
if(!measureData)return;
chantState.phase='holding';
announceLive('Recitando ' + step.verseLabel + ', parte ' +(PART_NUMERALS[step.measureIdx % 4]||(step.measureIdx + 1)));
var toneScoreKey=chantState.toneScoreDomId||'dock-tone';
clearScoreHighlights(toneScoreKey);
updateHalfLineVisuals();
var activeEl=els.psalmSection.querySelector('.od-half-line[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(activeEl);
var holdBtn=els.chantDock&&els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if(holdBtn){
holdBtn.classList.add('is-holding');
holdBtn.classList.remove('is-releasing','is-done','is-note-pulse');
holdBtn.setAttribute('aria-label',getOrbAriaLabel(false));
holdBtn.setAttribute('data-cantor-label',getCantorBarText(false,false));
}
triggerChantHaptic(CHANT_HAPTICS.pressIn);
clearLiveChantNotes(true);
player.startChantHold(measureData,{
includeChords:state.chantChords,
onNoteStart:function(nIdx,noteInfo){
setScoreHighlight(toneScoreKey,'note',nIdx,true);
showLiveChantNote(nIdx,noteInfo||{midi:measureData.hold.midi,step:measureData.hold.step,alter:measureData.hold.alter,octave:measureData.hold.octave,noteType:measureData.hold.noteType||'whole',isHold:true});
},
onHarmStart:function(hIdx){setScoreHighlight(toneScoreKey,'harm',hIdx,true);}
});
}
function releaseHoldStep(){
chantActionToken++;
if(chantState.phase!=='holding')return;
var player=getPianoPlayer();
var step=chantState.steps[chantState.stepIdx];
var measures=chantState.toneMeasures;
if(!player||!step||!measures||!measures.length){
chantState.phase='idle';
stopBellowsAnim();
chantState.bellowsAir=1;
clearLiveChantNotes(true);
renderChantDock();
return;
}
var measureData=measures[step.measureIdx % measures.length];
var releasedIdx=chantState.stepIdx;
var toneScoreKey=chantState.toneScoreDomId||'dock-tone';
chantState.phase='releasing';
clearScoreHighlights(toneScoreKey);
fadeLiveChantNote(null,true);
updateHalfLineVisuals();
var holdBtn=els.chantDock&&els.chantDock.querySelector('[data-od-chant="hold-btn"]');
if(holdBtn){
holdBtn.classList.remove('is-holding','is-note-pulse');
holdBtn.classList.add('is-releasing');
holdBtn.setAttribute('aria-label',getOrbAriaLabel(false));
holdBtn.setAttribute('data-cantor-label',getCantorBarText(false,false));
}
var curTempo=CHANT_TEMPOS[state.chantTempo]||CHANT_TEMPOS.normal;
player.releaseChantHold(measureData,{
includeChords:state.chantChords,
bpm:curTempo.bpm,
onNoteStart:function(nIdx,noteInfo){
setScoreHighlight(toneScoreKey,'note',nIdx,true);
if(noteInfo)showLiveChantNote(nIdx,noteInfo);
},
onNoteEnd:function(nIdx){
setScoreHighlight(toneScoreKey,'note',nIdx,false);
fadeLiveChantNote(nIdx,false);
},
onHarmStart:function(hIdx){setScoreHighlight(toneScoreKey,'harm',hIdx,true);},
onHarmEnd:function(hIdx){setScoreHighlight(toneScoreKey,'harm',hIdx,false);},
onDone:function(){
if(chantState.phase!=='releasing'||chantState.stepIdx!==releasedIdx)return;
clearScoreHighlights(toneScoreKey);
clearLiveChantNotes(false);
if(chantState.stepIdx + 1<chantState.steps.length){
chantState.stepIdx +=1;
chantState.phase='idle';
var nextEl=els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(nextEl);
syncChantDockInPlace();
}else{
chantState.stepIdx=chantState.steps.length;
chantState.phase='done';
renderChantDock();
}
}
});
triggerChantHaptic(CHANT_HAPTICS.popOut);
}
function syncAntiphonButtons(playing){
var dockBtn=els.chantDock?els.chantDock.querySelector('[data-od-chant="play-ant"]'):null;
if(dockBtn){
dockBtn.classList.toggle('is-playing',Boolean(playing));
dockBtn.textContent=playing?'\u25a0':'\u266a';
var antLbl=playing?'Detener Ant\u00edfona':'Escuchar Ant\u00edfona';
dockBtn.setAttribute('title',antLbl);
dockBtn.setAttribute('aria-label',antLbl);
}
var inlineBtns=els.psalmSection?els.psalmSection.querySelectorAll('.od-ant-inline-play'):[];
for(var i=0;i<inlineBtns.length;i++){
inlineBtns[i].classList.toggle('is-playing',Boolean(playing));
inlineBtns[i].textContent=playing?'\u25a0 Detener':'\u25b6 Escuchar';
}
}
async function toggleDockAntiphon(){
stopHmPlayback(true);
state.activeDockFocus='psalm';
var player=getPianoPlayer();
var dockBtn=els.chantDock&&els.chantDock.querySelector('[data-od-chant="play-ant"]');
var inlineActive=els.psalmSection&&els.psalmSection.querySelector('.od-ant-inline-play.is-playing');
var alreadyPlaying=Boolean((dockBtn&&dockBtn.classList.contains('is-playing'))||inlineActive);
if(!player||!chantState.antKey)return;
if(typeof player.unlockAudio==='function')player.unlockAudio();
if(alreadyPlaying){
stopAntiphonHold(true);
resetAntiphonCursor();
player.stopScore();
syncAntiphonButtons(false);
return;
}
var assets=await getMusicAssets();
var xml=assets.antiphons&&assets.antiphons[chantState.antKey];
if(!xml)return;
var parsed=verovioState.parsedScoreCache[chantState.antKey];
if(!parsed){
parsed=player.parseMusicXmlScore(xml);
verovioState.parsedScoreCache[chantState.antKey]=parsed;
}
stopAntiphonHold(true);
resetAntiphonCursor();
player.stopScore();
chantState.phase='idle';
updateHalfLineVisuals();
clearScoreHighlights(chantState.antScoreDomId);
var antHarms=[];
if(chantState.antScoreDomId){
if(chantState._antCachedDomId!==chantState.antScoreDomId||!chantState._antCachedHarms){
var antHost=document.getElementById(chantState.antScoreDomId);
chantState._antCachedDomId=chantState.antScoreDomId;
chantState._antCachedHarms=antHost?antHost.querySelectorAll('svg g.harm'):[];
}
antHarms=chantState._antCachedHarms;
}
var antFactor=state.chantTempo==='slow'?0.88:(state.chantTempo==='brisk'?1.12:1);
syncAntiphonButtons(true);
player.playScore(parsed,{
includeChords:state.chantChords,
tempoFactor:antFactor,
onStart:function(totalMs,timingInfo){
if(timingInfo)startAntiphonBallLoop(parsed,timingInfo);
},
onHarmStart:function(i){if(antHarms[i])antHarms[i].classList.add('od-harm-playing');},
onHarmEnd:function(i){if(antHarms[i])antHarms[i].classList.remove('od-harm-playing');},
onStop:function(){
stopAntiphonBallLoop(true);
clearScoreHighlights(chantState.antScoreDomId);
syncAntiphonButtons(false);
}
});
}
function slHeartSvg(filled,cls){
return '<svg class="' +(cls||'sl-heart-ico')+(filled?' is-filled':'')+ '" viewBox="0 0 24 24" aria-hidden="true" focusable="false">' +
'<path d="M12 21.35l-1.45-1.32C5.4 15.36 2 12.28 2 8.5 2 5.42 4.42 3 7.5 3c1.74 0 3.41.81 4.5 2.09C13.09 3.81 14.76 3 16.5 3 19.58 3 22 5.42 22 8.5c0 3.78-3.4 6.86-8.55 11.54L12 21.35z" ' +
(filled?'fill="currentColor" stroke="currentColor" stroke-width="1.2"':'fill="none" stroke="currentColor" stroke-width="2"')+
' stroke-linejoin="round"/></svg>';
}
function getFavoritesSet(){
var map={};
for(var i=0;i<state.favoritePsalms.length;i++)map[state.favoritePsalms[i]]=true;
return map;
}
function getTodayPsalmContext(psalmInfo){
var pInfo=psalmInfo||resolveDailyPsalms(state.date,state.office,state.calendar);
var todaySlugs={};
var slots=[];
if(pInfo&&pInfo.all){
var defs=[
{office:'morning',vespersPick:0,label:'Ma\u00f1ana',ref:pInfo.all.m},
{office:'evening',vespersPick:0,label:'Tarde I',ref:pInfo.all.v&&pInfo.all.v[0]},
{office:'evening',vespersPick:1,label:'Tarde II',ref:pInfo.all.v&&pInfo.all.v[1]},
{office:'night',vespersPick:0,label:'Noche',ref:pInfo.all.v&&pInfo.all.v[1]}
];
for(var i=0;i<defs.length;i++){
if(!defs[i].ref)continue;
var sl=resolvePsalmSlug(defs[i].ref,state.psalterIndex);
if(sl)todaySlugs[sl]=true;
slots.push({
office:defs[i].office,
vespersPick:defs[i].vespersPick,
label:defs[i].label,
ref:defs[i].ref,
slug:sl
});
}
}
return{psalmInfo:pInfo,todaySlugs:todaySlugs,slots:slots};
}
function toggleFavoriteSlug(slug){
if(!slug)return;
var idx=state.favoritePsalms.indexOf(slug);
if(idx!==-1){
state.favoritePsalms.splice(idx,1);
showToast('Quitado de favoritos');
}else{
state.favoritePsalms.push(slug);
showToast('Guardado en favoritos');
}
persistPrefs();
}
function closePsalmPicker(){
if(!state.pickerOpen)return;
clearDebouncedSearch('picker');
state.pickerOpen=false;
if(els.pickerLayer){
els.pickerLayer.hidden=true;
els.pickerLayer.innerHTML='';
}
}
function selectPsalmSlug(slug){
state.selectedPsalmSlug=slug||null;
state.selectedModeOverride=null;
state.forceFullChapter=false;
chantState.stepIdx=0;
closePsalmPicker();
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}
function stepPsalm(delta){
var sorted=state.psalterIndex?sortPsalmSlugs(Object.keys(state.psalterIndex)):[];
if(!sorted.length)return;
var pInfo=resolveDailyPsalms(state.date,state.office,state.calendar);
var appointedRef=state.office==='evening'?pInfo.all.v[state.vespersPick]:pInfo.primary;
var curSlug=state.selectedPsalmSlug||resolvePsalmSlug(appointedRef,state.psalterIndex);
var idx=curSlug?sorted.indexOf(curSlug):-1;
var nextIdx=idx===-1?(delta>0?0:sorted.length - 1):((idx + delta + sorted.length)% sorted.length);
selectPsalmSlug(sorted[nextIdx]);
}
function renderPsalmPickerBody(){
if(!els.pickerLayer||!state.pickerOpen||!state.psalterIndex)return;
var bodyEl=els.pickerLayer.querySelector('[data-sl="picker-body"]');
if(!bodyEl)return;
var ctx=getTodayPsalmContext();
var favs=getFavoritesSet();
var pInfo=ctx.psalmInfo;
var appointedRef=state.office==='evening'?pInfo.all.v[state.vespersPick]:pInfo.primary;
var activeSlug=state.selectedPsalmSlug||resolvePsalmSlug(appointedRef,state.psalterIndex);
var todayPrimarySlug=resolvePsalmSlug(appointedRef,state.psalterIndex);
var clearBtn=els.pickerLayer.querySelector('[data-sl-act="clear-search"]');
if(clearBtn)clearBtn.hidden=!state.pickerQuery;
var modeStripEl=els.pickerLayer.querySelector('[data-sl="mode-strip"]');
if(modeStripEl){
if(state.pickerTab==='modes'){
var modeCounts={};
Object.keys(state.psalterIndex).forEach(function(sl){
var m=state.psalterIndex[sl].m;
if(m)modeCounts[m]=(modeCounts[m]||0)+ 1;
});
var mKeys=Object.keys(MODE_LABELS);
var mChips=['<button type="button" class="sl-mode-chip' +(!state.pickerModeFilter?' is-active':'')+ '" data-sl-mode-pick="">Todos los tonos</button>'];
for(var mi=0;mi<mKeys.length;mi++){
var mk=mKeys[mi];
var shortLbl=MODE_LABELS[mk].replace('Modo ','M');
mChips.push(
'<button type="button" class="sl-mode-chip' +(state.pickerModeFilter===mk?' is-active':'')+ '" data-sl-mode-pick="' + escapeHtml(mk)+ '">' +
escapeHtml(shortLbl)+ ' (' +(modeCounts[mk]||0)+ ')' +
'</button>'
);
}
modeStripEl.hidden=false;
modeStripEl.innerHTML=mChips.join('');
}else{
modeStripEl.hidden=true;
modeStripEl.innerHTML='';
}
}
if(state.pickerTab==='today'&&!state.pickerQuery.trim()){
var seasonLabel=(pInfo&&pInfo.season&&pInfo.season.label)?pInfo.season.label:'Tabla p. 340';
var cards=ctx.slots.map(function(slot){
var meta=slot.slug?state.psalterIndex[slot.slug]:null;
var isCur=(state.office===slot.office&&(slot.office!=='evening'||state.vespersPick===slot.vespersPick)&&!state.selectedPsalmSlug);
var hasAnt=Boolean(meta&&meta.a);
var modeTxt=meta&&meta.m?(MODE_LABELS[meta.m]||meta.m):'Texto b\u00edblico';
return(
'<button type="button" class="sl-today-card' +(isCur?' is-active':'')+ '" data-sl-pick-today="' + escapeHtml(slot.office + '|' + slot.vespersPick)+ '">' +
'<span class="sl-today-office">' + escapeHtml(slot.label)+ '</span>' +
'<span class="sl-today-ref">Salmo ' + escapeHtml(slot.ref)+(hasAnt?' \u266a':'')+ '</span>' +
'<span class="sl-today-meta">' + escapeHtml(modeTxt)+(meta&&meta.inc?(' \u00b7 ' + escapeHtml(meta.inc)):'')+ '</span>' +
'</button>'
);
}).join('');
bodyEl.innerHTML=
'<div class="sl-today-head">' + escapeHtml(seasonLabel)+ ' \u00b7 Salmos del d\u00eda (Tabla p. 340)</div>' +
'<div class="sl-today-list">' + cards + '</div>';
return;
}
var filtered=filterPsalms(state.psalterIndex,{
tab:state.pickerTab,
modeFilter:state.pickerModeFilter,
query:state.pickerQuery,
favoritesSet:favs,
todaySlugs:ctx.todaySlugs
});
var countEl=els.pickerLayer.querySelector('[data-sl="picker-count"]');
if(countEl)countEl.textContent=filtered.length + ' salmos';
if(!filtered.length){
var emptyMsg=state.pickerTab==='favorites'&&!state.pickerQuery.trim()
?'A\u00fan no has guardado salmos favoritos. Toca el coraz\u00f3n en cualquier salmo para guardarlo.'
:'No se encontraron salmos con ese criterio.';
bodyEl.innerHTML='<div class="sl-picker-empty">' + escapeHtml(emptyMsg)+ '</div>';
return;
}
var qTrim=state.pickerQuery.trim();
var useList=state.pickerView==='list'||(qTrim&&!/^\d+$/.test(qTrim));
if(!useList){
var tiles=filtered.map(function(slug){
var meta=state.psalterIndex[slug];
var lbl=getPsalmTileLabel(slug);
var isAct=slug===activeSlug;
var isToday=slug===todayPrimarySlug;
var isFav=Boolean(favs[slug]);
var modeShort=meta.m?meta.m.replace(/^modo-0?(\d+).*$/,'M$1'):'';
var cls='sl-psalm-tile' +(isAct?' is-active':'')+(isToday?' is-today':'')+(meta.a?' has-ant':'');
return(
'<button type="button" class="' + cls + '" data-sl-pick="' + escapeHtml(slug)+ '" title="' + escapeHtml(meta.t +(meta.inc?' \u2014 ' + meta.inc:''))+ '">' +
(meta.a?'<span class="sl-tile-badge sl-tile-ant" aria-hidden="true">\u266a</span>':'')+
(isFav?'<span class="sl-tile-badge sl-tile-fav" aria-hidden="true">' + slHeartSvg(true)+ '</span>':'')+
'<span class="sl-tile-num">' + escapeHtml(lbl.main)+(lbl.sub?'<span class="sl-tile-sub">:' + escapeHtml(lbl.sub)+ '</span>':'')+ '</span>' +
'<span class="sl-tile-mode">' + escapeHtml(modeShort)+ '</span>' +
'</button>'
);
}).join('');
bodyEl.innerHTML='<div class="sl-psalm-grid">' + tiles + '</div>';
}else{
var rows=filtered.map(function(slug){
var meta=state.psalterIndex[slug];
var lbl=getPsalmTileLabel(slug);
var isAct=slug===activeSlug;
var isToday=slug===todayPrimarySlug;
var isFav=Boolean(favs[slug]);
var modeTxt=meta.m?(MODE_LABELS[meta.m]||meta.m):'';
return(
'<div class="sl-psalm-row' +(isAct?' is-active':'')+(isToday?' is-today':'')+ '">' +
'<button type="button" class="sl-row-main" data-sl-pick="' + escapeHtml(slug)+ '">' +
'<span class="sl-row-num">' + escapeHtml(lbl.main)+(lbl.sub?'<small>:' + escapeHtml(lbl.sub)+ '</small>':'')+ '</span>' +
'<span class="sl-row-body">' +
'<span class="sl-row-top">' +
'<span class="sl-row-title">' + escapeHtml(meta.t)+ '</span>' +
(meta.a?'<span class="sl-row-tag is-ant">\u266a Ant\u00edfona</span>':'')+
(modeTxt?'<span class="sl-row-tag">' + escapeHtml(modeTxt)+ '</span>':'')+
'</span>' +
(meta.inc?'<span class="sl-row-inc">' + escapeHtml(meta.inc)+ '</span>':'')+
'</span>' +
'</button>' +
'<button type="button" class="sl-row-fav' +(isFav?' is-fav':'')+ '" data-sl-fav="' + escapeHtml(slug)+ '" aria-pressed="' +(isFav?'true':'false')+ '" aria-label="' +(isFav?'Quitar de favoritos':'Guardar en favoritos')+ '">' + slHeartSvg(isFav)+ '</button>' +
'</div>'
);
}).join('');
bodyEl.innerHTML='<div class="sl-psalm-list">' + rows + '</div>';
}
}
function renderPsalmPicker(){
if(!els.pickerLayer)return;
if(!state.pickerOpen){
els.pickerLayer.hidden=true;
els.pickerLayer.innerHTML='';
return;
}
var allCount=state.psalterIndex?Object.keys(state.psalterIndex).length:0;
var antCount=0;
if(state.psalterIndex){
Object.keys(state.psalterIndex).forEach(function(sl){if(state.psalterIndex[sl].a)antCount++;});
}
var favCount=state.favoritePsalms.length;
var tabs=[
{id:'all',label:'Todos (' + allCount + ')'},
{id:'today',label:'Hoy'},
{id:'antiphon',label:'\u266a Ant\u00edfona (' + antCount + ')'},
{id:'classics',label:'Cl\u00e1sicos'},
{id:'modes',label:'Por Tono'},
{id:'favorites',label:'Favoritos' +(favCount?' (' + favCount + ')':''),icon:slHeartSvg(state.pickerTab==='favorites')}
];
var tabsHtml=tabs.map(function(tb){
return '<button type="button" class="sl-picker-tab' +(state.pickerTab===tb.id?' is-active':'')+ '" data-sl-picker-tab="' + tb.id + '">' +(tb.icon||'')+ escapeHtml(tb.label)+ '</button>';
}).join('');
els.pickerLayer.hidden=false;
els.pickerLayer.innerHTML=
'<div class="sl-picker-backdrop" data-sl-act="close-picker"></div>' +
'<div class="sl-picker-sheet" role="dialog" aria-modal="true" aria-label="Explorar el Salterio">' +
'<div class="sl-picker-head">' +
'<div class="sl-picker-title-col">' +
'<span class="sl-picker-title">SALTERIO \u00b7 ORACI\u00d3N DIARIA</span>' +
'<span class="sl-picker-count" data-sl="picker-count">' + allCount + ' salmos</span>' +
'</div>' +
'<div class="sl-picker-head-actions">' +
'<div class="sl-view-toggle" role="group" aria-label="Vista del Salterio">' +
'<button type="button" class="sl-view-btn' +(state.pickerView==='grid'?' is-active':'')+ '" data-sl-view="grid" title="Vista en cuadr\u00edcula" aria-label="Cuadr\u00edcula">\u229e</button>' +
'<button type="button" class="sl-view-btn' +(state.pickerView==='list'?' is-active':'')+ '" data-sl-view="list" title="Vista en lista" aria-label="Lista">\u2261</button>' +
'</div>' +
'<button type="button" class="od-icon-btn sl-picker-close" data-sl-act="close-picker" aria-label="Cerrar selector">\u00d7</button>' +
'</div>' +
'</div>' +
'<div class="sl-picker-search-wrap">' +
'<span class="sl-search-ico" aria-hidden="true">\u2315</span>' +
'<input type="search" class="sl-picker-search" data-od="picker-search" value="' + escapeHtml(state.pickerQuery)+ '" placeholder="Buscar por n\u00famero, verso o ant\u00edfona\u2026" autocomplete="off" spellcheck="false">' +
'<button type="button" class="sl-search-clear" data-sl-act="clear-search" aria-label="Limpiar b\u00fasqueda"' +(state.pickerQuery?'':' hidden')+ '>\u00d7</button>' +
'</div>' +
'<div class="sl-picker-tabs">' + tabsHtml + '</div>' +
'<div class="sl-mode-strip" data-sl="mode-strip" hidden></div>' +
'<div class="sl-picker-body" data-sl="picker-body"></div>' +
'</div>';
renderPsalmPickerBody();
}
var psalmRenderToken=0;
async function renderPsalmSection(psalmInfo){
var myPsalmToken=++psalmRenderToken;
var isPsalmOpen=Boolean(state.psalmOpen);
els.psalmSection.classList.toggle('is-open',isPsalmOpen);
var activePlayer=getPianoPlayer();
if(activePlayer)activePlayer.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
stopAntiphonBallLoop(false);
var tr=TRANSLATIONS[state.translation]||TRANSLATIONS.RVR60;
var appointedRef=state.office==='evening'?psalmInfo.all.v[state.vespersPick]:psalmInfo.primary;
var appointedDisplay='Salmo ' + appointedRef;
var resolvedSlug=state.selectedPsalmSlug||resolvePsalmSlug(appointedRef,state.psalterIndex);
var isCustomPick=Boolean(state.selectedPsalmSlug);
var activeIndexMeta=(resolvedSlug&&state.psalterIndex&&state.psalterIndex[resolvedSlug])?state.psalterIndex[resolvedSlug]:null;
if(!isPsalmOpen){
var fastMode=(!state.forceFullChapter&&activeIndexMeta)?(state.selectedModeOverride||activeIndexMeta.m||null):null;
var fastHeading=(isCustomPick&&activeIndexMeta)?activeIndexMeta.t:appointedDisplay;
var fastBadge=fastMode?((MODE_LABELS[fastMode]||fastMode)+(state.selectedModeOverride?' \u00b7 personalizado':'')):('Texto ' + tr.short);
var pFastKey=(isCustomPick?'1':'0')+ '|' + fastHeading + '|' + fastBadge;
if(renderKeys.psalmCollapsed!==pFastKey){
renderKeys.psalmCollapsed=pFastKey;
els.psalmSection.innerHTML=
'<button type="button" class="od-fold-btn od-psalm-toggle" data-od-act="toggle-psalm" aria-expanded="false">' +
'<div class="od-fold-title-col">' +
'<span class="od-fold-kicker">' +(isCustomPick?'Salterio seleccionado':'Salmo del d\u00eda')+ '</span>' +
'<h3 class="od-psalm-heading">' + escapeHtml(fastHeading)+ '</h3>' +
'<span class="od-psalm-meta">Tabla p. 340 \u00b7 ' + escapeHtml(fastBadge)+ '</span>' +
'</div>' +
'<span class="od-fold-pill">Cantar Salmo \u25be</span>' +
'</button>' +
'<div class="od-psalm-body"></div>';
}
chantState.steps=[];
chantState.psalmInView=false;
renderChantDock();
return;
}
renderKeys.psalmCollapsed=null;
var psalmDoc=resolvedSlug?await getPsalmDoc(resolvedSlug).catch(function(){return null;}):null;
if(myPsalmToken!==psalmRenderToken||!state.psalmOpen)return;
var useSalterio=Boolean(psalmDoc&&!state.forceFullChapter);
var coverage=useSalterio?psalmCoversRequestedRange(psalmDoc,isCustomPick?'':appointedRef):{coversAll:false};
var defaultMode=useSalterio?(psalmDoc.m||null):null;
var activeMode=useSalterio?(state.selectedModeOverride||defaultMode):null;
var hasAntiphon=Boolean(psalmDoc&&psalmDoc.a);
var hasMusic=Boolean(psalmDoc&&(activeMode||hasAntiphon));
var headingText=psalmDoc
?(isCustomPick?psalmDoc.t:appointedDisplay)
:appointedDisplay;
var modeLabel=activeMode?(MODE_LABELS[activeMode]||activeMode):'';
var modeBadge=activeMode?(modeLabel +(state.selectedModeOverride?' \u00b7 personalizado':'')):('Texto ' + tr.short);
var triggerLabel=resolvedSlug?getPsalmTileLabel(resolvedSlug):{main:(appointedRef.split(':')[0]||'\u00b7'),sub:''};
var triggerIncipit=(activeIndexMeta&&activeIndexMeta.inc)||extractPsalmIncipit(psalmDoc)||(psalmDoc?'':'Cargar cap\u00edtulo b\u00edblico');
var isFav=Boolean(resolvedSlug&&state.favoritePsalms.indexOf(resolvedSlug)!==-1);
var modeKeys=Object.keys(MODE_LABELS);
var toneOptions=['<option value="">' +(defaultMode?('Tono asignado: ' + escapeHtml(MODE_LABELS[defaultMode]||defaultMode)):'Elegir tono')+ '</option>'];
for(var mi=0;mi<modeKeys.length;mi++){
var mk=modeKeys[mi];
var mSel=state.selectedModeOverride===mk?' selected':'';
toneOptions.push('<option value="' + escapeHtml(mk)+ '"' + mSel + '>' + escapeHtml(MODE_LABELS[mk])+ '</option>');
}
var toneSelectHtml=(useSalterio&&activeMode)
?'<select class="od-psalm-select od-tone-select" data-od="tone-select" aria-label="Cambiar tono del Salmo">' + toneOptions.join('')+ '</select>'
:'';
var vespersToggle='';
if(!isCustomPick&&state.office==='evening'){
vespersToggle=
'<button type="button" class="od-pill-btn' +(state.vespersPick===0?' is-active':'')+ '" data-od-vespers="0">Salmo ' + escapeHtml(psalmInfo.all.v[0])+ '</button>' +
'<button type="button" class="od-pill-btn' +(state.vespersPick===1?' is-active':'')+ '" data-od-vespers="1">Salmo ' + escapeHtml(psalmInfo.all.v[1])+ '</button>';
}
var selectorRowHtml=
'<div class="sl-selector-row">' +
'<button type="button" class="od-icon-btn sl-step-btn" data-od-act="prev-psalm" title="Salmo anterior" aria-label="Salmo anterior">\u2039</button>' +
'<button type="button" class="sl-picker-trigger" data-od-act="open-picker" aria-haspopup="dialog" aria-expanded="' +(state.pickerOpen?'true':'false')+ '">' +
'<span class="sl-trigger-num">' + escapeHtml(triggerLabel.main)+(triggerLabel.sub?'<small>:' + escapeHtml(triggerLabel.sub)+ '</small>':'')+ '</span>' +
'<span class="sl-trigger-body">' +
'<span class="sl-trigger-title-row">' +
'<span class="sl-trigger-title">' + escapeHtml(headingText)+ '</span>' +
(hasAntiphon?'<span class="sl-trigger-ant-badge">\u266a Ant\u00edfona</span>':'')+
'</span>' +
(triggerIncipit?'<span class="sl-trigger-incipit">' + escapeHtml(triggerIncipit)+ '</span>':'')+
'</span>' +
'<span class="sl-trigger-caret">Salterio \u25be</span>' +
'</button>' +
'<button type="button" class="od-icon-btn sl-step-btn" data-od-act="next-psalm" title="Siguiente Salmo" aria-label="Siguiente Salmo">\u203a</button>' +
(resolvedSlug?'<button type="button" class="od-icon-btn sl-fav-btn' +(isFav?' is-fav':'')+ '" data-od-act="toggle-fav-current" aria-pressed="' +(isFav?'true':'false')+ '" title="' +(isFav?'Quitar de favoritos':'Guardar en favoritos')+ '" aria-label="' +(isFav?'Quitar de favoritos':'Guardar en favoritos')+ '">' + slHeartSvg(isFav)+ '</button>':'')+
'</div>';
var cantataPsalmLinkHtml=cantataUrl
?'<a class="od-pill-btn" href="' + escapeHtml(cantataUrl +(cantataUrl.indexOf('?')===-1?'?':'&')+ 'vista=salterio' +(resolvedSlug?('&psalm=' + encodeURIComponent(resolvedSlug)):''))+ '">Abrir en Cantata \u2197</a>'
:'';
var toolbarHtml=
'<div class="od-psalm-toolbar">' +
selectorRowHtml +
'<div class="od-psalm-chips">' +
(isCustomPick?'<button type="button" class="od-pill-btn" data-od-act="psalm-back-today">\u21a9 ' + escapeHtml(appointedDisplay)+ '</button>':'')+
vespersToggle +
toneSelectHtml +
(activeMode&&useSalterio?'<button type="button" class="od-pill-btn od-psalm-inst-cta' +(state.instrumentMode?' is-active':'')+ '" data-od-act="toggle-inst-mode">Modo Instrumento</button>':'')+
(hasMusic?'<button type="button" class="od-pill-btn' +(state.showMusic?' is-active':'')+ '" data-od-act="toggle-music">\u266a Partitura</button>':'')+
(psalmDoc&&!state.forceFullChapter?'<button type="button" class="od-pill-btn' +(state.showPointing?' is-active':'')+ '" data-od-act="toggle-pointing">| Puntuaci\u00f3n</button>':'')+
(hasAntiphon?'<button type="button" class="od-pill-btn' +(state.showAntiphon?' is-active':'')+ '" data-od-act="toggle-antiphon">Ant\u00edfona</button>':'')+
cantataPsalmLinkHtml +
'</div>' +
'</div>';
var headerHtml=
'<button type="button" class="od-fold-btn od-psalm-toggle" data-od-act="toggle-psalm" aria-expanded="true">' +
'<div class="od-fold-title-col">' +
'<span class="od-fold-kicker">' +(isCustomPick?'Salterio seleccionado':'Salmo del d\u00eda')+ '</span>' +
'<h3 class="od-psalm-heading">' + escapeHtml(headingText)+ '</h3>' +
'<span class="od-psalm-meta">Tabla p. 340 \u00b7 ' + escapeHtml(modeBadge)+ '</span>' +
'</div>' +
'<span class="od-fold-pill">Ocultar \u25b4</span>' +
'</button>';
var toolbarBlock=
'<div class="od-psalm-header">' +
toolbarHtml +
'</div>';
var bodyParts=[];
var scoreSlots=[];
chantState.steps=[];
chantState.phase='idle';
chantState.activePointerId=null;
stopAntiphonProgress();
chantState.antParsed=null;
chantState.toneMeasures=null;
chantState.modeKey=activeMode;
if(chantState.toneSvgModeKey!==activeMode){
chantState.toneSvgHtml='';
chantState.toneSvgModeKey=null;
}
if(useSalterio&&chantState.modeKey){
await ensurePsalterAndMusicLoaded();
if(myPsalmToken!==psalmRenderToken||!state.psalmOpen)return;
if(activePlayer&&typeof activePlayer.parsePsalmToneMeasures==='function'&&state.tonesXml&&state.tonesXml[chantState.modeKey]){
chantState.toneMeasures=activePlayer.parsePsalmToneMeasures(state.tonesXml[chantState.modeKey]);
}
}
chantState.antKey=(useSalterio&&hasAntiphon)?resolvedSlug:null;
chantState.antText=(useSalterio&&hasAntiphon)?psalmDoc.a:'';
chantState.toneScoreDomId=null;
chantState.antScoreDomId=null;
chantState._antCachedDomId=null;
chantState._antCachedHarms=null;
if(useSalterio){
function pushAntiphonStep(){
var sIdx=chantState.steps.length;
chantState.steps.push({
stepIdx:sIdx,
verseLabel:'Ant\u00edfona',
measureIdx:-1,
kind:'antiphon',
holdHtml:escapeHtml(psalmDoc.a),
releaseHtml:''
});
return sIdx;
}
var useAnt=hasAntiphon&&state.showAntiphon;
var hasAntMusic=Boolean(useAnt&&((state.antiphonsXml&&state.antiphonsXml[resolvedSlug])||psalmDoc.a));
if(useAnt){
var openAntStepIdx=pushAntiphonStep();
if(state.showMusic){
var antDomId=nextDomId('od-score-ant-');
chantState.antScoreDomId=antDomId;
scoreSlots.push({domId:antDomId,kind:'antiphon',key:resolvedSlug});
bodyParts.push(
'<div class="od-antiphon-block is-score-open" data-od-step="' + openAntStepIdx + '">' +
'<div class="od-antiphon-head"><div class="od-antiphon-label">Ant\u00edfona</div></div>' +
'<div class="od-score-wrap od-ant-score-wrap">' +
'<div id="' + antDomId + '"><div class="od-score-loading">Cargando partitura de la ant\u00edfona...</div></div>' +
'</div>' +
'<div class="od-antiphon-text is-subtext">' + escapeHtml(psalmDoc.a)+ '</div>' +
'</div>'
);
}else{
bodyParts.push(
'<div class="od-antiphon-block" data-od-step="' + openAntStepIdx + '">' +
'<div class="od-antiphon-head">' +
'<div class="od-antiphon-label">Ant\u00edfona</div>' +
'<button type="button" class="od-ant-inline-play" data-od-act="play-antiphon-inline">\u25b6 Escuchar</button>' +
'</div>' +
'<div class="od-antiphon-text">' +
(hasAntMusic?'<span class="od-sung-note" aria-label="Cantado">\u266a</span>':'')+
escapeHtml(psalmDoc.a)+
'</div>' +
'</div>'
);
}
}
if(state.showMusic&&activeMode){
var toneDomId=nextDomId('od-score-tone-');
chantState.toneScoreDomId=toneDomId;
scoreSlots.push({domId:toneDomId,kind:'tone',key:activeMode});
bodyParts.push(
'<div class="od-score-wrap">' +
'<div class="od-score-label">Tono del Salmo \u00b7 ' + escapeHtml(MODE_LABELS[activeMode]||activeMode)+ '</div>' +
'<div id="' + toneDomId + '"><div class="od-score-loading">Cargando partitura del tono...</div></div>' +
'</div>'
);
}
var allowedSet=(!isCustomPick&&coverage.coversAll)?parseVerseSet(appointedRef):null;
var numMeasures=(activeMode==='modo-09-am'||activeMode==='modo-10-e')?4:2;
var toneCursor=0;
var versesHtml=[];
var lastKeptWasSkipped=false;
var blocks=psalmDoc.b||[];
function buildSegmentedLines(rawText,verseLabel,kind){
var lines=String(rawText||'').split('\n').filter(function(ln){return ln.trim().length>0;});
var lineHtmls=[];
for(var li=0;li<lines.length;li++){
var segs=splitPointedHalfVerse(lines[li],state.showPointing);
var stepIdx=chantState.steps.length;
var measureIdx=toneCursor;
var isPartB=(li % 2===1);
toneCursor=(toneCursor + 1)% numMeasures;
chantState.steps.push({
stepIdx:stepIdx,
verseLabel:verseLabel,
measureIdx:measureIdx,
kind:kind,
holdHtml:segs.holdHtml,
releaseHtml:segs.releaseHtml
});
lineHtmls.push(
'<span class="od-half-line' +(isPartB?' is-part-b':'')+ '" data-od-step="' + stepIdx + '" data-od-measure="' + measureIdx + '">' +
'<span class="od-part-tag" aria-hidden="true">' + PART_NUMERALS[measureIdx % 4]+ '</span>' +
'<span class="od-seg-hold">' + segs.holdHtml + '</span>' +
'<span class="od-seg-release">' + segs.releaseHtml + '</span>' +
'</span>'
);
}
return lineHtmls.join('');
}
for(var bi=0;bi<blocks.length;bi++){
var blk=blocks[bi];
if(blk[0]==='a'){
if(!useAnt||lastKeptWasSkipped)continue;
toneCursor=0;
var midAntStepIdx=pushAntiphonStep();
versesHtml.push(
'<div class="od-antiphon-block" data-od-step="' + midAntStepIdx + '">' +
'<div class="od-antiphon-head">' +
'<div class="od-antiphon-label">Ant\u00edfona</div>' +
'<button type="button" class="od-ant-inline-play" data-od-act="play-antiphon-inline">\u25b6 Escuchar</button>' +
'</div>' +
'<div class="od-antiphon-text">' + escapeHtml(psalmDoc.a)+ '</div>' +
'</div>'
);
continue;
}
var vNum=blk[0];
var vText=blk[1];
if(allowedSet&&vNum!=null&&!allowedSet[vNum]){
lastKeptWasSkipped=true;
continue;
}
lastKeptWasSkipped=false;
var vLabel=vNum!=null?('Vers\u00edculo ' + vNum):'Vers\u00edculo';
versesHtml.push(
'<div class="od-psalm-verse">' +
'<span class="od-psalm-vnum">' +(vNum!=null?escapeHtml(vNum):'')+ '</span>' +
'<div class="od-psalm-vtext">' + buildSegmentedLines(vText,vLabel,'verse')+ '</div>' +
'</div>'
);
}
bodyParts.push('<div class="od-psalm-verses">' + versesHtml.join('')+ '</div>');
if(useAnt){
var closeAntStepIdx=pushAntiphonStep();
bodyParts.push(
'<div class="od-antiphon-block" data-od-step="' + closeAntStepIdx + '">' +
'<div class="od-antiphon-head">' +
'<div class="od-antiphon-label">Ant\u00edfona</div>' +
'<button type="button" class="od-ant-inline-play" data-od-act="play-antiphon-inline">\u25b6 Escuchar</button>' +
'</div>' +
'<div class="od-antiphon-text">' + escapeHtml(psalmDoc.a)+ '</div>' +
'</div>'
);
}
toneCursor=0;
bodyParts.push(
'<div class="od-psalm-gloria">' +
'<span class="od-psalm-gloria-icon">' + doxologySvg()+ '</span>' +
'<div>' + buildSegmentedLines(GLORIA_PATRI_POINTED,'Gloria Patri','gloria')+ '</div>' +
'</div>'
);
if(chantState.stepIdx>=chantState.steps.length)chantState.stepIdx=0;
if(!isCustomPick&&!coverage.coversAll){
bodyParts.push(
'<div class="od-psalm-note">' +
'<span>Salterio del <i>Himnario Luterano</i> (vv. ' + coverage.minV + '\u2013' + coverage.maxV + ').</span>' +
'<button type="button" class="od-pill-btn" data-od-act="psalm-full-api">Cargar cap\u00edtulo completo (' + escapeHtml(tr.short)+ ')</button>' +
'</div>'
);
}
}else{
var apiTargetRef=isCustomPick&&psalmDoc?psalmDoc.t:appointedDisplay;
var psalmBodyId=nextDomId('od-psalm-api-');
bodyParts.push(
'<div id="' + psalmBodyId + '" class="od-reading-body">' +
'<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>' +
'</div>' +
'<div class="od-psalm-gloria">' +
'<span class="od-psalm-gloria-icon">' + doxologySvg()+ '</span>' +
'<div>' + formatPointed(GLORIA_PATRI_POINTED,state.showPointing)+ '</div>' +
'</div>' +
(psalmDoc&&state.forceFullChapter
?'<div class="od-psalm-note"><button type="button" class="od-pill-btn" data-od-act="psalm-salterio-back">Volver al Salterio puntuado</button></div>'
:'<div class="od-psalm-note">Este Salmo no est\u00e1 impreso en el Salterio del HL; texto cargado en ' + escapeHtml(tr.short)+ '.</div>')
);
els.psalmSection.innerHTML=headerHtml + '<div class="od-psalm-body">' + toolbarBlock + bodyParts.join('')+ '</div>';
renderChantDock();
fetchPassageHtml(apiTargetRef,state.translation,proxyUrl,apiKey)
.then(function(html){
var box=document.getElementById(psalmBodyId);
if(box)box.innerHTML=html;
})
.catch(function(){
var box=document.getElementById(psalmBodyId);
if(box){
var bgUrl='https://www.biblegateway.com/passage/?search=' + encodeURIComponent(apiTargetRef)+ '&version=' + encodeURIComponent(tr.bgCode);
box.innerHTML=
'<div class="od-error-box">' +
'<span>No se pudo cargar ' + escapeHtml(apiTargetRef)+ '.</span>' +
'<span><button type="button" class="od-pill-btn" data-od-act="retry-psalm">Reintentar</button> ' +
'<a class="od-ext-link" href="' + bgUrl + '" target="_blank" rel="noopener">BibleGateway \u2197</a></span>' +
'</div>';
}
});
return;
}
els.psalmSection.innerHTML=headerHtml + '<div class="od-psalm-body">' + toolbarBlock + bodyParts.join('')+ '</div>';
chantState.psalmInView=checkPsalmInViewport();
renderChantDock();
if(state.instrumentMode&&chantState.modeKey)ensureChantToneMeasures().catch(function(){});
if(scoreSlots.length)mountScores(scoreSlots);
}
function renderReadingsSection(lectResult){
if(!lectResult||!lectResult.entry){
els.readingsSec.innerHTML='<div class="od-error-box">No se encontraron lecturas para esta fecha.</div>';
return;
}
var entry=lectResult.entry;
var items=[
{label:'Primera Lectura (Maitines)',ref:entry.r1},
{label:'Segunda Lectura (V\u00edsperas)',ref:entry.r2}
];
var cardsHtml=['<h3 class="od-section-title">Lecturas</h3>'];
var loadQueue=[];
for(var i=0;i<items.length;i++){
var domId=nextDomId('od-read-body-' + i + '-');
var isOpen=Boolean(state.readingsOpen[i]);
if(isOpen)loadQueue.push({domId:domId,ref:items[i].ref});
cardsHtml.push(
'<article class="od-reading-card' +(isOpen?' is-open':'')+ '" data-od-reading-idx="' + i + '">' +
'<button type="button" class="od-fold-btn od-reading-toggle" data-od-reading-toggle="' + i + '" aria-expanded="' +(isOpen?'true':'false')+ '">' +
'<div class="od-fold-title-col">' +
'<span class="od-reading-label">' + escapeHtml(items[i].label)+ '</span>' +
'<span class="od-reading-ref">' + escapeHtml(items[i].ref)+ '</span>' +
'</div>' +
'<span class="od-fold-pill">' +(isOpen?'Ocultar \u25b4':'Leer lectura \u25be')+ '</span>' +
'</button>' +
'<div id="' + domId + '" class="od-reading-body" data-od-reading-ref="' + escapeHtml(items[i].ref)+ '" data-od-loaded="' +(isOpen?'1':'0')+ '">' +
'<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>' +
'</div>' +
'</article>'
);
}
if(entry.opt&&entry.opt.length){
var optBtns=entry.opt.map(function(optRef,idx){
return '<button type="button" class="od-pill-btn" data-od-opt-ref="' + escapeHtml(optRef)+ '" data-od-opt-idx="' + idx + '">+ Lectura continua opcional: ' + escapeHtml(optRef)+ '</button>';
}).join('');
cardsHtml.push('<div class="od-opt-wrap" data-od="opt-wrap">' + optBtns + '</div>');
}
els.readingsSec.innerHTML=cardsHtml.join('');
loadQueue.forEach(function(job){
loadReadingIntoDom(job.domId,job.ref);
});
}
function loadReadingIntoDom(domId,ref){
var tr=TRANSLATIONS[state.translation]||TRANSLATIONS.RVR60;
fetchPassageHtml(ref,state.translation,proxyUrl,apiKey)
.then(function(html){
var box=document.getElementById(domId);
if(box)box.innerHTML=html;
})
.catch(function(){
var box=document.getElementById(domId);
if(!box)return;
var bgUrl='https://www.biblegateway.com/passage/?search=' + encodeURIComponent(ref)+ '&version=' + encodeURIComponent(tr.bgCode);
box.innerHTML=
'<div class="od-error-box">' +
'<span>No se pudo cargar \u00ab' + escapeHtml(ref)+ '\u00bb (' + escapeHtml(tr.short)+ '). Verifica tu conexi\u00f3n.</span>' +
'<span><button type="button" class="od-pill-btn" data-od-retry-dom="' + escapeHtml(domId)+ '" data-od-retry-ref="' + escapeHtml(ref)+ '">Reintentar</button> ' +
'<a class="od-ext-link" href="' + bgUrl + '" target="_blank" rel="noopener">Leer en BibleGateway \u2197</a></span>' +
'</div>';
});
}
function shortestDegDelta(fromDeg,toDeg){
var d=((toDeg - fromDeg)% 360 + 540)% 360 - 180;
return d;
}
function truncateWheelLabel(str,maxLen){
var s=String(str||'');
return s.length>maxLen?s.slice(0,maxLen - 1)+ '\u2026':s;
}
var WHEEL_CX=350;
var WHEEL_CY=1080;
var WHEEL_LABEL_R=703;
function stopWheelAnim(){
if(cyUi.animRaf&&typeof cancelAnimationFrame!=='undefined'){
cancelAnimationFrame(cyUi.animRaf);
}
cyUi.animRaf=null;
}
function applyWheelRotation(deg){
cyUi.wheelRotDeg=deg;
if(!els.churchYear)return;
var rotor=els.churchYear.querySelector('.od-wheel-rotor');
if(rotor){
rotor.setAttribute('transform','rotate(' + deg.toFixed(2)+ ' ' + WHEEL_CX + ' ' + WHEEL_CY + ')');
}
}
function animateWheelTo(targetDeg,durationMs){
stopWheelAnim();
var reduced=typeof window!=='undefined'&&window.matchMedia&&window.matchMedia('(prefers-reduced-motion: reduce)').matches;
var dur=durationMs||340;
var startDeg=cyUi.wheelRotDeg;
var delta=shortestDegDelta(startDeg,targetDeg);
if(reduced||Math.abs(delta)<0.25||typeof requestAnimationFrame==='undefined'){
applyWheelRotation(targetDeg);
return;
}
var t0=typeof performance!=='undefined'?performance.now():Date.now();
function step(now){
var elapsed=(now||Date.now())- t0;
var p=Math.min(1,elapsed / dur);
var ease=1 - Math.pow(1 - p,3);
applyWheelRotation(startDeg + delta*ease);
if(p<1){
cyUi.animRaf=requestAnimationFrame(step);
}else{
cyUi.animRaf=null;
}
}
cyUi.animRaf=requestAnimationFrame(step);
}
function formatShortEsDate(d){
try{
return d.toLocaleDateString('es-ES',{day:'numeric',month:'short',year:'numeric'});
}catch(_){
return formatDateISO(d);
}
}
function renderReadingChipsHtml(item,cardKey){
if(!item||!item.readings)return '';
var defs=[
{k:'r1',lbl:'1.\u00aa'},
{k:'ps',lbl:'Sal'},
{k:'r2',lbl:'2.\u00aa'},
{k:'g',lbl:'Ev'}
];
var out=[];
for(var i=0;i<defs.length;i++){
var d=defs[i];
var val=item.readings[d.k];
if(!val)continue;
var isAct=cyUi.activeReader&&cyUi.activeReader.cardKey===cardKey&&cyUi.activeReader.key===d.k;
out.push(
'<button type="button" class="od-cy-reading-chip' +(isAct?' is-active':'')+ '"' +
' data-od-cy-ref="' + escapeHtml(val)+ '"' +
' data-od-cy-card="' + escapeHtml(cardKey)+ '"' +
' data-od-cy-rkey="' + d.k + '"' +
' data-od-cy-title="' + escapeHtml(item.title)+ '"' +
' data-od-cy-lbl="' + d.lbl + '">' +
'<b>' + d.lbl + ':</b> ' + escapeHtml(val)+
'</button>'
);
}
return '<div class="od-cy-chips">' + out.join('')+ '</div>';
}
function getCyItemExtras(item){
if(!item||!state.churchYear)return{art:'',summary:null};
var artMap=state.churchYear.art||{};
var sumMap=state.churchYear.summaries||{};
var art=artMap[item.dayId]||(item.coFeast&&artMap[item.coFeast.id])||'';
var summary=sumMap[item.dayId]||(item.coFeast&&sumMap[item.coFeast.id])||null;
return{art:art,summary:summary};
}
function renderSundayCardHtml(item,badgeLabel,cardKey,isTodayCard){
if(!item)return '';
var colorClass='od-cy-c-' +(item.color||'green');
var ex=getCyItemExtras(item);
var artHtml=ex.art
?'<img class="od-cy-sun-art" src="data:image/png;base64,' + ex.art + '" alt="" width="64" height="64">'
:'';
var sumHtml='';
if(ex.summary&&(ex.summary.t||ex.summary.s)){
sumHtml=
'<div class="od-cy-sun-sum">' +
(ex.summary.t?'<div class="od-cy-sun-theme">' + escapeHtml(ex.summary.t)+ '</div>':'')+
(ex.summary.s?'<p class="od-cy-sun-summary">' + escapeHtml(ex.summary.s)+ '</p>':'')+
'</div>';
}
return(
'<article class="od-cy-sunday-card ' + colorClass +(isTodayCard?' is-today':'')+ '">' +
'<div class="od-cy-sun-head">' +
'<div class="od-cy-sun-head-info">' +
'<div class="od-cy-card-top"><span>' + escapeHtml(badgeLabel)+ '</span></div>' +
'<div class="od-cy-sun-title">' + escapeHtml(item.title)+(item.latin?' <span class="od-cy-latin">(' + escapeHtml(item.latin)+ ')</span>':'')+ '</div>' +
'<div class="od-cy-sun-date">' + escapeHtml(formatShortEsDate(item.date))+(item.coFeast?(' \u00b7 Conmemora: ' + escapeHtml(item.coFeast.title)):'')+ '</div>' +
'</div>' +
artHtml +
'</div>' +
sumHtml +
renderReadingChipsHtml(item,cardKey)+
'</article>'
);
}
async function loadCyReaderPassage(){
if(!els.churchYear||!cyUi.activeReader)return;
var bodyEl=els.churchYear.querySelector('[data-od-cy="reader-body"]');
if(!bodyEl)return;
var ref=cyUi.activeReader.ref;
var tr=TRANSLATIONS[state.translation]||TRANSLATIONS.RVR60;
try{
var html=await fetchPassageHtml(ref,state.translation,proxyUrl,apiKey);
var cur=els.churchYear&&els.churchYear.querySelector('[data-od-cy="reader-body"]');
if(cur&&cyUi.activeReader&&cyUi.activeReader.ref===ref)cur.innerHTML=html;
}catch(_){
var curErr=els.churchYear&&els.churchYear.querySelector('[data-od-cy="reader-body"]');
if(curErr){
var bgUrl='https://www.biblegateway.com/passage/?search=' + encodeURIComponent(ref)+ '&version=' + encodeURIComponent(tr.bgCode);
curErr.innerHTML=
'<div class="od-error-box">' +
'<span>No se pudo cargar \u00ab' + escapeHtml(ref)+ '\u00bb (' + escapeHtml(tr.short)+ ').</span>' +
'<a class="od-ext-link" href="' + bgUrl + '" target="_blank" rel="noopener">BibleGateway \u2197</a>' +
'</div>';
}
}
}
function renderChurchYear(preserveRot){
if(!els.churchYear)return;
var banner;
if(state.churchYear){
banner=getChurchYearBannerInfo(state.date,state.churchYear);
}else{
var fallbackSea=resolveDailySeason(state.date);
var fallbackColor=(CY_SEASON_INFO[fallbackSea.id]&&CY_SEASON_INFO[fallbackSea.id].color)||'green';
banner={
weekTitle:fallbackSea.label||'A\u00f1o Lit\u00fargico',
seasonDisplay:CY_SEASON_DISPLAY[fallbackSea.id]||fallbackSea.label||'',
seasonFocus:CY_SEASON_FOCUS[fallbackSea.id]||'',
colorKey:fallbackColor,
feastNote:''
};
}
var bannerColor=escapeHtml(banner.colorKey||'green');
var liveHex=LIVING_COLOR_HEX[banner.colorKey]||LIVING_COLOR_HEX.green;
if(liveHex){
root.style.setProperty('--od-season',liveHex.main);
root.style.setProperty('--od-season-soft',liveHex.soft);
}
els.churchYear.classList.toggle('is-open',Boolean(state.churchYearOpen&&state.churchYear));
var officeTabsHtml=
'<nav class="od-office-tabs" aria-label="Momento del d\u00eda">' +
OFFICES.map(function(o){
var activeCls=o.id===state.office?' is-active':'';
return '<button type="button" class="od-office-btn' + activeCls + '" data-od-office="' + o.id + '" title="' + o.label + '" aria-label="' + o.label + '">' + officeIconSvg(o.id)+ '</button>';
}).join('')+
'</nav>';
var headerRowHtml=
'<div class="od-cy-header-row">' +
'<button type="button" class="od-cy-toggle-bar" data-od-cy="toggle-open" aria-expanded="' +(state.churchYearOpen&&state.churchYear?'true':'false')+ '">' +
'<div class="od-cy-brand">' +
'<span class="od-cy-banner c-' + bannerColor + '" aria-hidden="true">' + churchYearBannerSvg(banner.colorKey)+ '</span>' +
'<div class="od-cy-title-wrap">' +
'<div class="od-cy-date" data-od="date-subtitle">' + escapeHtml(formatSpanishDate(state.date))+ '</div>' +
'<h3 class="od-cy-title">' + escapeHtml(banner.weekTitle)+ '</h3>' +
'<div class="od-cy-sub">' +
'<span>' + escapeHtml(banner.seasonDisplay)+ '</span>' +
(banner.seasonFocus?'<span class="od-cy-sep" aria-hidden="true">\u00b7</span><span class="od-cy-focus">' + escapeHtml(banner.seasonFocus)+ '</span>':'')+
(banner.feastNote?'<span class="od-cy-sep" aria-hidden="true">\u00b7</span><span class="od-cy-feast-tag">' + escapeHtml(banner.feastNote)+ '</span>':'')+
'</div>' +
'</div>' +
'</div>' +
'</button>' +
'<div class="od-cy-header-actions">' +
officeTabsHtml +
'<button type="button" class="od-settings-btn' +(state.settingsOpen?' is-active':'')+ '" data-od-act="toggle-settings" title="Ajustes de lectura, tema y modo" aria-label="Ajustes" aria-expanded="' +(state.settingsOpen?'true':'false')+ '">' +
'<svg class="od-settings-svg" viewBox="0 0 24 24" width="15" height="15" aria-hidden="true"><path fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" d="M12 15.5A3.5 3.5 0 1 0 12 8.5a3.5 3.5 0 0 0 0 7Z"/><path fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" d="M19.4 15a1.65 1.65 0 0 0 .33 1.82l.06.06a2 2 0 1 1-2.83 2.83l-.06-.06a1.65 1.65 0 0 0-1.82-.33 1.65 1.65 0 0 0-1 1.51V21a2 2 0 1 1-4 0v-.09a1.65 1.65 0 0 0-1-1.51 1.65 1.65 0 0 0-1.82.33l-.06.06a2 2 0 1 1-2.83-2.83l.06-.06a1.65 1.65 0 0 0 .33-1.82 1.65 1.65 0 0 0-1.51-1H3a2 2 0 1 1 0-4h.09a1.65 1.65 0 0 0 1.51-1 1.65 1.65 0 0 0-.33-1.82l-.06-.06a2 2 0 1 1 2.83-2.83l.06.06a1.65 1.65 0 0 0 1.82.33h.08a1.65 1.65 0 0 0 1-1.51V3a2 2 0 1 1 4 0v.09a1.65 1.65 0 0 0 1 1.51 1.65 1.65 0 0 0 1.82-.33l.06-.06a2 2 0 1 1 2.83 2.83l-.06.06a1.65 1.65 0 0 0-.33 1.82v.08a1.65 1.65 0 0 0 1.51 1H21a2 2 0 1 1 0 4h-.09a1.65 1.65 0 0 0-1.51 1Z"/></svg>' +
'<span>Ajustes</span>' +
'</button>' +
(state.churchYear?'<button type="button" class="od-cy-toggle-pill" data-od-cy="toggle-open" aria-expanded="' +(state.churchYearOpen?'true':'false')+ '">' +(state.churchYearOpen?'Ocultar \u25b4':'Ver calendario \u25be')+ '</button>':'')+
'</div>' +
'</div>';
if(!state.churchYearOpen||!state.churchYear){
var cyFastKey=[
formatDateISO(state.date),state.office,state.settingsOpen?'1':'0',
state.churchYear?'1':'0',banner.colorKey,banner.weekTitle,
banner.seasonDisplay,banner.seasonFocus,banner.feastNote
].join('|');
if(renderKeys.cyCollapsed!==cyFastKey){
renderKeys.cyCollapsed=cyFastKey;
renderKeys.cyWheelStatic=null;
els.churchYear.innerHTML=headerRowHtml + '<div class="od-cy-body"></div>';
}
return;
}
renderKeys.cyCollapsed=null;
var sur=getSurroundingSundays(state.date,state.churchYear);
var info=sur.churchYear;
var tl=sur.timeline;
var items=tl.items;
cyUi.items=items;
var totalWeight=0;
for(var i=0;i<items.length;i++){
items[i]._w=(items[i].isMajor||items[i].isSunday)?1.55:(items[i].isCommemoration?0.80:1.05);
totalWeight +=items[i]._w;
}
var cursorDeg=0;
for(var j=0;j<items.length;j++){
var spanDeg=(items[j]._w / Math.max(1,totalWeight))*360;
items[j]._startDeg=cursorDeg;
items[j]._endDeg=cursorDeg + spanDeg;
items[j]._midDeg=cursorDeg + spanDeg / 2;
cursorDeg +=spanDeg;
}
var targetDate=new Date(state.date.getFullYear(),state.date.getMonth(),state.date.getDate());
var targetIso=formatDateISO(targetDate);
var todayIso=formatDateISO(new Date());
var todayAngleDeg=0;
var exactIdx=-1;
for(var k=0;k<items.length;k++){
if(items[k].iso===targetIso){exactIdx=k;break;}
}
if(exactIdx>=0){
todayAngleDeg=items[exactIdx]._midDeg;
}else{
var prevIt=null,nextIt=null;
for(var p=0;p<items.length;p++){
if(items[p].date<targetDate)prevIt=items[p];
else if(!nextIt)nextIt=items[p];
}
if(prevIt&&nextIt){
var frac=diffDays(targetDate,prevIt.date)/ Math.max(1,diffDays(nextIt.date,prevIt.date));
todayAngleDeg=prevIt._midDeg + frac*(nextIt._midDeg - prevIt._midDeg);
}else if(nextIt){
todayAngleDeg=Math.max(0,nextIt._startDeg);
}else{
todayAngleDeg=359;
}
}
cyUi.todayAngleDeg=todayAngleDeg;
var tlKey=info.startYear + ':' + targetIso;
if(!preserveRot||cyUi.lastTimelineKey!==tlKey){
cyUi.wheelRotDeg=-todayAngleDeg;
cyUi.lastTimelineKey=tlKey;
}
var seasonSpans=[];
var monthSpans=[];
for(var si=0;si<items.length;si++){
var cur=items[si];
var lastS=seasonSpans[seasonSpans.length - 1];
if(lastS&&lastS.seasonId===cur.seasonId){
lastS.endDeg=cur._endDeg;
}else{
seasonSpans.push({
seasonId:cur.seasonId,
label:(CY_SEASON_INFO[cur.seasonId]||{}).label||cur.seasonId,
color:(CY_SEASON_INFO[cur.seasonId]||{}).color||cur.color,
startDeg:cur._startDeg,
endDeg:cur._endDeg,
midDeg:cur._midDeg
});
}
var lastM=monthSpans[monthSpans.length - 1];
if(lastM&&lastM.monthIdx===cur.monthIdx){
lastM.endDeg=cur._endDeg;
}else{
monthSpans.push({
monthIdx:cur.monthIdx,
label:CY_MONTH_NAMES[cur.monthIdx]||'',
startDeg:cur._startDeg,
endDeg:cur._endDeg
});
}
}
var miniColorMap={
purple:'var(--od-lit-purple)',blue:'var(--od-lit-blue)',rose:'var(--od-lit-rose)',white:'var(--od-lit-white-bg)',
green:'var(--od-lit-green)',red:'var(--od-lit-red)',scarlet:'var(--od-lit-scarlet)',black:'var(--od-lit-black)'
};
var minimapHtml=
'<div class="od-cy-minimap" title="Toca un tiempo lit\u00fargico para girar la rueda hasta \u00e9l">' +
seasonSpans.map(function(sp){
var spanDeg=sp.endDeg - sp.startDeg;
var pct=((spanDeg / 360)*100).toFixed(3);
var bg=miniColorMap[sp.color]||'var(--od-lit-green)';
return '<button type="button" class="od-cy-mini-seg" style="width:' + pct + '%;background:' + bg + ';" data-od-cy-season="' + escapeHtml(sp.seasonId)+ '" data-od-cy-deg="' +((sp.startDeg + spanDeg*0.25).toFixed(2))+ '" title="' + escapeHtml(sp.label)+ '"></button>';
}).join('')+
'<span class="od-cy-mini-marker" style="left:' + Math.max(0,Math.min(100,(todayAngleDeg / 360)*100)).toFixed(2)+ '%;"></span>' +
'</div>';
var CX=WHEEL_CX,CY=WHEEL_CY;
var defsParts=[
'<pattern id="od-wheel-damask-dark" width="34" height="34" patternUnits="userSpaceOnUse">' +
'<path d="M17 1.5 C21.8 7 24.8 11.4 32.5 17 C24.8 22.6 21.8 27 17 32.5 C12.2 27 9.2 22.6 1.5 17 C9.2 11.4 12.2 7 17 1.5 Z" fill="none" stroke="rgba(255,255,255,0.11)" stroke-width="0.75"/>' +
'<path d="M17 6 C20.4 10.2 22.5 13 28 17 C22.5 21 20.4 23.8 17 28 C13.6 23.8 11.5 21 6 17 C11.5 13 13.6 10.2 17 6 Z" fill="rgba(255,255,255,0.038)"/>' +
'<path d="M16.1 11.2 H17.9 V15.8 H22.8 V18.2 H17.9 V22.8 H16.1 V18.2 H11.2 V15.8 H16.1 Z" fill="rgba(255,255,255,0.085)"/>' +
'</pattern>',
'<pattern id="od-wheel-damask-light" width="34" height="34" patternUnits="userSpaceOnUse">' +
'<path d="M17 1.5 C21.8 7 24.8 11.4 32.5 17 C24.8 22.6 21.8 27 17 32.5 C12.2 27 9.2 22.6 1.5 17 C9.2 11.4 12.2 7 17 1.5 Z" fill="none" stroke="rgba(169,129,52,0.17)" stroke-width="0.75"/>' +
'<path d="M17 6 C20.4 10.2 22.5 13 28 17 C22.5 21 20.4 23.8 17 28 C13.6 23.8 11.5 21 6 17 C11.5 13 13.6 10.2 17 6 Z" fill="rgba(169,129,52,0.055)"/>' +
'<path d="M16.1 11.2 H17.9 V15.8 H22.8 V18.2 H17.9 V22.8 H16.1 V18.2 H11.2 V15.8 H16.1 Z" fill="rgba(169,129,52,0.12)"/>' +
'</pattern>'
];
var seasonArcs=[];
for(var sa=0;sa<seasonSpans.length;sa++){
var ss=seasonSpans[sa];
var sDegSpan=ss.endDeg - ss.startDeg;
var sColor=ss.color||'green';
var sPath=annularSectorPath(CX,CY,977,1015,ss.startDeg,ss.endDeg);
var sTxtId='od-wy-s-' + sa;
var fullSeasonTxt=ss.label.toUpperCase();
var seasonArcLen=17.296*Math.max(0,sDegSpan - 1.2);
var sTxt='';
var sCompact=false;
if(seasonArcLen>=fullSeasonTxt.length*16.0){
sTxt=fullSeasonTxt;
}else if(seasonArcLen>=fullSeasonTxt.length*8.0){
sTxt=fullSeasonTxt;
sCompact=true;
}
if(sTxt){
defsParts.push('<path id="' + sTxtId + '" d="' + arcTextPath(CX,CY,991,ss.startDeg + 0.6,ss.endDeg - 0.6)+ '"/>');
}
var sDamaskFill=sColor==='white'?'url(#od-wheel-damask-light)':'url(#od-wheel-damask-dark)';
seasonArcs.push(
'<g>' +
'<path class="od-wheel-season-arc c-' + sColor + '" d="' + sPath + '"/>' +
'<path class="od-wheel-damask-ov" d="' + sPath + '" fill="' + sDamaskFill + '"/>' +
(sTxt?'<text class="od-wheel-season-txt' +(sCompact?' is-compact':'')+(sColor==='white'?' is-light-bg':'')+ '"><textPath href="#' + sTxtId + '" startOffset="50%" text-anchor="middle">' + escapeHtml(sTxt)+ '</textPath></text>':'')+
'</g>'
);
}
var monthArcs=[];
for(var ma=0;ma<monthSpans.length;ma++){
var mm=monthSpans[ma];
var mDegSpan=mm.endDeg - mm.startDeg;
var mPath=annularSectorPath(CX,CY,615,653,mm.startDeg,mm.endDeg);
var mTxtId='od-wy-m-' + ma;
if(mDegSpan>=4.5){
defsParts.push('<path id="' + mTxtId + '" d="' + arcTextPath(CX,CY,629,mm.startDeg + 0.4,mm.endDeg - 0.4)+ '"/>');
}
monthArcs.push(
'<g>' +
'<path class="od-wheel-band-arc" d="' + mPath + '"/>' +
(mDegSpan>=4.5?'<text class="od-wheel-month-txt"><textPath href="#' + mTxtId + '" startOffset="50%" text-anchor="middle">' + escapeHtml(mm.label)+ '</textPath></text>':'')+
'</g>'
);
}
var rayEls=[];
var wedgeEls=[];
for(var wi=0;wi<items.length;wi++){
var it=items[wi];
var prevBound=items[(wi - 1 + items.length)% items.length];
var isSeasonBound=prevBound.seasonId!==it.seasonId;
var isMonthBound=prevBound.monthIdx!==it.monthIdx;
var rayCls='od-wheel-ray' +(isSeasonBound?' is-season':(isMonthBound?' is-month':''));
var rStart=polarToXY(CX,CY,1015,it._startDeg);
var rEnd=polarToXY(CX,CY,1280,it._startDeg);
rayEls.push('<line class="' + rayCls + '" x1="' + rStart.x + '" y1="' + rStart.y + '" x2="' + rEnd.x + '" y2="' + rEnd.y + '"/>');
if(isSeasonBound){
var tickPos=polarToXY(CX,CY,1023,it._startDeg);
rayEls.push('<circle class="od-wheel-ray-tick" cx="' + tickPos.x + '" cy="' + tickPos.y + '" r="2.6"/>');
}
var cCls='c-' +(it.color||'green');
var wCls='od-wheel-wedge ' + cCls;
if(!it.isMajor&&!it.isSunday)wCls +=' is-minor';
if(it.isCommemoration)wCls +=' is-commem';
if(cyUi.selectedUid===it.uid)wCls +=' is-selected';
var wPath=annularSectorPath(CX,CY,691,977,it._startDeg,it._endDeg);
var dPath=annularSectorPath(CX,CY,653,691,it._startDeg,it._endDeg);
var wDamaskFill=(it.color||'green')==='white'?'url(#od-wheel-damask-light)':'url(#od-wheel-damask-dark)';
var mid=it._midDeg;
var lblTxt=truncateWheelLabel(it.shortTitle,28);
wedgeEls.push(
'<g class="' + wCls + '" data-od-cy-uid="' + escapeHtml(it.uid)+ '">' +
'<title>' + escapeHtml(it.title + ' \u00b7 ' + formatShortEsDate(it.date))+ '</title>' +
'<path class="od-wheel-arc ' + cCls + '" d="' + wPath + '"/>' +
'<path class="od-wheel-damask-ov" d="' + wPath + '" fill="' + wDamaskFill + '"/>' +
'<path class="od-wheel-day-arc ' + cCls + '" d="' + dPath + '"/>' +
'<path class="od-wheel-damask-ov" d="' + dPath + '" fill="' + wDamaskFill + '"/>' +
'<text class="od-wheel-label" transform="translate(' + CX + ' ' + CY + ') rotate(' +(mid - 90).toFixed(2)+ ')" x="' + WHEEL_LABEL_R + '" y="5.5" text-anchor="start">' + escapeHtml(lblTxt)+ '</text>' +
'<text class="od-wheel-daynum" transform="translate(' + CX + ' ' + CY + ') rotate(' + mid.toFixed(2)+ ')" x="0" y="-667" text-anchor="middle">' + it.dayNum + '</text>' +
'</g>'
);
}
var todayMarkerPos=polarToXY(CX,CY,1015,todayAngleDeg);
var todayPillLabel=targetIso===todayIso?'HOY':(targetDate.getDate()+ ' ' + CY_MONTH_NAMES[targetDate.getMonth()]);
var todayMarkerGroup=
'<g transform="translate(' + todayMarkerPos.x + ' ' + todayMarkerPos.y + ') rotate(' + todayAngleDeg.toFixed(2)+ ')">' +
'<circle class="od-wheel-today-mark" cx="0" cy="0" r="5"/>' +
'<rect class="od-wheel-today-pill" x="-25" y="-31" width="50" height="22" rx="11"/>' +
'<text class="od-wheel-today-pill-txt" x="0" y="-16" text-anchor="middle">' + escapeHtml(todayPillLabel)+ '</text>' +
'</g>';
var wheelSvgHtml=
'<div class="od-wheel-stage">' +
'<svg class="od-wheel-svg" viewBox="0 0 700 580" role="img" aria-label="Rueda interactiva del A\u00f1o Lit\u00fargico">' +
'<defs>' + defsParts.join('')+ '</defs>' +
'<circle class="od-wheel-compass-ring is-dashed" cx="' + CX + '" cy="' + CY + '" r="1043"/>' +
'<circle class="od-wheel-compass-ring" cx="' + CX + '" cy="' + CY + '" r="1081"/>' +
'<g class="od-wheel-rotor" transform="rotate(' + cyUi.wheelRotDeg.toFixed(2)+ ' ' + CX + ' ' + CY + ')">' +
'<g class="od-wheel-rays">' + rayEls.join('')+ '</g>' +
seasonArcs.join('')+
wedgeEls.join('')+
monthArcs.join('')+
todayMarkerGroup +
'</g>' +
'<polygon class="od-wheel-zenith-ptr" points="350,27 339,6 361,6"/>' +
'<g class="od-wheel-hub">' +
'<path class="od-wheel-hub-bg" d="M-259 ' + CY + ' A609 609 0 0 1 959 ' + CY + ' Z"/>' +
'<path class="od-wheel-hub-ring" d="M-251 ' + CY + ' A601 601 0 0 1 951 ' + CY + '"/>' +
'</g>' +
'</svg>' +
'</div>';
var inspectedItem=null;
if(cyUi.selectedUid){
for(var xi=0;xi<items.length;xi++){
if(items[xi].uid===cyUi.selectedUid){inspectedItem=items[xi];break;}
}
}
var inspHtml='';
if(inspectedItem){
var inspEx=getCyItemExtras(inspectedItem);
var inspArtHtml=inspEx.art
?'<img class="od-cy-sun-art is-insp" src="data:image/png;base64,' + inspEx.art + '" alt="" width="64" height="64">'
:'';
var inspSumHtml='';
if(inspEx.summary&&(inspEx.summary.t||inspEx.summary.s)){
inspSumHtml=
'<div class="od-cy-sun-sum">' +
(inspEx.summary.t?'<div class="od-cy-sun-theme">' + escapeHtml(inspEx.summary.t)+ '</div>':'')+
(inspEx.summary.s?'<p class="od-cy-sun-summary">' + escapeHtml(inspEx.summary.s)+ '</p>':'')+
'</div>';
}
inspHtml=
'<div class="od-cy-inspector od-cy-c-' + escapeHtml(inspectedItem.color||'green')+ '">' +
'<div class="od-cy-insp-head">' +
inspArtHtml +
'<div class="od-cy-insp-main">' +
'<h4 class="od-cy-insp-title">' + escapeHtml(inspectedItem.title)+(inspectedItem.latin?' <span class="od-cy-latin">(' + escapeHtml(inspectedItem.latin)+ ')</span>':'')+ '</h4>' +
'<div class="od-cy-insp-meta">' + escapeHtml(formatSpanishDate(inspectedItem.date))+ ' \u00b7 ' + escapeHtml(inspectedItem.seasonLabel)+ ' \u00b7 Color ' + escapeHtml(CY_COLOR_NAMES[inspectedItem.color]||'')+ ' \u00b7 Leccionario Anual</div>' +
'</div>' +
'<div class="od-cy-insp-actions">' +
'<button type="button" class="od-pill-btn" data-od-cy-jump-date="' + escapeHtml(inspectedItem.iso)+ '">Ir a esta fecha</button>' +
'<button type="button" class="od-icon-btn" data-od-cy="close-insp" title="Cerrar detalle">\u00d7</button>' +
'</div>' +
'</div>' +
inspSumHtml +
(inspectedItem.isCommemoration?'<div class="od-cy-insp-meta" style="margin-top:4px">Conmemoraci\u00f3n luterana (LCMS \u00b7 <i>Lutheran Service Book</i>). Se recuerda en la oraci\u00f3n diaria conservando el color del tiempo lit\u00fargico.</div>':renderReadingChipsHtml(inspectedItem,'insp'))+
(inspectedItem.coFeast?'<div class="od-cy-insp-meta" style="margin-top:6px">' +(inspectedItem.coFeast.isSunday?'Domingo coincidente: ':'Observancia en esta fecha: ')+ '<b>' + escapeHtml(inspectedItem.coFeast.title)+ '</b></div>':'')+
(inspectedItem.coFeast&&inspectedItem.coFeast.readings&&inspectedItem.coFeast.readings.g?'<div style="margin-top:6px">' + renderReadingChipsHtml(inspectedItem.coFeast,'insp-co')+ '</div>':'')+
'</div>';
}
var sundayGridHtml='<div class="od-cy-sundays">';
if(sur.currentSunday){
sundayGridHtml +=renderSundayCardHtml(sur.currentSunday,'\u2726 Este Domingo','cur',true);
}
if(sur.prevSunday){
sundayGridHtml +=renderSundayCardHtml(sur.prevSunday,'\u2190 Domingo Anterior','prev',false);
}
if(sur.nextSunday){
sundayGridHtml +=renderSundayCardHtml(sur.nextSunday,'Pr\u00f3ximo Domingo \u2192','next',false);
}
sundayGridHtml +='</div>';
var readerHtml='';
if(cyUi.activeReader){
var actTr=TRANSLATIONS[state.translation]||TRANSLATIONS.RVR60;
readerHtml=
'<div class="od-cy-reader-drawer">' +
'<div class="od-cy-reader-head">' +
'<span>' + escapeHtml(cyUi.activeReader.title)+ ' \u00b7 ' + escapeHtml(cyUi.activeReader.ref)+ ' (' + escapeHtml(actTr.short)+ ')</span>' +
'<button type="button" class="od-icon-btn" data-od-cy="close-reader" title="Cerrar lectura">\u00d7</button>' +
'</div>' +
'<div class="od-reading-body" data-od-cy="reader-body">' +
'<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>' +
'</div>' +
'</div>';
}
var wheelStaticKey=info.startYear + '|' + getAdventColorKey()+ '|' + targetIso + '|' +(targetIso===todayIso?'1':'0')+ '|' +(state.churchYearDetailsLoaded?'1':'0');
var existingHeaderSlot=els.churchYear.querySelector('[data-od-cy="header-slot"]');
var existingInspSlot=els.churchYear.querySelector('[data-od-cy="insp-slot"]');
var existingSundaysSlot=els.churchYear.querySelector('[data-od-cy="sundays-slot"]');
var existingReaderSlot=els.churchYear.querySelector('[data-od-cy="reader-slot"]');
if(renderKeys.cyWheelStatic===wheelStaticKey&&existingHeaderSlot&&existingInspSlot&&existingSundaysSlot&&existingReaderSlot){
if(renderKeys.cySelectedUid!==cyUi.selectedUid){
if(renderKeys.cySelectedUid){
var prevWedge=els.churchYear.querySelector('.od-wheel-wedge.is-selected');
if(prevWedge)prevWedge.classList.remove('is-selected');
}
if(cyUi.selectedUid){
var wedges=els.churchYear.querySelectorAll('.od-wheel-wedge[data-od-cy-uid]');
for(var sw=0;sw<wedges.length;sw++){
if(wedges[sw].getAttribute('data-od-cy-uid')===cyUi.selectedUid){
wedges[sw].classList.add('is-selected');
break;
}
}
}
renderKeys.cySelectedUid=cyUi.selectedUid;
}
existingHeaderSlot.innerHTML=headerRowHtml;
existingInspSlot.innerHTML=inspHtml;
existingSundaysSlot.innerHTML=sundayGridHtml;
existingReaderSlot.innerHTML=readerHtml;
applyWheelRotation(cyUi.wheelRotDeg);
if(cyUi.activeReader)loadCyReaderPassage();
return;
}
renderKeys.cyWheelStatic=wheelStaticKey;
renderKeys.cySelectedUid=cyUi.selectedUid;
els.churchYear.innerHTML=
'<div data-od-cy="header-slot">' + headerRowHtml + '</div>' +
'<div class="od-cy-body">' +
'<div class="od-cy-toolbar">' +
'<div class="od-cy-nav">' +
'<button type="button" class="od-icon-btn" data-od-cy="spin-left" title="Girar rueda atr\u00e1s">\u2039 Girar</button>' +
'<button type="button" class="od-pill-btn" data-od-cy="center-now" title="Centrar rueda en la fecha actual">Centrar en hoy</button>' +
'<button type="button" class="od-icon-btn" data-od-cy="spin-right" title="Girar rueda adelante">Girar \u203a</button>' +
(calendarioUrl?'<a class="od-pill-btn" href="' + escapeHtml(calendarioUrl)+ '">Calendario completo \u2197</a>':'')+
'</div>' +
'<div class="od-date-nav">' +
'<button type="button" class="od-icon-btn" data-od-act="prev-day" title="D\u00eda anterior">\u2039</button>' +
'<button type="button" class="od-pill-btn" data-od-act="today">Hoy</button>' +
'<button type="button" class="od-icon-btn" data-od-act="next-day" title="D\u00eda siguiente">\u203a</button>' +
'<input type="date" class="od-date-input" data-od="date-input" value="' + escapeHtml(formatDateISO(state.date))+ '" aria-label="Seleccionar fecha">' +
'</div>' +
'<span class="od-cy-hint">Arrastra la rueda para girar \u00b7 Toca cualquier d\u00eda</span>' +
'</div>' +
minimapHtml +
wheelSvgHtml +
'<div data-od-cy="insp-slot">' + inspHtml + '</div>' +
'<div data-od-cy="sundays-slot">' + sundayGridHtml + '</div>' +
'<div data-od-cy="reader-slot">' + readerHtml + '</div>' +
'</div>';
applyWheelRotation(cyUi.wheelRotDeg);
if(cyUi.activeReader)loadCyReaderPassage();
}
function renderHymnReasonPills(reasons,maxCount){
if(!reasons||!reasons.length)return '';
var lim=Math.min(reasons.length,maxCount||2);
var out=[];
for(var i=0;i<lim;i++){
var r=reasons[i];
var cls='od-hymn-reason-pill';
if(r.kind==='hod')cls +=' is-hod';
else if(r.kind==='scripture')cls +=' is-scripture';
else if(r.kind==='season')cls +=' is-season';
out.push('<span class="' + cls + '">' + escapeHtml(r.text)+ '</span>');
}
return out.join('');
}
var HL_COLOPHON_HTML='<div class="hl-colophon-cross"><svg width="26" height="26" viewBox="0 0 36 36" aria-hidden="true"><path d="M14 3 H22 V14 H33 V22 H22 V33 H14 V22 H3 V14 H14 Z" fill="none" stroke="#b31038" stroke-width="1.6"/></svg></div>';
var HM_RING_CIRCUM=282.74;
var HM_AUDIO_LOOKAHEAD_SEC=0.145;
var HM_STANZA_BREATH_PULSES=0.70;
var hmPhraseSvgCache=new Map();
var hmPrewarmedStanzas=new Set();
var hmPendingNoteTimers=[];
var hmActivePhraseDom={noteEls:[],harmEls:[],ballCoords:[],ballOrb:null,ballShadow:null,sylEls:[]};
var hmEls={};
var hmRangePoll=null;
function getHmAudio(){return typeof window!=='undefined'?window.__HM_AUDIO__:null;}
function getHmCoach(){return typeof window!=='undefined'?window.__HM_COACH__:null;}
var _hymnTitleByNum=null;
var _hymnSearchIdx=null;
function getHymnTitleByNum(num){
var idx=state.hymnsIndex||(state.calendar&&state.calendar.hymnsIndex)||[];
if(!_hymnTitleByNum||_hymnTitleByNum.__src!==idx){
var map={__src:idx};
for(var i=0;i<idx.length;i++){
if(Array.isArray(idx[i]))map[String(idx[i][0])]=idx[i][1]||'';
}
_hymnTitleByNum=map;
}
return _hymnTitleByNum[String(num)]||'';
}
function getHymnSearchIndex(){
var idx=state.hymnsIndex||(state.calendar&&state.calendar.hymnsIndex)||[];
if(_hymnSearchIdx&&_hymnSearchIdx.src===idx&&_hymnSearchIdx.len===idx.length){
return _hymnSearchIdx.rows;
}
var rows=new Array(idx.length);
for(var i=0;i<idx.length;i++){
var entry=idx[i];
var n=Number(entry[0]);
rows[i]={
entry:entry,
n:n,
nStr:String(n),
tNorm:stripAccentsLower(String(entry[1]||''))
};
}
_hymnSearchIdx={src:idx,len:idx.length,rows:rows};
return rows;
}
function searchAllHymns(query,limit){
var rows=getHymnSearchIndex();
var qRaw=String(query||'').trim();
if(!qRaw||!rows.length)return[];
var qNorm=stripAccentsLower(qRaw);
var qDigits=qNorm.replace(/^(?:#|hl\s*|no\.?\s*)/i,'').trim();
var isNumQuery=/^\d+$/.test(qDigits);
var qNum=isNumQuery?Number(qDigits):null;
var tokens=[];
if(!isNumQuery){
var rawT=qNorm.split(' ');
for(var rt=0;rt<rawT.length;rt++){
if(rawT[rt])tokens.push(rawT[rt]);
}
}
var tLen=tokens.length;
var exact=[];
var numPrefix=[];
var titleHit=[];
for(var i=0;i<rows.length;i++){
var r=rows[i];
if(isNumQuery){
if(r.n===qNum)exact.push(r.entry);
else if(r.nStr.indexOf(qDigits)===0)numPrefix.push(r.entry);
continue;
}
var tNorm=r.tNorm;
var allOk=true;
for(var ti=0;ti<tLen;ti++){
if(tNorm.indexOf(tokens[ti])===-1){allOk=false;break;}
}
if(allOk)titleHit.push({entry:r.entry,n:r.n,pos:tNorm.indexOf(qNorm)});
}
if(titleHit.length>1){
titleHit.sort(function(a,b){
var ap=a.pos===-1?999:a.pos;
var bp=b.pos===-1?999:b.pos;
if(ap!==bp)return ap - bp;
return a.n - b.n;
});
}
var sortedTitles=new Array(titleHit.length);
for(var st=0;st<titleHit.length;st++)sortedTitles[st]=titleHit[st].entry;
return exact.concat(numPrefix,sortedTitles).slice(0,limit||10);
}
function renderHymnSearchResults(){
var box=els.hymnSection?els.hymnSection.querySelector('[data-od="hymn-search-results"]'):null;
if(!box)return;
var q=String(state.hymnSearch||'').trim();
if(!q){box.innerHTML='';box.hidden=true;return;}
var results=searchAllHymns(q,10);
if(!results.length){
box.innerHTML='<div class="od-hymn-search-empty">Sin resultados para \u00ab' + escapeHtml(q)+ '\u00bb.</div>';
box.hidden=false;
return;
}
var activeNum=hymnUi.activeNum;
box.innerHTML=results.map(function(entry){
var n=Number(entry[0]);
var t=String(entry[1]||'');
var isAct=n===activeNum;
var star=n===hymnUi.primaryNum?'\u2605 ':'';
return '<button type="button" class="od-hymn-opt od-hymn-search-opt' +(isAct?' is-selected':'')+ '" data-od-hymn-pick="' + n + '">' +
'<span class="od-hymn-num-badge">' + n + '</span>' +
'<span class="od-hymn-opt-main"><span class="od-hymn-opt-title">' + escapeHtml(star + t)+ '</span></span>' +
(isAct?'<span class="od-hymn-search-cur">actual</span>':'')+
'</button>';
}).join('');
box.hidden=false;
}
function computeDailyHymns(lectResult,psalmInfo){
hymnUi.primaryNum=null;
hymnUi.dayAlternates=[];
hymnUi.activeNum=null;
hymnUi.activeMeta=null;
hymnUi.activeReasons=[];
hymnUi.isExactDay=false;
var hod=state.hodMap||(state.calendar&&state.calendar.hod)||null;
var metaMap=state.hymnMeta||(state.calendar&&state.calendar.hymnMeta)||{};
var exactChurchItem=null;
var activeSunday=null;
if(state.churchYear){
var sur=getSurroundingSundays(state.date,state.churchYear);
var targetIso=formatDateISO(state.date);
var tlItems=(sur.timeline&&sur.timeline.items)||[];
for(var i=0;i<tlItems.length;i++){
if(tlItems[i].iso===targetIso){exactChurchItem=tlItems[i];break;}
}
activeSunday=sur.currentSunday||sur.prevSunday||null;
}
var hodEntry=null;
var hodLabel='';
if(hod){
if(exactChurchItem&&!exactChurchItem.isCommemoration&&exactChurchItem.dayId&&hod[exactChurchItem.dayId]){
hodEntry=hod[exactChurchItem.dayId];
hodLabel=exactChurchItem.shortTitle||exactChurchItem.title||'D\u00eda lit\u00fargico';
hymnUi.isExactDay=true;
}else if(exactChurchItem&&exactChurchItem.coFeast&&exactChurchItem.coFeast.dayId&&hod[exactChurchItem.coFeast.dayId]){
hodEntry=hod[exactChurchItem.coFeast.dayId];
hodLabel=exactChurchItem.coFeast.shortTitle||exactChurchItem.coFeast.title||'Observancia';
hymnUi.isExactDay=true;
}else if(activeSunday&&activeSunday.dayId&&hod[activeSunday.dayId]){
hodEntry=hod[activeSunday.dayId];
hodLabel=activeSunday.shortTitle||activeSunday.title||'Domingo';
hymnUi.isExactDay=false;
}
}
var primary=hodEntry?Number(hodEntry.p):371;
if(!metaMap[String(primary)]&&Object.keys(metaMap).length){
primary=Number(Object.keys(metaMap)[0]);
}
hymnUi.primaryNum=primary;
var alts=[];
if(hodEntry&&Array.isArray(hodEntry.a)){
for(var ai=0;ai<hodEntry.a.length;ai++){
var an=Number(hodEntry.a[ai]);
if(an&&an!==primary&&alts.indexOf(an)===-1&&metaMap[String(an)])alts.push(an);
}
}
var offPool=null;
if(state.officeHymns){
if(state.office==='morning')offPool=state.officeHymns.morning;
else if(state.office==='evening'||state.office==='night')offPool=state.officeHymns.night;
}
if(Array.isArray(offPool)&&offPool.length){
var doyIdx=getConcordDayOfYear(state.date)% offPool.length;
var offPick=Number(offPool[doyIdx]);
if(offPick&&offPick!==primary&&alts.indexOf(offPick)===-1&&metaMap[String(offPick)]){
alts.push(offPick);
}
}
hymnUi.dayAlternates=alts;
var pickedNum=primary;
if(state.selectedHymnKey){
var selNum=Number(state.selectedHymnKey);
if(metaMap[String(selNum)]||getHymnTitleByNum(selNum))pickedNum=selNum;
}
hymnUi.activeNum=pickedNum;
hymnUi.activeMeta=metaMap[String(pickedNum)]||{n:pickedNum,t:getHymnTitleByNum(pickedNum)||('Himno ' + pickedNum),s:''};
if(pickedNum===primary){
hymnUi.activeReasons.push({
kind:'hod',
text:(hymnUi.isExactDay?'\u2605 Himno del D\u00eda':'\u2605 Himno de la Semana')+(hodLabel?(' \u00b7 ' + hodLabel):'')
});
}else if(hodEntry&&Array.isArray(hodEntry.a)&&hodEntry.a.indexOf(pickedNum)!==-1){
hymnUi.activeReasons.push({
kind:'hod',
text:(hymnUi.isExactDay?'\u2605 Alterno del D\u00eda':'\u2605 Alterno de la Semana')
});
}else if(hymnUi.activeMeta&&hymnUi.activeMeta.s){
hymnUi.activeReasons.push({kind:'season',text:hymnUi.activeMeta.s});
}else{
hymnUi.activeReasons.push({kind:'season',text:'Elegido por b\u00fasqueda'});
}
if(hymnUi.activeMeta&&hymnUi.activeMeta.s&&hymnUi.activeReasons.length<2&&hymnUi.activeReasons[0].text.indexOf(hymnUi.activeMeta.s)===-1){
hymnUi.activeReasons.push({kind:'season',text:hymnUi.activeMeta.s});
}
}
function formatHmSvgUndertiesAndChords(svgEl){
if(!svgEl)return;
var mNums=svgEl.querySelectorAll('g.mNum');
for(var mi=0;mi<mNums.length;mi++)mNums[mi].remove();
var hTexts=svgEl.querySelectorAll('g.harm tspan, g.harm text');
for(var hi=0;hi<hTexts.length;hi++){
var t=hTexts[hi];
if(t.childNodes.length===1&&t.childNodes[0].nodeType===3){
t.textContent=t.textContent.replace(/\/([A-G])/,function(m,c){return '/' + c.toLowerCase();});
}
}
var allSylTspans=svgEl.querySelectorAll('g.syl tspan');
for(var si=0;si<allSylTspans.length;si++){
var leaf=allSylTspans[si];
if(leaf.children.length>0||leaf.textContent.indexOf('\u203f')===-1)continue;
var rawTxt=leaf.textContent;
var parentFs=parseFloat(leaf.getAttribute('font-size')||(leaf.parentElement&&leaf.parentElement.getAttribute('font-size'))||'380')||380;
var tieFs=Math.round(parentFs*0.78)+ 'px';
var parts=rawTxt.split('\u203f');
leaf.textContent='';
for(var pi=0;pi<parts.length;pi++){
if(parts[pi])leaf.appendChild(document.createTextNode(parts[pi]));
if(pi<parts.length - 1){
var ts=document.createElementNS(SVG_NS,'tspan');
ts.setAttribute('font-family',"'Segoe UI Symbol', 'Cambria Math', 'Apple Symbols', sans-serif");
ts.setAttribute('font-size',tieFs);
ts.textContent='\u203f';
leaf.appendChild(ts);
}
}
}
}
function renderHmSinglePhraseSvgString(tk,compiled){
if(hmPhraseSvgCache.has(compiled.cacheKey))return hmPhraseSvgCache.get(compiled.cacheKey);
var knownOpts=(typeof tk.getOptions==='function')?tk.getOptions():{};
var vOpts={
pageWidth:1240,pageHeight:2400,scale:46,
pageMarginLeft:10,pageMarginRight:10,pageMarginTop:18,pageMarginBottom:8,
adjustPageHeight:true,breaks:'none',header:'none',footer:'none',
spacingLinear:0.44,spacingNonLinear:0.65,
lyricSize:3.9,lyricTopMinMargin:1.9,topMarginHarm:1.8,bottomMarginHarm:1.4
};
if('minLastJustification' in knownOpts)vOpts.minLastJustification=0;
if('mNumInterval' in knownOpts)vOpts.mNumInterval=0;
if('lyricWordSpace' in knownOpts)vOpts.lyricWordSpace=1.6;
tk.setOptions(vOpts);
tk.loadData(compiled.xml);
var svgStr=tk.renderToSVG(1);
svgStr=normalizeHarmAlterGlyphs(svgStr
.replace(/\b(fill|stroke|color)=(["'])(?:#000000|#000|black)\2/gi,'$1="currentColor"')
.replace(/\b(fill|stroke|color)\s*:\s*(?:#000000|#000|black)/gi,'$1:currentColor'));
var maxPhraseCache=IS_COMPACT_DEVICE?48:120;
if(hmPhraseSvgCache.size>=maxPhraseCache){
hmPhraseSvgCache.delete(hmPhraseSvgCache.keys().next().value);
}
setHmPhraseSvgCache(compiled.cacheKey,svgStr);
return svgStr;
}
var HM_MAX_PHRASE_SVG_CACHE=64;
function setHmPhraseSvgCache(key,val){
if(!hmPhraseSvgCache.has(key)&&hmPhraseSvgCache.size>=HM_MAX_PHRASE_SVG_CACHE){
var oldestKey=hmPhraseSvgCache.keys().next().value;
if(oldestKey!==undefined)hmPhraseSvgCache.delete(oldestKey);
}
hmPhraseSvgCache.set(key,val);
}
var hmPrewarmGen=0;
function prewarmHmStanzaPhrases(hymnDef,hymnKey,stanzaIdx,transposeSemis){
var tk=verovioState.tk;
var audio=getHmAudio();
if(!tk||!hymnDef||!audio)return;
var sKey=hymnKey + '|' + stanzaIdx + '|t' + transposeSemis;
if(hmPrewarmedStanzas.has(sKey))return;
hmPrewarmedStanzas.add(sKey);
var myGen=++hmPrewarmGen;
var idxs=audio.activeIdxs(hymnDef,stanzaIdx).slice();
var pos=0;
var hasRIC=typeof window!=='undefined'&&typeof window.requestIdleCallback==='function';
var sched=hasRIC?function(cb,opts){window.requestIdleCallback(cb,opts);}:function(cb){setTimeout(cb,110);};
function step(){
if(myGen!==hmPrewarmGen||!state.hymnOpen||!verovioState.tk){
hmPrewarmedStanzas.delete(sKey);
return;
}
if(pos>=idxs.length)return;
if(isHmPlaying()||isAnyScorePlaying()){
setTimeout(step,350);
return;
}
var p=idxs[pos++];
var comp=audio.compilePhraseData(hymnDef,hymnKey,p,stanzaIdx,null,transposeSemis);
if(!hmPhraseSvgCache.has(comp.cacheKey)){
renderHmSinglePhraseSvgString(verovioState.tk,comp);
}
if(pos<idxs.length)sched(step,{timeout:300});
}
sched(step,{timeout:180});
}
function computeHmBounceDeform(u,isTieGlide){
if(isTieGlide)return{sx:1,sy:1,squashOffsetY:0,impactGlow:0};
var sx=1,sy=1,squashOffsetY=0,impactGlow=0;
if(u<0.14){
var imp=Math.cos((u / 0.14)*Math.PI*0.5);
sx=1 + 0.24*imp;sy=1 - 0.22*imp;
squashOffsetY=148*(1 - sy);impactGlow=imp;
}else if(u<=0.36){
var reb=Math.sin(((u - 0.14)/ 0.22)*Math.PI);
sx=1 - 0.14*reb;sy=1 + 0.19*reb;
}else if(u>0.72&&u<=0.94){
var fall=Math.sin(((u - 0.72)/ 0.22)*Math.PI);
sx=1 - 0.10*fall;sy=1 + 0.13*fall;
}else if(u>0.94){
var pre=(u - 0.94)/ 0.06;
var sq=pre*pre;
sx=1 + 0.24*sq;sy=1 - 0.22*sq;
squashOffsetY=148*(1 - sy);impactGlow=sq;
}
return{sx:sx,sy:sy,squashOffsetY:squashOffsetY,impactGlow:impactGlow};
}
function positionHmBouncingBall(cursorPulse,nextNotePtr,isActivePlay){
var pts=hmActivePhraseDom.ballCoords;
var orb=hmActivePhraseDom.ballOrb;
var shadow=hmActivePhraseDom.ballShadow;
if(!pts.length||!orb||!hmState.compiled)return;
var notes=hmState.compiled.notes;
var bx=pts[0].cx,by=pts[0].restY,baseLineY=pts[0].restY;
var sx=1,sy=1,squashOffsetY=0,impactGlow=0,tiltDeg=0;
var reduced=prefersReducedMotion();
if(!isActivePlay||reduced){
var restIdx=Math.min(pts.length - 1,Math.max(0,nextNotePtr));
bx=pts[restIdx].cx;by=pts[restIdx].restY;baseLineY=by;impactGlow=0.35;
}else{
var k=0;
for(var i=0;i<notes.length;i++){
if(notes[i].seqPulse<=cursorPulse + 0.001)k=i;
else break;
}
var pt0=pts[k];
if(k<notes.length - 1){
var pt1=pts[k + 1];
var p0=notes[k].seqPulse,p1=notes[k + 1].seqPulse;
var span=Math.max(0.05,p1 - p0);
var u=Math.max(0,Math.min(1,(cursorPulse - p0)/ span));
bx=pt0.cx +(pt1.cx - pt0.cx)*u;
baseLineY=pt0.restY +(pt1.restY - pt0.restY)*u;
var isTieGlide=notes[k + 1].isTieStop;
var arcH=isTieGlide?85:Math.max(210,Math.min(370,195 + 80*span));
by=baseLineY - 4*arcH*u*(1 - u);
var def=computeHmBounceDeform(u,isTieGlide);
sx=def.sx;sy=def.sy;squashOffsetY=def.squashOffsetY;impactGlow=def.impactGlow;
var tiltWeight=(u<0.14)?(u / 0.14):(u>0.94?(1 - u)/ 0.06:1);
tiltDeg=isTieGlide?0:((0.5 - u)*-16*tiltWeight);
}else{
var pLast=notes[k].seqPulse;
var spanL=Math.max(0.25,hmState.compiled.totalPulses - pLast);
var uL=Math.max(0,Math.min(1,(cursorPulse - pLast)/ spanL));
var hopU=Math.min(1,uL*2.2);
bx=pt0.cx;baseLineY=pt0.restY;
by=pt0.restY - 4*145*hopU*(1 - hopU);
var defL=computeHmBounceDeform(hopU,false);
sx=defL.sx;sy=defL.sy;squashOffsetY=defL.squashOffsetY;impactGlow=defL.impactGlow;
}
}
orb.setAttribute('transform','translate(' + bx.toFixed(1)+ ', ' +(by + squashOffsetY).toFixed(1)+ ') rotate(' + tiltDeg.toFixed(1)+ ') scale(' + sx.toFixed(3)+ ', ' + sy.toFixed(3)+ ')');
if(shadow){
var shOp=isActivePlay?(0.04 + 0.34*impactGlow):0.18;
shadow.setAttribute('cx',bx.toFixed(1));
shadow.setAttribute('cy',(baseLineY + 132).toFixed(1));
shadow.setAttribute('rx',(92 + 54*(isActivePlay?impactGlow:0.35)).toFixed(1));
shadow.setAttribute('ry',(18 + 12*(isActivePlay?impactGlow:0.35)).toFixed(1));
shadow.setAttribute('opacity',shOp.toFixed(3));
}
}
function mountPhraseScoreIntoDock(compiled){
var tk=verovioState.tk;
if(!tk||!compiled||!hmEls.scoreSlot)return;
hmEls.scoreSlot.innerHTML=renderHmSinglePhraseSvgString(tk,compiled);
var outerSvg=hmEls.scoreSlot.querySelector('svg');
if(!outerSvg)return;
var coordSvg=outerSvg.querySelector('svg.definition-scale')||outerSvg;
formatHmSvgUndertiesAndChords(outerSvg);
var staffEl=coordSvg.querySelector('g.staff');
var noteEls=Array.prototype.slice.call(coordSvg.querySelectorAll('g.note'));
var harmEls=Array.prototype.slice.call(coordSvg.querySelectorAll('g.harm'));
var staffTopY=900;
if(staffEl){try{staffTopY=staffEl.getBBox().y;}catch(_){}}
var measured=noteEls.map(function(nEl,idx){
var nh=nEl.querySelector('g.notehead')||nEl;
var rec=compiled.notes[idx];
try{
var bb=nh.getBBox();
if(!bb||(bb.width===0&&bb.height===0))return{nh:nh,nEl:nEl,rec:rec,ok:false};
return{nh:nh,nEl:nEl,rec:rec,ok:true,x:bb.x,y:bb.y,w:bb.width,h:bb.height};
}catch(_){
return{nh:nh,nEl:nEl,rec:rec,ok:false};
}
});
var vbAttr=coordSvg.getAttribute('viewBox');
if(vbAttr){
var nums=vbAttr.trim().split(/[\s,]+/).map(Number);
if(nums.length===4&&nums.every(isFinite)){
var extraTop=540;
coordSvg.setAttribute('viewBox',nums[0]+ ' ' +(nums[1]- extraTop)+ ' ' + nums[2]+ ' ' +(nums[3]+ extraTop));
var hAttr=outerSvg.getAttribute('height');
if(hAttr&&hAttr.slice(-2)==='px'){
var oldH=parseFloat(hAttr);
if(oldH>0)outerSvg.setAttribute('height',Math.round(oldH*((nums[3]+ extraTop)/ nums[3]))+ 'px');
}
}
}
for(var hi=0;hi<harmEls.length;hi++)harmEls[hi].setAttribute('transform','translate(0, -430)');
var ballCoords=measured.map(function(m){
if(!m.ok)return{cx:500,restY:staffTopY - 150,nhCy:staffTopY};
var cx=m.x + m.w*0.5;
var nhCy=m.y + m.h*0.5;
var isHollow=Boolean(m.rec&&(m.rec.noteType==='whole'||m.rec.noteType==='half'));
if(m.nh!==m.nEl){
var rx=Math.max(105,m.w*0.46);
var ry=Math.max(76,m.h*0.38);
var ell=document.createElementNS(SVG_NS,'ellipse');
ell.setAttribute('cx',cx.toFixed(1));
ell.setAttribute('cy',nhCy.toFixed(1));
ell.setAttribute('rx',rx.toFixed(1));
ell.setAttribute('ry',ry.toFixed(1));
ell.setAttribute('transform','rotate(-18 ' + cx.toFixed(1)+ ' ' + nhCy.toFixed(1)+ ')');
if(isHollow){
ell.setAttribute('fill','none');
ell.setAttribute('stroke','currentColor');
ell.setAttribute('stroke-width','34');
ell.setAttribute('class','kp-neume-head is-hollow');
}else{
ell.setAttribute('fill','currentColor');
ell.setAttribute('class','kp-neume-head');
}
m.nh.textContent='';
m.nh.appendChild(ell);
}
return{cx:cx,restY:Math.min(staffTopY - 145,m.y - 170),nhCy:nhCy};
});
var layer=document.createElementNS(SVG_NS,'g');
layer.style.pointerEvents='none';
var ballShadow=document.createElementNS(SVG_NS,'ellipse');
ballShadow.setAttribute('rx','128');ballShadow.setAttribute('ry','28');
ballShadow.setAttribute('fill','rgba(179, 16, 56, 0.14)');ballShadow.setAttribute('opacity','0');
layer.appendChild(ballShadow);
var ballOrb=document.createElementNS(SVG_NS,'g');
ballOrb.appendChild(createSvgEl('path',{d:'M -85 -70 L 85 -70 L 0 55 Z',fill:'#b31038'}));
ballOrb.appendChild(createSvgEl('rect',{x:'-85',y:'-102',width:'170',height:'18',fill:'#231f20'}));
layer.appendChild(ballOrb);
coordSvg.appendChild(layer);
outerSvg.setAttribute('data-hl-mode','hl');
hmActivePhraseDom={
noteEls:noteEls,harmEls:harmEls,ballCoords:ballCoords,
ballOrb:ballOrb,ballShadow:ballShadow,sylEls:hmActivePhraseDom.sylEls||[],
needsRemount:Boolean(noteEls.length&&measured.every(function(m){return!m.ok;}))
};
positionHmBouncingBall(0,0,false);
}
function isHmPlaying(){
return Boolean(hmState.isHolding||hmState.isAutoPlaying);
}
function getHmCurrentBpm(){
var h=hmState.activeHymnDef;
var base=hmState.bpmByHymn[hmState.hymnKey]!=null?hmState.bpmByHymn[hmState.hymnKey]:((h&&h.defaultBpm)||100);
if(hmState.loopPhrase&&hmState.tempoRamp){
var mult=hmState.tempoRampPass===0?0.80:(hmState.tempoRampPass===1?0.90:1.0);
return Math.max(44,Math.round(base*mult));
}
return base;
}
function getHmCurrentTranspose(){
return Number(hmState.transposeByHymn[hmState.hymnKey]||0);
}
function hmActiveList(){
var audio=getHmAudio();
return(hmState.activeHymnDef&&audio)?audio.activeIdxs(hmState.activeHymnDef,hmState.stanzaIdx):[0];
}
function hmTempoMarkingWord(bpm){
if(bpm<66)return 'Largo';
if(bpm<80)return 'Adagio';
if(bpm<94)return 'Andante';
if(bpm<112)return 'Moderato';
if(bpm<128)return 'Allegretto';
return 'Vivace';
}
function syncHmEngineAudioSettings(){
var audio=getHmAudio();
if(!audio)return;
var mel=hmState.melodyLevel;
var acc=hmState.accompLevel;
if(hmState.echoMode&&hmState.echoPhase==='sing'){mel=0;acc=acc*0.68;}
else if(hmState.melodyFade&&(hmState.phraseIdx>0||hmState.stanzaIdx>0)){mel=mel*0.22;}
audio.setEngineSettings({timbre:hmState.timbre,melodyLevel:mel,accompLevel:acc});
}
function hmPulseToAudioTime(pulse,bpm){
return hmState.anchorAudioTime +(pulse - hmState.anchorPulse)*(60 / bpm);
}
function hmAudioTimeToPulse(audioTime,bpm){
return hmState.anchorPulse +(audioTime - hmState.anchorAudioTime)*(bpm / 60);
}
function renderHmKaraokeLyricStrip(){
syncHmReaderHighlights(false);
}
function syncHmKaraokeSylHighlight(activeSylIdx){
if(activeSylIdx===hmState.activeSylIdx)return;
hmState.activeSylIdx=activeSylIdx;
var sylEls=hmActivePhraseDom.sylEls||[];
for(var i=0;i<sylEls.length;i++){
sylEls[i].classList.toggle('is-sung',activeSylIdx>=0&&i<activeSylIdx);
sylEls[i].classList.toggle('is-current',activeSylIdx>=0&&i===activeSylIdx);
}
}
function drawHmRibbonNow(curPitchOk){
var coach=getHmCoach();
if(!hmState.pitchRibbonOpen||!coach||!hmState.compiled||!hmEls.pitchCanvas)return;
coach.renderPitchRibbon(hmEls.pitchCanvas,hmState.compiled,hmState.cursorPulse,isHmPlaying(),{
darkMode:state.surface==='night',
curPitchOk:curPitchOk
});
}
function syncHmReaderHighlights(forceScroll){
if(!els.hymnSection||!state.hymnOpen)return;
var cards=els.hymnSection.querySelectorAll('[data-sr-stanza-card]');
for(var ci=0;ci<cards.length;ci++){
cards[ci].classList.toggle('is-active-stanza',Number(cards[ci].getAttribute('data-sr-stanza-card'))===hmState.stanzaIdx);
}
var lines=els.hymnSection.querySelectorAll('[data-sr-from]');
var activeLineEl=null;
var activeSinglePhrase=false;
for(var li=0;li<lines.length;li++){
var l=lines[li];
if(l._hmRawText==null)l._hmRawText=l.textContent;
var sIdx=Number(l.getAttribute('data-sr-stanza'));
var from=Number(l.getAttribute('data-sr-from'));
var to=Number(l.getAttribute('data-sr-to'));
var match=(sIdx===hmState.stanzaIdx)&&hmState.phraseIdx>=from&&hmState.phraseIdx<=to;
l.classList.toggle('is-active-line',match);
if(match){
activeLineEl=l;
activeSinglePhrase=(from===to);
}else if(l._hmHasSyls){
l.textContent=l._hmRawText;
l._hmHasSyls=false;
l._hmRenderedKey=null;
}
}
if(activeLineEl&&activeSinglePhrase&&hmState.compiled&&hmState.compiled.sylTokens&&hmState.compiled.sylTokens.length){
var cKey=hmState.compiled.cacheKey||(hmState.hymnKey + '|' + hmState.stanzaIdx + '|' + hmState.phraseIdx);
if(activeLineEl._hmRenderedKey!==cKey||!activeLineEl._hmHasSyls){
var tokens=hmState.compiled.sylTokens;
activeLineEl.innerHTML=tokens.map(function(tok,idx){
var prefix=(idx>0&&!tok.joinPrev)?' ':'';
var cls='hm-syl';
if(hmState.activeSylIdx>=0){
if(idx<hmState.activeSylIdx)cls +=' is-sung';
else if(idx===hmState.activeSylIdx)cls +=' is-current';
}
return prefix + '<span class="' + cls + '">' + escapeHtml(tok.text)+ '</span>';
}).join('');
activeLineEl._hmHasSyls=true;
activeLineEl._hmRenderedKey=cKey;
}
hmActivePhraseDom.sylEls=Array.prototype.slice.call(activeLineEl.querySelectorAll('.hm-syl'));
for(var si=0;si<hmActivePhraseDom.sylEls.length;si++){
hmActivePhraseDom.sylEls[si].classList.toggle('is-sung',hmState.activeSylIdx>=0&&si<hmState.activeSylIdx);
hmActivePhraseDom.sylEls[si].classList.toggle('is-current',hmState.activeSylIdx>=0&&si===hmState.activeSylIdx);
}
}else{
hmActivePhraseDom.sylEls=[];
}
if(activeLineEl&&(forceScroll||isHmPlaying())){
scrollHymnLineIntoComfortZone(activeLineEl,Boolean(forceScroll));
}
}
function syncHmSamplePillUi(st){
var audio=getHmAudio();
if(!hmEls.samplePill||!audio)return;
var sSt=(st&&st.state)?st.state:(audio.getSampleLoadState?audio.getSampleLoadState():'ready');
if(sSt==='ready'||sSt==='idle'){
hmEls.samplePill.hidden=true;
}else if(sSt==='loading'){
var pct=(st&&st.totalCount)?Math.min(99,Math.round((st.loadedCount / Math.min(9,st.totalCount))*100)):0;
hmEls.samplePill.textContent=pct>0?('Cargando piano ' + pct + '%'):'Preparando piano\u2026';
hmEls.samplePill.hidden=false;
}else if(sSt==='offline'){
hmEls.samplePill.textContent='Piano sint\u00e9tico (sin red)';
hmEls.samplePill.hidden=false;
}
}
if(getHmAudio()&&getHmAudio().onSampleStateChange){
getHmAudio().onSampleStateChange(syncHmSamplePillUi);
}
function syncHmPlaybackButtonsUi(){
if(!hmEls.holdBtn||!hmEls.autoPlayBtn)return;
hmEls.holdBtn.classList.toggle('is-loading-samples',hmState.isLoadingSamples);
hmEls.holdBtn.classList.toggle('is-holding',hmState.isHolding);
hmEls.holdBtn.classList.toggle('is-auto-playing',!hmState.isHolding&&hmState.isAutoPlaying);
hmEls.holdBtn.classList.toggle('is-breathing',hmState.isCountingIn||hmState.echoPhase==='breath');
hmEls.holdBtn.classList.toggle('is-echo-sing',hmState.echoPhase==='sing');
hmEls.autoPlayBtn.classList.toggle('is-playing',hmState.isAutoPlaying||(hmState.isLoadingSamples&&hmState.activePointerId==null&&!hmState.spaceHeld));
hmEls.autoPlayBtn.setAttribute('aria-pressed',hmState.isAutoPlaying?'true':'false');
syncHmSamplePillUi();
}
function syncHmAllUi(){
var h=hmState.activeHymnDef;
if(!h||!hmState.dockBuilt)return;
var coach=getHmCoach();
var bpm=getHmCurrentBpm();
var tSemi=getHmCurrentTranspose();
var keyBadge=hmState.compiled?(' \u00b7 ' + hmState.compiled.keyName):'';
hmEls.dockLabel.textContent='Himno ' + h.number + ' \u00b7 Estrofa ' + h.stanzaNums[hmState.stanzaIdx]+ '/' + h.stanzaNums.length + keyBadge;
hmEls.phrasePill.textContent='Frase ' +(hmState.phraseIdx + 1)+ '/' + hmActiveList().length +(hmState.loopPhrase&&hmState.tempoRamp?' \u00b7 ' +(hmState.tempoRampPass===0?'80%':hmState.tempoRampPass===1?'90%':'100%'):'');
hmEls.tempoSlider.value=String(bpm);
hmEls.tempoBpm.textContent=(h.pulseSymbol||'\u266a')+ ' = ' + bpm;
hmEls.tempoWord.textContent=hmTempoMarkingWord(bpm);
hmEls.verseChips.innerHTML=h.stanzaNums.map(function(num,idx){
return '<button type="button" class="hm-v-chip' +(idx===hmState.stanzaIdx?' is-active':'')+ '" data-hm-stanza-idx="' + idx + '">' + num + '</button>';
}).join('');
var totalP=hmState.compiled?Math.max(1,hmState.compiled.totalPulses):1;
var frac=Math.max(0,Math.min(1,hmState.cursorPulse / totalP));
if(hmEls.orbArc)hmEls.orbArc.style.strokeDashoffset=(HM_RING_CIRCUM*(1 - frac)).toFixed(2);
if(hmEls.lyricProgFill)hmEls.lyricProgFill.style.transform='scaleX(' + frac.toFixed(4)+ ')';
if(hmEls.nextLine)hmEls.nextLine.classList.toggle('is-imminent',isHmPlaying()&&frac>=0.72);
hmEls.transVal.textContent=(tSemi>0?'+':'')+ tSemi + ' st';
hmEls.melSlider.value=String(Math.round(hmState.melodyLevel*100));
hmEls.accSlider.value=String(Math.round(hmState.accompLevel*100));
hmEls.btnFade.classList.toggle('is-active',hmState.melodyFade);
hmEls.btnCountIn.classList.toggle('is-active',hmState.countInEnabled);
hmEls.btnLoop.classList.toggle('is-active',hmState.loopPhrase);
hmEls.btnRamp.classList.toggle('is-active',hmState.tempoRamp);
hmEls.btnChords.classList.toggle('is-active',hmState.includeChords);
hmEls.btnStudio.classList.toggle('is-active',hmState.studioOpen);
hmEls.studioDrawer.hidden=!hmState.studioOpen;
if(els.hymnDock)els.hymnDock.classList.toggle('is-studio-open',Boolean(hmState.studioOpen));
hmEls.pitchWrap.hidden=!hmState.pitchRibbonOpen;
hmEls.btnPitchRibbon.classList.toggle('is-active',hmState.pitchRibbonOpen);
hmEls.btnEcho.classList.toggle('is-active',hmState.echoMode);
hmEls.btnWait.classList.toggle('is-active',hmState.waitMode);
hmEls.btnToggleMic.textContent=(coach&&coach.isMicActive())?'Micr\u00f3fono activo':'Activar micr\u00f3fono';
syncHmReaderHighlights(false);
drawHmRibbonNow(false);
}
function loadHmPhrase(hymnKey,stanzaIdx,phraseIdx,quickStop){
var audio=getHmAudio();
var coach=getHmCoach();
if(!audio)return;
if(hmState.cueTimer){clearTimeout(hmState.cueTimer);hmState.cueTimer=null;}
for(var ti=0;ti<hmPendingNoteTimers.length;ti++)clearTimeout(hmPendingNoteTimers[ti]);
hmPendingNoteTimers.length=0;
if(quickStop&&isHmPlaying())stopHmPlayback(true);
hmState.queuedNext=null;
var h=hmState.activeHymnDef;
if(!h)return;
ensureHymnDockBuilt();
var isContinuation=(String(hymnKey)===hmState.hymnKey&&!quickStop);
var seedSATB=isContinuation?hmState.lastSATB:null;
hmState.hymnKey=String(hymnKey);
hmState.stanzaIdx=Math.max(0,Math.min(h.stanzaNums.length - 1,stanzaIdx));
var actNow=hmActiveList();
hmState.phraseIdx=Math.max(0,Math.min(actNow.length - 1,phraseIdx));
hmState.compiled=audio.compilePhraseData(h,hmState.hymnKey,actNow[hmState.phraseIdx],hmState.stanzaIdx,seedSATB,getHmCurrentTranspose());
hmState.cursorPulse=0;
hmState.nextNotePtr=0;
hmState.nextHarmPtr=0;
hmState.nextAccompPtr=0;
hmState.activeNoteIdx=-1;
hmState.activeHarmIdx=-1;
hmState.activeSylIdx=-1;
hmState.lastSATB=hmState.compiled.lastSATB||null;
hmState.waitHoldMs=0;
if(coach)coach.clearHistory();
syncHmEngineAudioSettings();
if(verovioState.tk){
prewarmHmStanzaPhrases(h,hmState.hymnKey,hmState.stanzaIdx,getHmCurrentTranspose());
mountPhraseScoreIntoDock(hmState.compiled);
}else{
ensureVerovio().then(function(){
if(hmState.activeHymnDef&&hmState.compiled){
prewarmHmStanzaPhrases(hmState.activeHymnDef,hmState.hymnKey,hmState.stanzaIdx,getHmCurrentTranspose());
mountPhraseScoreIntoDock(hmState.compiled);
}
}).catch(function(){});
}
syncHmAllUi();
}
function setHmTranspose(val){
var clamped=Math.max(-6,Math.min(6,Math.round(Number(val)||0)));
hmState.transposeByHymn[hmState.hymnKey]=clamped;
persistPrefs();
if(hmState.activeHymnDef){
loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx,true);
renderHymnSection();
}
}
function setHmBpm(val){
var audio=getHmAudio();
var clamped=Math.max(52,Math.min(152,Math.round(Number(val)/ 2)*2));
var ctx=audio?audio.getAudioContext():null;
if(isHmPlaying()&&ctx){
var now=ctx.currentTime;
var curP=hmAudioTimeToPulse(now,getHmCurrentBpm());
hmState.anchorAudioTime=now;
hmState.anchorPulse=curP;
}
hmState.bpmByHymn[hmState.hymnKey]=clamped;
persistPrefs();
if(hmState.queuedNext&&hmState.queuedNext.nextNotePtr===0&&hmState.compiled){
var gapP=hmState.queuedNext.isStanzaBreak?HM_STANZA_BREATH_PULSES:0;
hmState.queuedNext.startAudioTime=hmPulseToAudioTime(hmState.compiled.totalPulses + gapP,getHmCurrentBpm());
}
syncHmAllUi();
if(isHmPlaying()&&ctx)scheduleHmAudioAhead();
}
function getHmNextPhraseTarget(stanzaIdx,phraseIdx){
var h=hmState.activeHymnDef;
var audio=getHmAudio();
if(!h||!audio)return null;
if(hmState.loopPhrase||hmState.echoMode){
return{stanzaIdx:stanzaIdx,phraseIdx:phraseIdx,isStanzaBreak:false,isLoopRepeat:true};
}
var act=audio.activeIdxs(h,stanzaIdx);
if(phraseIdx + 1<act.length)return{stanzaIdx:stanzaIdx,phraseIdx:phraseIdx + 1,isStanzaBreak:false};
if(stanzaIdx + 1<h.stanzaNums.length)return{stanzaIdx:stanzaIdx + 1,phraseIdx:0,isStanzaBreak:true};
return null;
}
function ensureHmQueuedNext(bpm){
var audio=getHmAudio();
var target=getHmNextPhraseTarget(hmState.stanzaIdx,hmState.phraseIdx);
if(!target||!hmState.compiled||!audio){hmState.queuedNext=null;return null;}
if(target.isLoopRepeat)return null;
if(hmState.queuedNext&&hmState.queuedNext.stanzaIdx===target.stanzaIdx&&hmState.queuedNext.phraseIdx===target.phraseIdx){
return hmState.queuedNext;
}
var h=hmState.activeHymnDef;
var actNext=audio.activeIdxs(h,target.stanzaIdx);
var nextCompiled=audio.compilePhraseData(h,hmState.hymnKey,actNext[target.phraseIdx],target.stanzaIdx,hmState.compiled.lastSATB||hmState.lastSATB||null,getHmCurrentTranspose());
if(verovioState.tk){
renderHmSinglePhraseSvgString(verovioState.tk,nextCompiled);
if(target.isStanzaBreak)setTimeout(function(){prewarmHmStanzaPhrases(h,hmState.hymnKey,target.stanzaIdx,getHmCurrentTranspose());},0);
}
var gapPulses=target.isStanzaBreak?HM_STANZA_BREATH_PULSES:0;
hmState.queuedNext={
hymnKey:hmState.hymnKey,stanzaIdx:target.stanzaIdx,phraseIdx:target.phraseIdx,
isStanzaBreak:target.isStanzaBreak,compiled:nextCompiled,
startAudioTime:hmPulseToAudioTime(hmState.compiled.totalPulses + gapPulses,bpm),
nextNotePtr:0,nextAccompPtr:0,nextHarmPtr:0
};
return hmState.queuedNext;
}
function scheduleHmEventsForCompiled(compiled,ptrState,originAudioTime,horizonAudioTime,bpm,opts){
var audio=getHmAudio();
var ctx=audio?audio.getAudioContext():null;
if(!compiled||!ctx)return;
var now=ctx.currentTime;
var hDef=hmState.activeHymnDef;
var secPerPulse=60 / bpm;
var horizonPulse=(horizonAudioTime - originAudioTime)/ secPerPulse;
var accompList=compiled.accompEvents||[];
while(ptrState.nextAccompPtr<accompList.length){
var ev=accompList[ptrState.nextAccompPtr];
if(ev.seqPulse>horizonPulse)break;
ptrState.nextAccompPtr++;
if(ev.isChordChange)ptrState.nextHarmPtr=Math.max(ptrState.nextHarmPtr,ev.harmIdx + 1);
if(!hmState.includeChords)continue;
var rawBeatAt=originAudioTime + ev.seqPulse*secPerPulse;
if(rawBeatAt<now - 0.30)continue;
var beatAt=Math.max(now + 0.002,rawBeatAt);
var touchesEnd=(ev.seqPulse +(ev.durPulses||1))>=compiled.totalPulses - 0.06;
audio.triggerAccompEvent(ev,beatAt,secPerPulse,{
durMult:(touchesEnd&&opts.hasFollowingSameStanza)?1.08:0.995,
pedaled:Boolean(touchesEnd&&opts.isStanzaEnd)
});
}
while(ptrState.nextNotePtr<compiled.notes.length){
var idx=ptrState.nextNotePtr;
var n=compiled.notes[idx];
if(n.seqPulse>horizonPulse)break;
ptrState.nextNotePtr++;
var hNote=audio.humanizeMelodyNote(n,idx,compiled.notes,hDef);
var rawStartAt=originAudioTime + n.seqPulse*secPerPulse +(hNote.microOffsetSec||0);
if(rawStartAt<now - 0.30)continue;
var startAt=Math.max(now + 0.002,rawStartAt);
var touchesEndN=(n.seqPulse + n.playDurPulses)>=compiled.totalPulses - 0.06;
var playDurSec=Math.max(0.18,n.playDurPulses*secPerPulse*((touchesEndN&&opts.hasFollowingSameStanza)?1.08:0.995)*(hNote.durMult||1));
if(!n.isTieStop){
audio.schedulePianoVoice(n.midi,startAt,playDurSec,hNote.velocity,{
hand:'rh',voice:'soprano',pedaled:Boolean(touchesEndN&&opts.isStanzaEnd)
});
hmState.lastNoteAttackAudioTime=startAt;
hmState.lastStruckNoteDurSec=playDurSec;
}
}
}
function scheduleHmAudioAhead(){
if(typeof document!=='undefined'&&document.hidden){
releaseAllActiveHolds();
return;
}
var audio=getHmAudio();
var ctx=audio?audio.getAudioContext():null;
if(!isHmPlaying()||!ctx||!hmState.compiled)return;
if(hmState.waitMode||hmState.echoPhase==='sing')return;
var now=ctx.currentTime;
var bpm=getHmCurrentBpm();
var horizonAudioTime=now + HM_AUDIO_LOOKAHEAD_SEC;
var currentOriginTime=hmPulseToAudioTime(0,bpm);
var nextTarget=getHmNextPhraseTarget(hmState.stanzaIdx,hmState.phraseIdx);
scheduleHmEventsForCompiled(hmState.compiled,hmState,currentOriginTime,horizonAudioTime,bpm,{
hasFollowingSameStanza:Boolean(nextTarget&&!nextTarget.isStanzaBreak&&!nextTarget.isLoopRepeat),
isStanzaEnd:Boolean(nextTarget&&nextTarget.isStanzaBreak)
});
var horizonPulse=hmAudioTimeToPulse(horizonAudioTime,bpm);
if(nextTarget&&!nextTarget.isLoopRepeat&&(hmState.nextNotePtr>=hmState.compiled.notes.length||horizonPulse>=hmState.compiled.totalPulses - 0.25)){
var q=ensureHmQueuedNext(bpm);
if(q){
var afterQ=getHmNextPhraseTarget(q.stanzaIdx,q.phraseIdx);
scheduleHmEventsForCompiled(q.compiled,q,q.startAudioTime,horizonAudioTime,bpm,{
hasFollowingSameStanza:Boolean(afterQ&&!afterQ.isStanzaBreak),
isStanzaEnd:Boolean(afterQ&&afterQ.isStanzaBreak)
});
}
}
}
function renderHmVisualFrame(){
var audio=getHmAudio();
var coach=getHmCoach();
var ctx=audio?audio.getAudioContext():null;
if(!isHmPlaying()||!ctx||!hmState.compiled)return;
var bpm=getHmCurrentBpm();
var visAudioTime=audio.getVisualAudioTime(ctx);
var visPulse=Math.max(0,hmAudioTimeToPulse(visAudioTime,bpm));
if(hmState.waitMode&&coach&&coach.isMicActive()){
var notesW=hmState.compiled.notes;
var ptr=Math.min(notesW.length - 1,hmState.nextNotePtr);
var waitNote=notesW[ptr];
if(waitNote&&visPulse>=waitNote.seqPulse + waitNote.durPulses*0.65){
var pitchSample=coach.sampleCurrentPitch();
var nowMs=typeof performance!=='undefined'?performance.now():Date.now();
var dtMs=hmState.waitHoldLastTs?(nowMs - hmState.waitHoldLastTs):16;
hmState.waitHoldLastTs=nowMs;
var ok=false;
if(pitchSample&&Number.isFinite(pitchSample.midi)){
var centsW=coach.chromaDiffCents(pitchSample.midi,waitNote.midi);
ok=Math.abs(centsW)<=coach.getToleranceCents();
}
if(ok)hmState.waitHoldMs +=dtMs;
else hmState.waitHoldMs=Math.max(0,hmState.waitHoldMs - dtMs*0.5);
if(hmState.waitHoldMs>=160){
hmState.waitHoldMs=0;
if(hmState.nextNotePtr + 1<notesW.length){
hmState.nextNotePtr++;
var nxt=notesW[hmState.nextNotePtr];
audio.auditionSingleNote(nxt.midi);
hmState.anchorAudioTime=visAudioTime -(nxt.seqPulse*(60 / bpm));
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Modo Espera \u00b7 Nota ' +(hmState.nextNotePtr + 1)+ '/' + notesW.length;
}else{
loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx,true);
return;
}
}else{
visPulse=waitNote.seqPulse + waitNote.durPulses*0.35;
hmState.anchorAudioTime=visAudioTime -(visPulse*(60 / bpm));
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Espera \u00b7 Canta ' + audio.midiToNoteLabel(waitNote.midi);
}
}
}
var nextTarget=getHmNextPhraseTarget(hmState.stanzaIdx,hmState.phraseIdx);
var thresh=(nextTarget&&nextTarget.isStanzaBreak)
?(hmState.compiled.totalPulses + HM_STANZA_BREATH_PULSES)
:hmState.compiled.totalPulses;
if(visPulse>=thresh){
if(hmState.echoMode){
if(hmState.echoPhase==='listen'){
hmState.echoPhase='breath';
syncHmPlaybackButtonsUi();
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Respira\u2026 ahora t\u00fa (Eco)';
audio.releasePianoNaturally();
hmState.cueTimer=setTimeout(function(){
hmState.cueTimer=null;
if(!isHmPlaying())return;
hmState.echoPhase='sing';
syncHmEngineAudioSettings();
syncHmPlaybackButtonsUi();
if(coach)coach.clearHistory();
hmState.cursorPulse=0;
hmState.anchorAudioTime=audio.getAudioContext().currentTime + 0.02;
hmState.anchorPulse=0;
hmState.activeNoteIdx=-1;
hmState.activeSylIdx=-1;
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Canta la frase (Eco)';
renderHmVisualFrame();
},Math.round((60 / bpm)*1000));
return;
}else if(hmState.echoPhase==='sing'){
var sum=coach?coach.summarizeEchoAttempt():{message:'Eco completado'};
if(hmEls.pitchStatus)hmEls.pitchStatus.textContent=sum.message;
hmState.echoPhase='listen';
syncHmEngineAudioSettings();
syncHmPlaybackButtonsUi();
if(hmEls.orbCaption)hmEls.orbCaption.textContent=sum.message;
hmState.cursorPulse=0;
hmState.nextNotePtr=0;hmState.nextAccompPtr=0;hmState.nextHarmPtr=0;
hmState.anchorAudioTime=ctx.currentTime + 0.85;
hmState.anchorPulse=0;
scheduleHmAudioAhead();
renderHmVisualFrame();
return;
}
}
if(nextTarget&&nextTarget.isLoopRepeat){
if(hmState.tempoRamp&&hmState.tempoRampPass<2)hmState.tempoRampPass++;
else if(hmState.tempoRamp)hmState.tempoRampPass=2;
hmState.cursorPulse=0;
hmState.nextNotePtr=0;hmState.nextAccompPtr=0;hmState.nextHarmPtr=0;
hmState.activeNoteIdx=-1;hmState.activeSylIdx=-1;
hmState.anchorAudioTime=ctx.currentTime + 0.08;
hmState.anchorPulse=0;
syncHmAllUi();
scheduleHmAudioAhead();
renderHmVisualFrame();
return;
}
if(!nextTarget){
stopHmPlayback(false);
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Himno completado';
return;
}
var q=ensureHmQueuedNext(bpm);
if(q){
if(hmState.cueTimer){clearTimeout(hmState.cueTimer);hmState.cueTimer=null;}
for(var pt=0;pt<hmPendingNoteTimers.length;pt++)clearTimeout(hmPendingNoteTimers[pt]);
hmPendingNoteTimers.length=0;
hmState.stanzaIdx=q.stanzaIdx;
hmState.phraseIdx=q.phraseIdx;
hmState.compiled=q.compiled;
hmState.lastSATB=q.compiled.lastSATB||null;
hmState.anchorAudioTime=q.startAudioTime;
hmState.anchorPulse=0;
hmState.nextNotePtr=q.nextNotePtr;
hmState.nextAccompPtr=q.nextAccompPtr;
hmState.nextHarmPtr=q.nextHarmPtr;
hmState.activeNoteIdx=-1;hmState.activeHarmIdx=-1;hmState.activeSylIdx=-1;
hmState.queuedNext=null;
syncHmEngineAudioSettings();
if(verovioState.tk){
prewarmHmStanzaPhrases(hmState.activeHymnDef,hmState.hymnKey,hmState.stanzaIdx,getHmCurrentTranspose());
mountPhraseScoreIntoDock(hmState.compiled);
}
syncHmAllUi();
scheduleHmAudioAhead();
visAudioTime=audio.getVisualAudioTime(ctx);
visPulse=Math.max(0,hmAudioTimeToPulse(visAudioTime,bpm));
}
}
hmState.cursorPulse=visPulse;
var liveProg=Math.max(0,Math.min(1,visPulse / Math.max(1,hmState.compiled.totalPulses)));
if(hmEls.lyricProgFill)hmEls.lyricProgFill.style.transform='scaleX(' + liveProg.toFixed(4)+ ')';
if(hmEls.orbArc)hmEls.orbArc.style.strokeDashoffset=(HM_RING_CIRCUM*(1 - liveProg)).toFixed(2);
if(hmEls.nextLine){
var wantImm=liveProg>=0.72;
if(wantImm!==hmState._nextLineImm){
hmState._nextLineImm=wantImm;
hmEls.nextLine.classList.toggle('is-imminent',wantImm);
}
}
var nowPerfMs=typeof performance!=='undefined'?performance.now():Date.now();
if(!hmState._lastAtMs||nowPerfMs - hmState._lastAtMs>=65){
hmState._lastAtMs=nowPerfMs;
var archAt=0.28 + 0.24*Math.sin(liveProg*Math.PI);
var noteAge=Math.max(0,ctx.currentTime - hmState.lastNoteAttackAudioTime);
var isLongHold=hmState.lastStruckNoteDurSec>0.48;
var dwellBloom=isLongHold?Math.min(0.28,Math.max(0,(noteAge - 0.08)*0.42)):0.04;
var targetAt=Math.max(0.05,Math.min(1.0,archAt + dwellBloom + hmState.manualAftertouchOffset));
audio.applyLiveAftertouch(targetAt);
}
var notes=hmState.compiled.notes;
var activeK=-1;
for(var i2=0;i2<notes.length;i2++){
if(notes[i2].seqPulse<=visPulse + 0.002)activeK=i2;
else break;
}
var curPitchOk=Boolean(hmState._lastPitchOk);
var micOn=Boolean(coach&&coach.isMicActive());
if(micOn&&activeK>=0&&notes[activeK]){
if(!hmState._lastPitchMs||nowPerfMs - hmState._lastPitchMs>=30){
hmState._lastPitchMs=nowPerfMs;
var ps=coach.sampleCurrentPitch();
if(ps&&Number.isFinite(ps.midi)){
var recP=coach.recordPitchSample(visPulse,ps.midi,notes[activeK].midi);
if(recP){
curPitchOk=recP.ok;
hmState._lastPitchOk=curPitchOk;
var dirHint=recP.ok?'\u2713 Afinado':(recP.cents<0?'\u2191 Sube un poco':'\u2193 Baja un poco');
if(hmEls.pitchStatus)hmEls.pitchStatus.textContent=audio.midiToNoteLabel(ps.midi)+ ' \u00b7 ' + dirHint;
}
}
}
}else{
curPitchOk=false;
hmState._lastPitchOk=false;
}
if(activeK!==hmState.activeNoteIdx){
var prevK=hmState.activeNoteIdx;
hmState.activeNoteIdx=activeK;
if(prevK>=0&&activeK===prevK + 1&&hmActivePhraseDom.noteEls[prevK]&&hmActivePhraseDom.noteEls[activeK]){
hmActivePhraseDom.noteEls[prevK].classList.remove('is-playing');
hmActivePhraseDom.noteEls[prevK].classList.add('is-sung');
hmActivePhraseDom.noteEls[activeK].classList.add('is-playing');
}else{
for(var ni=0;ni<hmActivePhraseDom.noteEls.length;ni++){
var nel=hmActivePhraseDom.noteEls[ni];
nel.classList.toggle('is-sung',activeK>=0&&ni<activeK);
nel.classList.toggle('is-playing',activeK>=0&&ni===activeK);
}
}
}
if(micOn&&activeK>=0&&hmActivePhraseDom.noteEls[activeK]){
hmActivePhraseDom.noteEls[activeK].classList.toggle('is-pitch-ok',Boolean(curPitchOk));
}
var targetSyl=(activeK>=0&&notes[activeK]&&notes[activeK].sylTokenIdx>=0)?notes[activeK].sylTokenIdx:-1;
syncHmKaraokeSylHighlight(targetSyl);
var harmonies=hmState.compiled.harmonies||[];
var activeH=-1;
for(var ih=0;ih<harmonies.length;ih++){
if(harmonies[ih].seqPulse<=visPulse + 0.002)activeH=harmonies[ih].harmIdx;
else break;
}
if(activeH!==hmState.activeHarmIdx){
var prevH=hmState.activeHarmIdx;
hmState.activeHarmIdx=activeH;
if(prevH>=0&&hmActivePhraseDom.harmEls[prevH])hmActivePhraseDom.harmEls[prevH].classList.remove('is-playing');
if(activeH>=0&&hmActivePhraseDom.harmEls[activeH])hmActivePhraseDom.harmEls[activeH].classList.add('is-playing');
}
positionHmBouncingBall(visPulse,activeK>=0?activeK:0,true);
if(hmState.pitchRibbonOpen)drawHmRibbonNow(curPitchOk);
if(hmState.rafId==null&&typeof requestAnimationFrame==='function'){
hmState.rafId=requestAnimationFrame(function(){hmState.rafId=null;renderHmVisualFrame();});
}
}
function launchHmSequencerNow(mode,ctx){
var audio=getHmAudio();
hmState.isLoadingSamples=false;
hmState.isCountingIn=false;
hmState.isHolding=(mode==='hold');
hmState.isAutoPlaying=(mode==='auto');
hmState.queuedNext=null;
hmState.anchorAudioTime=ctx.currentTime + 0.065;
hmState.anchorPulse=hmState.cursorPulse;
hmState.activeNoteIdx=-1;
hmState.activeHarmIdx=-1;
hmState._lastAtMs=0;
hmState.echoPhase=hmState.echoMode?'listen':'idle';
syncHmEngineAudioSettings();
syncHmPlaybackButtonsUi();
if(hmEls.orbCaption){
hmEls.orbCaption.textContent=hmState.isHolding?'Cantando \u00b7 Soltar pausa':(hmState.echoMode?'Escucha la frase\u2026':'Reproduciendo \u00b7 Tocar pausa');
}
syncWakeLock();
if(hmState.waitMode&&hmState.compiled&&hmState.compiled.notes[0]&&audio){
audio.auditionSingleNote(hmState.compiled.notes[0].midi);
}
if(hmState.tickIntervalId)clearInterval(hmState.tickIntervalId);
hmState.tickIntervalId=setInterval(function(){
if(isHmPlaying())scheduleHmAudioAhead();
},35);
scheduleHmAudioAhead();
renderHmVisualFrame();
}
function startHmPlayback(mode){
var audio=getHmAudio();
if(!audio)return;
state.activeDockFocus='hymn';
var pPlayer=getPianoPlayer();
if(pPlayer)pPlayer.stopScore();
stopAntiphonHold(true);
if(hmState.cueTimer){clearTimeout(hmState.cueTimer);hmState.cueTimer=null;}
if(hmState.cancelCountIn){hmState.cancelCountIn();hmState.cancelCountIn=null;hmState.isCountingIn=false;}
var ctx=audio.unlockAudio();
if(!ctx||!hmState.compiled)return;
if(isHmPlaying()){
hmState.isHolding=(mode==='hold');
hmState.isAutoPlaying=(mode==='auto');
syncHmPlaybackButtonsUi();
return;
}
var h=hmState.activeHymnDef;
if(hmState.nextNotePtr>=hmState.compiled.notes.length&&
(hmState.activeNoteIdx>=hmState.compiled.notes.length - 1||hmState.cursorPulse>=hmState.compiled.totalPulses - 0.05)){
if(hmState.phraseIdx + 1<hmActiveList().length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx + 1,false);
else if(h&&hmState.stanzaIdx + 1<h.stanzaNums.length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx + 1,0,false);
else loadHmPhrase(hmState.hymnKey,0,0,false);
}else if(hmState.nextNotePtr>0&&hmState.nextNotePtr<hmState.compiled.notes.length){
var nextPulse=hmState.compiled.notes[hmState.nextNotePtr].seqPulse;
hmState.cursorPulse=nextPulse;
while(hmState.nextHarmPtr<hmState.compiled.harmonies.length&&hmState.compiled.harmonies[hmState.nextHarmPtr].seqPulse<nextPulse - 0.05){
hmState.nextHarmPtr++;
}
var al=hmState.compiled.accompEvents||[];
while(hmState.nextAccompPtr<al.length&&al[hmState.nextAccompPtr].seqPulse<nextPulse - 0.05){
hmState.nextAccompPtr++;
}
}
var myToken=++hmState.launchToken;
var sampleSt=audio.getSampleLoadState?audio.getSampleLoadState():'ready';
var needsWait=(sampleSt!=='ready'&&sampleSt!=='offline')||ctx.state!=='running';
if(needsWait){
hmState.isLoadingSamples=true;
syncHmPlaybackButtonsUi();
if(hmEls.orbCaption)hmEls.orbCaption.textContent=sampleSt!=='ready'?'Preparando muestras de piano\u2026':'Iniciando audio\u2026';
}
audio.ensurePianoReady(2800).then(function(readyCtx){
if(myToken!==hmState.launchToken||!readyCtx||!hmState.compiled)return;
if(mode==='hold'&&hmState.activePointerId==null&&!hmState.spaceHeld){
hmState.isLoadingSamples=false;
syncHmPlaybackButtonsUi();
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Piano listo \u00b7 Mantener o \u25b6';
return;
}
hmState.isLoadingSamples=false;
var atPhraseStart=hmState.cursorPulse<=0.02;
if(hmState.countInEnabled&&atPhraseStart){
hmState.isCountingIn=true;
syncHmPlaybackButtonsUi();
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Respira\u2026 (Entonaci\u00f3n)';
hmState.cancelCountIn=audio.scheduleIntonationCadence(hmState.compiled,getHmCurrentBpm(),function(step){
if(hmEls.orbCaption)hmEls.orbCaption.textContent=step===1?'Respira\u2026 1':'Respira\u2026 2';
},function(){
hmState.cancelCountIn=null;
if(myToken===hmState.launchToken)launchHmSequencerNow(mode,readyCtx);
});
return;
}
launchHmSequencerNow(mode,readyCtx);
});
}
function stopHmPlayback(quickDamp){
var audio=getHmAudio();
hmState.launchToken++;
hmState.isLoadingSamples=false;
if(hmState.cancelCountIn){hmState.cancelCountIn();hmState.cancelCountIn=null;}
hmState.isCountingIn=false;
var wasHolding=hmState.isHolding;
var wasPlaying=isHmPlaying();
hmState.isHolding=false;
hmState.isAutoPlaying=false;
hmState.echoPhase='idle';
hmState.queuedNext=null;
syncHmEngineAudioSettings();
syncWakeLock();
if(hmState.rafId!=null&&typeof cancelAnimationFrame==='function'){cancelAnimationFrame(hmState.rafId);hmState.rafId=null;}
if(hmState.tickIntervalId!=null){clearInterval(hmState.tickIntervalId);hmState.tickIntervalId=null;}
syncHmPlaybackButtonsUi();
for(var ni=0;ni<hmActivePhraseDom.noteEls.length;ni++){
var el=hmActivePhraseDom.noteEls[ni];
if(el&&el.classList.contains('is-playing')){el.classList.remove('is-playing');el.classList.add('is-sung');}
}
for(var hi=0;hi<hmActivePhraseDom.harmEls.length;hi++){
if(hmActivePhraseDom.harmEls[hi])hmActivePhraseDom.harmEls[hi].classList.remove('is-playing');
}
for(var ti=0;ti<hmPendingNoteTimers.length;ti++)clearTimeout(hmPendingNoteTimers[ti]);
hmPendingNoteTimers.length=0;
if(hmState.compiled){
var notes=hmState.compiled.notes;
var rn=0;
while(rn<notes.length&&notes[rn].seqPulse<=hmState.cursorPulse + 0.01)rn++;
hmState.nextNotePtr=rn;
var ac=hmState.compiled.accompEvents||[];
var ra=0;
while(ra<ac.length&&ac[ra].seqPulse<=hmState.cursorPulse + 0.01)ra++;
hmState.nextAccompPtr=ra;
var hm=hmState.compiled.harmonies||[];
var rh=0;
while(rh<hm.length&&hm[rh].seqPulse<=hmState.cursorPulse + 0.01)rh++;
hmState.nextHarmPtr=rh;
}
if(hmState.fadeTimer){clearTimeout(hmState.fadeTimer);hmState.fadeTimer=null;}
if(hmState.cueTimer&&quickDamp){clearTimeout(hmState.cueTimer);hmState.cueTimer=null;}
if(quickDamp){
if(audio)audio.dampPianoQuickly();
if(hmEls.holdBtn)hmEls.holdBtn.classList.remove('is-fading');
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Mantener \u00b7 Espacio \u00b7 o \u25b6';
positionHmBouncingBall(hmState.cursorPulse,hmState.nextNotePtr,false);
drawHmRibbonNow(false);
return;
}
if(wasPlaying){
if(audio)audio.releasePianoNaturally();
if(hmEls.holdBtn){
hmEls.holdBtn.classList.add('is-fading');
hmState.fadeTimer=setTimeout(function(){
hmState.fadeTimer=null;
if(hmEls.holdBtn)hmEls.holdBtn.classList.remove('is-fading');
},1050);
}
if(wasHolding&&hmState.compiled&&hmState.nextNotePtr>=hmState.compiled.notes.length&&!hmState.loopPhrase){
positionHmBouncingBall(hmState.cursorPulse,hmState.nextNotePtr,false);
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Siguiente frase lista';
hmState.cueTimer=setTimeout(function(){
hmState.cueTimer=null;
if(isHmPlaying())return;
var h=hmState.activeHymnDef;
if(hmState.phraseIdx + 1<hmActiveList().length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx + 1,false);
else if(h&&hmState.stanzaIdx + 1<h.stanzaNums.length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx + 1,0,false);
},420);
}else{
positionHmBouncingBall(hmState.cursorPulse,hmState.nextNotePtr,false);
if(hmEls.orbCaption)hmEls.orbCaption.textContent='En pausa \u00b7 Mantener o \u25b6';
}
}
drawHmRibbonNow(false);
}
function stopHmRangeCapture(){if(hmRangePoll){clearInterval(hmRangePoll);hmRangePoll=null;}}
function updateHmRangeReadout(){
var audio=getHmAudio();
if(!hmEls.rangeReadout||!audio)return;
if(hmState.vocalRange){
hmEls.rangeReadout.textContent='Tesitura guardada: ' + audio.midiToNoteLabel(hmState.vocalRange.minMidi)+ ' \u2013 ' + audio.midiToNoteLabel(hmState.vocalRange.maxMidi);
}else{
hmEls.rangeReadout.textContent='A\u00fan no calibrada \u2014 pulsa paso 1 o 2.';
}
}
function refreshHmMicList(){
var coach=getHmCoach();
if(!coach||!hmEls.micSel)return;
coach.listMicDevices().then(function(devs){
if(!hmEls.micSel)return;
if(!devs||!devs.length){hmEls.micSel.hidden=true;return;}
hmEls.micSel.hidden=false;
hmEls.micSel.innerHTML=devs.map(function(d,i){
return '<option value="' + escapeHtml(d.deviceId)+ '">' + escapeHtml(d.label||('Micr\u00f3fono ' +(i + 1)))+ '</option>';
}).join('');
}).catch(function(){});
}
function ensureHmMicOptIn(){
var coach=getHmCoach();
if(!coach)return Promise.reject(new Error('M\u00f3dulo vocal no disponible.'));
if(coach.isMicActive())return Promise.resolve(true);
return coach.startMic((hmEls.micSel&&hmEls.micSel.value)||'').then(function(){
refreshHmMicList();
syncHmAllUi();
return true;
}).catch(function(err){
if(hmEls.pitchStatus)hmEls.pitchStatus.textContent=(err&&err.message)?err.message:'Permiso de micr\u00f3fono necesario.';
throw err;
});
}
function measureHmRangeEdge(isHigh){
var coach=getHmCoach();
stopHmRangeCapture();
ensureHmMicOptIn().then(function(){
if(els.hmRangeModal&&els.hmRangeModal.hidden)return;
var samples=[];
var endAt=Date.now()+ 2200;
if(hmEls.rangeReadout)hmEls.rangeReadout.textContent=isHigh?'Canta una nota AGUDA c\u00f3moda\u2026':'Canta una nota GRAVE c\u00f3moda\u2026';
hmRangePoll=setInterval(function(){
if(els.hmRangeModal&&els.hmRangeModal.hidden){stopHmRangeCapture();return;}
var s=coach?coach.sampleCurrentPitch():null;
if(s&&isFinite(s.midi))samples.push(Math.round(s.midi));
if(Date.now()>=endAt){
stopHmRangeCapture();
if(!samples.length){
if(hmEls.rangeReadout)hmEls.rangeReadout.textContent='No se capt\u00f3 nota estable \u2014 intenta m\u00e1s cerca del micr\u00f3fono.';
return;
}
samples.sort(function(a,b){return a - b;});
var picked=samples[Math.floor(samples.length / 2)];
var cur=hmState.vocalRange||{minMidi:picked - 6,maxMidi:picked + 6};
if(isHigh)cur.maxMidi=picked;else cur.minMidi=picked;
if(cur.minMidi>cur.maxMidi){var tmp=cur.minMidi;cur.minMidi=cur.maxMidi;cur.maxMidi=tmp;}
hmState.vocalRange=cur;
persistPrefs();
updateHmRangeReadout();
if(state.hymnOpen)renderHymnSection();
}
},70);
}).catch(function(){
if(hmEls.rangeReadout)hmEls.rangeReadout.textContent='Activa el micr\u00f3fono para medir tu tesitura.';
});
}
function ensureHymnDockBuilt(){
if(hmState.dockBuilt||!els.hymnDock)return;
hmState.dockBuilt=true;
els.hymnDock.innerHTML=
'<div class="hm-dock-top">' +
'<div class="hm-dock-status">' +
'<span data-hm-el="dockLabel">Himno \u00b7 Estrofa 1</span>' +
'<span class="hm-phrase-pill" data-hm-el="phrasePill">Frase 1</span>' +
'<span class="hm-sample-pill" data-hm-el="samplePill" hidden>Cargando piano\u2026</span>' +
'</div>' +
'<div class="hm-dock-top-right">' +
'<div class="hm-verse-bar" data-hm-el="verseChips"></div>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnStudio" data-od-hmdock="studio" title="Afinaci\u00f3n, transposici\u00f3n, \u00f3rgano y pr\u00e1ctica vocal">Estudio y Voz</button>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnMinimize" data-od-hmdock="minimize" title="Minimizar o mostrar reproductor">\u25be</button>' +
'</div>' +
'</div>' +
'<div class="hm-dock-body">' +
'<div class="hm-score-stage"><div class="hm-score-slot" data-hm-el="scoreSlot"><span>Cargando partitura\u2026</span></div></div>' +
'<div class="hm-pitch-ribbon-wrap" data-hm-el="pitchWrap" hidden>' +
'<canvas class="hm-pitch-canvas" data-hm-el="pitchCanvas"></canvas>' +
'<div class="hm-pitch-hud"><span data-hm-el="pitchStatus">Gu\u00eda visual de tono</span><button type="button" class="hm-mini-btn" data-hm-el="btnToggleMic" data-od-hmdock="toggle-mic">Activar micr\u00f3fono</button></div>' +
'</div>' +
'<div class="hm-controls-grid">' +
'<div class="hm-tempo-box">' +
'<div class="hm-tempo-head"><span>Tempo <span class="hm-tempo-bpm" data-hm-el="tempoBpm">\u266a = 100</span></span><span class="hm-tempo-word" data-hm-el="tempoWord">Moderato</span></div>' +
'<div class="hm-slider-row">' +
'<button type="button" class="hm-step-btn" data-od-hmdock="tempo-down" aria-label="Reducir tempo">\u2212</button>' +
'<input type="range" class="hm-tempo-slider" data-hm-el="tempoSlider" min="52" max="152" step="2" value="100" aria-label="Tempo">' +
'<button type="button" class="hm-step-btn" data-od-hmdock="tempo-up" aria-label="Aumentar tempo">+</button>' +
'</div>' +
'</div>' +
'<div class="hm-orb-wrap">' +
'<div class="hm-orb-row">' +
'<button type="button" class="hm-orb" data-hm-el="holdBtn" data-od-hmdock="hold-btn" aria-label="Mantener presionado para cantar y tocar la frase">' +
'<svg class="hm-orb-ring-svg" viewBox="0 0 100 100" aria-hidden="true"><circle class="hm-orb-track" cx="50" cy="50" r="45" fill="none"/><circle class="hm-orb-prog-arc" data-hm-el="orbArc" cx="50" cy="50" r="45" fill="none" stroke-dasharray="282.74" stroke-dashoffset="282.74"/></svg>' +
'</button>' +
'<button type="button" class="hm-autoplay-btn" data-hm-el="autoPlayBtn" data-od-hmdock="autoplay" aria-pressed="false" title="Reproducci\u00f3n continua"><svg class="hm-ap-icon hm-ap-play" viewBox="0 0 24 24"><path d="M8 5.5v13l11-6.5z" fill="currentColor"/></svg><svg class="hm-ap-icon hm-ap-pause" viewBox="0 0 24 24"><rect x="6.5" y="5.5" width="4" height="13" rx="1.2" fill="currentColor"/><rect x="13.5" y="5.5" width="4" height="13" rx="1.2" fill="currentColor"/></svg></button>' +
'</div>' +
'<span class="hm-orb-caption" data-hm-el="orbCaption">Mantener \u00b7 Espacio \u00b7 o \u25b6</span>' +
'</div>' +
'<div class="hm-right-tools">' +
'<button type="button" class="hm-action-chip" data-od-hmdock="prev-phrase">\u2039 Frase</button>' +
'<button type="button" class="hm-action-chip" data-od-hmdock="next-phrase">Frase \u203a</button>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnLoop" data-od-hmdock="loop" title="Repetir frase en bucle">Repetir</button>' +
'<button type="button" class="hm-action-chip is-active" data-hm-el="btnChords" data-od-hmdock="chords">Acordes</button>' +
'<button type="button" class="hm-action-chip" data-od-hmdock="restart" title="Reiniciar estrofa">\u21ba</button>' +
'</div>' +
'</div>' +
'<div class="hm-studio-drawer" data-hm-el="studioDrawer" hidden>' +
'<div class="hm-studio-row">' +
'<div class="hm-studio-group"><span>Tono:</span><button type="button" class="hm-mini-btn" data-od-hmdock="trans-down">\u22121</button><b data-hm-el="transVal">0 st</b><button type="button" class="hm-mini-btn" data-od-hmdock="trans-up">+1</button><button type="button" class="hm-mini-btn" data-od-hmdock="trans-reset">0</button></div>' +
'<div class="hm-studio-group"><span>Melod\u00eda:</span><input type="range" class="hm-mini-slider" data-hm-el="melSlider" min="0" max="100" value="100" aria-label="Volumen melod\u00eda"><span>Acomp:</span><input type="range" class="hm-mini-slider" data-hm-el="accSlider" min="0" max="100" value="100" aria-label="Volumen acompa\u00f1amiento"></div>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnFade" data-od-hmdock="fade">Desvanecer gu\u00eda</button>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnCountIn" data-od-hmdock="count-in">Intro / Respira</button>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnRamp" data-od-hmdock="ramp">Subir tempo 80\u2192100%</button>' +
'</div>' +
'<div class="hm-studio-row">' +
'<button type="button" class="hm-action-chip" data-hm-el="btnPitchRibbon" data-od-hmdock="pitch-ribbon">Gu\u00eda de tono</button>' +
'<div class="hm-studio-group"><span>Tolerancia:</span><select data-hm-el="tolSel" aria-label="Tolerancia vocal"><option value="easy">F\u00e1cil (\u00b150\u00a2)</option><option value="normal" selected>Normal (\u00b130\u00a2)</option><option value="choir">Coro (\u00b115\u00a2)</option></select></div>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnEcho" data-od-hmdock="echo">Escucha \u2192 Eco</button>' +
'<button type="button" class="hm-action-chip" data-hm-el="btnWait" data-od-hmdock="wait">Modo Espera</button>' +
'<button type="button" class="hm-action-chip" data-od-hmdock="range-modal">Mi tesitura (30s)</button>' +
'<select data-hm-el="micSel" hidden aria-label="Seleccionar micr\u00f3fono"></select>' +
'</div>' +
'</div>' +
'</div>';
var nodes=els.hymnDock.querySelectorAll('[data-hm-el]');
for(var i=0;i<nodes.length;i++){
hmEls[nodes[i].getAttribute('data-hm-el')]=nodes[i];
}
if(els.hmRangeModal){
els.hmRangeModal.innerHTML=
'<div class="hm-modal" role="dialog" aria-modal="true" aria-label="Encuentra tu tesitura vocal">' +
'<h3>Encuentra tu tesitura c\u00f3moda</h3>' +
'<p style="margin:0 0 8px;font-size:13.5px;color:var(--hl-ink-soft);">Canta brevemente tu nota grave y aguda c\u00f3modas para sugerirte la mejor tonalidad en cada himno (100% en tu navegador).</p>' +
'<div class="hm-range-meter" data-hm-el="rangeReadout">Listo para medir</div>' +
'<div style="display:flex;flex-wrap:wrap;gap:6px;justify-content:center;margin-bottom:10px;">' +
'<button type="button" class="od-pill-btn" data-od-hmrange="low">1. Medir nota grave</button>' +
'<button type="button" class="od-pill-btn" data-od-hmrange="high">2. Medir nota aguda</button>' +
'<button type="button" class="od-pill-btn" data-od-hmrange="clear">Borrar</button>' +
'</div>' +
'<div style="display:flex;justify-content:flex-end;gap:6px;"><button type="button" class="od-pill-btn is-active" data-od-hmrange="close">Cerrar</button></div>' +
'</div>';
hmEls.rangeReadout=els.hmRangeModal.querySelector('[data-hm-el="rangeReadout"]');
}
hmEls.scoreSlot.addEventListener('click',function(ev){
var audio=getHmAudio();
if(!hmState.compiled||!audio)return;
var nEl=closestEl(ev.target,'g.note');
if(nEl){
ev.stopPropagation();
warmupPianoOnce();
var idx=hmActivePhraseDom.noteEls.indexOf(nEl);
var rec=idx>=0?hmState.compiled.notes[idx]:null;
if(!rec)return;
audio.auditionSingleNote(rec.midi);
nEl.classList.add('is-playing');
hmPendingNoteTimers.push(setTimeout(function(){nEl.classList.remove('is-playing');},420));
return;
}
var hEl=closestEl(ev.target,'g.harm');
if(hEl){
ev.stopPropagation();
warmupPianoOnce();
var hIdx=hmActivePhraseDom.harmEls.indexOf(hEl);
var hRec=hIdx>=0?(hmState.compiled.harmonies.find(function(hm){return hm.harmIdx===hIdx;})||hmState.compiled.harmonies[hIdx]):null;
if(!hRec)return;
audio.auditionChord(hRec);
hEl.classList.add('is-playing');
hmPendingNoteTimers.push(setTimeout(function(){hEl.classList.remove('is-playing');},750));
}
});
hmEls.tempoSlider.addEventListener('input',function(ev){setHmBpm(ev.target.value);});
hmEls.melSlider.addEventListener('input',function(){
hmState.melodyLevel=Number(hmEls.melSlider.value)/ 100;
syncHmEngineAudioSettings();persistPrefs();
});
hmEls.accSlider.addEventListener('input',function(){
hmState.accompLevel=Number(hmEls.accSlider.value)/ 100;
syncHmEngineAudioSettings();persistPrefs();
});
hmEls.tolSel.addEventListener('change',function(){
var coach=getHmCoach();
if(coach)coach.setToleranceMode(hmEls.tolSel.value);
});
hmEls.micSel.addEventListener('change',function(){
var coach=getHmCoach();
if(coach&&coach.isMicActive())coach.startMic(hmEls.micSel.value).catch(function(){});
});
}
var hymnRenderToken=0;
async function renderHymnSection(){
if(!els.hymnSection)return;
var myHymnToken=++hymnRenderToken;
var activeNum=hymnUi.activeNum;
var meta=hymnUi.activeMeta;
if(!activeNum||!meta){
els.hymnSection.innerHTML='';
return;
}
var isOpen=Boolean(state.hymnOpen);
els.hymnSection.classList.toggle('is-open',isOpen);
var isCustom=Boolean(state.selectedHymnKey&&hymnUi.primaryNum&&Number(state.selectedHymnKey)!==hymnUi.primaryNum);
var titleText=activeNum + ' \u2014 ' +(meta.t||('Himno ' + activeNum));
var headerReasons=renderHymnReasonPills(hymnUi.activeReasons,2);
var headerBtnHtml=
'<button type="button" class="od-fold-btn" data-od-act="toggle-hymn" aria-expanded="' +(isOpen?'true':'false')+ '">' +
'<div class="od-fold-title-col">' +
'<span class="od-hymn-kicker">' +(isCustom?'Himno seleccionado para hoy':'Himno del D\u00eda')+ '</span>' +
'<span class="od-hymn-title-line">' + escapeHtml(titleText)+ '</span>' +
(headerReasons?'<div class="od-hymn-reasons">' + headerReasons + '</div>':'')+
'</div>' +
'<span class="od-fold-pill">' +(isOpen?'Ocultar \u25b4':'Cantar himno \u25be')+ '</span>' +
'</button>';
if(!isOpen){
hmPrewarmGen++;
if(isHmPlaying()||hmState.isCountingIn||hmState.isLoadingSamples)stopHmPlayback(true);
var hFastKey=activeNum + '|' +(isCustom?'1':'0')+ '|' + titleText + '|' + headerReasons;
if(renderKeys.hymnCollapsed!==hFastKey){
renderKeys.hymnCollapsed=hFastKey;
els.hymnSection.innerHTML=headerBtnHtml + '<div class="od-hymn-body"></div>';
}
hmState.hymnInView=false;
syncAllDocksVisibility();
return;
}
renderKeys.hymnCollapsed=null;
var k=String(activeNum);
var h=state.karaokeHymns[k]||null;
if(!h){
els.hymnSection.innerHTML=
headerBtnHtml +
'<div class="od-hymn-body"><div class="od-skeleton"><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div></div>';
h=await ensureDailyHymnLoaded(k);
if(myHymnToken!==hymnRenderToken||!state.hymnOpen||String(hymnUi.activeNum)!==k)return;
}
if(!h){
els.hymnSection.innerHTML=
headerBtnHtml +
'<div class="od-hymn-body"><div class="od-error-box">No se pudo cargar el himno ' + escapeHtml(k)+ '.</div></div>';
return;
}
var audio=getHmAudio();
var coach=getHmCoach();
var hymnChanged=(hmState.hymnKey!==k||hmState.activeHymnDef!==h);
hmState.activeHymnDef=h;
var metaMap=state.hymnMeta||{};
var dayNums=[hymnUi.primaryNum].concat(hymnUi.dayAlternates||[]);
var altPills=[];
for(var di=0;di<dayNums.length;di++){
var dn=dayNums[di];
if(!dn)continue;
var dm=metaMap[String(dn)]||{n:dn,t:'Himno ' + dn};
var isAct=dn===activeNum;
var shortTitle=dm.t&&dm.t.length>26?(dm.t.slice(0,24)+ '\u2026'):(dm.t||'');
altPills.push(
'<button type="button" class="od-pill-btn' +(isAct?' is-active':'')+ '" data-od-hymn-pick="' + dn + '" title="' + escapeHtml(dn + ' \u2014 ' +(dm.t||''))+ '">' +
(dn===hymnUi.primaryNum?'\u2605 ':'')+ dn +(shortTitle?(' \u00b7 ' + escapeHtml(shortTitle)):'')+
'</button>'
);
}
var cantataHymnLink=cantataUrl
?'<a class="od-pill-btn" href="' + escapeHtml(cantataUrl +(cantataUrl.indexOf('?')===-1?'?':'&')+ 'himno=' + encodeURIComponent(k))+ '">Abrir en Cantata \u2197</a>'
:'';
var altsBarHtml=
'<div class="od-hod-alts">' +
'<div class="od-hod-alts-left">' +
(altPills.length>1?'<span class="od-hod-alts-lbl">Para hoy:</span>' + altPills.join(''):'')+
'</div>' +
'<div class="hm-reader-tools">' +
'<button type="button" class="od-pill-btn' +(state.hymnSingMode?' is-active':'')+ '" data-od-hymn="toggle-sing-mode">' +
(state.hymnSingMode?'\u266a Consola de Canto':'\u266a Abrir Consola de Canto')+
'</button>' +
cantataHymnLink +
'</div>' +
'</div>';
var comfortHtml='';
if(hmState.vocalRange&&coach&&meta&&meta.lo!=null&&meta.hi!=null){
var sug=coach.suggestTransposition(meta.lo,meta.hi,hmState.vocalRange);
if(sug){
var curT=(hmState.hymnKey===k)?getHmCurrentTranspose():Number(hmState.transposeByHymn[k]||0);
comfortHtml=
'<div class="hm-comfort-pill"><span>' + escapeHtml(sug.label)+ '</span>' +
(sug.status==='shift'&&curT!==sug.semitones
?'<button type="button" class="hm-mini-btn is-on" data-od-hymn-trans="' + sug.semitones + '">Aplicar ' +(sug.semitones>0?'+':'')+ sug.semitones + ' st</button>'
:'')+
'</div>';
}
}
var stanzasHtml=(h.stanzaNums||[]).map(function(sNum,sIdx){
var act=audio?audio.activeIdxs(h,sIdx):[];
var linesHtml='';
var pos=0;
while(pos<act.length){
var ph=h.phrases[act[pos]];
if(ph.isRefrain&&sIdx>0){
var end=pos;
var parts=[];
while(end<act.length&&h.phrases[act[end]].isRefrain){
parts.push(h.phrases[act[end]].lines?h.phrases[act[end]].lines[sIdx]:'');
end++;
}
linesHtml +='<div class="hm-line is-refrain-line" data-sr-stanza="' + sIdx + '" data-sr-from="' + pos + '" data-sr-to="' +(end - 1)+ '">' + escapeHtml('Estribillo: ' + parts.join(' '))+ '</div>';
pos=end;
}else{
linesHtml +='<div class="hm-line' +(ph.isRefrain?' is-refrain-line':'')+ '" data-sr-stanza="' + sIdx + '" data-sr-from="' + pos + '" data-sr-to="' + pos + '">' + escapeHtml((ph.lines&&ph.lines[sIdx])||'')+ '</div>';
pos++;
}
}
return '<div class="hm-stanza" data-sr-stanza-card="' + sIdx + '"><div class="hm-stanza-num">' + escapeHtml(String(sNum))+ '</div><div class="hm-stanza-lines">' + linesHtml + '</div></div>';
}).join('');
var oDrawer=k==='371'
?'<details class="hm-o-details"><summary>Las Ant\u00edfonas de la \u201c\u00a1Oh!\u201d (17\u201323 de diciembre)</summary>' +
'<div style="margin-top:8px;font-size:15px;line-height:1.4;display:grid;gap:7px;">' +
'<div><b><i>17 dic:</i></b> \u00a1Oh, Sabidur\u00eda!\u2026 Ven y mu\u00e9stranos el camino de la salvaci\u00f3n.</div>' +
'<div><b><i>18 dic:</i></b> \u00a1Oh, Adonai!, Pastor de la casa de Israel\u2026 Ven a librarnos con el poder de tu brazo.</div>' +
'<div><b><i>19 dic:</i></b> \u00a1Oh, Renuevo del tronco de Jes\u00e9!\u2026 Ven a librarnos, no tardes m\u00e1s.</div>' +
'<div><b><i>20 dic:</i></b> \u00a1Oh, Llave de David!\u2026 Ven y libra a los cautivos que viven en tinieblas.</div>' +
'<div><b><i>21 dic:</i></b> \u00a1Oh, Sol!, que naces de lo alto\u2026 Ven ahora a iluminar a los que viven en tinieblas.</div>' +
'<div><b><i>22 dic:</i></b> \u00a1Oh, Rey de las naciones!\u2026 Ven y salva al hombre que formaste del barro de la tierra.</div>' +
'<div><b><i>23 dic:</i></b> \u00a1Oh, Emanuel!, Rey y Legislador nuestro\u2026 Ven a salvarnos, Se\u00f1or Dios nuestro.</div>' +
'</div></details>'
:'';
var tuneMeterBits=[];
if(h.tune)tuneMeterBits.push(escapeHtml(h.tune));
if(h.meter)tuneMeterBits.push(escapeHtml(h.meter));
var hymnSearchHtml=
'<div class="od-hymn-searchbar">' +
'<div class="od-hymn-search-lbl">' +
'<span class="od-hymn-search-lbl-main">Buscar cualquier himno</span>' +
'<span class="od-hymn-search-lbl-sub">670 himnos del Himnario \u00b7 por n\u00famero o t\u00edtulo</span>' +
'</div>' +
'<div class="od-hymn-search-row">' +
'<span class="od-hymn-search-ico" aria-hidden="true">\u2315</span>' +
'<input type="search" class="od-hymn-search-input" data-od="hymn-search" value="' + escapeHtml(state.hymnSearch||'')+ '" placeholder="N\u00famero o t\u00edtulo\u2026 (ej. 371, \u00abOh ven\u00bb)" aria-label="Buscar himno por n\u00famero o t\u00edtulo" autocomplete="off" spellcheck="false">' +
'<button type="button" class="od-hymn-clear-btn" data-od-hymn="clear-hymn-search" title="Limpiar b\u00fasqueda" aria-label="Limpiar b\u00fasqueda"' +(state.hymnSearch?'':' hidden')+ '>\u00d7</button>' +
'</div>' +
'<div class="od-hymn-search-results" data-od="hymn-search-results" hidden></div>' +
'</div>';
els.hymnSection.innerHTML=
headerBtnHtml +
'<div class="od-hymn-body">' +
altsBarHtml +
hymnSearchHtml +
'<div class="hm-reader-season">' +
'<span>' + escapeHtml((h.section||'Himnario Luterano').toUpperCase())+ ' \u00b7 ORACI\u00d3N DIARIA</span>' +
'<span>' + tuneMeterBits.join(' \u00b7 ')+ '</span>' +
'</div>' +
'<div class="hm-reader-title-row">' +
'<div class="hm-reader-title-left"><span class="hm-reader-num">' + escapeHtml(String(h.number||k))+ '</span><h3 class="hm-reader-title">' + escapeHtml(h.title||meta.t||'')+ '</h3></div>' +
'</div>' +
comfortHtml +
'<p class="hm-reader-hint">Toca cualquier verso para cargarlo en la consola de canto; mant\u00e9n la barra del cantor o pulsa \u25b6 para cantar frase por frase.</p>' +
'<div class="hm-stanzas-list">' + stanzasHtml + '</div>' +
oDrawer +
HL_COLOPHON_HTML +
'<div class="hm-meta-foot"><span>' + escapeHtml(h.credits||'')+ '</span><i>' + escapeHtml(h.scripture||'')+ '</i></div>' +
'</div>';
hmState.hymnInView=checkHymnInViewport();
if(state.hymnSingMode){
ensureHymnDockBuilt();
if(hymnChanged||!hmState.compiled){
hmState.tempoRampPass=0;
hmState.echoPhase='idle';
loadHmPhrase(k,0,0,true);
}else{
syncHmAllUi();
}
}else{
syncHmReaderHighlights();
}
renderHymnSearchResults();
syncAllDocksVisibility();
}
function renderSettingsDrawer(){
if(!els.settingsDrawer)return;
els.settingsDrawer.hidden=!state.settingsOpen;
if(!state.settingsOpen){
if(renderKeys.settingsDrawer!=='closed'){
renderKeys.settingsDrawer='closed';
els.settingsDrawer.innerHTML='';
}
return;
}
var pctScale=Math.round(state.fontScale*100);
var allExpanded=Boolean(state.psalmOpen&&state.readingsOpen[0]&&state.readingsOpen[1]&&state.hymnOpen);
var sdKey=[
'open',state.surface,pctScale,state.translation,
state.soloMode?'1':'0',state.autoOpenPsalm?'1':'0',
state.autoOpenReadings?'1':'0',allExpanded?'1':'0'
].join('|');
if(renderKeys.settingsDrawer===sdKey)return;
renderKeys.settingsDrawer=sdKey;
var selOpts=Object.keys(TRANSLATIONS).map(function(k){
var t=TRANSLATIONS[k];
return '<option value="' + escapeHtml(t.id)+ '"' +(t.id===state.translation?' selected':'')+ '>' + escapeHtml(t.label||(t.short + ' \u2014 ' + t.name))+ '</option>';
}).join('');
els.settingsDrawer.innerHTML=
'<div class="od-settings-head">' +
'<span class="od-settings-title">Ajustes de Oraci\u00f3n Diaria</span>' +
'<button type="button" class="od-icon-btn" data-od-act="toggle-settings" title="Cerrar ajustes">\u00d7</button>' +
'</div>' +
'<div class="od-settings-grid">' +
'<div class="od-settings-row">' +
'<span class="od-settings-lbl">Apariencia</span>' +
'<div class="od-surface-pills">' +
'<button type="button" class="od-pill-btn' +(state.surface==='light'?' is-active':'')+ '" data-od-surface-pick="light">\u2600 Blanco</button>' +
'<button type="button" class="od-pill-btn' +(state.surface==='paper'?' is-active':'')+ '" data-od-surface-pick="paper">\ud83d\udcdc Papel</button>' +
'<button type="button" class="od-pill-btn' +(state.surface==='night'?' is-active':'')+ '" data-od-surface-pick="night">\ud83d\udd6f Noche</button>' +
'</div>' +
'</div>' +
'<div class="od-settings-row">' +
'<span class="od-settings-lbl">Tama\u00f1o de texto (' + pctScale + '%)</span>' +
'<div class="od-daily-tools">' +
'<button type="button" class="od-icon-btn" data-od-act="font-down" title="Reducir letra">A\u2212</button>' +
'<button type="button" class="od-icon-btn" data-od-act="font-up" title="Aumentar letra">A+</button>' +
'</div>' +
'</div>' +
'<div class="od-settings-row">' +
'<label class="od-settings-lbl" for="od-trans-sel">Versi\u00f3n b\u00edblica</label>' +
'<select id="od-trans-sel" class="od-trans-select" data-od="trans-select" aria-label="Traducci\u00f3n de la Biblia">' + selOpts + '</select>' +
'</div>' +
'<div class="od-settings-row">' +
'<span class="od-settings-lbl">Modo de oraci\u00f3n</span>' +
'<div class="od-surface-pills">' +
'<button type="button" class="od-pill-btn' +(!state.soloMode?' is-active':'')+ '" data-od-act="set-family-mode">En familia (L/R/C)</button>' +
'<button type="button" class="od-pill-btn' +(state.soloMode?' is-active':'')+ '" data-od-act="set-solo-mode">Solo</button>' +
'</div>' +
'</div>' +
'<div class="od-settings-row is-checks">' +
'<label class="od-settings-chk"><input type="checkbox" data-od="auto-psalm"' +(state.autoOpenPsalm?' checked':'')+ '> Abrir Salmo al iniciar</label>' +
'<label class="od-settings-chk"><input type="checkbox" data-od="auto-readings"' +(state.autoOpenReadings?' checked':'')+ '> Abrir Lecturas al iniciar</label>' +
'</div>' +
'<div class="od-settings-actions">' +
'<button type="button" class="od-pill-btn' +(allExpanded?' is-active':'')+ '" data-od-act="expand-office">' +(allExpanded?'Contraer oficio':'Abrir todo el oficio')+ '</button>' +
'<button type="button" class="od-pill-btn" data-od-act="print-office">\ud83d\udda8 Imprimir</button>' +
'<button type="button" class="od-pill-btn" data-od-act="share-office">\u2197 Compartir</button>' +
'</div>' +
'</div>' +
'<div class="od-settings-save-note">\u2713 Tus ajustes se guardan autom\u00e1ticamente en este navegador.</div>' +
'<details class="od-settings-help">' +
'<summary>C\u00f3mo orar este oficio (Himnario Luterano)</summary>' +
'<div class="od-settings-help-body">Este orden de servicio est\u00e1 dise\u00f1ado para orarse en familia o en solitario. En familia, <b>L</b> es el l\u00edder, <b>R</b> la congregaci\u00f3n/respuesta, y <b>C</b> todos juntos. Los Salmos, lecturas e himno siguen autom\u00e1ticamente el Leccionario del <i>Himnario Luterano</i>.</div>' +
'</details>';
}
function renderDailySummary(lectResult,psalmInfo){
if(!els.dailySummary)return;
var appointedRef=state.office==='evening'?psalmInfo.all.v[state.vespersPick]:psalmInfo.primary;
var entry=(lectResult&&lectResult.entry)||null;
var allExpanded=Boolean(state.psalmOpen&&state.readingsOpen[0]&&state.readingsOpen[1]&&state.hymnOpen);
var sumKey=[
appointedRef,
entry?(entry.r1||''):'',
entry?(entry.r2||''):'',
(entry&&entry.opt&&entry.opt.length)?entry.opt.join(';'):'',
hymnUi.activeNum||'',
allExpanded?'1':'0'
].join('|');
if(renderKeys.dailySummary===sumKey)return;
renderKeys.dailySummary=sumKey;
var chips=['<span class="od-summary-title">Hoy:</span>'];
chips.push('<button type="button" class="od-summary-chip" data-od-jump="psalm">Salmo ' + escapeHtml(appointedRef)+ '</button>');
if(entry){
if(entry.r1)chips.push('<button type="button" class="od-summary-chip" data-od-jump="reading-0">' + escapeHtml(entry.r1)+ '</button>');
if(entry.r2)chips.push('<button type="button" class="od-summary-chip" data-od-jump="reading-1">' + escapeHtml(entry.r2)+ '</button>');
if(entry.opt&&entry.opt.length){
chips.push('<button type="button" class="od-summary-chip is-opt" data-od-jump="readings">Opcional: ' + escapeHtml(entry.opt.join('; '))+ '</button>');
}
}
if(hymnUi.activeNum){
chips.push('<button type="button" class="od-summary-chip" data-od-jump="hymn">Himno ' + escapeHtml(String(hymnUi.activeNum))+ '</button>');
}
els.dailySummary.innerHTML=
'<div class="od-summary-chips">' + chips.join('')+ '</div>' +
'<div class="od-daily-tools">' +
'<button type="button" class="od-pill-btn od-quick-expand' +(allExpanded?' is-active':'')+ '" data-od-act="expand-office" title="Expandir o contraer todo el oficio">' +(allExpanded?'Contraer':'Abrir todo')+ '</button>' +
'<button type="button" class="od-icon-btn" data-od-act="print-office" title="Imprimir oficio completo" aria-label="Imprimir">\ud83d\udda8</button>' +
'<button type="button" class="od-icon-btn" data-od-act="share-office" title="Compartir enlace del d\u00eda" aria-label="Compartir">\u2197</button>' +
'</div>';
}
function renderDevotionalBlocksHtml(blocks){
if(!blocks||!blocks.length)return '';
var out=[];
for(var i=0;i<blocks.length;i++){
var b=blocks[i];
if(!b)continue;
if(b[0]===1){
out.push('<h4 class="od-opt-heading">' + escapeHtml(b[1])+ '</h4>');
}else{
out.push('<p>' + escapeHtml(b[1])+ '</p>');
}
}
return out.join('');
}
function renderDevotionalReadings(){
if(!els.devotionalReadings)return;
var parts=[];
var useEn=isEnglishTranslation(state.translation);
var catData=(useEn&&state.catechismEn&&Array.isArray(state.catechismEn.days)&&state.catechismEn.days.length)
?state.catechismEn
:state.catechism;
var catIsEn=Boolean(useEn&&catData===state.catechismEn);
var catBaseDay=state.catPaceMode==='pace'?state.catPaceDay:getCatechismDayIndex(state.date);
var catDayNum=state.catechismDayOverride||catBaseDay;
var catEntry=(catData&&Array.isArray(catData.days)&&catData.days.length)
?(catData.days[catDayNum - 1]||catData.days[0])
:null;
var catDone=state.catCompletedDays.indexOf(catEntry?catEntry.d:catDayNum)!==-1;
var catDoneCount=state.catCompletedDays.length;
var concPlanData=(useEn&&state.concordPlanEn&&Array.isArray(state.concordPlanEn.days)&&state.concordPlanEn.days.length)
?state.concordPlanEn
:state.concordPlan;
var concIsEn=Boolean(useEn&&concPlanData===state.concordPlanEn);
var concBaseDay=state.concPaceMode==='pace'?state.concPaceDay:getConcordDayOfYear(state.date);
var concDayNum=state.concordDayOverride||concBaseDay;
var concMeta=(concPlanData&&Array.isArray(concPlanData.days)&&concPlanData.days.length)
?(concPlanData.days[concDayNum - 1]||concPlanData.days[0])
:null;
var concDone=state.concCompletedDays.indexOf(concDayNum)!==-1;
var concDoneCount=state.concCompletedDays.length;
var devKey=[
useEn?'1':'0',
state.catechismOpen?'1':'0',catIsEn?'1':'0',catEntry?catEntry.d:catDayNum,
catDone?'1':'0',catDoneCount,state.catPaceMode,state.catechismDayOverride||'',
state.concordOpen?'1':'0',concIsEn?'1':'0',concDayNum,concMeta?'1':'0',
concDone?'1':'0',concDoneCount,state.concPaceMode,state.concordDayOverride||'',
(state.concordOpen&&((concIsEn?state.concordDaysCacheEn[concDayNum]:state.concordDaysCache[concDayNum])))?'1':'0'
].join('|');
if(renderKeys.devotional===devKey)return;
renderKeys.devotional=devKey;
var catRefText=catEntry
?(catEntry.p + ': ' + catEntry.t)
:(useEn?('Small Catechism \u00b7 Day ' + catDayNum):('Catecismo Menor \u00b7 D\u00eda ' + catDayNum));
var catBodyHtml='';
if(state.catechismOpen&&catEntry){
var catBase=catData.base||'https://bookofconcord.cph.org';
var catUrl=catBase +(catEntry.u||(catIsEn?'/en/small-catechism/preface':'/es/catecismo-menor/prefacio'));
var catOpts=[];
for(var ci=0;ci<catData.days.length;ci++){
var cd=catData.days[ci];
var isCdDone=state.catCompletedDays.indexOf(cd.d)!==-1;
catOpts.push('<option value="' + cd.d + '"' +(cd.d===catEntry.d?' selected':'')+ '>' +(isCdDone?'\u2713 ':'')+(catIsEn?'Day ':'D\u00eda ')+ cd.d + ': ' + escapeHtml(cd.p + ' \u2014 ' + cd.t)+ '</option>');
}
catBodyHtml=
'<div class="od-opt-nav">' +
'<button type="button" class="od-icon-btn" data-od-cat-step="-1" title="' +(catIsEn?'Previous Catechism day':'D\u00eda anterior del Catecismo')+ '">\u2039</button>' +
'<select class="od-opt-select" data-od="cat-day-select" aria-label="' +(catIsEn?'Select Catechism day':'Seleccionar d\u00eda del Catecismo')+ '">' + catOpts.join('')+ '</select>' +
'<button type="button" class="od-icon-btn" data-od-cat-step="1" title="' +(catIsEn?'Next Catechism day':'D\u00eda siguiente del Catecismo')+ '">\u203a</button>' +
'<button type="button" class="od-pill-btn' +(state.catPaceMode==='pace'?' is-active':'')+ '" data-od-act="toggle-cat-pace" title="' +(catIsEn?'Switch between calendar date and self-paced reading':'Alternar entre fecha del calendario o avanzar a mi ritmo')+ '">' +(state.catPaceMode==='pace'?(catIsEn?'My Pace':'A mi ritmo'):(catIsEn?'Calendar':'Calendario'))+ '</button>' +
(state.catechismDayOverride&&state.catechismDayOverride!==catBaseDay?'<button type="button" class="od-pill-btn" data-od-act="cat-reset">' +(catIsEn?'\u21ba Today':'\u21ba Hoy')+ '</button>':'')+
'</div>' +
'<div class="od-opt-prose">' + renderDevotionalBlocksHtml(catEntry.b)+ '</div>' +
'<div class="od-opt-source-bar">' +
'<button type="button" class="od-opt-done-btn' +(catDone?' is-done':'')+ '" data-od-act="toggle-cat-done">' +(catDone?(catIsEn?'\u2713 Read (day ':'\u2713 Le\u00eddo (d\u00eda ')+ catEntry.d + ')':(catIsEn?'Mark as read \u2713':'Marcar como le\u00eddo \u2713'))+ '</button>' +
'<a class="od-ext-link" href="' + escapeHtml(catUrl)+ '" target="_blank" rel="noopener">' +(catIsEn?'Read on bookofconcord.cph.org \u2197':'Leer en bookofconcord.cph.org \u2197')+ '</a>' +
'</div>';
}else if(state.catechismOpen){
catBodyHtml='<div class="od-skeleton"><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>';
}
parts.push(
'<article class="od-opt-read-card' +(state.catechismOpen?' is-open':'')+(catDone?' is-day-done':'')+ '" data-od-card="catechism">' +
'<button type="button" class="od-fold-btn" data-od-act="toggle-catechism" aria-expanded="' +(state.catechismOpen?'true':'false')+ '">' +
'<div class="od-fold-title-col">' +
'<span class="od-reading-label">' +(useEn?'Optional Reading \u00b7 Small Catechism \u00b7 Day ':'Lectura opcional \u00b7 Catecismo Menor \u00b7 D\u00eda ')+(catEntry?catEntry.d:catDayNum)+ '/30' +(catDoneCount?' \u00b7 ' + catDoneCount +(useEn?' read':' le\u00eddos'):'')+(catDone?' <span class="od-opt-done-badge">\u2713 ' +(useEn?'Read':'Le\u00eddo')+ '</span>':'')+ '</span>' +
'<span class="od-reading-ref">' + escapeHtml(catRefText)+ '</span>' +
'</div>' +
'<span class="od-fold-pill">' +(state.catechismOpen?(useEn?'Hide \u25b4':'Ocultar \u25b4'):(useEn?'Read Catechism \u25be':'Leer catecismo \u25be'))+ '</span>' +
'</button>' +
'<div class="od-opt-read-body">' + catBodyHtml + '</div>' +
'</article>'
);
var concDoc=concMeta?((concPlanData.docs&&concPlanData.docs[concMeta[0]])||(concIsEn?'Book of Concord':'Libro de Concordia')):(useEn?'Book of Concord':'Libro de Concordia');
var concTitle=concMeta?(concMeta[1]||''):(useEn?('Day ' + concDayNum):('D\u00eda ' + concDayNum));
var concBodyHtml='';
if(state.concordOpen&&concMeta){
var concUrl=(concPlanData.base||'https://bookofconcord.cph.org')+(concMeta[2]||(concIsEn?'/en':'/es'));
var cachedBlocks=(concIsEn?state.concordDaysCacheEn[concDayNum]:state.concordDaysCache[concDayNum])||null;
var concProseHtml=cachedBlocks
?renderDevotionalBlocksHtml(cachedBlocks)
:'<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>';
concBodyHtml=
'<div class="od-opt-nav">' +
'<button type="button" class="od-icon-btn" data-od-concord-step="-1" title="' +(concIsEn?'Previous Book of Concord day':'D\u00eda anterior del Libro de Concordia')+ '">\u2039</button>' +
'<span class="od-opt-day-label">' +(concIsEn?'Day ':'D\u00eda ')+ concDayNum +(concIsEn?' of 365 \u00b7 ':' de 365 \u00b7 ')+ escapeHtml(concDoc)+ '</span>' +
'<button type="button" class="od-icon-btn" data-od-concord-step="1" title="' +(concIsEn?'Next Book of Concord day':'D\u00eda siguiente del Libro de Concordia')+ '">\u203a</button>' +
'<button type="button" class="od-pill-btn' +(state.concPaceMode==='pace'?' is-active':'')+ '" data-od-act="toggle-concord-pace" title="' +(concIsEn?'Switch between calendar date and self-paced reading':'Alternar entre fecha del calendario o avanzar a mi ritmo')+ '">' +(state.concPaceMode==='pace'?(concIsEn?'My Pace':'A mi ritmo'):(concIsEn?'Calendar':'Calendario'))+ '</button>' +
(state.concordDayOverride&&state.concordDayOverride!==concBaseDay?'<button type="button" class="od-pill-btn" data-od-act="concord-reset">' +(concIsEn?'\u21ba Today':'\u21ba Hoy')+ '</button>':'')+
'</div>' +
'<div class="od-opt-prose" data-od="concord-prose">' + concProseHtml + '</div>' +
'<div class="od-opt-source-bar">' +
'<button type="button" class="od-opt-done-btn' +(concDone?' is-done':'')+ '" data-od-act="toggle-concord-done">' +(concDone?(concIsEn?'\u2713 Read (day ':'\u2713 Le\u00eddo (d\u00eda ')+ concDayNum + ')':(concIsEn?'Mark as read \u2713':'Marcar como le\u00eddo \u2713'))+ '</button>' +
'<a class="od-ext-link" href="' + escapeHtml(concUrl)+ '" target="_blank" rel="noopener">' +(concIsEn?'Read original text on bookofconcord.cph.org \u2197':'Leer texto original en bookofconcord.cph.org \u2197')+ '</a>' +
'</div>';
}else if(state.concordOpen){
concBodyHtml='<div class="od-skeleton"><div class="od-skel-line w-85"></div><div class="od-skel-line w-65"></div></div>';
}
parts.push(
'<article class="od-opt-read-card' +(state.concordOpen?' is-open':'')+(concDone?' is-day-done':'')+ '" data-od-card="concord">' +
'<button type="button" class="od-fold-btn" data-od-act="toggle-concord" aria-expanded="' +(state.concordOpen?'true':'false')+ '">' +
'<div class="od-fold-title-col">' +
'<span class="od-reading-label">' +(useEn?'Optional Reading \u00b7 Book of Concord \u00b7 Day ':'Lectura opcional \u00b7 Libro de Concordia \u00b7 D\u00eda ')+ concDayNum + '/365' +(concDoneCount?' \u00b7 ' + concDoneCount +(useEn?' read':' le\u00eddos'):'')+(concDone?' <span class="od-opt-done-badge">\u2713 ' +(useEn?'Read':'Le\u00eddo')+ '</span>':'')+ '</span>' +
'<span class="od-reading-ref">' + escapeHtml(concMeta?(concDoc + ' \u2014 ' + concTitle):concTitle)+ '</span>' +
'</div>' +
'<span class="od-fold-pill">' +(state.concordOpen?(useEn?'Hide \u25b4':'Ocultar \u25b4'):(useEn?'Read Concord \u25be':'Leer Concordia \u25be'))+ '</span>' +
'</button>' +
'<div class="od-opt-read-body">' + concBodyHtml + '</div>' +
'</article>'
);
els.devotionalReadings.innerHTML=parts.join('');
if(state.concordOpen&&concPlanData){
var reqDay=state.concordDayOverride||(state.concPaceMode==='pace'?state.concPaceDay:getConcordDayOfYear(state.date));
var reqCache=concIsEn?state.concordDaysCacheEn:state.concordDaysCache;
if(!reqCache[reqDay]){
getConcordDayBlocks(reqDay,concIsEn)
.then(function(blks){
var curDay=state.concordDayOverride||(state.concPaceMode==='pace'?state.concPaceDay:getConcordDayOfYear(state.date));
if(!state.concordOpen||curDay!==reqDay||isEnglishTranslation(state.translation)!==concIsEn||!els.devotionalReadings)return;
var proseBox=els.devotionalReadings.querySelector('[data-od="concord-prose"]');
if(proseBox)proseBox.innerHTML=renderDevotionalBlocksHtml(blks);
})
.catch(function(){
if(!els.devotionalReadings)return;
var proseBox=els.devotionalReadings.querySelector('[data-od="concord-prose"]');
if(proseBox)proseBox.innerHTML='<div class="od-error-box">' +(concIsEn?'Could not load the Book of Concord reading.':'No se pudo cargar la lectura del Libro de Concordia.')+ '</div>';
});
}
}
}
function getPersonalPrayersContainer(){
return(els.liturgyBottom&&els.liturgyBottom.querySelector('[data-od="personal-prayers"]'))
||root.querySelector('[data-od="personal-prayers"]');
}
function renderPrayerPickerList(){
var box=getPersonalPrayersContainer();
if(!box||!state.prayerLib)return;
var listEl=box.querySelector('[data-od="prayer-list"]');
var clearBtn=box.querySelector('[data-od-prayer="clear-search"]');
if(clearBtn){
clearBtn.hidden=!String(state.prayerSearch||'').trim();
}
if(!listEl)return;
var results=searchPrayers(state.prayerLib,state.prayerSearch,state.prayerCategory);
if(!results.length){
listEl.innerHTML='<div class="od-hymn-empty">No se encontraron oraciones para esa b\u00fasqueda.</div>';
return;
}
var savedSet={};
for(var si=0;si<state.savedPrayerIds.length;si++){
savedSet[state.savedPrayerIds[si]]=true;
}
var shown=results.slice(0,80);
var rows=[];
for(var i=0;i<shown.length;i++){
var p=shown[i];
var isAdded=Boolean(savedSet[p.id]);
var flatTxt=String(p.text||'').replace(/\s+/g,' ').trim();
var snip=flatTxt.length>78?(flatTxt.slice(0,75)+ '\u2026'):flatTxt;
rows.push(
'<button type="button" class="od-prayer-opt' +(isAdded?' is-added':'')+ '" data-od-prayer-toggle="' + escapeHtml(p.id)+ '">' +
'<span class="od-prayer-opt-main">' +
'<div class="od-prayer-opt-title">' + escapeHtml(p.title)+ '</div>' +
'<div class="od-prayer-opt-sub">' + escapeHtml(p.category + ' \u00b7 ' + p.source + ' \u2014 ' + snip)+ '</div>' +
'</span>' +
'<span class="od-prayer-opt-act">' +(isAdded?'\u2713 Agregada':'+ Agregar')+ '</span>' +
'</button>'
);
}
if(results.length>shown.length){
rows.push('<div class="od-hymn-empty">Mostrando ' + shown.length + ' de ' + results.length + ' oraciones \u00b7 Escribe una palabra o elige una categor\u00eda para filtrar.</div>');
}
listEl.innerHTML=rows.join('');
}
function renderCommemorationSection(){
if(!els.commemSection)return;
var item=resolveTodayCommemoration(state.date,state.churchYear);
if(!item){
if(renderKeys.commemSection!=='none'){
renderKeys.commemSection='none';
els.commemSection.hidden=true;
els.commemSection.innerHTML='';
els.commemSection.classList.remove('is-open');
}
return;
}
var cmKey=item.id + '|' +(state.commemOpen?'1':'0');
if(renderKeys.commemSection===cmKey)return;
renderKeys.commemSection=cmKey;
els.commemSection.hidden=false;
els.commemSection.classList.toggle('is-open',Boolean(state.commemOpen));
var kicker=item.k==='c'?'Conmemoraci\u00f3n del d\u00eda':'Fiesta del d\u00eda';
var bioHtml=state.commemOpen
?item.b.map(function(para){
return '<p class="od-commem-bio-p">' + escapeHtml(para)+ '</p>';
}).join('')
:'';
els.commemSection.innerHTML=
'<button type="button" class="od-fold-btn od-commem-toggle" data-od-act="toggle-commem" aria-expanded="' +(state.commemOpen?'true':'false')+ '">' +
'<span class="od-fold-title-col">' +
'<span class="od-commem-kicker">' + escapeHtml(kicker)+ '</span>' +
'<span class="od-commem-title">' + escapeHtml(item.t)+ '</span>' +
(item.h?'<span class="od-commem-lead">' + escapeHtml(item.h)+ '</span>':'')+
'</span>' +
'<span class="od-fold-pill">' +(state.commemOpen?'Ocultar \u25b4':'Leer biograf\u00eda \u25be')+ '</span>' +
'</button>' +
'<div class="od-commem-body">' +
bioHtml +
(item.p?'<div class="od-commem-foot"><button type="button" class="od-pill-btn" data-od-jump="commem-prayer">Ir a la oraci\u00f3n opcional \u2193</button></div>':'')+
'</div>';
}
function renderPersonalPrayersSection(){
var box=getPersonalPrayersContainer();
if(!box)return;
var todayCommem=resolveTodayCommemoration(state.date,state.churchYear);
var commemPrayerHtml='';
if(todayCommem&&todayCommem.p){
var cpKicker=todayCommem.k==='c'?'Oraci\u00f3n opcional \u00b7 Conmemoraci\u00f3n':'Oraci\u00f3n opcional \u00b7 Fiesta';
commemPrayerHtml=
'<article class="od-commem-prayer-card' +(state.commemPrayerOpen?' is-open':'')+ '" data-od="commem-prayer">' +
'<button type="button" class="od-fold-btn od-commem-prayer-head" data-od-act="toggle-commem-prayer" aria-expanded="' +(state.commemPrayerOpen?'true':'false')+ '">' +
'<span class="od-fold-title-col">' +
'<span class="od-commem-prayer-kicker">' + escapeHtml(cpKicker)+ '</span>' +
'<span class="od-commem-prayer-title">' + escapeHtml(todayCommem.t)+ '</span>' +
'</span>' +
'<span class="od-fold-pill">' +(state.commemPrayerOpen?'Ocultar \u25b4':'Leer oraci\u00f3n \u25be')+ '</span>' +
'</button>' +
'<div class="od-commem-prayer-body">' +
'<p class="od-added-prayer-text">' + escapeHtml(todayCommem.p)+ '</p>' +
'</div>' +
'</article>';
}
var dowToday=state.date.getDay();
var dowNames=['Domingo','Lunes','Martes','Mi\u00e9rcoles','Jueves','Viernes','S\u00e1bado'];
var savedCards=[];
for(var ci0=0;ci0<state.customPrayers.length;ci0++){
var cp=state.customPrayers[ci0];
if(!cp)continue;
if(cp.dow!=='all'&&Number(cp.dow)!==dowToday)continue;
var cpMeta='Petici\u00f3n personal \u00b7 ' +(cp.dow==='all'?'Todos los d\u00edas':dowNames[Number(cp.dow)]||'');
savedCards.push(
'<article class="od-added-prayer-card is-custom" data-od-custom-prayer-card="' + escapeHtml(cp.id)+ '">' +
'<div class="od-added-prayer-head">' +
'<div>' +
'<div class="od-added-prayer-title">' + escapeHtml(cp.title)+ '</div>' +
'<div class="od-added-prayer-meta">' + escapeHtml(cpMeta)+ '</div>' +
'</div>' +
'<button type="button" class="od-icon-btn" data-od-custom-prayer-remove="' + escapeHtml(cp.id)+ '" title="Eliminar petici\u00f3n">\u00d7</button>' +
'</div>' +
'<p class="od-added-prayer-text">' + escapeHtml(cp.text)+ '</p>' +
'</article>'
);
}
var validIds=[];
if(state.prayerLib){
for(var i=0;i<state.savedPrayerIds.length;i++){
var pr=state.prayerLib.byId[state.savedPrayerIds[i]];
if(!pr)continue;
validIds.push(pr.id);
savedCards.push(
'<article class="od-added-prayer-card" data-od-prayer-card="' + escapeHtml(pr.id)+ '">' +
'<div class="od-added-prayer-head">' +
'<div>' +
'<div class="od-added-prayer-title">' + escapeHtml(pr.title)+ '</div>' +
'<div class="od-added-prayer-meta">' + escapeHtml(pr.category + ' \u00b7 ' + pr.source)+ '</div>' +
'</div>' +
'<button type="button" class="od-icon-btn" data-od-prayer-remove="' + escapeHtml(pr.id)+ '" title="Quitar oraci\u00f3n">\u00d7</button>' +
'</div>' +
'<p class="od-added-prayer-text">' + escapeHtml(pr.text)+ '</p>' +
'</article>'
);
}
}
var customFormHtml='';
if(state.customPrayerFormOpen){
var dowOpts=['<option value="all">Todos los d\u00edas</option>'];
for(var di0=0;di0<dowNames.length;di0++){
dowOpts.push('<option value="' + di0 + '">' + escapeHtml(dowNames[di0])+ '</option>');
}
customFormHtml=
'<div class="od-custom-prayer-form">' +
'<input type="text" class="od-custom-prayer-input" data-od="custom-prayer-title" placeholder="T\u00edtulo breve (ej. Por la salud de...)" aria-label="T\u00edtulo de la petici\u00f3n">' +
'<textarea class="od-custom-prayer-textarea" data-od="custom-prayer-text" rows="3" placeholder="Escribe tu petici\u00f3n u oraci\u00f3n personal..." aria-label="Texto de la petici\u00f3n"></textarea>' +
'<div class="od-custom-prayer-foot">' +
'<select class="od-trans-select" data-od="custom-prayer-dow" aria-label="Frecuencia de la petici\u00f3n">' + dowOpts.join('')+ '</select>' +
'<button type="button" class="od-pill-btn is-active" data-od-prayer="save-custom">Guardar petici\u00f3n</button>' +
'</div>' +
'</div>';
}
var pickerHtml='';
if(state.prayerPickerOpen&&state.prayerLib){
var chipDefs=[
{val:'',label:'Todas'},
{val:'Oraci\u00f3n diaria',label:'Oraci\u00f3n diaria'},
{val:'A\u00f1o lit\u00fargico',label:'A\u00f1o lit\u00fargico'},
{val:'Intercesi\u00f3n',label:'Intercesi\u00f3n'},
{val:'Iglesia',label:'Iglesia'},
{val:'Familia',label:'Familia'},
{val:'Necesidad',label:'Necesidad'},
{val:'Alegr\u00eda',label:'Alegr\u00eda'},
{val:'Catecismo',label:'Catecismo'}
];
var chipBtns=[];
for(var ci=0;ci<chipDefs.length;ci++){
var ch=chipDefs[ci];
chipBtns.push('<button type="button" class="od-prayer-chip' +(state.prayerCategory===ch.val?' is-active':'')+ '" data-od-prayer-chip="' + escapeHtml(ch.val)+ '">' + escapeHtml(ch.label)+ '</button>');
}
var catOpts=['<option value="">Todas las categor\u00edas</option>'];
var cats=state.prayerLib.cats||[];
for(var k=0;k<cats.length;k++){
catOpts.push('<option value="' + escapeHtml(cats[k])+ '"' +(cats[k]===state.prayerCategory?' selected':'')+ '>' + escapeHtml(cats[k])+ '</option>');
}
pickerHtml=
'<div class="od-prayer-picker">' +
'<div class="od-prayer-search-row">' +
'<input type="search" class="od-prayer-search-input" data-od="prayer-search" value="' + escapeHtml(state.prayerSearch)+ '" placeholder="Buscar por tema (enfermedad, familia, paz)..." aria-label="Buscar en biblioteca de oraciones" autocomplete="off">' +
'<button type="button" class="od-hymn-clear-btn" data-od-prayer="clear-search" title="Limpiar b\u00fasqueda"' +(state.prayerSearch?'':' hidden')+ '>\u00d7</button>' +
'</div>' +
'<div class="od-prayer-chips">' + chipBtns.join('')+ '</div>' +
'<select class="od-hymn-cat-select" data-od="prayer-cat" aria-label="Filtrar oraciones por categor\u00eda">' + catOpts.join('')+ '</select>' +
'<div class="od-prayer-list" data-od="prayer-list"></div>' +
'</div>';
}
box.innerHTML=
commemPrayerHtml +
(savedCards.length?'<div class="od-added-prayers">' + savedCards.join('')+ '</div>':'')+
'<div class="od-prayer-toolbar">' +
'<button type="button" class="od-pill-btn' +(state.prayerPickerOpen?' is-active':'')+ '" data-od-prayer="toggle-picker">' +(state.prayerPickerOpen?'Cerrar biblioteca':'+ Agregar oraci\u00f3n')+ '</button>' +
'<button type="button" class="od-pill-btn' +(state.customPrayerFormOpen?' is-active':'')+ '" data-od-prayer="toggle-custom">' +(state.customPrayerFormOpen?'Cancelar petici\u00f3n':'+ Escribir petici\u00f3n')+ '</button>' +
(validIds.length>=2?'<button type="button" class="od-pill-btn" data-od-prayer="clear-all">Limpiar</button>':'')+
'</div>' +
customFormHtml +
pickerHtml;
if(state.prayerPickerOpen&&state.prayerLib){
renderPrayerPickerList();
}
}
async function renderAll(){
if(!state.calendar)return;
applySurfaceAndRoleMode();
var lect=resolveDailyLectionary(state.date,state.calendar);
var psalmInfo=resolveDailyPsalms(state.date,state.office,state.calendar);
computeDailyHymns(lect,psalmInfo);
renderChurchYear(false);
renderSettingsDrawer();
renderCommemorationSection();
renderDailySummary(lect,psalmInfo);
var di=root.querySelector('[data-od="date-input"]');
if(di)di.value=formatDateISO(state.date);
var officeBtns=root.querySelectorAll('[data-od-office]');
for(var i=0;i<officeBtns.length;i++){
officeBtns[i].classList.toggle('is-active',officeBtns[i].getAttribute('data-od-office')===state.office);
}
var ltKey=state.office;
if(renderKeys.liturgyTop!==ltKey){
renderKeys.liturgyTop=ltKey;
els.liturgyTop.innerHTML=renderOpeningLiturgy(state.office);
}
var lbKey=state.office + '|' + state.date.getDay();
if(renderKeys.liturgyBottom!==lbKey){
renderKeys.liturgyBottom=lbKey;
els.liturgyBottom.innerHTML=renderClosingLiturgy(state.office,state.date);
}
renderPersonalPrayersSection();
renderReadingsSection(lect);
renderDevotionalReadings();
renderHymnSection();
await renderPsalmSection(psalmInfo);
}
if(alreadyBound&&typeof root.__odRetryBoot==='function'){
root.__odRetryBoot();
return;
}
var wheelDrag={active:false,pointerId:null,svg:null,prevAng:0,velDegPerMs:0,lastTs:0};
function getWheelPointerAngleDeg(svgEl,clientX,clientY){
var rect=svgEl.getBoundingClientRect();
var cx=rect.left + rect.width*(WHEEL_CX / 700);
var cy=rect.top + rect.height*(WHEEL_CY / 580);
return Math.atan2(clientY - cy,clientX - cx)*180 / Math.PI;
}
var pianoWarmed=false;
function warmupPianoOnce(){
var audio=getHmAudio();
var p=getPianoPlayer();
if(!audio&&!p)return;
if(audio&&typeof audio.unlockAudio==='function'){
var ctx=audio.unlockAudio();
if(ctx&&ctx.state==='running')pianoWarmed=true;
}else if(!pianoWarmed&&p&&typeof p.unlockAudio==='function'){
var ctx2=p.unlockAudio();
if(ctx2&&ctx2.state==='running')pianoWarmed=true;
}else if(!pianoWarmed&&p&&typeof p.warmupSamples==='function'){
pianoWarmed=true;
p.warmupSamples();
}
}
function blurActiveButton(){
if(document.activeElement&&document.activeElement.tagName&&document.activeElement.tagName.toUpperCase()==='BUTTON'){
try{document.activeElement.blur();}catch(_){}
}
}
function beginHmHoldPress(pointerId,clientY){
blurActiveButton();
if(hmState.activePointerId!=null)return;
hmState.activePointerId=pointerId!=null?pointerId:'mouse';
hmState.pressOriginY=clientY;
warmupPianoOnce();
startHmPlayback('hold');
}
function beginChantHoldPress(pointerId){
var curPtrStep=chantState.steps[chantState.stepIdx];
warmupPianoOnce();
if(state.chantInputMode==='tap'){
chantState.lastPtrHandledTs=Date.now();
if(curPtrStep&&curPtrStep.kind==='antiphon'&&chantState.phase!=='done'){
if(chantState.antHolding)stopAntiphonHold(false);
else beginAntiphonHold('tap');
}else if(chantState.phase==='holding'){
releaseHoldStep();
}else{
beginHoldStep('tap');
}
return;
}
blurActiveButton();
if(chantState.activePointerId!=null)return;
chantState.activePointerId=pointerId!=null?pointerId:'mouse';
beginHoldStep('pointer');
}
function beginWheelDrag(wheelSvg,pointerId,clientX,clientY,ts){
stopWheelAnim();
wheelDrag.active=true;
wheelDrag.pointerId=pointerId;
wheelDrag.svg=wheelSvg;
wheelDrag.prevAng=getWheelPointerAngleDeg(wheelSvg,clientX,clientY);
wheelDrag.velDegPerMs=0;
wheelDrag.lastTs=ts||Date.now();
cyUi.dragMoved=false;
}
function updateDragMove(pointerId,clientX,clientY,ts){
if(hmState.activePointerId!=null&&hmState.isHolding){
if(pointerId==null||hmState.activePointerId==='mouse'||pointerId===hmState.activePointerId){
var dy=hmState.pressOriginY!=null?(hmState.pressOriginY - clientY):0;
hmState.manualAftertouchOffset=Math.max(-0.32,Math.min(0.45,dy / 65));
}
}
if(!wheelDrag.active||!wheelDrag.svg)return;
if(pointerId!=null&&wheelDrag.pointerId!=null&&pointerId!==wheelDrag.pointerId)return;
var curAng=getWheelPointerAngleDeg(wheelDrag.svg,clientX,clientY);
var da=shortestDegDelta(wheelDrag.prevAng,curAng);
if(Math.abs(da)>0.6){
cyUi.dragMoved=true;
wheelDrag.svg.classList.add('is-dragging');
}
if(cyUi.dragMoved){
var nowTs=ts||Date.now();
var dt=Math.max(8,nowTs - wheelDrag.lastTs);
wheelDrag.velDegPerMs=wheelDrag.velDegPerMs*0.4 +(da / dt)*0.6;
wheelDrag.lastTs=nowTs;
wheelDrag.prevAng=curAng;
applyWheelRotation(cyUi.wheelRotDeg + da);
}
}
root.addEventListener('touchstart',function(ev){
var holdBtn=closestEl(ev.target,'[data-od-chant="hold-btn"], [data-od-hmdock="hold-btn"]');
if(holdBtn){
warmupPianoOnce();
ev.preventDefault();
if(typeof window.PointerEvent==='undefined'){
var t=ev.changedTouches&&ev.changedTouches[0];
var pid=t?('touch-' + t.identifier):'touch';
if(holdBtn.getAttribute('data-od-hmdock')==='hold-btn'){
beginHmHoldPress(pid,t?t.clientY:0);
}else{
beginChantHoldPress(pid);
}
}
return;
}
if(typeof window.PointerEvent==='undefined'){
var wheelSvg=closestEl(ev.target,'.od-wheel-svg');
var wt=wheelSvg&&ev.changedTouches&&ev.changedTouches[0];
if(wheelSvg&&wt){
beginWheelDrag(wheelSvg,'touch-' + wt.identifier,wt.clientX,wt.clientY,ev.timeStamp);
}
}
},{passive:false});
root.addEventListener('contextmenu',function(ev){
if(closestEl(ev.target,'.od-chant-dock, .od-hymn-dock')){
ev.preventDefault();
}
});
root.addEventListener('dragstart',function(ev){
if(closestEl(ev.target,'.od-chant-dock, .od-hymn-dock')){
ev.preventDefault();
}
});
if(typeof window.PointerEvent!=='undefined'){
root.addEventListener('pointerdown',function(ev){
var hmHoldBtn=closestEl(ev.target,'[data-od-hmdock="hold-btn"]');
if(hmHoldBtn){
if(ev.pointerType==='mouse'&&ev.button!==0)return;
ev.preventDefault();
try{if(hmHoldBtn.setPointerCapture&&ev.pointerId!=null)hmHoldBtn.setPointerCapture(ev.pointerId);}catch(_){}
beginHmHoldPress(ev.pointerId,ev.clientY);
return;
}
var holdBtn=closestEl(ev.target,'[data-od-chant="hold-btn"]');
if(holdBtn){
if(ev.pointerType==='mouse'&&ev.button!==0)return;
ev.preventDefault();
if(state.chantInputMode!=='tap'){
try{
if(holdBtn.setPointerCapture&&ev.pointerId!=null)holdBtn.setPointerCapture(ev.pointerId);
}catch(_){}
}
beginChantHoldPress(ev.pointerId);
return;
}
var wheelSvg=closestEl(ev.target,'.od-wheel-svg');
if(wheelSvg&&(ev.pointerType==='touch'||ev.pointerType==='pen'||ev.button===0)){
beginWheelDrag(wheelSvg,ev.pointerId,ev.clientX,ev.clientY,ev.timeStamp);
}
});
window.addEventListener('pointermove',function(ev){
updateDragMove(ev.pointerId,ev.clientX,ev.clientY,ev.timeStamp);
});
}else{
root.addEventListener('mousedown',function(ev){
if(ev.button!==0)return;
var hmHoldBtn=closestEl(ev.target,'[data-od-hmdock="hold-btn"]');
if(hmHoldBtn){
ev.preventDefault();
beginHmHoldPress('mouse',ev.clientY);
return;
}
var holdBtn=closestEl(ev.target,'[data-od-chant="hold-btn"]');
if(holdBtn){
ev.preventDefault();
beginChantHoldPress('mouse');
return;
}
var wheelSvg=closestEl(ev.target,'.od-wheel-svg');
if(wheelSvg){
beginWheelDrag(wheelSvg,'mouse',ev.clientX,ev.clientY,ev.timeStamp);
}
});
window.addEventListener('mousemove',function(ev){
updateDragMove('mouse',ev.clientX,ev.clientY,ev.timeStamp);
});
window.addEventListener('touchmove',function(ev){
var t=ev.changedTouches&&ev.changedTouches[0];
if(!t)return;
if(wheelDrag.active)ev.preventDefault();
updateDragMove('touch-' + t.identifier,t.clientX,t.clientY,ev.timeStamp);
},{passive:false});
window.addEventListener('mouseup',function(){
handlePointerFinish({pointerId:'mouse'});
});
}
function handlePointerFinish(ev){
var pid=ev?ev.pointerId:null;
if(wheelDrag.active&&(pid==null||pid===wheelDrag.pointerId)){
if(wheelDrag.svg)wheelDrag.svg.classList.remove('is-dragging');
var v=wheelDrag.velDegPerMs;
var moved=cyUi.dragMoved;
wheelDrag.active=false;
wheelDrag.svg=null;
if(moved){
if(Math.abs(v)>0.08){
animateWheelTo(cyUi.wheelRotDeg + Math.max(-42,Math.min(42,v*150)),280);
}
setTimeout(function(){cyUi.dragMoved=false;},35);
}
}
if(hmState.activePointerId!=null){
if(pid==null||hmState.activePointerId==='mouse'||pid===hmState.activePointerId){
hmState.activePointerId=null;
hmState.pressOriginY=null;
hmState.manualAftertouchOffset=0;
if(hmState.isHolding||hmState.isCountingIn||hmState.isLoadingSamples)stopHmPlayback(false);
}
}
if(chantState.activePointerId==null)return;
if(pid!=null&&chantState.activePointerId!=='mouse'&&pid!==chantState.activePointerId)return;
chantState.activePointerId=null;
if(chantState.antHolding)stopAntiphonHold(false);
else releaseHoldStep();
}
function handleTouchEndSafety(ev){
if(ev&&ev.touches&&ev.touches.length>0)return;
if(wheelDrag.active&&typeof wheelDrag.pointerId==='string'&&wheelDrag.pointerId.indexOf('touch-')===0){
handlePointerFinish({pointerId:wheelDrag.pointerId});
}
if(hmState.activePointerId!=null&&hmState.activePointerId!=='mouse'){
hmState.activePointerId=null;
hmState.pressOriginY=null;
hmState.manualAftertouchOffset=0;
if(hmState.isHolding||hmState.isCountingIn||hmState.isLoadingSamples)stopHmPlayback(false);
}
if(chantState.activePointerId!=null&&chantState.activePointerId!=='mouse'){
chantState.activePointerId=null;
if(chantState.antHolding)stopAntiphonHold(false);
else releaseHoldStep();
}
}
window.addEventListener('touchend',handleTouchEndSafety,{passive:true});
window.addEventListener('touchcancel',handleTouchEndSafety,{passive:true});
if(typeof window.PointerEvent!=='undefined'){
window.addEventListener('pointerup',handlePointerFinish);
window.addEventListener('pointercancel',handlePointerFinish);
}
function releasePhysicalHoldsOnly(){
chantState.spaceHeld=false;
hmState.spaceHeld=false;
if(chantState.antHolding){
chantState.activePointerId=null;
stopAntiphonHold(false);
}else if(chantState.phase==='holding'){
chantState.activePointerId=null;
releaseHoldStep();
}
if(hmState.isHolding){
hmState.activePointerId=null;
stopHmPlayback(false);
}
}
function releaseAllActiveHolds(){
releasePhysicalHoldsOnly();
if(isHmPlaying()||hmState.isCountingIn||hmState.isLoadingSamples){
hmState.activePointerId=null;
var audio=getHmAudio();
var ctx=audio?audio.getAudioContext():null;
if(isHmPlaying()&&ctx&&hmState.compiled){
var livePulse=Math.max(0,hmAudioTimeToPulse(audio.getVisualAudioTime(ctx),getHmCurrentBpm()));
hmState.cursorPulse=Math.min(hmState.compiled.totalPulses,livePulse);
}
stopHmPlayback(true);
if(hmEls.orbCaption)hmEls.orbCaption.textContent='Pausado \u00b7 Pulsa \u25b6 para continuar';
}
}
window.addEventListener('blur',releasePhysicalHoldsOnly);
window.addEventListener('pagehide',releaseAllActiveHolds);
function isTextInputTarget(el){
if(!el)return false;
if(el.isContentEditable)return true;
var tag=el.tagName?el.tagName.toUpperCase():'';
return tag==='INPUT'||tag==='SELECT'||tag==='TEXTAREA';
}
window.addEventListener('keydown',function(ev){
if(ev.key==='Escape'){
if(state.pickerOpen){
ev.preventDefault();
closePsalmPicker();
return;
}
if(els.hmRangeModal&&!els.hmRangeModal.hidden){
ev.preventDefault();
stopHmRangeCapture();
els.hmRangeModal.hidden=true;
return;
}
}
if(isTextInputTarget(ev.target))return;
var hymnDockVisible=Boolean(els.hymnDock&&els.hymnDock.classList.contains('is-visible'));
var psalmDockVisible=Boolean(els.chantDock&&els.chantDock.classList.contains('is-visible'));
if(hymnDockVisible){
if(ev.code==='Space'||ev.key===' '){
if(ev.ctrlKey||ev.metaKey||ev.altKey)return;
ev.preventDefault();
if(document.activeElement&&document.activeElement.tagName&&document.activeElement.tagName.toUpperCase()==='BUTTON'){
try{document.activeElement.blur();}catch(_){}
}
if(!ev.repeat&&!hmState.spaceHeld){
hmState.spaceHeld=true;
startHmPlayback('hold');
}
return;
}
if(!ev.ctrlKey&&!ev.metaKey&&!ev.altKey){
if(ev.key==='p'||ev.key==='P'){
ev.preventDefault();
if(hmState.isAutoPlaying||hmState.isCountingIn||hmState.isLoadingSamples)stopHmPlayback(false);
else startHmPlayback('auto');
return;
}else if(ev.key==='ArrowRight'){
var hNext=hmState.activeHymnDef;
if(hmState.phraseIdx + 1<hmActiveList().length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx + 1,true);
else if(hNext&&hmState.stanzaIdx + 1<hNext.stanzaNums.length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx + 1,0,true);
return;
}else if(ev.key==='ArrowLeft'){
if(hmState.phraseIdx>0)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx - 1,true);
else if(hmState.stanzaIdx>0)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx - 1,999,true);
return;
}else if(ev.key==='['){
setHmTranspose(getHmCurrentTranspose()- 1);
return;
}else if(ev.key===']'){
setHmTranspose(getHmCurrentTranspose()+ 1);
return;
}
}
}
if(!psalmDockVisible||!chantState.steps.length)return;
var isSpace=ev.code==='Space'||ev.key===' ';
if(!isSpace||ev.ctrlKey||ev.metaKey||ev.altKey)return;
ev.preventDefault();
if(document.activeElement&&document.activeElement.tagName&&document.activeElement.tagName.toUpperCase()==='BUTTON'){
try{document.activeElement.blur();}catch(_){}
}
if(ev.repeat||chantState.spaceHeld)return;
chantState.spaceHeld=true;
var curSpaceStep=chantState.steps[chantState.stepIdx];
if(state.chantInputMode==='tap'){
if(curSpaceStep&&curSpaceStep.kind==='antiphon'&&chantState.phase!=='done'){
if(chantState.antHolding)stopAntiphonHold(false);
else beginAntiphonHold('tap');
}else if(chantState.phase==='holding'){
releaseHoldStep();
}else{
beginHoldStep('tap');
}
}else{
beginHoldStep('space');
}
},true);
window.addEventListener('keyup',function(ev){
var isSpace=ev.code==='Space'||ev.key===' ';
if(!isSpace)return;
if(hmState.spaceHeld){
ev.preventDefault();
hmState.spaceHeld=false;
if(!hmState.activePointerId&&(hmState.isHolding||hmState.isCountingIn||hmState.isLoadingSamples)){
stopHmPlayback(false);
}
}
var wasSpaceHeld=chantState.spaceHeld;
chantState.spaceHeld=false;
if(state.psalmOpen&&state.instrumentMode&&chantState.psalmInView&&chantState.steps.length&&!isTextInputTarget(ev.target)){
ev.preventDefault();
}
if(state.chantInputMode!=='tap'&&wasSpaceHeld){
if(chantState.antHolding)stopAntiphonHold(false);
else if(chantState.phase==='holding')releaseHoldStep();
}
},true);
function resetDailyState(){
stopHmPlayback(true);
stopAntiphonHold(true);
resetAntiphonCursor();
closePsalmPicker();
state.selectedPsalmSlug=null;
state.selectedModeOverride=null;
state.forceFullChapter=false;
state.commemOpen=false;
state.commemPrayerOpen=false;
state.psalmOpen=Boolean(state.autoOpenPsalm);
state.readingsOpen=state.autoOpenReadings?{0:true,1:true}:{};
state.selectedHymnKey=null;
state.hymnSearch='';
state.hymnOpen=false;
state.catechismOpen=false;
state.catechismDayOverride=null;
state.concordOpen=false;
state.concordDayOverride=null;
chantState.stepIdx=0;
}
function isAnyScorePlaying(){
var p=getPianoPlayer();
if(p&&typeof p.isPlaying==='function'&&p.isPlaying())return true;
if(isHmPlaying()||hmState.isCountingIn)return true;
return Boolean(chantState.antHolding||chantState.phase==='holding'||chantState.phase==='releasing');
}
function syncClockIfNeeded(){
if(!state.calendar)return;
if(isAnyScorePlaying())return;
var now=new Date();
var nowIso=formatDateISO(now);
var nowOffice=getOfficeForHour(now.getHours());
var prevClockDay=state.clockDayIso;
var prevClockOffice=state.clockOffice;
state.clockDayIso=nowIso;
state.clockOffice=nowOffice;
if(state.hasExplicitUrlParams)return;
var curDateIso=formatDateISO(state.date);
if(nowIso!==prevClockDay&&(state.autoFollowDate||curDateIso===prevClockDay)){
state.date=now;
state.office=nowOffice;
state.autoFollowDate=true;
state.autoFollowOffice=true;
state.manualOfficeClockSlot=null;
resetDailyState();
renderAll();
return;
}
if(curDateIso!==nowIso)return;
var officeWindowChanged=(nowOffice!==prevClockOffice);
var shouldSwitchOffice=(state.office!==nowOffice)&&(
state.autoFollowOffice||
(officeWindowChanged&&state.manualOfficeClockSlot!==nowOffice)
);
if(shouldSwitchOffice){
state.office=nowOffice;
state.autoFollowOffice=true;
state.manualOfficeClockSlot=null;
state.selectedPsalmSlug=null;
state.selectedModeOverride=null;
state.forceFullChapter=false;
chantState.stepIdx=0;
renderAll();
}
}
if(typeof document!=='undefined'&&document.addEventListener){
document.addEventListener('visibilitychange',function(){
if(document.hidden){
pianoWarmed=false;
releaseAllActiveHolds();
}
syncWakeLock();
if(document.visibilityState==='visible')syncClockIfNeeded();
});
}
if(typeof window!=='undefined'&&window.addEventListener){
window.addEventListener('pageshow',function(){
syncClockIfNeeded();
});
window.addEventListener('focus',function(){
syncClockIfNeeded();
});
}
if(typeof setInterval==='function'){
setInterval(function(){
if(typeof document==='undefined'||!document.hidden)syncClockIfNeeded();
},60000);
}
root.addEventListener('click',function(ev){
var target=ev.target;
var bootRetryBtn=closestEl(target,'[data-od-boot="retry"]');
if(bootRetryBtn){
root.removeAttribute('data-od-init');
initApp(root);
return;
}
var surfBtn=closestEl(target,'[data-od-surface-pick]');
if(surfBtn){
var nextSurf=surfBtn.getAttribute('data-od-surface-pick')||'light';
state.surface=(nextSurf==='paper'||nextSurf==='night')?nextSurf:'light';
if(state.surface!=='light')root.setAttribute('data-od-surface',state.surface);
else root.removeAttribute('data-od-surface');
root.removeAttribute('data-theme');
persistPrefs();
renderSettingsDrawer();
drawHmRibbonNow(false);
return;
}
var slActBtn=closestEl(target,'[data-sl-act]');
if(slActBtn){
var slAct=slActBtn.getAttribute('data-sl-act');
if(slAct==='close-picker'){
closePsalmPicker();
}else if(slAct==='clear-search'){
clearDebouncedSearch('picker');
state.pickerQuery='';
var pSearch=els.pickerLayer&&els.pickerLayer.querySelector('[data-od="picker-search"]');
if(pSearch){
pSearch.value='';
if(typeof pSearch.focus==='function')pSearch.focus();
}
renderPsalmPickerBody();
}
return;
}
var slTabBtn=closestEl(target,'[data-sl-picker-tab]');
if(slTabBtn){
state.pickerTab=slTabBtn.getAttribute('data-sl-picker-tab')||'all';
renderPsalmPicker();
return;
}
var slViewBtn=closestEl(target,'[data-sl-view]');
if(slViewBtn){
state.pickerView=slViewBtn.getAttribute('data-sl-view')==='list'?'list':'grid';
persistPrefs();
renderPsalmPicker();
return;
}
var slModeBtn=closestEl(target,'[data-sl-mode-pick]');
if(slModeBtn){
state.pickerModeFilter=slModeBtn.getAttribute('data-sl-mode-pick')||'';
renderPsalmPickerBody();
return;
}
var slFavBtn=closestEl(target,'[data-sl-fav]');
if(slFavBtn){
ev.stopPropagation();
toggleFavoriteSlug(slFavBtn.getAttribute('data-sl-fav'));
renderPsalmPicker();
if(state.psalmOpen)renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
return;
}
var slTodayBtn=closestEl(target,'[data-sl-pick-today]');
if(slTodayBtn){
var partsTd=String(slTodayBtn.getAttribute('data-sl-pick-today')||'').split('|');
if(partsTd[0]){
state.office=partsTd[0];
state.vespersPick=Number(partsTd[1])||0;
state.selectedPsalmSlug=null;
state.selectedModeOverride=null;
state.forceFullChapter=false;
chantState.stepIdx=0;
closePsalmPicker();
renderAll();
}
return;
}
var slPickBtn=closestEl(target,'[data-sl-pick]');
if(slPickBtn){
var pickedSlug=slPickBtn.getAttribute('data-sl-pick');
if(pickedSlug)selectPsalmSlug(pickedSlug);
return;
}
if(els.hmRangeModal&&!els.hmRangeModal.hidden&&target===els.hmRangeModal){
stopHmRangeCapture();
els.hmRangeModal.hidden=true;
return;
}
var hmRangeBtn=closestEl(target,'[data-od-hmrange]');
if(hmRangeBtn){
var rAct=hmRangeBtn.getAttribute('data-od-hmrange');
if(rAct==='low')measureHmRangeEdge(false);
else if(rAct==='high')measureHmRangeEdge(true);
else if(rAct==='clear'){
stopHmRangeCapture();
hmState.vocalRange=null;
persistPrefs();
updateHmRangeReadout();
if(state.hymnOpen)renderHymnSection();
}else if(rAct==='close'){
stopHmRangeCapture();
if(els.hmRangeModal)els.hmRangeModal.hidden=true;
}
return;
}
var hmStanzaChip=closestEl(target,'[data-hm-stanza-idx]');
if(hmStanzaChip){
state.activeDockFocus='hymn';
syncAllDocksVisibility();
loadHmPhrase(hmState.hymnKey,Number(hmStanzaChip.getAttribute('data-hm-stanza-idx')),0,true);
setTimeout(function(){syncHmReaderHighlights(true);},35);
return;
}
var hmDockBtn=closestEl(target,'[data-od-hmdock]');
if(hmDockBtn){
warmupPianoOnce();
state.activeDockFocus='hymn';
var hdAct=hmDockBtn.getAttribute('data-od-hmdock');
var coach=getHmCoach();
if(hdAct==='hold-btn')return;
if(hdAct==='autoplay'){
ev.preventDefault();
if(hmState.isAutoPlaying||hmState.isCountingIn||hmState.isLoadingSamples)stopHmPlayback(false);
else{
startHmPlayback('auto');
setTimeout(function(){syncHmReaderHighlights(true);},40);
}
}else if(hdAct==='tempo-down'){
setHmBpm(getHmCurrentBpm()- 4);
}else if(hdAct==='tempo-up'){
setHmBpm(getHmCurrentBpm()+ 4);
}else if(hdAct==='prev-phrase'){
if(hmState.phraseIdx>0)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx - 1,true);
else if(hmState.stanzaIdx>0)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx - 1,999,true);
setTimeout(function(){syncHmReaderHighlights(true);},35);
}else if(hdAct==='next-phrase'){
var hDef=hmState.activeHymnDef;
if(hmState.phraseIdx + 1<hmActiveList().length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,hmState.phraseIdx + 1,true);
else if(hDef&&hmState.stanzaIdx + 1<hDef.stanzaNums.length)loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx + 1,0,true);
setTimeout(function(){syncHmReaderHighlights(true);},35);
}else if(hdAct==='chords'){
hmState.includeChords=!hmState.includeChords;
syncHmAllUi();
}else if(hdAct==='loop'){
hmState.loopPhrase=!hmState.loopPhrase;
syncHmAllUi();
}else if(hdAct==='restart'){
loadHmPhrase(hmState.hymnKey,hmState.stanzaIdx,0,true);
setTimeout(function(){syncHmReaderHighlights(true);},35);
}else if(hdAct==='studio'){
hmState.studioOpen=!hmState.studioOpen;
syncHmAllUi();
syncAllDocksVisibility();
}else if(hdAct==='minimize'){
hmState.dockMinimized=!hmState.dockMinimized;
syncAllDocksVisibility();
}else if(hdAct==='trans-down'){
setHmTranspose(getHmCurrentTranspose()- 1);
}else if(hdAct==='trans-up'){
setHmTranspose(getHmCurrentTranspose()+ 1);
}else if(hdAct==='trans-reset'){
setHmTranspose(0);
}else if(hdAct==='fade'){
hmState.melodyFade=!hmState.melodyFade;
syncHmEngineAudioSettings();persistPrefs();syncHmAllUi();
}else if(hdAct==='count-in'){
hmState.countInEnabled=!hmState.countInEnabled;
persistPrefs();syncHmAllUi();
}else if(hdAct==='ramp'){
hmState.tempoRamp=!hmState.tempoRamp;
if(hmState.tempoRamp){hmState.loopPhrase=true;hmState.tempoRampPass=0;}
syncHmAllUi();
}else if(hdAct==='pitch-ribbon'){
hmState.pitchRibbonOpen=!hmState.pitchRibbonOpen;
syncHmAllUi();
}else if(hdAct==='toggle-mic'){
if(coach&&coach.isMicActive()){coach.stopMic();syncHmAllUi();}
else ensureHmMicOptIn().catch(function(){});
}else if(hdAct==='echo'){
hmState.echoMode=!hmState.echoMode;
if(hmState.echoMode){hmState.pitchRibbonOpen=true;ensureHmMicOptIn().catch(function(){});}
syncHmAllUi();
}else if(hdAct==='wait'){
hmState.waitMode=!hmState.waitMode;
if(hmState.waitMode){hmState.pitchRibbonOpen=true;ensureHmMicOptIn().catch(function(){});}
syncHmAllUi();
}else if(hdAct==='range-modal'){
updateHmRangeReadout();
if(els.hmRangeModal)els.hmRangeModal.hidden=false;
}
return;
}
var hmLineEl=closestEl(target,'[data-sr-from]');
if(hmLineEl&&hmState.activeHymnDef){
warmupPianoOnce();
state.activeDockFocus='hymn';
if(!state.hymnSingMode){
state.hymnSingMode=true;
persistPrefs();
renderHymnSection();
}
hmState.dockMinimized=false;
syncAllDocksVisibility();
loadHmPhrase(
String(hmState.activeHymnDef.number||hymnUi.activeNum),
Number(hmLineEl.getAttribute('data-sr-stanza'))||0,
Number(hmLineEl.getAttribute('data-sr-from'))||0,
true
);
setTimeout(function(){scrollHymnLineIntoComfortZone(hmLineEl,false);},50);
return;
}
var hmTransSugBtn=closestEl(target,'[data-od-hymn-trans]');
if(hmTransSugBtn){
setHmTranspose(Number(hmTransSugBtn.getAttribute('data-od-hymn-trans'))||0);
return;
}
var cyWedgeEl=closestEl(target,'.od-wheel-wedge[data-od-cy-uid]');
if(cyWedgeEl){
if(cyUi.dragMoved)return;
var uid=cyWedgeEl.getAttribute('data-od-cy-uid');
cyUi.selectedUid=(cyUi.selectedUid===uid)?null:uid;
var picked=null;
for(var wi=0;wi<cyUi.items.length;wi++){
if(cyUi.items[wi].uid===uid){picked=cyUi.items[wi];break;}
}
renderChurchYear(true);
if(picked&&cyUi.selectedUid){
animateWheelTo(-picked._midDeg,320);
}
return;
}
var cySeasonBtn=closestEl(target,'[data-od-cy-season]');
if(cySeasonBtn){
var targetDeg=Number(cySeasonBtn.getAttribute('data-od-cy-deg'))||0;
if(!state.churchYearOpen){
state.churchYearOpen=true;
renderChurchYear(true);
if(!state.churchYearDetailsLoaded){
ensureChurchYearDetailsLoaded().then(function(){if(state.churchYearOpen)renderChurchYear(true);});
}
}
animateWheelTo(-targetDeg,360);
return;
}
var cyJumpDateBtn=closestEl(target,'[data-od-cy-jump-date]');
if(cyJumpDateBtn){
var iso=cyJumpDateBtn.getAttribute('data-od-cy-jump-date');
state.date=parseISODateLocal(iso);
state.autoFollowDate=(formatDateISO(state.date)===formatDateISO(new Date()));
state.hasExplicitUrlParams=false;
resetDailyState();
cyUi.selectedUid=null;
renderAll();
return;
}
var catStepBtn=closestEl(target,'[data-od-cat-step]');
if(catStepBtn){
var cStep=Number(catStepBtn.getAttribute('data-od-cat-step'))||0;
var curCat=state.catechismDayOverride||(state.catPaceMode==='pace'?state.catPaceDay:getCatechismDayIndex(state.date));
state.catechismDayOverride=(((curCat - 1 + cStep)% 30)+ 30)% 30 + 1;
state.catechismOpen=true;
renderDevotionalReadings();
return;
}
var concStepBtn=closestEl(target,'[data-od-concord-step]');
if(concStepBtn){
var dStep=Number(concStepBtn.getAttribute('data-od-concord-step'))||0;
var curConc=state.concordDayOverride||(state.concPaceMode==='pace'?state.concPaceDay:getConcordDayOfYear(state.date));
state.concordDayOverride=(((curConc - 1 + dStep)% 365)+ 365)% 365 + 1;
state.concordOpen=true;
renderDevotionalReadings();
return;
}
var prActBtn=closestEl(target,'[data-od-prayer]');
if(prActBtn){
var pAct=prActBtn.getAttribute('data-od-prayer');
if(pAct==='toggle-picker'){
state.prayerPickerOpen=!state.prayerPickerOpen;
if(state.prayerPickerOpen&&!state.prayerLib){
renderPersonalPrayersSection();
ensurePrayersLoaded().then(function(){
renderPersonalPrayersSection();
var pBoxL=getPersonalPrayersContainer();
var pInL=pBoxL&&pBoxL.querySelector('[data-od="prayer-search"]');
if(pInL&&typeof pInL.focus==='function')pInL.focus();
});
return;
}
renderPersonalPrayersSection();
if(state.prayerPickerOpen){
var pBox=getPersonalPrayersContainer();
var pIn=pBox&&pBox.querySelector('[data-od="prayer-search"]');
if(pIn&&typeof pIn.focus==='function')pIn.focus();
}
}else if(pAct==='toggle-custom'){
state.customPrayerFormOpen=!state.customPrayerFormOpen;
renderPersonalPrayersSection();
if(state.customPrayerFormOpen){
var cpBox=getPersonalPrayersContainer();
var cpIn=cpBox&&cpBox.querySelector('[data-od="custom-prayer-title"]');
if(cpIn&&typeof cpIn.focus==='function')cpIn.focus();
}
}else if(pAct==='save-custom'){
var svBox=getPersonalPrayersContainer();
var svTitleEl=svBox&&svBox.querySelector('[data-od="custom-prayer-title"]');
var svTextEl=svBox&&svBox.querySelector('[data-od="custom-prayer-text"]');
var svDowEl=svBox&&svBox.querySelector('[data-od="custom-prayer-dow"]');
var svTitle=svTitleEl&&svTitleEl.value?svTitleEl.value.trim():'';
var svText=svTextEl&&svTextEl.value?svTextEl.value.trim():'';
var svDow=svDowEl&&svDowEl.value?svDowEl.value:'all';
if(!svText){
showToast('Escribe el texto de tu petici\u00f3n.');
if(svTextEl&&typeof svTextEl.focus==='function')svTextEl.focus();
}else{
state.customPrayers.push({
id:'cp-' + Date.now()+ '-' + Math.floor(Math.random()*1000),
title:svTitle||'Petici\u00f3n personal',
text:svText,
dow:svDow
});
state.customPrayerFormOpen=false;
persistPrefs();
renderPersonalPrayersSection();
showToast('Petici\u00f3n guardada');
}
}else if(pAct==='clear-search'){
clearDebouncedSearch('prayer');
state.prayerSearch='';
var pBox2=getPersonalPrayersContainer();
var pIn2=pBox2&&pBox2.querySelector('[data-od="prayer-search"]');
if(pIn2){
pIn2.value='';
if(typeof pIn2.focus==='function')pIn2.focus();
}
renderPrayerPickerList();
}else if(pAct==='clear-all'){
state.savedPrayerIds=[];
persistPrefs();
renderPersonalPrayersSection();
}
return;
}
var prChipBtn=closestEl(target,'[data-od-prayer-chip]');
if(prChipBtn){
state.prayerCategory=prChipBtn.getAttribute('data-od-prayer-chip')||'';
renderPersonalPrayersSection();
return;
}
var prToggleBtn=closestEl(target,'[data-od-prayer-toggle]');
if(prToggleBtn){
var pId=prToggleBtn.getAttribute('data-od-prayer-toggle');
if(pId){
var idxP=state.savedPrayerIds.indexOf(pId);
if(idxP!==-1)state.savedPrayerIds.splice(idxP,1);
else state.savedPrayerIds.push(pId);
persistPrefs();
renderPersonalPrayersSection();
}
return;
}
var prCustomRemoveBtn=closestEl(target,'[data-od-custom-prayer-remove]');
if(prCustomRemoveBtn){
var rmCpId=prCustomRemoveBtn.getAttribute('data-od-custom-prayer-remove');
state.customPrayers=state.customPrayers.filter(function(cp){return cp&&cp.id!==rmCpId;});
persistPrefs();
renderPersonalPrayersSection();
showToast('Petici\u00f3n eliminada');
return;
}
var prRemoveBtn=closestEl(target,'[data-od-prayer-remove]');
if(prRemoveBtn){
var rmId=prRemoveBtn.getAttribute('data-od-prayer-remove');
var rIdxP=state.savedPrayerIds.indexOf(rmId);
if(rIdxP!==-1){
state.savedPrayerIds.splice(rIdxP,1);
persistPrefs();
renderPersonalPrayersSection();
}
return;
}
var hymnActBtn=closestEl(target,'[data-od-hymn]');
if(hymnActBtn){
var hAct=hymnActBtn.getAttribute('data-od-hymn');
if(hAct==='toggle-sing-mode'){
state.hymnSingMode=!state.hymnSingMode;
if(state.hymnSingMode)warmupPianoOnce();
if(state.hymnSingMode){
state.activeDockFocus='hymn';
hmState.dockMinimized=false;
}else{
stopHmPlayback(true);
}
persistPrefs();
renderHymnSection();
}else if(hAct==='clear-hymn-search'){
clearDebouncedSearch('hymn');
state.hymnSearch='';
var hsIn=els.hymnSection.querySelector('[data-od="hymn-search"]');
if(hsIn){
hsIn.value='';
if(typeof hsIn.focus==='function')hsIn.focus();
}
var hsClear=els.hymnSection.querySelector('[data-od-hymn="clear-hymn-search"]');
if(hsClear)hsClear.hidden=true;
renderHymnSearchResults();
}else if(hAct==='reset-suggested'){
state.selectedHymnKey=null;
var rLect=resolveDailyLectionary(state.date,state.calendar);
var rPs=resolveDailyPsalms(state.date,state.office,state.calendar);
computeDailyHymns(rLect,rPs);
renderDailySummary(rLect,rPs);
renderHymnSection();
}
return;
}
var hymnPickBtn=closestEl(target,'[data-od-hymn-pick]');
if(hymnPickBtn){
warmupPianoOnce();
var pickedKey=hymnPickBtn.getAttribute('data-od-hymn-pick');
if(pickedKey){
stopHmPlayback(true);
state.hymnSearch='';
state.selectedHymnKey=(Number(pickedKey)===hymnUi.primaryNum)?null:pickedKey;
state.activeDockFocus='hymn';
var pLect=resolveDailyLectionary(state.date,state.calendar);
var pPs=resolveDailyPsalms(state.date,state.office,state.calendar);
computeDailyHymns(pLect,pPs);
renderDailySummary(pLect,pPs);
renderHymnSection().then(function(){
if(state.hymnOpen){
setTimeout(function(){
syncAllDocksVisibility();
var firstLine=els.hymnSection&&(els.hymnSection.querySelector('.hm-line.is-active-line')||els.hymnSection.querySelector('.hm-reader-title-row'));
if(firstLine)scrollHymnLineIntoComfortZone(firstLine,true);
},80);
}
});
}
return;
}
var cyReadBtn=closestEl(target,'[data-od-cy-ref]');
if(cyReadBtn){
var cRef=cyReadBtn.getAttribute('data-od-cy-ref');
var cCard=cyReadBtn.getAttribute('data-od-cy-card');
var cKey=cyReadBtn.getAttribute('data-od-cy-rkey');
var cTitle=cyReadBtn.getAttribute('data-od-cy-title');
if(cyUi.activeReader&&cyUi.activeReader.cardKey===cCard&&cyUi.activeReader.key===cKey){
cyUi.activeReader=null;
}else{
cyUi.activeReader={cardKey:cCard,key:cKey,ref:cRef,title:cTitle};
}
renderChurchYear(true);
return;
}
var cyActBtn=closestEl(target,'[data-od-cy]');
if(cyActBtn){
var cyAct=cyActBtn.getAttribute('data-od-cy');
if(cyAct==='spin-left'){
animateWheelTo(cyUi.wheelRotDeg + 22,260);
}else if(cyAct==='spin-right'){
animateWheelTo(cyUi.wheelRotDeg - 22,260);
}else if(cyAct==='center-now'){
if(!state.churchYearOpen){
state.churchYearOpen=true;
renderChurchYear(false);
if(!state.churchYearDetailsLoaded){
ensureChurchYearDetailsLoaded().then(function(){if(state.churchYearOpen)renderChurchYear(true);});
}
}else{
animateWheelTo(-cyUi.todayAngleDeg,340);
}
}else if(cyAct==='toggle-open'){
state.churchYearOpen=!state.churchYearOpen;
renderChurchYear(false);
if(state.churchYearOpen&&!state.churchYearDetailsLoaded){
ensureChurchYearDetailsLoaded().then(function(){if(state.churchYearOpen)renderChurchYear(true);});
}
}else if(cyAct==='close-insp'){
cyUi.selectedUid=null;
renderChurchYear(true);
}else if(cyAct==='close-reader'){
cyUi.activeReader=null;
renderChurchYear(true);
}
return;
}
var stepTargetEl=closestEl(target,'[data-od-step]');
if(stepTargetEl&&state.instrumentMode){
warmupPianoOnce();
state.activeDockFocus='psalm';
stopHmPlayback(true);
stopAntiphonHold(true);
resetAntiphonCursor();
var player=getPianoPlayer();
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId);
chantState.stepIdx=Number(stepTargetEl.getAttribute('data-od-step'))||0;
chantState.phase='idle';
chantState.dockMinimized=false;
renderChantDock();
setTimeout(function(){scrollLineIntoComfortZone(stepTargetEl,false);},50);
return;
}
var chantActBtn=closestEl(target,'[data-od-chant]');
if(chantActBtn){
warmupPianoOnce();
state.activeDockFocus='psalm';
var cAct=chantActBtn.getAttribute('data-od-chant');
var player=getPianoPlayer();
if(cAct==='hold-btn'){
if(Date.now()-(chantState.lastPtrHandledTs||0)<450)return;
if(state.chantInputMode==='tap'){
var curClkStep=chantState.steps[chantState.stepIdx];
if(curClkStep&&curClkStep.kind==='antiphon'&&chantState.phase!=='done'){
if(chantState.antHolding)stopAntiphonHold(false);
else beginAntiphonHold('tap');
}else if(chantState.phase==='holding'){
releaseHoldStep();
}else{
beginHoldStep('tap');
}
}
return;
}
if(cAct==='toggle-input'){
stopAntiphonHold(true);
resetAntiphonCursor();
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId||'dock-tone');
stopBellowsAnim();
chantState.bellowsAir=1;
chantState.phase='idle';
chantState.activePointerId=null;
state.chantInputMode=(state.chantInputMode==='tap')?'hold':'tap';
persistPrefs();
renderChantDock();
return;
}
if(cAct==='toggle-opts'){
chantState.optsOpen=!chantState.optsOpen;
renderChantDock();
return;
}
if(cAct==='minimize'){
chantState.dockMinimized=!chantState.dockMinimized;
syncAllDocksVisibility();
return;
}
if(cAct==='cycle-tempo'){
if(isAntiphonLocked())return;
var tOrder=['normal','brisk','slow'];
var nextIdx=(tOrder.indexOf(state.chantTempo)+ 1)% tOrder.length;
state.chantTempo=tOrder[nextIdx];
persistPrefs();
renderChantDock();
return;
}
if(cAct==='toggle-chords'){
state.chantChords=!state.chantChords;
persistPrefs();
renderChantDock();
return;
}
if(cAct==='play-ant'){
if(isAntiphonLocked())return;
toggleDockAntiphon();
}else if(cAct==='prev-step'){
stopAntiphonHold(true);
resetAntiphonCursor();
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId);
stopBellowsAnim();
chantState.bellowsAir=1;
chantState.phase='idle';
chantState.stepIdx=Math.max(0,Math.min(chantState.stepIdx - 1,chantState.steps.length - 1));
syncChantDockInPlace();
scrollLineIntoComfortZone(els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]'),true);
}else if(cAct==='next-step'){
stopAntiphonHold(true);
resetAntiphonCursor();
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId);
stopBellowsAnim();
chantState.bellowsAir=1;
chantState.phase='idle';
chantState.stepIdx=Math.min(Math.max(0,chantState.steps.length - 1),chantState.stepIdx + 1);
syncChantDockInPlace();
scrollLineIntoComfortZone(els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]'),true);
}else if(cAct==='reset-step'){
stopAntiphonHold(true);
resetAntiphonCursor();
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId);
stopBellowsAnim();
chantState.bellowsAir=1;
chantState.phase='idle';
chantState.stepIdx=0;
syncChantDockInPlace();
scrollLineIntoComfortZone(els.psalmSection.querySelector('[data-od-step="0"]'),true);
}else if(cAct==='toggle-tip'){
chantState.tipOpen=!chantState.tipOpen;
renderChantDock();
}else if(cAct==='dismiss-tip'){
chantState.tipOpen=false;
state.chantTipSeen=true;
persistPrefs();
renderChantDock();
}else if(cAct==='close-mode'){
stopAntiphonHold(true);
resetAntiphonCursor();
stopAntiphonProgress();
if(player)player.stopScore();
clearScoreHighlights(chantState.toneScoreDomId);
clearScoreHighlights(chantState.antScoreDomId);
stopBellowsAnim();
triggerChantHaptic(0);
chantState.bellowsAir=1;
state.instrumentMode=false;
root.classList.remove('is-inst-mode');
chantState.phase='idle';
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}
return;
}
var officeBtn=closestEl(target,'[data-od-office]');
if(officeBtn){
state.office=officeBtn.getAttribute('data-od-office');
var curClockOff=getOfficeForHour(new Date().getHours());
state.autoFollowOffice=(state.office===curClockOff);
state.manualOfficeClockSlot=state.autoFollowOffice?null:curClockOff;
state.hasExplicitUrlParams=false;
state.selectedPsalmSlug=null;
state.selectedModeOverride=null;
state.forceFullChapter=false;
chantState.stepIdx=0;
renderAll();
return;
}
var vespersBtn=closestEl(target,'[data-od-vespers]');
if(vespersBtn){
state.vespersPick=Number(vespersBtn.getAttribute('data-od-vespers'))||0;
state.selectedPsalmSlug=null;
state.forceFullChapter=false;
chantState.stepIdx=0;
var vLect=resolveDailyLectionary(state.date,state.calendar);
var vPsalms=resolveDailyPsalms(state.date,state.office,state.calendar);
renderDailySummary(vLect,vPsalms);
renderPsalmSection(vPsalms);
return;
}
function setReadingCardOpen(cardEl,open){
if(!cardEl)return;
cardEl.classList.toggle('is-open',open);
var btnEl=cardEl.querySelector('.od-reading-toggle');
if(btnEl){
btnEl.setAttribute('aria-expanded',open?'true':'false');
var pillEl=btnEl.querySelector('.od-fold-pill');
if(pillEl)pillEl.textContent=open?'Ocultar \u25b4':'Leer lectura \u25be';
}
if(open){
var rBody=cardEl.querySelector('.od-reading-body');
if(rBody&&rBody.getAttribute('data-od-loaded')!=='1'){
rBody.setAttribute('data-od-loaded','1');
loadReadingIntoDom(rBody.id,rBody.getAttribute('data-od-reading-ref'));
}
}
}
var readToggleBtn=closestEl(target,'[data-od-reading-toggle], [data-od-opt-toggle]');
if(readToggleBtn){
var rCard=closestEl(readToggleBtn,'.od-reading-card');
if(rCard){
var nextOpen=!rCard.classList.contains('is-open');
var rIdx=readToggleBtn.getAttribute('data-od-reading-toggle');
if(rIdx!==null)state.readingsOpen[rIdx]=nextOpen;
setReadingCardOpen(rCard,nextOpen);
}
return;
}
var jumpBtn=closestEl(target,'[data-od-jump]');
if(jumpBtn){
var jumpTo=jumpBtn.getAttribute('data-od-jump');
var jumpEl=null;
if(jumpTo==='psalm'){
jumpEl=els.psalmSection;
if(!state.psalmOpen){
state.psalmOpen=true;
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}
}else if(jumpTo==='readings'){
jumpEl=els.readingsSec;
}else if(jumpTo==='hymn'){
state.hymnOpen=true;
renderHymnSection();
jumpEl=els.hymnSection;
}else if(jumpTo==='commem-prayer'){
state.commemPrayerOpen=true;
renderPersonalPrayersSection();
jumpEl=root.querySelector('[data-od="commem-prayer"]')||getPersonalPrayersContainer();
}else if(jumpTo&&jumpTo.indexOf('reading-')===0){
var jIdx=jumpTo.slice(8);
state.readingsOpen[jIdx]=true;
jumpEl=root.querySelector('.od-reading-card[data-od-reading-idx="' + jIdx + '"]')||els.readingsSec;
if(jumpEl&&jumpEl.classList&&jumpEl.classList.contains('od-reading-card')){
setReadingCardOpen(jumpEl,true);
}
}
if(jumpTo==='psalm'||jumpTo==='hymn'){
warmupPianoOnce();
}
safeScrollIntoView(jumpEl);
return;
}
var retryBtn=closestEl(target,'[data-od-retry-dom]');
if(retryBtn){
var dId=retryBtn.getAttribute('data-od-retry-dom');
var rRef=retryBtn.getAttribute('data-od-retry-ref');
var box=document.getElementById(dId);
if(box)box.innerHTML='<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div></div>';
loadReadingIntoDom(dId,rRef);
return;
}
var optBtn=closestEl(target,'[data-od-opt-ref]');
if(optBtn){
var optRef=optBtn.getAttribute('data-od-opt-ref');
var optDomId=nextDomId('od-opt-body-');
var card=document.createElement('article');
card.className='od-reading-card is-open';
card.innerHTML=
'<button type="button" class="od-fold-btn od-reading-toggle" data-od-opt-toggle="1" aria-expanded="true">' +
'<div class="od-fold-title-col">' +
'<span class="od-reading-label">Lectura continua opcional</span>' +
'<span class="od-reading-ref">' + escapeHtml(optRef)+ '</span>' +
'</div>' +
'<span class="od-fold-pill">Ocultar \u25b4</span>' +
'</button>' +
'<div id="' + optDomId + '" class="od-reading-body" data-od-reading-ref="' + escapeHtml(optRef)+ '" data-od-loaded="1">' +
'<div class="od-skeleton"><div class="od-skel-line w-95"></div><div class="od-skel-line w-85"></div></div>' +
'</div>';
var optWrap=optBtn.parentNode;
optWrap.parentNode.insertBefore(card,optWrap);
optBtn.remove();
if(!optWrap.children.length)optWrap.remove();
loadReadingIntoDom(optDomId,optRef);
return;
}
var actBtn=closestEl(target,'[data-od-act]');
if(!actBtn)return;
var act=actBtn.getAttribute('data-od-act');
if(act==='toggle-psalm'){
state.psalmOpen=!state.psalmOpen;
var pCtrl=getPianoPlayer();
if(state.psalmOpen){
warmupPianoOnce();
state.activeDockFocus='psalm';
chantState.dockMinimized=false;
if(pCtrl&&typeof pCtrl.unlockAudio==='function')pCtrl.unlockAudio();
if(!state.calendarExtrasLoaded){
ensureCalendarExtrasLoaded().then(function(){
if(state.psalmOpen&&state.calendar){
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}
});
}
}else{
if(pCtrl)pCtrl.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
chantState.phase='idle';
}
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar)).then(function(){
if(state.psalmOpen&&state.instrumentMode){
setTimeout(function(){
syncAllDocksVisibility();
var focusEl=els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]')||els.psalmSection;
scrollLineIntoComfortZone(focusEl,true);
},90);
}
});
}else if(act==='open-picker'){
state.pickerOpen=true;
if(!state.psalterIndex){
ensureCalendarExtrasLoaded()
.then(function(){return ensurePsalterAndMusicLoaded();})
.then(function(){
if(state.pickerOpen){
renderPsalmPicker();
var pIn0=els.pickerLayer&&els.pickerLayer.querySelector('[data-od="picker-search"]');
if(pIn0&&typeof pIn0.focus==='function')pIn0.focus();
}
});
return;
}
renderPsalmPicker();
var pIn1=els.pickerLayer&&els.pickerLayer.querySelector('[data-od="picker-search"]');
if(pIn1&&typeof pIn1.focus==='function')pIn1.focus();
}else if(act==='prev-psalm'){
stepPsalm(-1);
}else if(act==='next-psalm'){
stepPsalm(1);
}else if(act==='psalm-back-today'){
selectPsalmSlug(null);
}else if(act==='toggle-fav-current'){
var curPInfo=resolveDailyPsalms(state.date,state.office,state.calendar);
var curAppRef=state.office==='evening'?curPInfo.all.v[state.vespersPick]:curPInfo.primary;
var curFavSlug=state.selectedPsalmSlug||resolvePsalmSlug(curAppRef,state.psalterIndex);
if(curFavSlug){
toggleFavoriteSlug(curFavSlug);
renderPsalmSection(curPInfo);
}
}else if(act==='toggle-hymn'){
state.hymnOpen=!state.hymnOpen;
if(state.hymnOpen){
warmupPianoOnce();
state.activeDockFocus='hymn';
hmState.dockMinimized=false;
if(!state.calendarExtrasLoaded){
ensureCalendarExtrasLoaded().then(function(){
if(state.calendar&&state.hymnOpen){
var hLect=resolveDailyLectionary(state.date,state.calendar);
var hPs=resolveDailyPsalms(state.date,state.office,state.calendar);
computeDailyHymns(hLect,hPs);
renderHymnSection();
}
});
}
}else{
stopHmPlayback(true);
}
renderHymnSection().then(function(){
if(state.hymnOpen){
setTimeout(function(){
syncAllDocksVisibility();
var firstLine=els.hymnSection&&(els.hymnSection.querySelector('.hm-line.is-active-line')||els.hymnSection.querySelector('.hm-reader-title-row'));
if(firstLine)scrollHymnLineIntoComfortZone(firstLine,true);
},90);
}
});
}else if(act==='toggle-catechism'){
state.catechismOpen=!state.catechismOpen;
renderDevotionalReadings();
if(state.catechismOpen){
ensureDevotionalDataLoaded(isEnglishTranslation(state.translation)).then(function(){
if(state.catechismOpen)renderDevotionalReadings();
}).catch(function(){});
}
}else if(act==='cat-reset'){
state.catechismDayOverride=null;
renderDevotionalReadings();
}else if(act==='toggle-cat-pace'){
state.catPaceMode=state.catPaceMode==='pace'?'calendar':'pace';
state.catechismDayOverride=null;
persistPrefs();
renderDevotionalReadings();
}else if(act==='toggle-cat-done'){
var curCatDay=state.catechismDayOverride||(state.catPaceMode==='pace'?state.catPaceDay:getCatechismDayIndex(state.date));
var cIdx=state.catCompletedDays.indexOf(curCatDay);
if(cIdx!==-1){
state.catCompletedDays.splice(cIdx,1);
}else{
state.catCompletedDays.push(curCatDay);
if(state.catPaceMode==='pace'&&curCatDay===state.catPaceDay){
state.catPaceDay=(curCatDay % 30)+ 1;
state.catechismDayOverride=null;
}
}
persistPrefs();
renderDevotionalReadings();
}else if(act==='toggle-concord'){
state.concordOpen=!state.concordOpen;
renderDevotionalReadings();
if(state.concordOpen){
ensureDevotionalDataLoaded(isEnglishTranslation(state.translation)).then(function(){
if(state.concordOpen)renderDevotionalReadings();
}).catch(function(){});
}
}else if(act==='concord-reset'){
state.concordDayOverride=null;
renderDevotionalReadings();
}else if(act==='toggle-concord-pace'){
state.concPaceMode=state.concPaceMode==='pace'?'calendar':'pace';
state.concordDayOverride=null;
persistPrefs();
renderDevotionalReadings();
}else if(act==='toggle-concord-done'){
var curConcDay=state.concordDayOverride||(state.concPaceMode==='pace'?state.concPaceDay:getConcordDayOfYear(state.date));
var dIdx=state.concCompletedDays.indexOf(curConcDay);
if(dIdx!==-1){
state.concCompletedDays.splice(dIdx,1);
}else{
state.concCompletedDays.push(curConcDay);
if(state.concPaceMode==='pace'&&curConcDay===state.concPaceDay){
state.concPaceDay=(curConcDay % 365)+ 1;
state.concordDayOverride=null;
}
}
persistPrefs();
renderDevotionalReadings();
}else if(act==='toggle-settings'){
state.settingsOpen=!state.settingsOpen;
renderChurchYear(true);
renderSettingsDrawer();
}else if(act==='set-family-mode'){
state.soloMode=false;
root.classList.remove('is-solo-mode');
persistPrefs();
renderSettingsDrawer();
}else if(act==='set-solo-mode'){
state.soloMode=true;
root.classList.add('is-solo-mode');
persistPrefs();
renderSettingsDrawer();
}else if(act==='toggle-commem'){
state.commemOpen=!state.commemOpen;
renderCommemorationSection();
if(state.commemOpen&&!state.churchYearDetailsLoaded&&state.churchYear){
ensureChurchYearDetailsLoaded().then(function(){
if(state.commemOpen)renderCommemorationSection();
});
}
}else if(act==='toggle-commem-prayer'){
state.commemPrayerOpen=!state.commemPrayerOpen;
renderPersonalPrayersSection();
if(state.commemPrayerOpen&&!state.churchYearDetailsLoaded&&state.churchYear){
ensureChurchYearDetailsLoaded().then(function(){
if(state.commemPrayerOpen)renderPersonalPrayersSection();
});
}
}else if(act==='expand-office'){
var isAllOpen=Boolean(state.psalmOpen&&state.hymnOpen&&state.readingsOpen[0]&&state.readingsOpen[1]);
var nextOpen=!isAllOpen;
if(nextOpen)warmupPianoOnce();
state.commemOpen=nextOpen;
state.commemPrayerOpen=nextOpen;
state.psalmOpen=nextOpen;
state.hymnOpen=nextOpen;
state.readingsOpen=nextOpen?{0:true,1:true}:{};
if(!nextOpen){
state.catechismOpen=false;
state.concordOpen=false;
stopHmPlayback(true);
stopAntiphonHold(true);
}
var expLect=resolveDailyLectionary(state.date,state.calendar);
var expPs=resolveDailyPsalms(state.date,state.office,state.calendar);
computeDailyHymns(expLect,expPs);
renderDailySummary(expLect,expPs);
if(state.settingsOpen)renderSettingsDrawer();
renderCommemorationSection();
renderPsalmSection(expPs);
renderReadingsSection(expLect);
renderHymnSection();
renderPersonalPrayersSection();
renderDevotionalReadings();
}else if(act==='print-office'){
if(typeof window!=='undefined'&&typeof window.print==='function'){
window.print();
}
}else if(act==='share-office'){
syncUrlParams();
var shareUrl=(typeof window!=='undefined'&&window.location&&window.location.href)?window.location.href:'';
var shareTitle='Oraci\u00f3n Diaria \u00b7 Himnario Luterano';
var copyFallback=function(){
if(typeof navigator!=='undefined'&&navigator.clipboard&&typeof navigator.clipboard.writeText==='function'&&shareUrl){
navigator.clipboard.writeText(shareUrl).then(function(){
showToast('Enlace del oficio copiado');
}).catch(function(){
showToast('Copia la direcci\u00f3n del navegador para compartir');
});
}else{
showToast('Copia la direcci\u00f3n del navegador para compartir');
}
};
if(typeof navigator!=='undefined'&&typeof navigator.share==='function'&&shareUrl){
navigator.share({title:shareTitle,url:shareUrl}).catch(function(err){
if(!err||err.name!=='AbortError')copyFallback();
});
}else{
copyFallback();
}
}else if(act==='prev-day'){
state.date=addDays(state.date,-1);
state.autoFollowDate=(formatDateISO(state.date)===formatDateISO(new Date()));
state.hasExplicitUrlParams=false;
resetDailyState();
renderAll();
}else if(act==='next-day'){
state.date=addDays(state.date,1);
state.autoFollowDate=(formatDateISO(state.date)===formatDateISO(new Date()));
state.hasExplicitUrlParams=false;
resetDailyState();
renderAll();
}else if(act==='today'){
state.date=new Date();
state.office=getOfficeForHour(state.date.getHours());
state.clockDayIso=formatDateISO(state.date);
state.clockOffice=state.office;
state.autoFollowDate=true;
state.autoFollowOffice=true;
state.manualOfficeClockSlot=null;
state.hasExplicitUrlParams=false;
clearUrlParams();
resetDailyState();
renderAll();
}else if(act==='font-up'){
state.fontScale=Math.min(2.0,Math.round((state.fontScale + 0.08)*100)/ 100);
root.style.setProperty('--od-font-scale',String(state.fontScale));
persistPrefs();
if(state.settingsOpen)renderSettingsDrawer();
}else if(act==='font-down'){
state.fontScale=Math.max(0.8,Math.round((state.fontScale - 0.08)*100)/ 100);
root.style.setProperty('--od-font-scale',String(state.fontScale));
persistPrefs();
if(state.settingsOpen)renderSettingsDrawer();
}else if(act==='toggle-inst-mode'){
try{actBtn.blur();}catch(_){}
var curPlayer=getPianoPlayer();
if(curPlayer)curPlayer.stopScore();
stopAntiphonHold(true);
resetAntiphonCursor();
state.instrumentMode=!state.instrumentMode;
if(state.instrumentMode){
warmupPianoOnce();
state.activeDockFocus='psalm';
stopHmPlayback(true);
if(curPlayer&&typeof curPlayer.unlockAudio==='function')curPlayer.unlockAudio();
}
root.classList.toggle('is-inst-mode',state.instrumentMode);
if(state.instrumentMode)chantState.dockMinimized=false;
if(state.instrumentMode&&!state.chantTipSeen&&(typeof window==='undefined'||window.innerWidth>680))chantState.tipOpen=true;
chantState.phase='idle';
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar)).then(function(){
if(state.instrumentMode){
setTimeout(function(){
syncAllDocksVisibility();
var firstEl=els.psalmSection.querySelector('[data-od-step="' + chantState.stepIdx + '"]');
scrollLineIntoComfortZone(firstEl,true);
},70);
}
});
}else if(act==='toggle-pointing'){
state.showPointing=!state.showPointing;
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}else if(act==='toggle-music'){
state.showMusic=!state.showMusic;
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}else if(act==='toggle-antiphon'){
state.showAntiphon=!state.showAntiphon;
persistPrefs();
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}else if(act==='play-antiphon-inline'){
if(isAntiphonLocked())return;
warmupPianoOnce();
toggleDockAntiphon();
}else if(act==='psalm-full-api'){
state.forceFullChapter=true;
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}else if(act==='psalm-salterio-back'||act==='retry-psalm'){
if(act==='psalm-salterio-back')state.forceFullChapter=false;
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}
});
root.addEventListener('input',function(ev){
var target=ev.target;
var attr=target&&typeof target.getAttribute==='function'?target.getAttribute('data-od'):null;
if(attr==='picker-search'){
state.pickerQuery=target.value||'';
scheduleDebouncedSearch('picker',renderPsalmPickerBody,45);
}else if(attr==='hymn-search'){
state.hymnSearch=target.value||'';
var clearBtn=els.hymnSection&&els.hymnSection.querySelector('[data-od-hymn="clear-hymn-search"]');
if(clearBtn)clearBtn.hidden=!state.hymnSearch;
if(state.hymnSearch&&!state.calendarExtrasLoaded){
ensureCalendarExtrasLoaded().then(function(){
if(state.hymnSearch)renderHymnSearchResults();
});
}else{
scheduleDebouncedSearch('hymn',renderHymnSearchResults,45);
}
}else if(attr==='prayer-search'){
state.prayerSearch=target.value||'';
scheduleDebouncedSearch('prayer',renderPrayerPickerList,45);
}
});
root.addEventListener('keydown',function(ev){
var target=ev.target;
var attr=target&&typeof target.getAttribute==='function'?target.getAttribute('data-od'):null;
if(ev.key==='Enter'&&attr==='hymn-search'){
clearDebouncedSearch('hymn');
renderHymnSearchResults();
var firstHymn=els.hymnSection&&els.hymnSection.querySelector('[data-od="hymn-search-results"] [data-od-hymn-pick]');
if(firstHymn){
ev.preventDefault();
firstHymn.click();
}
return;
}
if(ev.key==='Enter'&&attr==='picker-search'){
clearDebouncedSearch('picker');
renderPsalmPickerBody();
var firstPick=els.pickerLayer&&els.pickerLayer.querySelector('[data-sl-pick]');
if(firstPick){
ev.preventDefault();
selectPsalmSlug(firstPick.getAttribute('data-sl-pick'));
}
}
});
root.addEventListener('change',function(ev){
var target=ev.target;
var attr=target&&typeof target.getAttribute==='function'?target.getAttribute('data-od'):null;
if(attr==='date-input'&&target.value){
state.date=parseISODateLocal(target.value);
state.autoFollowDate=(formatDateISO(state.date)===formatDateISO(new Date()));
state.hasExplicitUrlParams=false;
resetDailyState();
renderAll();
}else if(attr==='cat-day-select'){
state.catechismDayOverride=Number(target.value)||1;
state.catechismOpen=true;
renderDevotionalReadings();
}else if(attr==='prayer-cat'){
state.prayerCategory=target.value||'';
renderPrayerPickerList();
}else if(attr==='auto-psalm'){
state.autoOpenPsalm=Boolean(target.checked);
persistPrefs();
}else if(attr==='auto-readings'){
state.autoOpenReadings=Boolean(target.checked);
persistPrefs();
}else if(attr==='psalm-select'){
selectPsalmSlug(target.value||null);
}else if(attr==='tone-select'){
state.selectedModeOverride=target.value||null;
chantState.toneMeasures=null;
chantState.toneSvgHtml='';
chantState.toneSvgModeKey=null;
chantState.stepIdx=0;
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
}else if(attr==='trans-select'&&TRANSLATIONS[target.value]){
state.translation=target.value;
persistPrefs();
updateFooterTrans();
if(state.settingsOpen)renderSettingsDrawer();
ensureDevotionalDataLoaded(isEnglishTranslation(state.translation)).then(function(){
renderDevotionalReadings();
}).catch(function(){});
if(state.calendar){
var trLect=resolveDailyLectionary(state.date,state.calendar);
var trPs=resolveDailyPsalms(state.date,state.office,state.calendar);
renderChurchYear(true);
renderDailySummary(trLect,trPs);
renderReadingsSection(trLect);
renderPsalmSection(trPs);
renderDevotionalReadings();
}
}
});
if(typeof IntersectionObserver!=='undefined'){
if(els.psalmSection){
var psalmObs=new IntersectionObserver(function(entries){
if(entries&&entries[0]){
chantState.psalmInView=Boolean(state.psalmOpen&&(entries[0].isIntersecting||checkPsalmInViewport()));
syncAllDocksVisibility();
}
},{threshold:[0,0.04]});
psalmObs.observe(els.psalmSection);
}
if(els.hymnSection){
var hymnObs=new IntersectionObserver(function(entries){
if(entries&&entries[0]){
hmState.hymnInView=Boolean(state.hymnOpen&&(entries[0].isIntersecting||checkHymnInViewport()));
syncAllDocksVisibility();
}
},{threshold:[0,0.04]});
hymnObs.observe(els.hymnSection);
}
}
var scrollTicking=false;
window.addEventListener('scroll',function(){
if((!state.instrumentMode&&!state.hymnSingMode)||scrollTicking)return;
scrollTicking=true;
setTimeout(function(){
scrollTicking=false;
var pView=checkPsalmInViewport();
var hView=checkHymnInViewport();
if(pView!==chantState.psalmInView||hView!==hmState.hymnInView){
chantState.psalmInView=pView;
hmState.hymnInView=hView;
syncAllDocksVisibility();
}
},90);
},{passive:true});
var resizeTimer=null;
var lastScoreViewportWidth=(typeof window!=='undefined'&&isFinite(window.innerWidth))?window.innerWidth:0;
window.addEventListener('resize',function(){
var curW=(typeof window!=='undefined'&&isFinite(window.innerWidth))?window.innerWidth:0;
if(Math.abs(curW - lastScoreViewportWidth)<24)return;
lastScoreViewportWidth=curW;
if(!state.psalmOpen||!state.showMusic||!verovioState.tk)return;
clearTimeout(resizeTimer);
resizeTimer=setTimeout(function(){
if(!state.calendar||!state.psalmOpen||!state.showMusic)return;
if(isAnyScorePlaying())return;
renderPsalmSection(resolveDailyPsalms(state.date,state.office,state.calendar));
},350);
});
function applyExternalAdventColor(nextMode){
var norm=nextMode==='blue'?'blue':'purple';
if(norm===activeAdventColor)return;
syncAdventColorMaps(norm);
root.setAttribute('data-lsb-advent-blue',norm==='blue'?'true':'false');
if(state&&state.calendar&&state.churchYear){
renderChurchYear(true);
}
}
syncAdventColorMaps(readExternalAdventColor());
root.setAttribute('data-lsb-advent-blue',activeAdventColor==='blue'?'true':'false');
if(typeof window!=='undefined'&&typeof window.addEventListener==='function'){
window.addEventListener('lsb:advent-color-change',function(ev){
var d=ev&&ev.detail;
if(!d)return;
var next=(d.adventBlue===true||d.adventColor==='blue')?'blue':'purple';
applyExternalAdventColor(next);
});
window.addEventListener('storage',function(ev){
if(ev&&(ev.key==='lsb_advent_color_v1'||ev.key==='cl_prefs_v2')){
applyExternalAdventColor(readExternalAdventColor());
}
});
}
function runInitialBoot(){
return loadCoreData().then(function(){
syncAdventColorMaps(readExternalAdventColor());
root.setAttribute('data-lsb-advent-blue',activeAdventColor==='blue'?'true':'false');
return renderAll();
}).then(function(){
scheduleIdleHydration();
setTimeout(prefetchTodayReadings,750);
}).catch(function(err){
root.removeAttribute('data-od-init');
root.innerHTML='<div class="od-error-box"><p>Error al inicializar Oraci\u00f3n Diaria: ' + escapeHtml(err&&err.message?err.message:err)+ '</p><button type="button" class="od-pill-btn" data-od-boot="retry">Reintentar</button></div>';
});
}
root.__odRetryBoot=function(){
if(!els.dailySummary||!root.contains(els.dailySummary)){
root.innerHTML=
'<section class="od-cy-card" data-od="church-year" aria-label="L\u00ednea de tiempo del A\u00f1o Lit\u00fargico"></section>' +
'<div class="od-settings-drawer" data-od="settings-drawer" hidden></div>' +
'<section class="od-commem-card" data-od="commemoration-section" aria-label="Conmemoraci\u00f3n del d\u00eda" hidden></section>' +
'<header class="od-header">' +
'<div class="od-daily-summary" data-od="daily-summary" aria-label="Resumen de lecturas del d\u00eda"></div>' +
'</header>' +
'<div data-od="liturgy-top"></div>' +
'<section class="od-psalm-card" data-od="psalm-section" aria-label="Salmo del d\u00eda"></section>' +
'<section class="od-readings-section" data-od="readings-section" aria-label="Lecturas"></section>' +
'<section class="od-devotional-readings" data-od="devotional-readings" aria-label="Lecturas devocionales opcionales"></section>' +
'<section class="od-hymn-card" data-od="hymn-section" aria-label="Himno del d\u00eda"></section>' +
'<div data-od="liturgy-bottom"></div>' +
'<footer class="od-footer-meta">Orden de Oraci\u00f3n Diaria, Leccionario Diario y Salterio del <i>Himnario Luterano</i> \u00b7 Texto b\u00edblico <span data-od="footer-trans"></span><span data-od="footer-links"></span></footer>' +
'<div class="od-chant-dock" data-od="chant-dock" aria-live="polite"></div>' +
'<aside class="od-hymn-dock" data-od="hymn-dock" aria-label="Reproductor de Himno del D\u00eda"></aside>' +
'<div class="sl-picker-layer" data-od="picker-layer" hidden></div>' +
'<div class="hm-modal-backdrop" data-od="hm-range-modal" hidden></div>' +
'<div class="od-toast" data-od="toast" role="status" aria-live="polite" hidden></div>' +
'<div class="od-sr-only" data-od="live-announcer" aria-live="polite"></div>';
els.dailySummary=root.querySelector('[data-od="daily-summary"]');
els.churchYear=root.querySelector('[data-od="church-year"]');
els.settingsDrawer=root.querySelector('[data-od="settings-drawer"]');
els.commemSection=root.querySelector('[data-od="commemoration-section"]');
els.footerTrans=root.querySelector('[data-od="footer-trans"]');
els.footerLinks=root.querySelector('[data-od="footer-links"]');
els.liturgyTop=root.querySelector('[data-od="liturgy-top"]');
els.psalmSection=root.querySelector('[data-od="psalm-section"]');
els.readingsSec=root.querySelector('[data-od="readings-section"]');
els.devotionalReadings=root.querySelector('[data-od="devotional-readings"]');
els.hymnSection=root.querySelector('[data-od="hymn-section"]');
els.liturgyBottom=root.querySelector('[data-od="liturgy-bottom"]');
els.chantDock=root.querySelector('[data-od="chant-dock"]');
els.hymnDock=root.querySelector('[data-od="hymn-dock"]');
els.pickerLayer=root.querySelector('[data-od="picker-layer"]');
els.hmRangeModal=root.querySelector('[data-od="hm-range-modal"]');
els.toast=root.querySelector('[data-od="toast"]');
els.liveAnnouncer=root.querySelector('[data-od="live-announcer"]');
hmState.dockBuilt=false;
Object.keys(renderKeys).forEach(function(rk){renderKeys[rk]=null;});
updateFooterTrans();
}
return runInitialBoot();
};
root.setAttribute('data-od-bound','1');
await runInitialBoot();
}
function boot(){
var root=document.getElementById('oracion-diaria-app');
if(root)initApp(root);
}
if(typeof module!=='undefined'&&module.exports){
module.exports={
computeEaster:computeEaster,
getAdvent1:getAdvent1,
diffDays:diffDays,
resolveDailyLectionary:resolveDailyLectionary,
resolveDailySeason:resolveDailySeason,
resolveDailyPsalms:resolveDailyPsalms,
getChurchYearInfo:getChurchYearInfo,
buildChurchYearTimeline:buildChurchYearTimeline,
getSurroundingSundays:getSurroundingSundays,
getChurchYearBannerInfo:getChurchYearBannerInfo,
resolveTodayCommemoration:resolveTodayCommemoration,
normalizeRefForApi:normalizeRefForApi,
parseQueryForBolls:parseQueryForBolls,
TRANSLATIONS:TRANSLATIONS,
isEnglishTranslation:isEnglishTranslation,
resolvePsalmSlug:resolvePsalmSlug,
formatPointed:formatPointed,
splitPointedHalfVerse:splitPointedHalfVerse,
expandHymnLibrary:expandHymnLibrary,
extractAudioUrlFromSqsJson:extractAudioUrlFromSqsJson,
extractRefSlices:extractRefSlices,
suggestDailyHymns:suggestDailyHymns,
searchHymns:searchHymns,
getCatechismDayIndex:getCatechismDayIndex,
getConcordDayOfYear:getConcordDayOfYear,
expandPrayerLibrary:expandPrayerLibrary,
searchPrayers:searchPrayers
};
return;
}
if(document.readyState==='loading'){
document.addEventListener('DOMContentLoaded',boot);
}else{
boot();
}
if(typeof window!=='undefined'&&window.addEventListener){
window.addEventListener('load',boot);
window.addEventListener('mercury:load',boot);
}
})();