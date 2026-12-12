// ==UserScript==
// @name         Torn_Bookie_Shortlist
// @namespace    https://github.com/ShavedW00kie/
// @version      1.0.8
// @description  Two-outcome Bookie profit plans, match-list indicators, local performance journal and optional external odds.
// @author       ShavedW00kie (Torn: ThaWookie [2954173] )
// @license      BSD-3-Clause
// @match        https://www.torn.com/page.php*
// @run-at       document-start
// @noframes
// @grant        GM_info
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_deleteValue
// @grant        GM_setClipboard
// @grant        GM_xmlhttpRequest
// @grant        GM.getValue
// @grant        GM.setValue
// @grant        GM.deleteValue
// @grant        GM.setClipboard
// @grant        GM.xmlHttpRequest
// @grant        unsafeWindow
// @connect      api.the-odds-api.com
// ==/UserScript==

(function (nativeInfo) {
'use strict';
if (window.top !== window.self || location.hostname !== 'www.torn.com' || location.pathname !== '/page.php' || new URLSearchParams(location.search).get('sid') !== 'bookie') return;
const VERSION = '1.0.8';
const GM_info = {...(nativeInfo || {}), script: {...(nativeInfo?.script || {}), name: 'Torn_Bookie_Shortlist', version: VERSION}};
const MyDebug = initializeModularDebugger(GM_info.script.name);
/*
Install: replace the previous script in Tampermonkey or TornPDA, save, reload
https://www.torn.com/page.php?sid=bookie. The draggable ticket opens settings.

v1.0.8: native TornPDA settings and journal, batched writes, session-only
mobile keys, active-page capture, cached market analysis, on-demand details
and cancelable external checks. No authenticated Torn API calls.

v1.0.7: body-driven startup does not wait for DOMContentLoaded. The interface
mounts before storage reads, and diagnostics remain reachable on failures.
Details open outside native fixed-height rows in an isolated scrollable dialog.
Automatic favorite protection maximizes favorite payout subject to at least
10% net on BOTH team wins when feasible; otherwise it seeks a nonnegative
opponent result with positive favorite net. If impossible, a balanced LOSING
COMPARISON is shown, never advertised as protected. This is a constrained
odds calculation, not an independently validated statistical prediction.

v1.0.6: two-outcome winner markets are the default. Draw wagering is removed.
Old odds thresholds are retained as an optional advanced filter, disabled by
default on upgrade. Equal-odds opponents are supported. Indicators use the
SMALLEST team-win net / total stake, never a win probability: yellow >= 5%,
green >= 2%, orange > 0%. Other states are labeled separately. Three-way
comparisons are opt-in and never receive a positive listing indicator.

Coverage is PARTIAL. This script reads loaded DOM and passively observes native
Bookie responses. It does not fetch, open or bet on Torn events automatically.
Unseen cards say Open to analyze. Cached prices survive collapse for 5 minutes;
unrelated DOM changes do not renew them. Only explicitly labeled, complete
2-Way Full event and 3-Way Ordinary time winner markets are accepted. Races,
outrights, handicaps and ambiguous or unknown market scopes are excluded.

New wagers only. Existing bets are NOT included in plans or the $1b budget cap.
Net = winning payout minus ALL stakes. Whole-dollar payout estimates round
down using exact decimal arithmetic. Positive two-win net requires favorable
prices; two outcomes alone do not create profit. Ties in Torn two-way markets
push/refund, giving zero net, not the displayed winning profit. An uncovered
three-way draw loses the entire plan. Verify accepted odds on BOTH wagers;
prices can move and betting can be suspended. Nothing fills or submits bets.

The optional local journal records paper snapshots, never assumes a real bet
was placed, and keeps manually reported actual totals separate. Results are
entered by the user after the scheduled start. There is no automatic result
feed or proof of long-term edge. It keeps up to 200 records; export for longer
history. A repeated event/market is not counted again on rerender or reload.

External odds are optional context, not an independent guarantee. Manual scans
query only loaded/selected sport families, with a default 5-competition cap,
one h2h market and one region. Catalog tests cost no odds credits. Cached odds
last 5 minutes, catalog 24 hours. Strict sport/name/time/outcome matching rejects
ambiguous, stale or incompatible quotes. League/settlement equivalence remains
unverified. External quotes do not alter stakes or positive-return indicators.

No Torn API key or Torn API calls are required. The optional external key
goes only to api.the-odds-api.com. On TornPDA it stays in session memory.
Supported desktop managers may remember it if requested. Settings and
journal use TornPDA native storage first, then manager or browser storage
when native support is absent. Unread records are protected from overwrite.
No betting history is transmitted. Embedded Donation UI v1.4 and debugger
v1.0.4, with their licenses, are retained below. Live TornPDA validation remains
necessary; automated fixture tests do not reproduce every native layout.
*/
const PREFIX = 'tw-shortlist-v1:', TTL = 5 * 60000, DAY = 86400000;
const HEADING_SELECTOR='.matchName .name p, [class*="matchName___"] .name p, ul.pop-game > li.team .name p';
const CARD_SELECTOR='li.c-pointer, ul.pop-list > li';
const MARKET_NAMES=['2-Way Full event','3-Way Ordinary time'];
const defaults = {min:1.3,max:2.5,dog:4,sex:'both',region:'all',country:'',sports:[],events:[],collapsed:true,x:null,y:null,providerRegion:'eu',inline:true,inlineScope:'all',budget:500000000,splitMode:'protect',favoriteShare:80,planVersion:2,marketScope:'twoWay',oddsFilters:false,indicators:true,trackPaper:false,externalLimit:5};
let cfg = {...defaults}, key = '', root, uiStyle, body, home, settings, resultBox, statusBox, coverageBox, coverageDetails;
let keyStatusBox, providerBox, providerSettingsBox, sportBox, eventBox, filterStatusBox, externalSettings, rememberBox;
let externalButton, stopButton, testButton, gearButton, support;
let planStatusBox, inlineStatusBox, domMarkets=[], expiryTimer=0, expiryAt=0, rankedGroup;
let rosterChanged=true, externalRevision=0;
const inlineViews=new Map(), listingViews=new Map(), cardStates=new Map(), dirtyCards=new Set(), selfRemoved=new WeakSet(), ownClassState=new WeakMap(), planCache=new WeakMap();
let discoverCards=true, journal=[], journalBox, journalStatusBox, journalGroup, journalSignature='', journalPage=0;
const MAX_RECORDS=200, MAX_MARKETS=600, metrics={discoveries:0,cardReads:0,renders:0};
let busy=false, stopped=false, frame=0, catalog=[], quota={}, providerStatus='External: not checked.', keyStatus='No key saved.', lastRender='';
let externalScanCursor=0, externalScanGroup='';
let externalLoaded=false, scanComplete=false, lastCaptureSummary='', lastExternalRequestAt=0;
const fields={}, events=new Map(), external=new Map(), metadata=new Map(), cache=new Map(), cardSignatures=new WeakMap(), seenIDs=new Set();
let visibleCards=0, expandedCards=0, captureDiagnostics={};
const norm=s=>String(s??'').normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase().replace(/[^a-z0-9]+/g,' ').trim();
const txt=n=>(n?.textContent||'').replace(/\s+/g,' ').trim();
const stamp=v=>{const n=Number(v);return Number.isFinite(n)&&n>1e9?(n<1e11?n*1000:n):typeof v==='string'&&/(Z|[+-]\d\d:\d\d)$/.test(v)?Date.parse(v):NaN;};
const log=(event,extra={},level='INFO')=>MyDebug.log({event,...extra},level);
// PDA_storage is a per-script native store for preferences and history.
// Never pass a credential through this adapter or through page storage.
const nativeStore=typeof PDA_storage!=='undefined'&&PDA_storage&&typeof PDA_storage.setMany==='function'&&
 (typeof PDA_storage.getMany==='function'||typeof PDA_storage.loadAll==='function')?PDA_storage:null;
const managerName=String(nativeInfo?.scriptHandler||(typeof GM!=='undefined'&&GM?.info?.scriptHandler)||'');
const onPDA=!!nativeStore||typeof PDA_httpGet==='function'||/pda/i.test(managerName)||!!window.flutter_inappwebview;
const gmRead=typeof GM_getValue==='function'?GM_getValue:typeof GM!=='undefined'&&typeof GM?.getValue==='function'?GM.getValue.bind(GM):null;
const gmWrite=typeof GM_setValue==='function'?GM_setValue:typeof GM!=='undefined'&&typeof GM?.setValue==='function'?GM.setValue.bind(GM):null;
const canRemember=!onPDA&&!!gmRead&&!!gmWrite&&/^(?:Tampermonkey|Violentmonkey|Greasemonkey|FireMonkey)\b/i.test(managerName);
const dataKeys=['settings','journal'],migrateKeys=new Set(),backends=new Map(),pendingWrites=new Map();
let writeActive=false,writeQueued=false,storageBox,storageAlert,keyState='unread';
function storageWarning(reason){
 if(!storageAlert)return;
 storageAlert.hidden=false;
 text(storageAlert,reason==='QuotaExceeded'?'TornPDA storage is full. Changes are in memory only. Increase the script storage limit, then save again.':
 'Storage unavailable. Affected changes are in memory only. Export any new journal entries before reloading.');
}
function validSaved(k,value){
 if(typeof value==='string')value=JSON.parse(value);
 if(k==='journal'? !Array.isArray(value):!value||typeof value!=='object'||Array.isArray(value))throw new Error('Unexpected saved format');
 return value;
}
async function readLegacy(k){
 const name=PREFIX+k;
 if(gmRead){
  const value=await boundedRead(gmRead(name,null));
  if(value!=null)return value;
 }
 let raw;
 try{raw=localStorage.getItem(name);}catch(error){
  if(nativeStore||gmRead&&gmWrite)return null;
  throw error;
 }
 return raw==null?null:JSON.parse(raw.startsWith('GMV2_')?raw.slice(5):raw);
}
async function loadPreferences(){
 const data={settings:{},journal:[]};
 let batch=null;
 if(nativeStore){
  try{
   batch=await boundedRead(typeof nativeStore.getMany==='function'?nativeStore.getMany(dataKeys.map(k=>PREFIX+k)):nativeStore.loadAll());
   if(!batch||typeof batch!=='object'||Array.isArray(batch))throw new Error('Invalid storage response');
  }catch(_){
   // The store may contain newer history. Never overwrite it with defaults.
   for(const k of dataKeys)readState.set(k,'failed');
   log('Native storage read unavailable',{},'WARN');return data;
  }
 }
 await Promise.all(dataKeys.map(async k=>{
  const source=nativeStore?'TornPDA native':gmRead&&gmWrite?'Userscript manager':'Browser';
  backends.set(k,source);
  try{
   const fromNative=batch?.[PREFIX+k];
   const value=fromNative??await readLegacy(k);
   if(value!=null){
    data[k]=validSaved(k,value);
    if(nativeStore&&fromNative==null)migrateKeys.add(k);
   }
   readState.set(k,'ok');
  }catch(_){readState.set(k,'failed');log('Storage read unavailable',{item:k,source},'WARN');}
 }));
 return data;
}
async function loadSavedKey(){
 if(!canRemember)return '';
 try{
  const value=await boundedRead(gmRead(PREFIX+'key','')),saved=typeof value==='string'?value.trim():'';
  readState.set('key','ok');keyState=saved?'saved':'empty';return saved;
 }
 catch(_){readState.set('key','failed');return '';}
}
async function storeKey(value){
 if(value&&!canRemember)return false;
 try{
  if(canRemember){
   if(value&&keyState==='saved'||!value&&keyState==='empty')return true;
   await boundedRead(gmWrite(PREFIX+'key',value));keyState=value?'saved':'empty';
  }
  else if(!value&&onPDA){
   // Only when Forget is tapped, clear any key left by a pre-native version.
   if(typeof GM_deleteValue==='function')await boundedRead(GM_deleteValue(PREFIX+'key'));
   else if(typeof GM!=='undefined'&&typeof GM?.deleteValue==='function')await boundedRead(GM.deleteValue(PREFIX+'key'));
   localStorage.removeItem(PREFIX+'key');
  }
  return true;
 }catch(_){log('Key storage unavailable',{},'WARN');return false;}
}
function enqueueSave(k){
 if(!ready||readState.get(k)==='failed')return Promise.resolve(false);
 // A burst of edits shares one snapshot and one result per key. Older writes
 // finish before the next batch can reach the same storage backend.
 const queued=pendingWrites.get(k);if(queued)return queued.promise;
 let resolve;const promise=new Promise(done=>{resolve=done;});
 pendingWrites.set(k,{promise,resolve});
 if(!writeActive&&!writeQueued){writeQueued=true;Promise.resolve().then(flushWrites);}
 return promise;
}
async function flushWrites(){
 writeQueued=false;if(writeActive||!pendingWrites.size)return;
 writeActive=true;
 const entries=[...pendingWrites];pendingWrites.clear();
 const finish=(k,task,ok,reason)=>{
  if(!ok){storageWarning(reason);log('Storage write failed',{item:k,source:backends.get(k),reason},'WARN');}
  task.resolve(ok);
 };
 try{
  const batch={};
  for(const [k] of entries)batch[PREFIX+k]=JSON.parse(JSON.stringify(k==='settings'?cfg:journal));
  if(nativeStore){
   await boundedRead(nativeStore.setMany(batch));
   for(const [k,t] of entries)finish(k,t,true);
  }else{
   await Promise.all(entries.map(async([k,t])=>{
    const name=PREFIX+k;
    try{
     if(backends.get(k)==='Userscript manager')await boundedRead(gmWrite(name,batch[name]));
     else localStorage.setItem(name,JSON.stringify(batch[name]));
     finish(k,t,true);
    }catch(error){finish(k,t,false,error?.code==='QuotaExceeded'?'QuotaExceeded':'Unavailable');}
   }));
  }
 }catch(error){
  const reason=error?.code==='QuotaExceeded'?'QuotaExceeded':'Unavailable';
  for(const [k,t]of entries)finish(k,t,false,reason);
 }finally{
  writeActive=false;if(pendingWrites.size)void flushWrites();
 }
}
function savePrefs(){return enqueueSave('settings');}
function saveJournal(){return enqueueSave('journal');}
function el(tag,text,cls){const n=document.createElement(tag);if(text!==undefined)n.textContent=text;if(cls)n.className=cls;return n;}
function button(label,fn){const b=el('button',label);b.type='button';b.addEventListener('click',fn);return b;}
function text(n,s){if(n&&n.textContent!==s)n.textContent=s;}
function note(s){if(statusBox){text(statusBox,s);statusBox.hidden=!s;}}
function route(hash){const m=String(hash).match(/^#\/([a-z0-9-]+)\/(\d+)\/?$/i);return m?{sport:m[1],id:m[2]}:null;}
function validMarket(e){
 if(!e||!/^\d+$/.test(e.id)||!e.sport||!Number.isFinite(e.start)||!Array.isArray(e.participants)||e.participants.length!==2||!Array.isArray(e.outcomes))return false;
 if(!MARKET_NAMES.includes(e.market))return false;
 const names=e.outcomes.map(o=>norm(o.name));
 if(names.length!==(e.market.startsWith('3')?3:2)||new Set(names).size!==names.length)return false;
 if(e.participants.some(p=>!norm(p)||!names.includes(norm(p)))||new Set(e.participants.map(norm)).size!==2)return false;
 if(names.length===3&&!names.includes('draw')||e.participants.some(p=>norm(p)==='draw')||names.length===2&&names.includes('draw'))return false;
 return e.outcomes.every(o=>o.name&&Number.isFinite(o.odds)&&o.odds>1&&o.odds<=1e6&&!o.suspended);
}
function gender(e){const s=norm(e.competition+' '+e.name);if(/\b(women|womens|female|ladies|wnba|wta)\b/.test(s))return 'women';if(/\b(men|mens|male|atp)\b/.test(s))return 'men';return 'unknown';}
const eligibility=new WeakMap(),quoteKeys=new WeakMap(),assessments=new WeakMap();
function qualifying(e,now=Date.now()){
 if(!e||!Number.isFinite(e.at)||!Number.isFinite(e.start)||e.start<=now||e.start>now+DAY||now-e.at>TTL||e.at>now+30000)return null;
 const cached=eligibility.get(e);
 if(cached?.settings===cfg)return cached.value;
 const value=filterQuote(e);
 eligibility.set(e,{settings:cfg,value});return value;
}
function filterQuote(e){
 if(cfg.marketScope!=='all'&&e?.market!=='2-Way Full event')return null;
 if(!validMarket(e))return null;
 if(cfg.sports.length&&!cfg.sports.includes(e.sport))return null;
 if(cfg.events.length&&!cfg.events.includes(e.id))return null;
 if(cfg.sex!=='both'&&gender(e)!==cfg.sex)return null;
 if(cfg.region!=='all'&&(!e.country||(cfg.region==='international'?e.country==='US':e.country!==(cfg.region==='us'?'US':cfg.country))))return null;
 const teams=e.outcomes.filter(o=>e.participants.some(p=>norm(p)===norm(o.name))).sort((a,b)=>a.odds-b.odds);
 if(teams.length!==2)return null;
 if(cfg.oddsFilters&&(teams[0].odds<cfg.min||teams[0].odds>cfg.max||teams[1].odds<cfg.dog||e.outcomes.some(o=>o.odds<teams[0].odds)))return null;
 return {e,favorite:teams[0],underdog:teams[1],p:(1/teams[0].odds)/e.outcomes.reduce((s,o)=>s+1/o.odds,0)};
}
function worstNet(p){return p.drawNet===null?p.minimumNet:Math.min(p.minimumNet,p.drawNet);}
function getPlan(q){
 if(!q)return null;
 const prior=planCache.get(q.e);
 if(prior&&prior.budget===cfg.budget&&prior.mode===cfg.splitMode&&prior.share===cfg.favoriteShare)return prior;
 const plan=stakePlan(q);if(plan)planCache.set(q.e,plan);return plan;
}
function rankings(now=Date.now()){
 const best=new Map();for(const e of events.values()){
  const q=qualifying(e,now),p=getPlan(q);if(!q||!p)continue;
  q.roi=worstNet(p)/p.budget;q.favoriteROI=p.favoriteNet/p.budget;const prior=best.get(e.id);
  if(!prior||q.roi>prior.roi)best.set(e.id,q);
 }
 return [...best.values()].sort((a,b)=>b.roi-a.roi||b.favoriteROI-a.favoriteROI||a.e.start-b.e.start||a.e.id.localeCompare(b.e.id)).slice(0,5);
}
function decimalRatio(value){
 const s=String(value);if(!/^\d+(?:\.\d+)?$/.test(s))return null;
 const [whole,part='']=s.split('.');return {n:BigInt(whole+part),d:10n**BigInt(part.length)};
}

function stakePlan(q,budget=cfg.budget,mode=cfg.splitMode,share=cfg.favoriteShare){
 if(!q||!Number.isSafeInteger(budget)||budget<2||budget>1000000000||!['balanced','custom','protect'].includes(mode))return null;
 const f=decimalRatio(q.favorite.odds),d=decimalRatio(q.underdog.odds),total=BigInt(budget);
 if(!f||!d||f.n<=f.d||d.n<=d.d)return null;
 const draw=q.e.outcomes.find(o=>norm(o.name)==='draw');
 const evaluate=a=>{const b=total-a;if(a<1n||b<1n)return null;
  const fp=a*f.n/f.d,dp=b*d.n/d.d,fn=fp-total,dn=dp-total;
  return {a,b,fp,dp,fn,dn,min:fn<dn?fn:dn};};
 let best;
 if(mode==='balanced'||mode==='protect'){
  const a=total*d.n*f.d/(f.n*d.d+d.n*f.d);
  for(const candidate of [a,a+1n]){const r=evaluate(candidate);if(r&&(!best||r.min>best.min))best=r;}
 }else{
  if(!Number.isFinite(share)||share<=50||share>=100)return null;
  best=evaluate((total*BigInt(Math.round(share*100))+5000n)/10000n);
 }
 if(!best)return null;
 let protection=mode==='protect'?'unavailable':'balanced',opponentFloor=null;
 if(mode==='protect'){
  const equal=f.n*d.d===d.n*f.d;
  if(equal){protection=best.min>=0n?'equal':'unavailable';}
  else{
   // Smallest whole-dollar opponent stake meeting the required TOTAL payout.
   // The remainder maximizes the favorite payout under that constraint.
   const cover=net=>{const payout=total+net,b=(payout*d.d+d.n-1n)/d.n;return evaluate(total-b);};
   const target=(total+9n)/10n,ten=cover(target),zero=cover(0n);
   if(ten&&ten.fn>=target&&ten.dn>=target&&ten.a>=ten.b){best=ten;protection='target10';opponentFloor=.10;}
   else if(zero&&zero.fn>0n&&zero.dn>=0n&&zero.a>=zero.b){best=zero;protection='breakeven';opponentFloor=0;}
  }
 }
 return {budget,mode,share,protection,opponentFloor,drawCovered:false,favoriteStake:Number(best.a),underdogStake:Number(best.b),favoritePayout:Number(best.fp),underdogPayout:Number(best.dp),favoriteNet:Number(best.fn),underdogNet:Number(best.dn),minimumNet:Number(best.min),drawStake:draw?0:null,drawPayout:draw?0:null,drawNet:draw?-budget:null};
}
function money(value,compact=false,signed=false){
 const n=Math.abs(value),sign=value<0?'−':signed&&value>0?'+':'';
 if(!compact)return sign+'$'+n.toLocaleString('en-US');
 const unit=n>=1e9?[1e9,'b']:n>=1e6?[1e6,'m']:n>=1e3?[1e3,'k']:[1,''];
 const valueText=unit[0]===1?String(n):(n/unit[0]).toFixed(2).replace(/\.?0+$/,'');
 return (Number(valueText)*unit[0]!==n?'≈':'')+sign+'$'+valueText+unit[1];
}
function percent(r){return (Math.abs(r)<0.0001&&r!==0?(r>0?'+<0.01':'−<0.01'):(r>0?'+':'')+(r*100).toFixed(2))+'%';}
function planMethod(p){
 if(p.protection==='unavailable'&&p.minimumNet===0)return 'Break-even comparison. Neither win has a loss, but one or both return only your stake.';
 if(p.mode!=='protect')return p.mode==='balanced'?'Balanced team-win returns.':'Legacy custom split: '+p.share+'% on the odds favorite.';
 if(p.protection==='target10')return 'Automatic favorite focus: maximize favorite payout while keeping at least 10% net on either team win.';
 if(p.protection==='breakeven')return '10% on both wins is unavailable. Automatic break-even cover: maximize favorite payout while covering the total stake on an opponent win.';
 if(p.protection==='equal')return 'Equal odds: no odds favorite. Balanced returns are used.';
 return 'No protected split at these odds. These stakes are a balanced loss comparison, not a profitable suggestion.';
}
function planCondition(p){
 if(p.minimumNet===0)return 'At least one team result only breaks even.';
 if(p.mode==='protect'&&p.protection==='unavailable')return 'No protected split: changing the split or lowering filters cannot make both team-win results nonnegative at these prices.';
 if(p.minimumNet>0)return p.drawNet===null?'Positive net if either team wins. A tie/push refunds both stakes (zero net).':'Positive net if either team wins; a draw loses both stakes.';
 return p.mode==='balanced'?'These odds cannot produce profit on both team wins.':'This split loses money on at least one team win.';
}
function assessment(q,p=getPlan(q)){
 if(!p)return {tier:'unknown',label:'Open to analyze'};
 if(!assessments.has(p))assessments.set(p,describePlan(p));
 return assessments.get(p);
}
function describePlan(p){
 if(!p)return {tier:'unknown',label:'Open to analyze'};
 if(p.drawNet!==null)return {tier:'draw',label:'Draw risk',detail:'Three-way market: a draw loses '+money(p.budget)+'. Not an all-outcome profit.'};
 const roi=p.minimumNet/p.budget,tier=roi>=0.05?'yellow':roi>=0.02?'green':roi>0?'orange':roi===0?'even':'loss';
 if(p.mode==='protect'&&p.protection==='breakeven')return {tier:'cover',roi,label:'Cover · F '+percent(p.favoriteNet/p.budget),detail:`Favorite net ${money(p.favoriteNet,false,true)}; opponent net ${money(p.underdogNet,false,true)}. 10% on both wins is unavailable. Lowest net ${money(p.minimumNet,false,true)}; both stakes refunded gives zero. Verify accepted odds.`};
 return {tier,roi,label:(p.protection==='unavailable'&&p.minimumNet<0?'Skip ':'')+percent(roi),detail:`Lowest team-win net ${money(p.minimumNet,false,true)} (${percent(roi)}) on ${money(p.budget)} total. ${planCondition(p)} Verify both accepted odds.`};
}
function quoteSignature(e){const prior=quoteKeys.get(e);if(prior)return prior;const sig=JSON.stringify([e.id,e.sport,e.start,e.market,e.participants.map(norm).sort(),e.outcomes.map(o=>[norm(o.name),o.odds,!!o.suspended]).sort((a,b)=>a[0].localeCompare(b[0]))]);quoteKeys.set(e,sig);return sig;}
function dropInline(view){
 for(const n of view.nodes){selfRemoved.add(n);n.remove();}
 for(const n of view.targets){n.classList.remove('twsl-inline-target');ownClassState.set(n,n.className);}
}
function buildPlanContent({event:e,plan,q}){
 const match=externalMatch(e);
  const content=el('div');
  content.append(el('p',`New wagers only. Existing bets are not included. Total: ${money(plan.budget)}.`));
  content.append(el('p',planMethod(plan)));
  const lines=[[q.favorite.name,plan.favoriteStake,plan.favoritePayout,plan.favoriteNet]];

  lines.push([q.underdog.name,plan.underdogStake,plan.underdogPayout,plan.underdogNet]);
  for(const [name,stake,payout,net]of lines){
   const line=el('p');line.append(el('strong',name+': '),el('span',`Bet ${money(stake)}`,'twsl-stake'),document.createTextNode(` · payout ${money(payout)} · `),el('span',`net ${money(net,false,true)}`,net>0?'twsl-profit':net<0?'twsl-loss':'twsl-even'));content.append(line);
  }
  if(plan.drawNet!==null&&!plan.drawCovered)content.append(el('p',`Draw: ${money(plan.drawNet)} net. No draw wager in this plan.`,'twsl-loss'));
  content.append(el('p',planCondition(plan)),el('p','Net subtracts all wagers in this plan. Inline amounts are rounded for display; exact stakes are above. Estimates use the displayed decimal odds, with payouts rounded down to whole dollars.'));
  content.append(el('p',`${(q.p*100).toFixed(1)}% Torn implied favorite estimate, not a measured win rate. Observed ${new Date(e.at).toLocaleTimeString()}.`));
  if(match){for(const row of match.rows)content.append(el('p',`${row.book}: ${row.outcomes.map(o=>o.name+' x'+o.price.toFixed(2)).join(' / ')}`,'twsl-inline-external'));content.append(el('p','External league and settlement equivalence are unverified. These quotes do not change the stake split.'));}
  else content.append(el('p',unmatchedLabel(),'twsl-inline-external'));
  const paper=button(journal.some(r=>r.id===journalID(e))?'Paper plan saved':'Save paper plan',async()=>{
   const current=events.get(journalID(e));
   text(paper,current&&current===e?await recordPaper(q,plan):'Plan changed. Recheck the market.');
  });
  paper.className='twsl-paper-save';content.append(paper);return content;
}
function renderInline(now,ranked){
 const keep=new Set();let shown=0;
 for(const item of domMarkets){
  const {e:dom,header,rows,card}=item,k=dom.id+'|'+dom.market,e=events.get(k),q=e&&qualifying(e,now);
  if(!cfg.inline||!header.isConnected||!card.isConnected||card.classList.contains('disabled')||card.getAttribute('aria-disabled')==='true'||!q||!item.valid||quoteSignature(dom)!==quoteSignature(e))continue;
  if(cfg.inlineScope==='top5'&&!ranked.some(x=>x.e.id===e.id&&x.e.market===e.market))continue;
  const plan=getPlan(q);if(!plan)continue;
  const names=rows.map(r=>norm(r.name));if(rows.length!==e.outcomes.length||new Set(names).size!==names.length||e.outcomes.some(o=>!names.includes(norm(o.name))))continue;
  const sig=quoteSignature(e)+'|'+e.at+'|'+plan.budget+'|'+plan.mode+'|'+plan.share;
  const prior=inlineViews.get(header);keep.add(header);shown++;
  if(prior?.signature===sig&&prior.event===e&&prior.nodes.every(n=>n.isConnected)&&prior.targets.every((n,i)=>n===rows[i].target&&n.classList.contains('twsl-inline-target'))&&prior.nodes[0].parentElement===header&&prior.nodes.slice(1).every((n,i)=>n.parentElement===rows[i].target))continue;
  const open=prior?.nodes[0].open||false;if(prior)dropInline(prior);
  const details=el('details',undefined,'twsl-inline-plan');details.dataset.twslOwned='';details.open=open;
  const a=assessment(q,plan);const label=el('summary',`${plan.drawNet===null?(plan.protection==='unavailable'&&plan.minimumNet<0?'No protected split':'Plan'):'Draw not covered'} · ${a.label} · details`);details.append(label);
  details.addEventListener('click',event=>{event.stopPropagation();if(event.target.closest('summary')){event.preventDefault();details.open=true;openPlanDialog(header);}});

  liveAnnotations.add(details);header.append(details);
  const nodes=[details],targets=[];
  for(const row of rows){
   const wrap=el('span',undefined,'twsl-inline-values');wrap.dataset.twslOwned='';
   const isDraw=norm(row.name)==='draw',isFavorite=norm(row.name)===norm(q.favorite.name),stake=isDraw?plan.drawStake:isFavorite?plan.favoriteStake:plan.underdogStake,net=isDraw?plan.drawNet:isFavorite?plan.favoriteNet:plan.underdogNet;
   if(!isDraw||plan.drawCovered){const bet=el('span',`Bet ${money(stake,true)}`,'twsl-stake');bet.title=`New stake: ${money(stake)}. Open Plan for exact amounts.`;bet.setAttribute('aria-label',`${row.name}: new stake ${money(stake)}`);wrap.append(bet);}
   const profit=el('span',`${net<0?'Loss':'Net'} ${money(net,true,true)}`,net>0?'twsl-profit':net<0?'twsl-loss':'twsl-even');profit.title=`Estimated net ${money(net,false,true)} after all stakes`;profit.setAttribute('aria-label',`${row.name}: estimated net ${money(net,false,true)} after all stakes`);wrap.append(profit);
   row.target.classList.add('twsl-inline-target');ownClassState.set(row.target,row.target.className);liveAnnotations.add(wrap);row.target.append(wrap);nodes.push(wrap);targets.push(row.target);
  }
  inlineViews.set(header,{signature:sig,nodes,targets,event:e,plan,q});
 }
 for(const [header,view]of inlineViews)if(!keep.has(header)){dropInline(view);inlineViews.delete(header);}
 let summary=cfg.inline?`${shown} expanded market${shown===1?'':'s'} annotated · ${money(cfg.budget,true)} new total per match`:'Inline plans are off.';
 if(cfg.inline&&!shown&&captureDiagnostics.marketHeaders){
  if(captureDiagnostics.missingIdentity||captureDiagnostics.missingStart||captureDiagnostics.incompleteMarkets||captureDiagnostics.ambiguousMarkets)summary+=' Capture needs review; copy logs in Diagnostics.';
  else if(!expandedCards)summary+=' Open a 2-Way Full event or 3-Way Ordinary time market.';
  else summary+=' No fresh expanded markets meet the saved filters.';
 }
 text(inlineStatusBox,summary);refreshPlanDialog();
}
let planOverlay,planPanel,planContent,planTitle,planClose,planHeader,planFocus,planDialogSignature='';
function closePlanDialog(){
 if(!planOverlay)return;planOverlay.hidden=true;
 const view=inlineViews.get(planHeader);if(view)view.nodes[0].open=false;
 planHeader=null;planDialogSignature='';if(planFocus?.isConnected)planFocus.focus();
}
function ensurePlanDialog(){
 if(planOverlay){if(!planOverlay.isConnected)document.body.append(planOverlay);return;}
 planOverlay=el('div');planOverlay.id='twsl-plan-overlay';planOverlay.hidden=true;planOverlay.dataset.twslOwned='';
 planPanel=el('section');planPanel.id='twsl-plan-dialog';planPanel.setAttribute('role','dialog');planPanel.setAttribute('aria-modal','true');planPanel.setAttribute('aria-labelledby','twsl-plan-title');
 const head=el('div',undefined,'twsl-dialog-bar');planTitle=el('h2');planTitle.id='twsl-plan-title';planClose=button('Close ×',closePlanDialog);planClose.setAttribute('aria-label','Close calculation details');head.append(planTitle,planClose);
 planContent=el('div',undefined,'twsl-dialog-content');planPanel.append(head,planContent);planOverlay.append(planPanel);document.body.append(planOverlay);
 planOverlay.addEventListener('click',event=>{event.stopPropagation();if(event.target===planOverlay)closePlanDialog();});
 planOverlay.addEventListener('keydown',event=>{
  if(event.key==='Escape'){event.preventDefault();event.stopPropagation();closePlanDialog();return;}
  if(event.key!=='Tab')return;const controls=[...planPanel.querySelectorAll('button:not(:disabled),a[href],[tabindex="0"]')].filter(n=>!n.hidden),first=controls[0],last=controls[controls.length-1];
  if(event.shiftKey&&document.activeElement===first){event.preventDefault();last.focus();}
  else if(!event.shiftKey&&document.activeElement===last){event.preventDefault();first.focus();}
 });
}
function refreshPlanDialog(){
 if(!planHeader||!planOverlay||planOverlay.hidden)return;
 const view=inlineViews.get(planHeader);
 if(!view||!planHeader.isConnected){closePlanDialog();return;}
 const signature=view.signature+'|'+externalRevision+'|'+unmatchedLabel()+'|'+journal.some(r=>r.id===journalID(view.event));
 if(signature===planDialogSignature&&planOverlay.isConnected)return;
 ensurePlanDialog();planFocus=view.nodes[0].querySelector('summary');planDialogSignature=signature;text(planTitle,view.event.name);
 const hadContentFocus=planContent.contains(document.activeElement);
 planContent.replaceChildren(...buildPlanContent(view).childNodes);
 if(hadContentFocus)planClose.focus();
}
function openPlanDialog(header){
 const view=inlineViews.get(header);if(!view)return;
 if(!qualifying(view.event)||events.get(journalID(view.event))!==view.event){render();return;}
 ensurePlanDialog();planFocus=view.nodes[0].querySelector('summary');planHeader=header;planDialogSignature='';planOverlay.hidden=false;refreshPlanDialog();planClose.focus();
}

const journalID=e=>e.id+'|'+e.market;
function loadJournal(value){
 if(!Array.isArray(value))return [];
 const unique=new Map();
 for(const r of value.slice(-MAX_RECORDS)){
  if(!r||typeof r.id!=='string'||unique.has(r.id)||!/^\d+\|(2-Way Full event|3-Way Ordinary time)$/.test(r.id)||!Number.isFinite(r.start)||!Number.isFinite(r.at))continue;
  if(!Number.isSafeInteger(r.budget)||r.budget<2||r.budget>1e9||!Array.isArray(r.legs)||r.legs.length!==2)continue;
  if(r.legs.some(l=>!l||typeof l.name!=='string'||l.name.length>160||!Number.isSafeInteger(l.stake)||l.stake<1||!Number.isFinite(l.odds)||l.odds<=1||l.odds>1e6))continue;
  if(r.legs[0].stake+r.legs[1].stake!==r.budget||norm(r.legs[0].name)===norm(r.legs[1].name))continue;
  const legs=r.legs.map(l=>{const ratio=decimalRatio(l.odds);return {name:l.name,odds:l.odds,stake:l.stake,payout:Number(BigInt(l.stake)*ratio.n/ratio.d)};});
  const result=['pending','a','b','refund',...(r.id.endsWith('3-Way Ordinary time')?['draw']:[])].includes(r.result)?r.result:'pending';
  const actual=r.actual&&Number.isSafeInteger(r.actual.stake)&&r.actual.stake>0&&r.actual.stake<=1e9&&Number.isSafeInteger(r.actual.payout)&&r.actual.payout>=0&&r.actual.payout<=1e15?{stake:r.actual.stake,payout:r.actual.payout}:null;
  unique.set(r.id,{id:r.id,name:legs.map(l=>l.name).join(' v '),start:r.start,at:r.at,budget:r.budget,legs,result,actual,version:String(r.version||'unknown').slice(0,20),mode:['custom','protect'].includes(r.mode)?r.mode:'balanced'});
 }return [...unique.values()];
}
function addPaper(q,p){
 const id=journalID(q.e);if(journal.some(r=>r.id===id))return false;
 if(journal.length>=MAX_RECORDS){const i=journal.findIndex(r=>r.result!=='pending');if(i<0)return false;journal.splice(i,1);}
 const legs=[[q.favorite,p.favoriteStake,p.favoritePayout],[q.underdog,p.underdogStake,p.underdogPayout]].map(([o,stake,payout])=>({name:o.name,odds:o.odds,stake,payout}));
 journal.push({id,name:q.e.name,start:q.e.start,at:Date.now(),budget:p.budget,legs,result:'pending',actual:null,version:VERSION,mode:p.mode});return true;
}
async function recordPaper(q,p){
 const current=events.get(journalID(q.e));
 if(!current||!qualifying(current)||quoteSignature(current)!==quoteSignature(q.e)||JSON.stringify(getPlan(qualifying(current)))!==JSON.stringify(p))return 'Plan changed; recheck';
 if(journal.some(r=>r.id===journalID(q.e)))return 'Paper plan already saved';
 if(!addPaper(q,p))return 'Journal full: export or remove records';
 const ok=await saveJournal();journalSignature='';renderJournal();log('Paper plan saved',{id:q.e.id,version:VERSION});return ok?'Paper plan saved':'Paper saved for this session';
}
function capturePaperPlans(now){
 if(!cfg.trackPaper)return;let added=0;const recorded=new Set(journal.map(r=>r.id));
 for(const e of events.values()){
  if(e.market!=='2-Way Full event'||recorded.has(journalID(e)))continue;
  const q=qualifying(e,now),p=getPlan(q);if(p&&p.minimumNet>0&&addPaper(q,p))added++;
 }
 if(added){void saveJournal().then(ok=>{if(!ok)text(journalStatusBox,'History could not be saved; current records are session-only.');});journalSignature='';log('Paper snapshots recorded',{count:added,records:journal.length});}
}
function paperNet(r){return r.result==='pending'?null:r.result==='refund'?0:r.result==='draw'?-r.budget:r.legs[r.result==='a'?0:1].payout-r.budget;}
function journalStats(){
 const settled=journal.filter(r=>paperNet(r)!==null),actual=journal.filter(r=>r.actual);
 const stake=settled.reduce((s,r)=>s+r.budget,0),net=settled.reduce((s,r)=>s+paperNet(r),0),actualStake=actual.reduce((s,r)=>s+r.actual.stake,0),actualNet=actual.reduce((s,r)=>s+r.actual.payout-r.actual.stake,0);
 return {settled:settled.length,pending:journal.length-settled.length,stake,net,roi:stake?net/stake:null,actual:actual.length,actualStake,actualNet,actualROI:actualStake?actualNet/actualStake:null};
}
async function settlePaper(id,result){
 const r=journal.find(x=>x.id===id);if(!r)return false;
 const allowed=['pending','a','b','refund',...(id.endsWith('3-Way Ordinary time')?['draw']:[])];
 if(!allowed.includes(result)||result!=='pending'&&r.start>Date.now()){text(journalStatusBox,'Record a result only after the scheduled start.');return false;}
 r.result=result;const ok=await saveJournal();journalSignature='';renderJournal();text(journalStatusBox,ok?'Paper result saved. This is a hypothetical plan, not confirmed earnings.':'Result is session-only; saving failed.');return true;
}
function parseAmount(raw){const m=String(raw).trim().replace(/^\$\s*/,'').match(/^(\d+(?:,\d{3})*(?:\.\d+)?)\s*([kmb]?)$/i);return m?Number(m[1].replace(/,/g,''))*({k:1e3,m:1e6,b:1e9}[m[2].toLowerCase()]||1):NaN;}
async function recordActual(id,stake,payout){
 const r=journal.find(x=>x.id===id);
 if(!r||r.start>Date.now()||!Number.isSafeInteger(stake)||stake<1||stake>1e9||!Number.isSafeInteger(payout)||payout<0||payout>1e15){text(journalStatusBox,'After settlement, enter actual whole-dollar totals: stake $1 to $1b, payout $0 or more.');return false;}
 r.actual={stake,payout};const ok=await saveJournal();journalSignature='';renderJournal();text(journalStatusBox,ok?'Manually reported actual totals saved separately.':'Actual totals are session-only; saving failed.');return true;
}
function exportJournal(){
 const blob=new Blob([JSON.stringify({format:'twsl-journal-1',exportedAt:new Date().toISOString(),paperResultsAreHypothetical:true,records:journal},null,2)],{type:'application/json'}),url=URL.createObjectURL(blob),a=el('a');
 a.href=url;a.download='Torn_Bookie_Performance_'+new Date().toISOString().slice(0,10)+'.json';a.click();
 // Release the export URL after the browser has processed the click.
 requestAnimationFrame(()=>URL.revokeObjectURL(url));
}
function renderJournal(){
 if(!journalBox||!journalGroup.open)return;
 journalPage=Math.max(0,Math.min(journalPage,Math.ceil(journal.length/20)-1));
 const now=Date.now();const sig=journalPage+'|'+journal.length+'|'+journal.reduce((n,r)=>n+(r.start<=now),0);if(sig===journalSignature)return;journalSignature=sig;
 const s=journalStats();journalBox.replaceChildren();
 journalBox.append(el('p',s.settled?`Paper: ${s.settled} settled · ${money(s.net,false,true)} · ROI ${percent(s.roi)}.`:'Paper: no settled results yet.'));
 journalBox.append(el('p',s.actual?`Actual (entered by you): ${s.actual} records · ${money(s.actualNet,false,true)} · ROI ${percent(s.actualROI)}.`:'Actual: no earnings recorded.'),el('p',`${s.pending} paper plans pending. ${journal.length} retained records; totals are not lifetime performance.`));
 if(journal.length>20){const nav=el('div',undefined,'twsl-actions'),newer=button('Newer',()=>{journalPage--;renderJournal();}),older=button('Older',()=>{journalPage++;renderJournal();});newer.disabled=journalPage===0;older.disabled=(journalPage+1)*20>=journal.length;nav.append(newer,el('span',`Page ${journalPage+1} of ${Math.ceil(journal.length/20)}`),older);journalBox.append(nav);}
 for(const r of [...journal].reverse().slice(journalPage*20,(journalPage+1)*20)){
  const d=group(journalBox,r.name+' · '+(paperNet(r)===null?'pending':money(paperNet(r),true,true)));
  d.append(el('p',`Paper snapshot v${r.version} · ${r.mode} · ${new Date(r.at).toLocaleString()}`));
  for(const l of r.legs)d.append(el('p',`${l.name}: ${money(l.stake)} at x${l.odds} · net ${money(l.payout-r.budget,false,true)} if winner.`));
  const label=el('label','Paper result'),out=el('select');label.append(out);d.append(label);
  for(const [value,name]of [['pending','Pending'],['a',r.legs[0].name+' wins'],['b',r.legs[1].name+' wins'],...(r.id.endsWith('3-Way Ordinary time')?[['draw','Draw: both stakes lost']]:[]),['refund','Both stakes refunded / push']]){const o=el('option',name);o.value=value;out.append(o);}
  out.value=r.result;out.disabled=r.start>Date.now();out.addEventListener('change',()=>void settlePaper(r.id,out.value));
  const reported=group(d,'Record actual totals (optional)');reported.append(el('p','Use settled Torn receipts. Enter all actual stakes and all returned money, including returned stakes/refunds. These totals stay separate from paper performance.'));
  const stake=el('input'),payout=el('input');for(const [n,t,v]of [[stake,'Actual total staked',r.actual?.stake],[payout,'Actual total returned',r.actual?.payout]]){n.type='text';n.inputMode='decimal';n.value=v??'';const l=el('label',t);l.append(n);reported.append(l);}
  reported.append(button('Save actual totals',()=>void recordActual(r.id,parseAmount(stake.value),parseAmount(payout.value))));
  if(r.actual)reported.append(el('p',`Reported actual net: ${money(r.actual.payout-r.actual.stake,false,true)}`));
  d.append(button('Remove record',async()=>{journal=journal.filter(x=>x.id!==r.id);cfg.trackPaper=false;fields.trackPaper.checked=false;const [ok]=await Promise.all([saveJournal(),savePrefs()]);journalSignature='';renderJournal();text(journalStatusBox,ok?'Record removed. Auto-recording paused to prevent re-adding it.':'Record removed for this session; saving failed.');}));
 }
}

function marketSignature(e){return JSON.stringify([e.id,e.sport,e.start,e.country,e.competition,e.participants,e.market,e.outcomes]);}
function forgetMarket(k){const deleted=events.delete(k);if(deleted)rosterChanged=true;return deleted;}
function remember(e){
 const k=e.id+'|'+e.market,previous=events.get(k);
 
 if(!validMarket(e)){if(forgetMarket(k))log('Market invalidated',{id:e.id,market:e.market},'WARN');return;}
 if(!previous&&events.size>=MAX_MARKETS)forgetMarket(events.keys().next().value);
 if(!previous||previous.name!==e.name||previous.sport!==e.sport)rosterChanged=true;
 events.set(k,e);seenIDs.add(e.id);
 if(!previous||marketSignature(previous)!==marketSignature(e))log(previous?'Market updated':'Market captured',{id:e.id,sport:e.sport,outcomes:e.outcomes.length});
}
function parseTCT(value){
 const m=String(value||'').replace(/\s+/g,' ').trim().match(/^(?:Due to start at|Starts at)\s*(\d{1,2}):(\d{2})(?::(\d{2}))?\s*(?:-|on)\s*(\d{1,2})\/(\d{1,2})\/(\d{4})(?:\s*(?:TCT|UTC|GMT))?$/i);
 if(!m)return NaN;const t=Date.UTC(+m[6],+m[5]-1,+m[4],+m[1],+m[2],+(m[3]||0)),d=new Date(t);
 return d.getUTCFullYear()===+m[6]&&d.getUTCMonth()===+m[5]-1&&d.getUTCDate()===+m[4]&&d.getUTCHours()===+m[1]&&d.getUTCMinutes()===+m[2]&&d.getUTCSeconds()===+(m[3]||0)?t:NaN;
}
function dateFromDOM(card){
 for(const n of [card,...card.querySelectorAll('[data-start-timestamp],[data-start-time],[data-start],time[datetime],[title]')]){
  if(n.closest('[data-twsl-owned]'))continue;
  for(const a of ['data-start-timestamp','data-start-time','data-start','datetime','title']){const s=n.getAttribute(a);if(!s)continue;const t=stamp(s);if(Number.isFinite(t))return t;
   const displayed=parseTCT(s);if(Number.isFinite(displayed))return displayed;
  }
 }
 // The current Bookie renders its TCT date in a paragraph, not an attribute.
 for(const n of card.querySelectorAll('.market-name-cell p,[class*="marketTime___"]')){
  if(n.closest('[data-twsl-owned]'))continue;const t=parseTCT(clean(n));if(Number.isFinite(t))return t;
 }return NaN;
}
const SKIP_TEXT='.label,.tbma-inline,[data-twsl-owned]';
function clean(n){
 if(!n)return '';
 if(!n.firstElementChild||!n.querySelector(SKIP_TEXT))return txt(n);
 let value='';
 function visit(parent){
  for(let c=parent.firstChild;c;c=c.nextSibling){
   if(c.nodeType===3)value+=c.data;
   else if(c.nodeType===1&&!c.matches(SKIP_TEXT))visit(c);
  }
 }
 visit(n);return value.replace(/\s+/g,' ').trim();
}
function marketLabel(header){
 // Bold spans can be the start time and date. Require an explicit winner label.
 const nodes=[...new Set([header,...header.childNodes,...header.querySelectorAll('p,span,strong,b')])];
 const candidates=nodes.filter(n=>n.nodeType===3||!n.closest('[data-twsl-owned]')).map(n=>n.nodeType===3?txt(n):clean(n));
 const found=MARKET_NAMES.filter(label=>candidates.some(s=>{
  if(norm(s)===norm(label))return true;
  const head=s.match(/^(2-Way Full event|3-Way Ordinary time)(?=\s*(?:Due to start at|Starts at|$))/i);
  return !!head&&norm(head[1])===norm(label);
 }));return found.length===1?found[0]:'';
}
let activeCards=null;
function cardRoute(card,heading){
 const link=heading.closest('a[href]'),links=link&&card.contains(link)?[link]:[...card.querySelectorAll('a[href]')].filter(a=>!a.closest('[data-twsl-owned]'));
 const found=new Map();for(const a of links){try{const u=new URL(a.href,location.href),r=u.origin===location.origin&&u.pathname==='/page.php'?route(u.hash):null;if(r)found.set(r.sport+'|'+r.id,r);}catch(_){}}
 if(found.size===1)return [...found.values()][0];if(found.size>1)return null;
 // A page hash is usable only when it identifies the sole active match card.
 if(!card.classList.contains('active'))return null;
 activeCards??=document.querySelectorAll('li.c-pointer.active');
 return activeCards.length===1&&activeCards[0]===card?route(location.hash):null;
}
// Some page redraws clone DOM including our decorations. Only keep nodes
// created by this instance, since copied buttons have no event handlers.
const liveAnnotations=new WeakSet();
function removeCopiedAnnotations(card){
 for(const n of card.querySelectorAll('[data-twsl-owned].twsl-list-signal,[data-twsl-owned].twsl-inline-plan,[data-twsl-owned].twsl-inline-values')){
  if(liveAnnotations.has(n))continue;
  const target=n.parentElement;
  selfRemoved.add(n);n.remove();
  if(target?.classList.contains('twsl-inline-target')&&!target.querySelector('.twsl-inline-values')){
   target.classList.remove('twsl-inline-target');ownClassState.set(target,target.className);
  }
 }
}
function parseCard(card,p){
 metrics.cardReads++;
 if(!cardStates.has(card)||card.classList.contains('active')||listingViews.get(p)?.node!==p.firstElementChild)removeCopiedAnnotations(card);
 const diagnostic={headingNodes:1,marketHeaders:0,unsupportedHeaders:0,missingIdentity:0,missingStart:0,incompleteMarkets:0,ambiguousMarkets:0},markets=[],items=[];
 for(const ul of card.querySelectorAll('ul.bets-wrap')){
  if(ul.closest(CARD_SELECTOR)!==card&&card.matches(CARD_SELECTOR))continue;
  let m=null;
  for(const li of ul.children){if(!li.classList.contains('bets'))continue;const h=li.querySelector('.market-name-cell');
   if(h){diagnostic.marketHeaders++;const label=marketLabel(h);if(!label)diagnostic.unsupportedHeaders++;m={market:label,outcomes:[],header:h,rows:[],rowCount:0};markets.push(m);continue;}
   if(!m?.market)continue;const c=li.querySelector('.cells-wrap'),dest=c?.querySelector('.result'),o=c?.querySelector('.odds.decimal'),input=c?.querySelector('input.amount');m.rowCount++;
   if(!dest||!o)continue;const name=clean(dest);
   m.outcomes.push({name,odds:Number(clean(o).replace(/^x\s*/i,'')),suspended:!input||!!input.disabled||input.getAttribute('aria-disabled')==='true'||/suspended/i.test(input.value||'')||/suspended/i.test(input.placeholder||'')});m.rows.push({name,target:dest});
  }
 }
 const supported=markets.filter(m=>MARKET_NAMES.includes(m.market)),r=cardRoute(card,p);
 const state={card,heading:p,r,items,diagnostic,expanded:supported.length>0};
 if(!r){diagnostic.missingIdentity++;return state;}seenIDs.add(r.id);
 // A Popular listing may also occur in a native sport tab.
 const meta=metadata.get(r.id)||{};
 if(r.sport==='popular'&&meta.sport)r.sport=meta.sport;
 const disabled=card.classList.contains('disabled')||card.getAttribute('aria-disabled')==='true';
 if(disabled||!markets.length){
  cardSignatures.delete(card);
  if(disabled)for(const name of MARKET_NAMES)forgetMarket(r.id+'|'+name);
  return state;
 }
 const start=dateFromDOM(card),headingText=clean(p),dash=headingText.indexOf(' - ');
 const base={...r,competition:dash<0?'':headingText.slice(dash+3),start:Number.isFinite(start)?start:meta.start,country:meta.country||'',at:Date.now()};
 const data=[],ambiguous=new Set(supported.filter(m=>supported.filter(other=>other.market===m.market).length>1).map(m=>m.market));
 for(const m of supported){
  if(ambiguous.has(m.market)){diagnostic.ambiguousMarkets++;continue;}
  const participants=m.outcomes.filter(o=>norm(o.name)!=='draw').map(o=>o.name);
  const e={...base,name:participants.join(' v '),participants,market:m.market,outcomes:m.outcomes};
  if(!Number.isFinite(e.start))diagnostic.missingStart++;
  if(m.rowCount!==(m.market.startsWith('3')?3:2)||!validMarket({...e,start:Number.isFinite(e.start)?e.start:0}))diagnostic.incompleteMarkets++;
  if(m.rowCount!==m.outcomes.length)e.outcomes=[];
  data.push(e);items.push({e,header:m.header,rows:m.rows,card,valid:validMarket(e)});
 }
 const signature=JSON.stringify([r.id,r.sport,base.start,base.country,base.competition,disabled,[...ambiguous],data.map(m=>[m.market,m.participants,m.outcomes])]);
 if(cardSignatures.get(card)===signature)return state;cardSignatures.set(card,signature);
 // A closed card retains its quote. A visible changed/unsupported market does
 // not leave the old market approved after React reuses the same card.
 for(const name of MARKET_NAMES)if(!supported.some(m=>m.market===name))forgetMarket(r.id+'|'+name);
 for(const name of ambiguous)forgetMarket(r.id+'|'+name);
 for(const e of data)remember(e);
 return state;
}
const changedMetadata=new Set();
let seenCount=0;
const diagnosticTotals={headingNodes:0,marketHeaders:0,unsupportedHeaders:0,missingIdentity:0,missingStart:0,incompleteMarkets:0,ambiguousMarkets:0};
function countCard(state,sign){
 if(state.expanded)expandedCards+=sign;
 for(const k in diagnosticTotals)diagnosticTotals[k]+=sign*state.diagnostic[k];
}
function scanDOM(force=true){
 if(!isActivePage())return;
 activeCards=null;
 const discover=force||discoverCards;
 let cards=null;
 if(discover){
  metrics.discoveries++;cards=new Map();
  for(const p of document.querySelectorAll(HEADING_SELECTOR)){
   if(p.closest('[data-twsl-owned],#tw-shortlist'))continue;
   const card=p.closest(CARD_SELECTOR)||p.closest('li');if(card&&!cards.has(card))cards.set(card,p);
  }
  for(const [card,prior]of cardStates)if(!cards.has(card)){
   countCard(prior,-1);cardStates.delete(card);cardSignatures.delete(card);
  }
  observeMarketLists(cards);
 }
 if(changedMetadata.size){
  for(const [card,state]of cardStates)if(state.r&&changedMetadata.has(state.r.id))dirtyCards.add(card);
  changedMetadata.clear();
 }
 let changed=discover;
 const refresh=(card,p)=>{
  const prior=cardStates.get(card);
  if(!force&&!dirtyCards.has(card)&&prior?.heading===p)return;
  const next=parseCard(card,p);
  if(prior)countCard(prior,-1);
  cardStates.set(card,next);countCard(next,1);changed=true;
 };
 if(discover){for(const [card,p]of cards)refresh(card,p);}
 else for(const card of dirtyCards){
  const prior=cardStates.get(card);
  if(prior&&card.isConnected&&prior.heading.isConnected)refresh(card,prior.heading);
  else if(prior){countCard(prior,-1);cardStates.delete(card);cardSignatures.delete(card);changed=true;}
 }
 discoverCards=false;dirtyCards.clear();activeCards=null;
 if(changed){
  visibleCards=cardStates.size;domMarkets=[];
  for(const state of cardStates.values())if(state.items.length)domMarkets.push(...state.items);
  captureDiagnostics=diagnosticTotals;
 }
 // Reconcile only on native responses. A delayed price cannot overrule
 // a suspended, incomplete or differently priced market on the page.
 if(passiveIDs.size){
  for(const state of cardStates.values()){
   const id=state.r?.id;
   if(!passiveIDs.has(id))continue;
   const disabled=state.card.classList.contains('disabled')||state.card.getAttribute('aria-disabled')==='true';
   if(!disabled&&!state.diagnostic.marketHeaders)continue;
   for(const name of MARKET_NAMES){
    const k=id+'|'+name,e=events.get(k);if(!e)continue;
    if(disabled||!state.items.some(item=>item.valid&&item.e.market===name&&quoteSignature(item.e)===quoteSignature(e)))forgetMarket(k);
   }
  }
  passiveIDs.clear();
 }
 while(metadata.size>MAX_MARKETS*2)metadata.delete(metadata.keys().next().value);
 while(seenIDs.size>MAX_MARKETS*2)seenIDs.delete(seenIDs.values().next().value);
 seenCount=seenIDs.size;for(const id of metadata.keys())if(!seenIDs.has(id))seenCount++;
 const summary={visibleCards,expandedCards,capturedMarkets:events.size,seenEvents:seenCount,...diagnosticTotals};
 const sig=JSON.stringify(summary);if(sig!==lastCaptureSummary){lastCaptureSummary=sig;log('Capture summary',summary);}
}
function listingAssessment(state,now,index){
 if(state.card.classList.contains('disabled')||state.card.getAttribute('aria-disabled')==='true')return {tier:'neutral',label:'Unavailable',detail:'Betting is suspended or disabled.'};
 if(!state.r)return {tier:'unknown',label:'Unknown',detail:'Event identity is unavailable. Open the match to analyze.'};
 if(state.diagnostic.ambiguousMarkets||state.diagnostic.incompleteMarkets)return {tier:'unknown',label:'Incomplete',detail:'No suggestion: incomplete or ambiguous winner prices.'};
 const records=index.get(state.r.sport+'|'+state.r.id)||[];
 let best=null,plan=null;
 for(const e of records){
  const q=qualifying(e,now),p=getPlan(q);
  if(p&&(!plan||worstNet(p)>worstNet(plan))){best=q;plan=p;}
 }
 if(best)return assessment(best,plan);
 if(records.some(e=>e.start<=now))return {tier:'neutral',label:'Started',detail:'Pre-match analysis has ended.'};
 if(records.length&&records.every(e=>now-e.at>TTL))return {tier:'neutral',label:'Stale',detail:'Prices are over 5 minutes old. Reopen the native market for a new observation.'};
 if(records.some(e=>e.market==='3-Way Ordinary time'))return {tier:'draw',label:'Draw risk',detail:'Three-way market excluded by default. Betting both teams leaves the draw uncovered.'};
 if(records.length){
  const e=records.find(e=>e.market==='2-Way Full event')||records[0];let reason='Outside the saved filters';
  if(e.start>now+DAY)reason='Starts beyond the next 24 hours';
  else if(cfg.sports.length&&!cfg.sports.includes(e.sport))reason='Sport excluded by saved selection';
  else if(cfg.events.length&&!cfg.events.includes(e.id))reason='Match excluded by saved selection';
  else if(cfg.sex!=='both'&&gender(e)!==cfg.sex)reason='Event category excluded or unknown';
  else if(cfg.region!=='all')reason='Event country excluded or unknown';
  else if(cfg.oddsFilters)reason='Favorite or opponent odds outside saved limits';
  return {tier:'neutral',label:e.start>now+DAY?'Over 24h':'Filtered',detail:reason+'. Reset filters in settings to clear saved selections.'};
 }

 if(state.diagnostic.unsupportedHeaders)return {tier:'neutral',label:'Unsupported',detail:'This is not a supported complete full-match winner market.'};
 return {tier:'unknown',label:'Open to analyze',detail:'No complete winner prices captured. Open this match. No odds have been assumed.'};
}
function renderListings(now){
 const keep=new Set(),index=new Map();
 for(const e of events.values()){const k=e.sport+'|'+e.id;if(!index.has(k))index.set(k,[]);index.get(k).push(e);}
 if(cfg.inline&&cfg.indicators)for(const state of cardStates.values()){
  const p=state.heading;if(!p.isConnected)continue;keep.add(p);const a=listingAssessment(state,now,index),prior=listingViews.get(p);
  if(prior&&prior.node.parentElement===p&&(prior.signal===a||prior.signal.label===a.label&&prior.signal.detail===a.detail&&prior.signal.tier===a.tier))continue;
  if(prior){selfRemoved.add(prior.node);prior.node.remove();}
  const n=el('span',undefined,'twsl-list-signal twsl-tier-'+a.tier);n.dataset.twslOwned='';n.dataset.tier=a.tier;
  n.title=a.detail;n.setAttribute('aria-label',a.label+'. '+a.detail);n.setAttribute('role','img');
  n.append(el('span',a.tier==='unknown'?'○':'●','twsl-dot'));
  // A short label makes meaning available on touch screens and without color.
  n.append(el('span',a.label,'twsl-signal-label'));liveAnnotations.add(n);p.prepend(n);listingViews.set(p,{signal:a,node:n});
 }
 for(const [p,view]of listingViews)if(!keep.has(p)){selfRemoved.add(view.node);view.node.remove();listingViews.delete(p);}
}

function updateMetadata(m){
 if(!m?.ID||!/^\d+$/.test(String(m.ID)))return;const id=String(m.ID),previous=metadata.get(id)||{},start=stamp(m.startTimestamp);
 const alias=typeof m.alias==='string'?m.alias.toLowerCase():'';
 const sport=/^[a-z]+(?:-[a-z0-9]+)*$/.test(alias)&&alias!=='popular'?alias:previous.sport;
 const next={sport,start:Number.isFinite(start)?start:previous.start,country:/^[A-Za-z]{2}$/.test(m.countryCode||'')?m.countryCode.toUpperCase():previous.country||''};metadata.set(id,next);
 if(previous.start!==next.start||previous.country!==next.country||previous.sport!==sport)changedMetadata.add(id);
}
const passiveIDs=new Set();
function consume(data){
 if(!isActivePage()||!data||typeof data!=='object'||data.error!=null)return;
 const payload=[data,data.data,data.response].find(x=>x&&(Array.isArray(x.gameBoxesList)||Array.isArray(x.outcomeTypes)))||data;
 for(const box of Array.isArray(payload.gameBoxesList)?payload.gameBoxesList:[])for(const m of Array.isArray(box?.matches)?box.matches:[])updateMetadata(m);
 const m=payload.match;
 if(m?.ID&&/^\d+$/.test(String(m.ID))){updateMetadata(m);passiveIDs.add(String(m.ID));const id=String(m.ID),sport=metadata.get(id)?.sport||String(m.alias||'');
  const markets=(Array.isArray(payload.outcomeTypes)?payload.outcomeTypes:[]).filter(Boolean).map(market=>({market,name:MARKET_NAMES.find(n=>norm(n)===norm(market.name||market.outcome||''))}));
  for(const {market,name}of markets){if(!name)continue;
   if(markets.filter(x=>x.name===name).length>1){forgetMarket(id+'|'+name);continue;}
   const e={id,name:String(m.name||''),competition:String(m.competition||''),participants:(Array.isArray(m.ep)?m.ep:[]).map(p=>String(p?.name||'')),...metadata.get(id),sport,market:name,at:Date.now(),outcomes:(Array.isArray(market.odds)?market.odds:[]).map(o=>({name:String(o?.bettingoffer||o?.label||''),odds:Number(o?.odds),suspended:o?.betIsAllowed!==true||o.active===false||Number(o.is_live)===1||/suspend|closed/i.test(String(o.state||''))}))};
   if(/^[a-z]+(?:-[a-z0-9]+)*$/.test(sport))remember(e);
  }
 }if(m?.ID||changedMetadata.size)schedule();
}
function isBookieURL(value){try{const u=new URL(String(value),location.href);return u.origin===location.origin&&u.pathname==='/page.php'&&u.searchParams.get('sid')==='bookieApi';}catch(_){return false;}}
function hook(){
 const w=typeof unsafeWindow!=='undefined'?unsafeWindow:window;
 const current=epoch=>epoch===routeEpoch&&isActivePage();
 try{
  const f=w.fetch;
  if(typeof f==='function')w.fetch=function(...args){
   const epoch=routeEpoch,p=Reflect.apply(f,this,args);
   if(isBookieURL(args[0]?.url||args[0])&&current(epoch)){
    p.then(r=>r.ok&&current(epoch)?r.clone().json():null)
     .then(data=>{if(data&&current(epoch))consume(data);})
     .catch(()=>log('Bookie response unavailable',{},'DEBUG'));
   }
   return p;
  };
 }catch(_){log('Fetch capture unavailable',{},'WARN');}
 try{
  const proto=w.XMLHttpRequest?.prototype;if(!proto)return;
  const open=proto.open,send=proto.send,urls=new WeakMap();
  proto.open=function(method,url,...rest){urls.set(this,isBookieURL(url));return Reflect.apply(open,this,[method,url,...rest]);};
  proto.send=function(...args){
   const epoch=routeEpoch;
   if(urls.get(this)&&current(epoch))this.addEventListener('loadend',function(){
    try{if(this.status===200&&current(epoch)&&urls.get(this))consume(this.responseType==='json'?this.response:JSON.parse(this.responseText));}
    catch(_){log('Bookie capture unavailable',{},'DEBUG');}
   },{once:true});
   return Reflect.apply(send,this,args);
  };
  log('Passive Bookie response capture installed');
 }catch(_){log('XHR capture unavailable. DOM capture remains active.',{},'WARN');}
}
function schedule(discover=false){
 if(discover===true)discoverCards=true;
 if(!ready||frame||!isActivePage())return;
 frame=requestAnimationFrame(()=>{
  frame=0;if(!document.body||!isActivePage())return;
  try{mount();safeScan(false);render();}catch(error){reportRuntime('page update',error);}
 });
}
function sportFamily(s){const n=norm(s).replace(/ /g,'');return ({football:'soccer',soccer:'soccer',americanfootball:'americanfootball',basketball:'basketball',baseball:'baseball',icehockey:'icehockey',tennis:'tennis',cricket:'cricket',mma:'mma',mixedmartialarts:'mma',boxing:'boxing',rugbyleague:'rugbyleague',rugbyunion:'rugbyunion',aussierules:'aussierules'})[n]||'';}
const externalIndex=new Map();
let nextExternalExpiry=Infinity,abortExternal=null,providerSummary='',forgetButton;
function externalKey(family,participants){return family+'|'+participants.map(norm).sort().join('|');}
function reindexExternal(now=Date.now()){
 externalIndex.clear();nextExternalExpiry=Infinity;externalRevision++;
 for(const [id,x] of external){
  const start=stamp(x.commence_time);
  if(!Number.isFinite(start)||start<=now){external.delete(id);continue;}
  const rows=[];
  for(const b of x.bookmakers){
   for(const m of b.markets){
    if(m.key!=='h2h')continue;
    const at=m.last_update||b.last_update,observed=stamp(at),expiry=observed+TTL+1;
    if(!Number.isFinite(observed)||observed>now+30000||expiry<=now)continue;
    const out=m.outcomes;
    if(!Array.isArray(out)||![2,3].includes(out.length)||out.some(o=>!o||typeof o.name!=='string'||!Number.isFinite(o.price)||o.price<=1))continue;
    rows.push({book:b.title||b.key,outcomes:out,at});nextExternalExpiry=Math.min(nextExternalExpiry,expiry,start);
   }
  }
  if(!rows.length){external.delete(id);continue;}
  const k=externalKey(x.sport_key.split('_')[0],[x.home_team,x.away_team]);
  if(!externalIndex.has(k))externalIndex.set(k,[]);
  externalIndex.get(k).push({start,rows});
 }
}
function externalMatch(e){
 if(!externalIndex.size)return null;
 const family=sportFamily(e.sport);if(!family)return null;
 const bucket=externalIndex.get(externalKey(family,e.participants));if(!bucket)return null;
 const candidates=bucket.filter(x=>Math.abs(x.start-e.start)<=300000);
 if(candidates.length!==1)return null;
 const names=e.outcomes.map(o=>norm(o.name)).sort().join('|');
 const rows=candidates[0].rows.filter(r=>r.outcomes.length===e.outcomes.length&&r.outcomes.map(o=>norm(o.name)).sort().join('|')===names);
 return rows.length?{rows}:null;
}
function renderProvider(){
 text(keyStatusBox,keyStatus);text(providerBox,providerStatus);
 if(!externalSettings.open||settings.hidden||cfg.collapsed)return;
 const summary=[providerStatus,quotaText(),catalog.length,cfg.externalLimit,events.size,visibleCards,cfg.sports.join(',')].join('|');
 if(summary===providerSummary&&!rosterChanged)return;
 providerSummary=summary;
 const quotaSummary=quotaText();
 text(providerSettingsBox,[providerStatus,quotaSummary&&!providerStatus.includes(quotaSummary)?quotaSummary:'',
  catalog.length?relevantSports().length+' relevant competitions. Up to '+cfg.externalLimit+' per manual check. One region and market cost up to one credit per uncached competition.':'Key testing loads the sports catalog without using odds credits.'].filter(Boolean).join(' '));
}
function cancelExternal(){
 if(!busy)return;
 stopped=true;stopButton.disabled=true;abortExternal?.();providerStatus='External check stopped.';renderProvider();
}
function checkRun(epoch){
 if(stopped||epoch!==routeEpoch||!isActivePage())throw new Error('External check stopped.');
}
function sendExternal(url){
 // Exactly one transport per request. Cancellation rejects immediately even
 // if the platform bridge cannot physically abort an already dispatched GET.
 return new Promise((resolve,reject)=>{
  let done=false,abort;
  const finish=(error,r)=>{
   if(done)return;done=true;clearTimeout(timer);abortExternal=null;
   if(error){reject(error);return;}
   resolve({status:Number(r?.status)||0,text:r?.responseText??r?.response,headers:r?.responseHeaders});
  };
  const stop=message=>{finish(new Error(message));try{abort?.();}catch(_){}};
  const fail=()=>finish(new Error(providerError(0)));
  const ok=r=>finish(null,r);
  const timeout=()=>stop('External request timed out after 20 seconds.');
  const timer=setTimeout(timeout,20000);
  abortExternal=()=>stop('External check stopped.');
  try{
   if(typeof PDA_httpGet==='function'){
    Promise.resolve(PDA_httpGet(url,{Accept:'application/json'})).then(ok,fail);
    return;
   }
   const gm=typeof GM_xmlhttpRequest==='function'?GM_xmlhttpRequest:typeof GM!=='undefined'&&typeof GM?.xmlHttpRequest==='function'?GM.xmlHttpRequest.bind(GM):null;
   if(gm){
    const h=gm({method:'GET',url,anonymous:true,redirect:'error',timeout:20000,onload:ok,onerror:fail,ontimeout:timeout,onabort:()=>finish(new Error('External check stopped.'))});
    abort=()=>h?.abort?.();
    if(h&&typeof h.then==='function')h.then(r=>{if(r&&typeof r==='object'&&'status'in r)ok(r);},fail);
    return;
   }
   const controller=new AbortController();abort=()=>controller.abort();
   fetch(url,{credentials:'omit',redirect:'error',referrerPolicy:'no-referrer',signal:controller.signal})
    .then(async r=>({status:r.status,responseText:await r.text(),responseHeaders:r.headers})).then(ok,fail);
  }catch(_){fail();}
 });
}
function validProviderRows(path,rows){
 if(!Array.isArray(rows))return false;
 if(path==='sports/')return rows.every(x=>x&&typeof x.key==='string'&&/^[a-z0-9_-]+$/i.test(x.key)&&typeof x.active==='boolean');
 return rows.every(x=>x&&typeof x.id==='string'&&x.id&&typeof x.home_team==='string'&&typeof x.away_team==='string'&&
  (x.sport_key==null||typeof x.sport_key==='string')&&Number.isFinite(stamp(x.commence_time))&&Array.isArray(x.bookmakers)&&
  x.bookmakers.every(b=>b&&Array.isArray(b.markets)&&b.markets.every(m=>m&&typeof m.key==='string'&&Array.isArray(m.outcomes))));
}
function quotaText(){return Number.isFinite(quota.remaining)?`${quota.remaining} credits remaining`:'';}
function readQuota(headers){
 for(const [field,name]of [['remaining','x-requests-remaining'],['used','x-requests-used'],['last','x-requests-last']]){
  const value=typeof headers?.get==='function'?headers.get(name):headers&&typeof headers==='object'?Object.entries(headers).find(([k])=>k.toLowerCase()===name)?.[1]:String(headers||'').match(new RegExp('(?:^|\\r?\\n)'+name+':\\s*(\\d+)','i'))?.[1];
  if(value!==undefined&&value!==null&&/^\d+$/.test(String(value)))quota[field]=Number(value);
 }
}
const providerMessages={MISSING_KEY:'The external provider did not receive a key.',INVALID_KEY:'The Odds API key is invalid or not associated with a subscription.',DEACTIVATED_KEY:'The Odds API key has been deactivated.',OUT_OF_USAGE_CREDITS:'The external account has no usage credits remaining.',EXCEEDED_FREQ_LIMIT:'The external provider rate limit was reached. Try again later.',INVALID_REGION:'The provider rejected the bookmaker region.',INVALID_MARKET:'The provider does not support the requested market.',INVALID_MARKET_COMBO:'This competition does not support head-to-head odds.',UNKNOWN_SPORT:'The external competition is no longer available.',INVALID_SPORT:'The external competition identifier was rejected.'};
function providerError(status,data){
 const code=data&&typeof data==='object'?data.error_code:'';

 if(typeof code==='string'&&Object.prototype.hasOwnProperty.call(providerMessages,code))return providerMessages[code];
 if(status===200)return 'The provider reported an error. Check the key and plan.';
 if(status===401)return 'Key rejected (HTTP 401). Recheck your The Odds API key.';
 if(status===402)return 'External quota unavailable (HTTP 402). Check your provider account.';
 if(status===403)return 'Provider denied access (HTTP 403). Check your key and account.';
 if(status===429)return 'Provider rate limit or quota reached (HTTP 429). Scan stopped; try later.';
 if(!status)return 'No external response. Check your connection and TornPDA cross-domain request support.';
 return `External provider returned HTTP ${status}. The scan stopped.`;
}
async function request(path,params={},maxAge=TTL,force=false,cacheID=''){
 const epoch=routeEpoch;checkRun(epoch);
 if(!key||!/^sports\/(?:[a-z0-9_-]+\/odds\/)?$/i.test(path))throw new Error('Invalid provider request.');
 const cacheKey=cacheID||path+'?'+new URLSearchParams(params),c=cache.get(cacheKey);
 if(!force&&c&&Date.now()-c.at<maxAge&&(!params.commenceTimeTo||stamp(c.windowTo)>=Date.now()+DAY))return c.data;
 if(path!=='sports/'&&quota.remaining===0)throw new Error('No external credits remaining. Scan stopped.');
 // Provider pacing only, never a wait for the DOM.
 const delay=250-(Date.now()-lastExternalRequestAt);if(delay>0)await new Promise(resolve=>setTimeout(resolve,delay));
 checkRun(epoch);lastExternalRequestAt=Date.now();
 const url=new URL('https://api.the-odds-api.com/v4/'+path);
 for(const [k,v]of Object.entries({...params,apiKey:key}))url.searchParams.set(k,v);
 const route=path==='sports/'?'/v4/sports/':'/v4/sports/{sport}/odds/';
 const start=performance.now();let status=0,code='';
 try{
  const response=await sendExternal(url.href);checkRun(epoch);
  status=response.status;readQuota(response.headers);
  let data;
  try{data=typeof response.text==='string'?JSON.parse(response.text):response.text;}
  catch(_){throw new Error(status===200?'The external provider returned invalid JSON.':providerError(status));}
  if(status!==200||data?.error!=null||data?.error_code!=null){
   code=typeof data?.error_code==='string'&&Object.prototype.hasOwnProperty.call(providerMessages,data.error_code)?data.error_code:'PROVIDER_ERROR';
   throw new Error(providerError(status,data));
  }
  if(!validProviderRows(path,data))throw new Error('The external provider returned an unexpected response.');
  if(!cache.has(cacheKey)&&cache.size>=100)cache.delete(cache.keys().next().value);
  cache.set(cacheKey,{at:Date.now(),windowTo:params.commenceTimeTo,data});
  log('External response',{route,status,ms:Math.round(performance.now()-start),count:data.length,...quota});
  return data;
 }catch(error){
  if(force||status===401||status===403)cache.delete(cacheKey);
  if(status===401||status===403||['INVALID_KEY','DEACTIVATED_KEY'].includes(code))cache.delete('sports/?');
  log('External request ended',{route,status,ms:Math.round(performance.now()-start),code:stopped?'STOPPED':code||'NO_VALID_DATA'},'WARN');
  throw error;
 }
}
function clearExternal(){
 cache.clear();external.clear();catalog=[];quota={};externalLoaded=false;scanComplete=false;
 externalScanCursor=0;externalScanGroup='';providerSummary='';reindexExternal();
}
function syncKeyField(){
 fields.key.value='';
 fields.key.placeholder=key?'Key loaded. Type to replace.':'Paste The Odds API key';
}
function activateKey(){
 const entered=fields.key.value.trim()||key;
 if(!entered)throw new Error('Paste your The Odds API key in External odds settings.');
 if(/[\s\u0000-\u001f\u007f]/.test(entered)||entered.length>256)throw new Error('Paste only the external API key.');
 if(/^[a-z0-9]{16}$/i.test(entered))throw new Error('This looks like a Torn key. Paste only a key from The Odds API.');
 if(entered!==key){clearExternal();key=entered;if(keyState==='saved')keyState='changed';}
 const oldRegion=cfg.providerRegion,oldLimit=cfg.externalLimit;
 if(cfg.providerRegion!==fields.providerRegion.value){
  external.clear();externalLoaded=false;scanComplete=false;cfg.providerRegion=fields.providerRegion.value;reindexExternal();
 }
 syncKeyField();
 const limit=Number(fields.externalLimit.value);if(Number.isInteger(limit)&&limit>=1&&limit<=20)cfg.externalLimit=limit;
 if(oldRegion!==cfg.providerRegion||oldLimit!==cfg.externalLimit)void savePrefs();
}
async function persistVerifiedKey(){
 if(!canRemember)return 'Key active for this session.';
 const remember=rememberBox.checked;
 if(!remember&&keyState==='unread')return 'Key active for this session. Saved key was unreadable and left untouched.';
 const saved=await storeKey(remember?key:'');
 return saved?(remember?'Key saved.':'Key active for this session.'):'Key active for this session. Saved key could not be updated.';
}
function setBusy(value){
 busy=value;
 for(const n of [testButton,externalButton,fields.key,fields.providerRegion,fields.externalLimit,forgetButton])if(n)n.disabled=value;
 rememberBox.disabled=value||!canRemember;
 stopButton.hidden=!value;stopButton.disabled=stopped;render();
}
async function loadSports(){
 if(busy||!isActivePage())return;
 const epoch=routeEpoch;stopped=false;setBusy(true);note('');
 try{
  activateKey();keyStatus='Testing key...';renderProvider();
  catalog=await request('sports/',{},DAY,true);checkRun(epoch);
  const saved=await persistVerifiedKey();checkRun(epoch);
  const count=catalog.filter(s=>s.active&&!s.has_outrights).length;
  keyStatus='Key verified. '+saved;providerStatus=count+' active competitions. '+(quotaText()||'Quota headers unavailable.');
 }catch(e){keyStatus=stopped?'External check stopped.':e.message;providerStatus=stopped?'External check stopped.':'External setup needs attention.';}
 finally{setBusy(false);}
}
function relevantSports(){
 const families=new Set((cfg.sports.length?cfg.sports:[...cardStates.values()].map(s=>s.r?.sport).filter(Boolean).concat([...events.values()].map(e=>e.sport))).map(sportFamily).filter(Boolean));
 return catalog.filter(s=>s.active&&!s.has_outrights&&typeof s.key==='string'&&[...families].some(f=>s.key.startsWith(f+'_')));
}
async function refreshExternal(){
 if(busy||!isActivePage())return;const epoch=routeEpoch;stopped=false;setBusy(true);note('');let done=0,sports=[];
 try{
  activateKey();catalog=await request('sports/',{},DAY);checkRun(epoch);const saved=await persistVerifiedKey();checkRun(epoch);keyStatus=`Key verified. ${saved}`;
  const relevant=relevantSports(),group=JSON.stringify([relevant.map(s=>s.key),cfg.providerRegion]);
  if(group!==externalScanGroup){externalScanCursor=0;externalScanGroup=group;}
  sports=relevant.slice(externalScanCursor,externalScanCursor+cfg.externalLimit);if(!sports.length)sports=relevant.slice(0,cfg.externalLimit);
  if(stopped){providerStatus='External scan stopped before odds requests.';return;}
  if(!sports.length){providerStatus='Open or select a supported sport first. No relevant external competitions are loaded.';return;}
  scanComplete=false;
  for(const s of sports){
   if(stopped)break;const cacheID=`odds:${s.key}:${cfg.providerRegion}`,cached=cache.get(cacheID);
   if(quota.remaining===0&&!(cached&&Date.now()-cached.at<TTL))throw new Error('No external credits remaining. Scan stopped.');
   providerStatus=`Checking external odds: ${done}/${sports.length} competitions`;renderProvider();
   // Extra TTL at the end makes cached responses cover the whole next-24h window.
   const from=Date.now(),rows=await request('sports/'+encodeURIComponent(s.key)+'/odds/',{regions:cfg.providerRegion,markets:'h2h',oddsFormat:'decimal',dateFormat:'iso',commenceTimeFrom:new Date(from).toISOString().replace(/\.\d{3}Z$/,'Z'),commenceTimeTo:new Date(from+DAY+TTL).toISOString().replace(/\.\d{3}Z$/,'Z')},TTL,false,cacheID);
   checkRun(epoch);
   for(const [id,x] of external)if(x.sport_key===s.key)external.delete(id);
   for(const x of rows)if(x.id&&x.home_team&&x.away_team&&(!x.sport_key||x.sport_key===s.key))external.set(x.id,{...x,sport_key:x.sport_key||s.key});
   while(external.size>1500)external.delete(external.keys().next().value);
   externalLoaded=true;done++;
  }
  externalScanCursor=(externalScanCursor+done)%relevant.length;
  scanComplete=!stopped&&relevant.every(s=>{const c=cache.get(`odds:${s.key}:${cfg.providerRegion}`);return c&&Date.now()-c.at<TTL;});
  providerStatus=`External ${stopped?'stopped':'checked'}: ${done}/${sports.length} competitions this batch, ${external.size} fixtures. ${relevant.length>sports.length?'Check again for the next batch.':''}`;
  log('External scan finished',{completed:done,total:sports.length,fixtures:external.size,partial:!scanComplete,...quota});
 }catch(e){providerStatus=`External scan stopped (${done}/${sports.length}): ${e.message}`;keyStatus=done?keyStatus:e.message;log('External scan stopped',{completed:done,total:sports.length},'WARN');
  if(!key){showSettings(true);externalSettings.open=true;}
 }finally{if(done)reindexExternal();setBusy(false);}
}
function updateOptions(box,values,selected){
 const sig=JSON.stringify(values);if(box._twslOptions===sig)return;
 const chosen=box._twslOptions===undefined?selected:[...box.selectedOptions].map(o=>o.value);
 // Preserve unsaved choices, including temporarily absent options.
 const prior=new Map([...box.options].map(o=>[o.value,o.textContent]));
 for(const value of chosen)if(!values.some(v=>v[0]===value))values.push([value,prior.get(value)||value]);
 box._twslOptions=sig;const fragment=document.createDocumentFragment(),chosenSet=new Set(chosen);
 for(const [value,label]of values){const o=el('option',label);o.value=value;o.selected=chosenSet.has(value);fragment.append(o);}box.replaceChildren(fragment);
}
function unmatchedLabel(){return !externalLoaded?(busy?'External: checking...':'External: not checked.'):(scanComplete?'External: no fresh matching quote.':'External: no match in loaded data.');}
function scheduleExpiry(now){
 let next=Infinity;
 const consider=t=>{if(Number.isFinite(t)&&t>now)next=Math.min(next,t);};
 for(const e of events.values()){consider(e.at+TTL+1);consider(e.start);consider(e.start-DAY);}
 for(const r of journal)if(r.result==='pending')consider(r.start);
 consider(nextExternalExpiry);
 if(next===expiryAt)return;
 clearTimeout(expiryTimer);expiryAt=next;
 // A deadline for data expiry only. DOM discovery is observer-driven.
 if(next<Infinity)expiryTimer=setTimeout(()=>{expiryAt=0;render();},Math.max(1,Math.min(2147483647,next-now)));
}
function renderContent(){
 if(!root)return;metrics.renders++;const now=Date.now();
 if(now>=nextExternalExpiry)reindexExternal(now);
 const showRanked=!cfg.collapsed&&!home.hidden&&rankedGroup.open;
 const ranked=showRanked||cfg.inlineScope==='top5'?rankings(now):[];
 capturePaperPlans(now);renderInline(now,ranked);renderListings(now);renderJournal();
 let fresh=0;for(const e of events.values())if(now-e.at<=TTL&&e.start>now)fresh++;
 text(coverageBox,`${fresh} fresh markets · ${seenCount} events seen · PARTIAL`);
 text(coverageDetails,`${events.size} complete markets captured this session; ${visibleCards} cards currently loaded, ${expandedCards} with winner markets expanded. Open sports and expand matches to collect more. Capture is partial, never all Torn events. Prices expire after 5 minutes. Reopen a market to observe it again.`);
 renderProvider();
 if(showRanked){
 const sig=JSON.stringify([!!fresh,ranked.map(q=>[quoteSignature(q.e),q.e.at,q.e.competition,q.e.name]),externalRevision,unmatchedLabel(),cfg.budget,cfg.splitMode,cfg.favoriteShare,cfg.marketScope]);
 if(sig!==lastRender){
  const matched=ranked.map(q=>externalMatch(q.e));lastRender=sig;const opened=new Set([...resultBox.querySelectorAll('details[open]')].map(n=>n.dataset.event));resultBox.replaceChildren();
  for(const [i,q]of ranked.entries()){
   const card=el('article'),a=el('a',`${i+1}. ${q.e.name}`,'twsl-match');a.href='https://www.torn.com/page.php?sid=bookie#/'+encodeURIComponent(q.e.sport)+'/'+q.e.id;card.append(a);
   card.append(el('div',`${q.favorite.name} x${q.favorite.odds.toFixed(2)} · Opponent x${q.underdog.odds.toFixed(2)}`,'twsl-torn'));
   const plan=getPlan(q);if(plan)card.append(el('div',`New plan ${money(plan.budget,true)}: ${money(plan.favoriteStake,true)} favorite / ${money(plan.underdogStake,true)} opponent${plan.drawCovered?' / '+money(plan.drawStake,true)+' draw':''}`),el('div',`Team-win net ${money(plan.favoriteNet,true,true)} / ${money(plan.underdogNet,true,true)}${plan.drawNet===null?'':'; draw '+money(plan.drawNet,true,true)}`,plan.minimumNet<0?'twsl-loss':'twsl-torn'));
   card.append(el('div',`${assessment(q,plan).label} lowest net · ${new Date(q.e.start).toLocaleString(undefined,{weekday:'short',hour:'2-digit',minute:'2-digit'})}`,'twsl-torn'));
   const match=matched[i];card.append(el('div',match?`External: ${match.rows.length} matching bookmaker${match.rows.length===1?'':'s'}.`:unmatchedLabel(),'twsl-web'));
   const details=el('details');details.dataset.event=q.e.id;details.open=opened.has(q.e.id);details.append(el('summary','Details and quotes'));
   details.append(el('div',q.e.competition),el('div',`Starts: ${new Date(q.e.start).toLocaleString()} (device time)`),el('div',`Opponent: ${q.underdog.name} x${q.underdog.odds.toFixed(2)}`,'twsl-torn'),el('div',`Observed: ${new Date(q.e.at).toLocaleTimeString()} · ${q.e.market}`,'twsl-torn'));
   if(match){for(const row of match.rows)details.append(el('p',`${row.book}: ${row.outcomes.map(o=>o.name+' x'+o.price.toFixed(2)).join(' / ')} · ${new Date(row.at).toLocaleTimeString()}`,'twsl-web'));
    details.append(el('p','Sport, names, start and outcome set match. League and settlement equivalence are unverified; external quotes do not change ranking.','twsl-web'));
   }else details.append(el('p','External coverage can omit competitions. Name differences, ambiguous fixtures, stale prices or different outcome sets also prevent a match.','twsl-web'));
   card.append(details);resultBox.append(card);
  }
  if(!ranked.length)resultBox.append(el('p',fresh?'No captured markets meet your filters.':'Open a Bookie match to capture a fresh winner market.'));
 }
 }
 if(rosterChanged){
 const unique=[...new Map([...events.values()].map(e=>[e.id,e])).values()];
 updateOptions(sportBox,[...new Set(unique.map(e=>e.sport))].sort().map(s=>[s,s]),cfg.sports);
 updateOptions(eventBox,unique.map(e=>[e.id,e.name]),cfg.events);
 rosterChanged=false;
 }
 scheduleExpiry(now);
}
function clamp(){
 if(!root)return;const v=viewportBounds(),width=cfg.collapsed?48:Math.min(380,Math.max(48,v.width-16)),height=cfg.collapsed?48:Math.min(root.offsetHeight||300,v.height-16);
 const x=Number.isFinite(cfg.x)?cfg.x:v.left+v.width-60,y=Number.isFinite(cfg.y)?cfg.y:v.top+150;
 cfg.x=Math.max(v.left+4,Math.min(x,v.left+v.width-width-4));cfg.y=Math.max(v.top+4,Math.min(y,v.top+v.height-height-4));
 root.style.setProperty('left',cfg.x+'px','important');root.style.setProperty('top',cfg.y+'px','important');
}
function drag(handle){let d=null,ignore=false;
 handle.addEventListener('pointerdown',e=>{if(e.button!==0||e.target.closest('button')&&e.target!==handle)return;ignore=false;uiTouched=true;d={id:e.pointerId,x:e.clientX,y:e.clientY,left:cfg.x,top:cfg.y,moved:false};try{handle.setPointerCapture(e.pointerId);}catch(_){} });
 handle.addEventListener('pointermove',e=>{if(!d||d.id!==e.pointerId)return;const dx=e.clientX-d.x,dy=e.clientY-d.y;if(Math.hypot(dx,dy)>5)d.moved=true;if(d.moved){cfg.x=d.left+dx;cfg.y=d.top+dy;clamp();}});
 const end=e=>{if(!d||d.id!==e.pointerId)return;ignore=d.moved;d=null;if(ignore)void savePrefs();};handle.addEventListener('pointerup',end);handle.addEventListener('pointercancel',end);
 handle.addEventListener('click',e=>{if(ignore){e.preventDefault();e.stopImmediatePropagation();ignore=false;}},true);
}
function showSettings(open){settings.hidden=!open;home.hidden=open;gearButton.setAttribute('aria-expanded',String(open));body.scrollTop=0;if(open)renderProvider();if(!open&&rankedGroup.open)render();else clamp();}
function field(parent,name,label,type,value){
 const wrap=el('label',label),n=el('input');n.type=type;n.id='twsl-'+name;n.value=value;n.autocomplete='off';wrap.htmlFor=n.id;wrap.append(n);parent.append(wrap);fields[name]=n;return n;
}
function select(parent,name,label,options,value){
 const wrap=el('label',label),n=el('select');n.id='twsl-'+name;wrap.htmlFor=n.id;for(const [v,t]of options){const o=el('option',t);o.value=v;n.append(o);}if(value!==null)n.value=value;wrap.append(n);parent.append(wrap);fields[name]=n;return n;
}
function group(parent,label,open=false){const d=el('details');d.open=open;d.append(el('summary',label));parent.append(d);return d;}
function syncCountry(){const active=fields.region.value==='country';fields.country.disabled=!active;fields.country.parentElement.hidden=!active;}
async function saveFilters(){
 const min=Number(fields.min.value),max=Number(fields.max.value),dog=Number(fields.dog.value),country=fields.country.value.trim().toUpperCase();
 if(![min,max,dog].every(x=>Number.isFinite(x)&&x>1&&x<=1e6)||min>max){text(filterStatusBox,'Use multipliers greater than 1, with minimum no larger than maximum.');return;}
 if(fields.region.value==='country'&&!/^[A-Z]{2}$/.test(country)){text(filterStatusBox,'Enter a two-letter country code, such as GB or BR.');fields.country.focus();return;}
 cfg={...cfg,min,max,dog,country,oddsFilters:fields.oddsFilters.checked,sex:fields.sex.value,region:fields.region.value,sports:[...sportBox.selectedOptions].map(o=>o.value),events:[...eventBox.selectedOptions].map(o=>o.value)};
 render();const saved=await savePrefs();text(filterStatusBox,saved?'Filters saved.':'Filters applied for this session; saving failed.');log('Filters applied',{sports:cfg.sports.length,events:cfg.events.length,countryMode:cfg.region});
}
async function savePlanSettings(){
 const budget=parseAmount(fields.budget.value);
 if(!Number.isSafeInteger(budget)||budget<2||budget>1000000000){text(planStatusBox,'Enter a total from $2 to $1b in whole dollars, for example 500m.');fields.budget.focus();return;}
 cfg={...cfg,budget,inline:fields.inline.checked,indicators:fields.indicators.checked,marketScope:fields.marketScope.value,inlineScope:fields.inlineScope.value,splitMode:fields.splitMode.value==='balanced'?'balanced':'protect',planVersion:2};
 render();const saved=await savePrefs();text(planStatusBox,saved?'Inline plan settings saved.':'Plan settings applied for this session; saving failed.');log('Inline plan settings applied',{budget,mode:cfg.splitMode,inline:cfg.inline,marketScope:cfg.marketScope});
}
function resetFilters(){
 cfg={...cfg,oddsFilters:false,min:1.3,max:2.5,dog:4,sex:'both',region:'all',country:'',sports:[],events:[],inlineScope:'all'};
 for(const box of [sportBox,eventBox])for(const o of box.options)o.selected=false;
 syncFields();render();void savePrefs().then(ok=>text(filterStatusBox,ok?'Filters reset. Losses and draw risks still reflect the actual market.':'Filters reset for this session.'));
}
function mount(){
 if(root){if(!uiStyle.isConnected)document.documentElement.append(uiStyle);if(!root.isConnected)document.body.append(root);return;}
 uiStyle=el('style');uiStyle.id='twsl-ui-css';uiStyle.textContent=`
 #tw-shortlist{position:fixed;width:380px;max-width:calc(100vw - 16px);z-index:2147483644!important;background:#151c27;color:#e5eaf2;border:1px solid #53647d;border-radius:12px;box-shadow:0 8px 28px #0009;font:13px/1.45 Arial,sans-serif;box-sizing:border-box;overflow:hidden}
 #tw-shortlist *{box-sizing:border-box}#tw-shortlist .twsl-bar{display:flex;align-items:center;gap:6px;padding:6px 8px;background:#24334b;touch-action:none;cursor:move;user-select:none}
 #tw-shortlist .twsl-bar strong{flex:1}#tw-shortlist button,#tw-shortlist input,#tw-shortlist select{font:inherit;background:#26344a;color:#fff;border:1px solid #718199;border-radius:5px;padding:7px;min-height:40px;max-width:100%}
 #tw-shortlist button{cursor:pointer;touch-action:manipulation}#tw-shortlist button:disabled{opacity:.55;cursor:default}#tw-shortlist .twsl-body{padding:10px;max-height:62vh;max-height:62dvh;overflow:auto;overscroll-behavior:contain}
 #tw-shortlist p{margin:6px 0}#tw-shortlist article{padding:9px 0;border-bottom:1px solid #445268}#tw-shortlist .twsl-torn{color:#b7b7b7}#tw-shortlist .twsl-web{color:#a4d8f4}#tw-shortlist .twsl-coverage{color:#f0c67f;font-size:12px;margin:7px 0}
 #tw-shortlist a.twsl-match{display:block;color:#9bd0ff!important;background:#203249;padding:6px;border-radius:5px;font-weight:bold;text-decoration:underline;overflow-wrap:anywhere;margin-bottom:4px}
 #tw-shortlist label{display:block;margin:9px 0}#tw-shortlist label>input:not([type=checkbox]),#tw-shortlist label>select{display:block;width:100%;margin-top:4px}
 #tw-shortlist label.twsl-check{display:flex;align-items:center;gap:8px;min-height:40px}#tw-shortlist input[type=checkbox]{width:20px;height:20px;min-height:20px;margin:0;flex:none;accent-color:#458cff;order:-1}
 #tw-shortlist .twsl-actions{display:flex;flex-wrap:wrap;gap:6px;margin:5px 0}#tw-shortlist .twsl-numbers{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:7px}#tw-shortlist .twsl-numbers input{min-width:0}
 #tw-shortlist summary{cursor:pointer;min-height:40px;display:list-item;padding:8px 0;color:#c6dbf5}#tw-shortlist details{margin:5px 0}#tw-shortlist details>details{padding-left:8px}#tw-shortlist [role=status]{overflow-wrap:anywhere}#tw-shortlist [hidden]{display:none!important}
 #tw-shortlist[data-twsl-view=collapsed]{width:48px;height:48px;border-radius:50%}#tw-shortlist[data-twsl-view=collapsed]>.twsl-bar,#tw-shortlist[data-twsl-view=collapsed]>.twsl-body{display:none}
 #tw-shortlist-token{display:none;width:48px;height:48px;border:0!important;font-size:25px!important;touch-action:none}#tw-shortlist[data-twsl-view=collapsed]>#tw-shortlist-token{display:block!important;visibility:visible!important;opacity:1!important}
 #tw-shortlist #tw-shortlist-support{position:static!important;inset:auto!important;width:100%!important;margin-top:12px}#tw-shortlist button:focus-visible,#tw-shortlist summary:focus-visible{outline:2px solid #a4d8f4}
 #tw-shortlist a{color:#91caff;text-decoration:underline}#tw-shortlist .twsl-muted{font-size:12px;color:#b1bdce}
 .twsl-list-signal{display:inline-flex!important;align-items:center;vertical-align:baseline;gap:4px;margin-right:7px;padding:0 4px;border-radius:4px;background:#101923;color:#b7c5d6;font:600 11px/1.6 Arial,sans-serif;white-space:nowrap;float:none!important}
 .twsl-list-signal .twsl-dot{font-size:14px;line-height:1}.twsl-list-signal.twsl-tier-yellow{color:#ffe568;background:#39310d}.twsl-list-signal.twsl-tier-green{color:#9bf0b4;background:#153324}.twsl-list-signal.twsl-tier-orange{color:#ffc17b;background:#432b13}.twsl-list-signal.twsl-tier-cover{color:#9de9f6;background:#16333d}.twsl-list-signal.twsl-tier-loss{color:#ffb3b3;background:#442428}.twsl-list-signal.twsl-tier-draw{color:#dcc3ff;background:#332746}
 .twsl-tier-unknown .twsl-signal-label{display:none!important}
 .bets-wrap .twsl-paper-save{font:inherit;background:#26344a;color:#c6d1df;border:1px solid #718199;border-radius:4px;min-height:36px;padding:6px;cursor:pointer}
 .bets-wrap .result.twsl-inline-target{display:flex!important;align-items:center;flex-wrap:wrap;gap:4px 8px;white-space:normal!important;min-width:0;line-height:1.4}
 .bets-wrap .twsl-inline-values{display:inline-flex;align-items:center;flex-wrap:wrap;gap:5px;margin-left:auto;max-width:100%;font:600 12px/1.5 Arial,sans-serif;vertical-align:middle}
 [data-twsl-owned] .twsl-stake,[data-twsl-owned] .twsl-profit,[data-twsl-owned] .twsl-loss,[data-twsl-owned] .twsl-even{display:inline-block;border-radius:5px;padding:2px 6px;white-space:nowrap;float:none!important}
 [data-twsl-owned] .twsl-stake{color:#90caff!important;background:#153451!important;border:1px solid #4488bd}
 [data-twsl-owned] .twsl-profit{color:#93f2b4!important;background:#163d29!important;border:1px solid #438c5c}
 [data-twsl-owned] .twsl-loss,#tw-shortlist .twsl-loss{color:#ffb3b3!important;background:#492225!important;border:1px solid #a95761}
 [data-twsl-owned] .twsl-even{color:#efcf8b!important;background:#3e3521!important;border:1px solid #928053}
 /* Only the compact launcher lives inside Torn's fixed-height market row. */
 .bets-wrap details.twsl-inline-plan{display:inline-block!important;position:static!important;float:none!important;clear:none!important;width:auto!important;height:auto!important;max-width:100%;margin:0 0 0 8px!important;padding:0!important;font:12px/1.4 Arial,sans-serif!important;color:#b9dcff;vertical-align:middle;overflow:hidden!important}
 .bets-wrap details.twsl-inline-plan>summary{display:block!important;position:static!important;float:none!important;width:auto!important;height:auto!important;list-style:none!important;cursor:pointer;padding:4px!important;color:#b9dcff!important;font:12px/1.4 Arial,sans-serif!important;white-space:normal!important}
 .bets-wrap details.twsl-inline-plan>summary::before{content:'▸ ';}.bets-wrap details.twsl-inline-plan>summary::-webkit-details-marker{display:none}
 .bets-wrap details.twsl-inline-plan>:not(summary){display:none!important}
 #twsl-plan-overlay{position:fixed!important;inset:0!important;z-index:2147483645!important;display:flex!important;align-items:center;justify-content:center;padding:12px!important;margin:0!important;background:#000a!important;box-sizing:border-box!important;isolation:isolate}
 #twsl-plan-overlay[hidden]{display:none!important}
 #twsl-plan-dialog{display:block!important;position:relative!important;float:none!important;width:600px!important;max-width:100%!important;max-height:calc(100vh - 24px)!important;max-height:calc(100dvh - 24px)!important;height:auto!important;margin:0!important;padding:0!important;overflow:auto!important;overscroll-behavior:contain;background:#151e2b!important;color:#e6edf7!important;border:1px solid #7192b5!important;border-radius:12px!important;box-shadow:0 12px 48px #000b!important;font:14px/1.5 Arial,sans-serif!important;text-align:left!important;white-space:normal!important}
 #twsl-plan-dialog *{box-sizing:border-box;float:none!important;position:static!important;white-space:normal!important}
 #twsl-plan-dialog .twsl-dialog-bar{display:flex!important;align-items:center!important;gap:10px;padding:12px!important;background:#233650!important}
 #twsl-plan-dialog h2{flex:1;font:600 16px/1.4 Arial,sans-serif!important;margin:0!important;padding:0!important;width:auto!important;height:auto!important;color:#ecf4ff!important}
 #twsl-plan-dialog button{display:inline-block!important;width:auto!important;height:auto!important;min-height:42px;padding:8px 12px!important;margin:0!important;border:1px solid #7192b5!important;border-radius:6px;background:#263b56!important;color:#fff!important;font:14px/1.4 Arial,sans-serif!important;cursor:pointer;touch-action:manipulation}
 #twsl-plan-dialog .twsl-dialog-content{display:block!important;padding:12px!important;width:100%!important;height:auto!important}
 #twsl-plan-dialog p{display:block!important;width:auto!important;height:auto!important;margin:0 0 12px!important;padding:0!important;font:14px/1.5 Arial,sans-serif!important;text-align:left!important;color:inherit!important;line-height:1.5!important;overflow-wrap:anywhere}
 #twsl-plan-dialog strong,#twsl-plan-dialog span{width:auto!important;height:auto!important}
 #twsl-plan-dialog .twsl-inline-external{color:#a4d8f4!important}
 #twsl-plan-dialog button:focus-visible,.bets-wrap .twsl-inline-plan summary:focus-visible{outline:2px solid #a4d8f4;outline-offset:2px}
 `;document.documentElement.append(uiStyle);
 root=el('section');root.id='tw-shortlist';root.dataset.twslView=cfg.collapsed?'collapsed':'expanded';root.setAttribute('aria-label','Bookie shortlist');
 const token=button('🎟️',()=>{uiTouched=true;cfg.collapsed=false;render();void savePrefs();});token.id='tw-shortlist-token';token.title='Open Bookie shortlist; drag to move';token.setAttribute('aria-label','Open Bookie shortlist');drag(token);
 const bar=el('div',undefined,'twsl-bar');gearButton=button('⚙️',()=>showSettings(settings.hidden));gearButton.id='twsl-settings-toggle';gearButton.title='Settings';gearButton.setAttribute('aria-label','Settings');gearButton.setAttribute('aria-expanded','false');
 const minimize=button('−',()=>{uiTouched=true;cfg.collapsed=true;render();placeTicket();void savePrefs();});minimize.setAttribute('aria-label','Minimize shortlist');bar.append(el('strong','🎟️ Bookie shortlist'),gearButton,minimize);drag(bar);
 body=el('div',undefined,'twsl-body');runtimeStatus=el('p',undefined,'twsl-runtime-status');runtimeStatus.setAttribute('role','status');runtimeStatus.hidden=true;storageAlert=el('p',undefined,'twsl-coverage');storageAlert.hidden=true;storageAlert.setAttribute('role','status');body.append(runtimeStatus,storageAlert);home=el('div');settings=el('section');settings.hidden=true;
 statusBox=el('div');statusBox.setAttribute('role','status');statusBox.hidden=true;
 const actions=el('div',undefined,'twsl-actions');externalButton=button('Check external odds',()=>void refreshExternal());externalButton.id='twsl-check-external';
 const recheck=button('Recheck',()=>{safeScan(true);render();note('Captured data rechecked. Open or reopen matches to capture prices.');});recheck.title='Recheck loaded markets; this does not request new prices';
 stopButton=button('Stop',cancelExternal);stopButton.id='twsl-stop';stopButton.hidden=true;bar.insertBefore(stopButton,gearButton);
 actions.append(externalButton,recheck);coverageBox=el('div',undefined,'twsl-coverage');resultBox=el('div');providerBox=el('p',undefined,'twsl-web');providerBox.setAttribute('role','status');
 inlineStatusBox=el('p');inlineStatusBox.setAttribute('role','status');home.append(statusBox,inlineStatusBox,actions,coverageBox,providerBox);
 rankedGroup=group(home,'Best captured returns');rankedGroup.addEventListener('toggle',()=>{if(rankedGroup.open)render();});rankedGroup.id='twsl-ranked-summary';rankedGroup.append(resultBox);
 const about=group(home,'Colors, coverage and method');coverageDetails=el('p');
 about.append(coverageDetails,el('p','Yellow: at least 5% net. Green: 2% to below 5%. Orange: above 0% to below 2%. Percentages use the LOWER team-win net divided by the total stake. These tiers are display thresholds, not win probabilities.'),el('p','Cyan Cover: opponent break-even cover with favorite upside, not profit on every result. Gray: unknown, stale, filtered or break-even. Red: a loss. Purple: uncovered draw risk. Open an unseen match to capture its prices. External quotes cannot fill missing Torn odds.'),el('p','Next 24 hours. Best returns ranks the worst calculated outcome, then favorite upside for ties. It is not a prediction of win probability. Positive two-way plans can be rare. A tie/push refunds both stakes, giving zero net. Verify accepted odds on both bets; existing wagers are not included.'));

 settings.append(button('← Back to shortlist',()=>showSettings(false)),el('p','Version '+VERSION));
 const planSettings=group(settings,'Stakes and display',true);
 const inlineField=field(planSettings,'inline','Show inline calculations','checkbox','');inlineField.checked=cfg.inline;inlineField.parentElement.className='twsl-check';
 field(planSettings,'budget','Total stake per match (e.g. 500m)','text',String(cfg.budget)).inputMode='decimal';
 const indicatorField=field(planSettings,'indicators','Show match-list indicators','checkbox','');indicatorField.checked=cfg.indicators;indicatorField.parentElement.className='twsl-check';
 planSettings.append(el('p','Blue = stake. Green = net profit. Red = loss. Two-outcome winner markets are the default.'));
 const advanced=group(planSettings,'Advanced plan options');
 select(advanced,'marketScope','Markets',[['twoWay','Two-outcome winners only'],['all','Also compare three-way (draw uncovered)']],cfg.marketScope);
 select(advanced,'splitMode','Stake split',[['protect','Automatic favorite focus + opponent cover'],['balanced','Balance the two winner returns']],cfg.splitMode);
 select(advanced,'inlineScope','Annotate',[['all','All loaded matches meeting filters'],['top5','Only the top five ranked matches']],cfg.inlineScope);
 advanced.append(el('p','Automatic mode seeks at least 10% net on both team wins, then gives all remaining stake to the odds favorite. If that target is impossible, it seeks break-even opponent cover. If neither works, the market is marked No protected split. This uses prices, not a measured win probability. Draws remain uncovered in three-way comparisons.'),el('p','New wagers only. Torn limits combined bets on one event to $1b, including existing bets. Check both accepted prices before committing.'));
 planStatusBox=el('p');planStatusBox.setAttribute('role','status');const savePlanButton=button('Save inline settings',()=>void savePlanSettings());savePlanButton.id='twsl-save-plan';planSettings.append(savePlanButton,planStatusBox);

 externalSettings=group(settings,'The Odds API (optional)');
 externalSettings.addEventListener('toggle',()=>{if(externalSettings.open)renderProvider();});
 const keyField=field(externalSettings,'key','The Odds API key (optional)','password','');keyField.spellcheck=false;keyField.setAttribute('autocapitalize','none');
 const apiLink=el('a','Get a key at the-odds-api.com');apiLink.href='https://the-odds-api.com/';apiLink.target='_blank';apiLink.rel='noopener noreferrer';keyField.parentElement.after(apiLink);
 const usage=group(externalSettings,'Free plan and monthly credits');usage.id='twsl-api-usage';
 usage.append(el('p','The Odds API free Starter plan includes 500 usage credits per month. Credits reset on the 1st of each month.'),el('p','Exact reset hour: 00:00 TCT (UTC) is unconfirmed in the provider’s public FAQ. The server-reported remaining credits are authoritative; this script never assumes a midnight refill.'),el('p','Save & test key uses no odds credits. Each uncached competition request uses up to one credit for one market and one region. Requests are manual, limited per batch, and cached for 5 minutes.'));
 const faq=el('a','Provider usage FAQ');faq.href='https://the-odds-api.com/manage/faqs.html';faq.target='_blank';faq.rel='noopener noreferrer';usage.append(faq);
 const providerTerms=el('a','The Odds API terms');providerTerms.href='https://the-odds-api.com/terms-and-conditions.html';providerTerms.target='_blank';providerTerms.rel='noopener noreferrer';
 externalSettings.append(el('p','No Torn key needed. Manual checks send your external key and competition, time and region filters to The Odds API. No betting history is sent. The catalog stays in memory for up to 24 hours and odds for 5 minutes.','twsl-muted'),providerTerms);
 keyField.addEventListener('input',()=>{keyStatus=keyField.value.trim()?'Key edited. Tap Save & test key.':key?'Current key active.':'No key entered.';text(keyStatusBox,keyStatus);});
 rememberBox=field(externalSettings,'remember','Remember key in userscript manager','checkbox','');rememberBox.parentElement.className='twsl-check';
 rememberBox.parentElement.hidden=!canRemember;
 externalSettings.append(el('p',canRemember?'Remember keeps a verified key on this device until replaced or forgotten.':'Session only. Re-enter the external key after a reload. Forget key also clears any previous TornPDA browser copy.','twsl-muted'));
 select(externalSettings,'providerRegion','Bookmaker region',[['eu','Europe'],['uk','United Kingdom'],['us','US'],['au','Australia']],cfg.providerRegion);
 const requestLimit=field(externalSettings,'externalLimit','Maximum competitions per manual check','number',cfg.externalLimit);requestLimit.min='1';requestLimit.max='20';requestLimit.step='1';
 const keyActions=el('div',undefined,'twsl-actions');testButton=button('Save & test key',()=>void loadSports());testButton.id='twsl-test-key';
 forgetButton=button('Forget key',async()=>{
  if(busy)return;
  key='';syncKeyField();rememberBox.checked=false;clearExternal();keyStatus='Removing key...';providerStatus='External: not checked.';setBusy(true);
  try{keyStatus=await storeKey('')?'Key removed.':'Key cleared from memory. Previous storage could not be cleared.';}finally{setBusy(false);}
 });
 keyActions.append(testButton,forgetButton);keyStatusBox=el('p',undefined,'twsl-web');keyStatusBox.setAttribute('role','status');providerSettingsBox=el('p',undefined,'twsl-web');externalSettings.append(keyActions,keyStatusBox,providerSettingsBox);
 const filters=group(settings,'Advanced filters');const useOdds=field(filters,'oddsFilters','Apply favorite/opponent odds limits','checkbox','');useOdds.checked=cfg.oddsFilters;useOdds.parentElement.className='twsl-check';
 const numbers=el('div',undefined,'twsl-numbers');filters.append(numbers);
 for(const [k,t]of [['min','Favorite min'],['max','Favorite max'],['dog','Opponent min']]){const n=field(numbers,k,t,'number',cfg[k]);n.step='0.01';n.min='1.01';n.inputMode='decimal';}
 select(filters,'sex','Event category',[['both','Both, including unknown'],['men','Men only, explicitly identified'],['women','Women only, explicitly identified']],cfg.sex);
 select(filters,'region','Event country (not team nationality)',[['all','All countries, including unknown'],['us','United States'],['country','Specific country'],['international','Outside US, known countries only']],cfg.region).addEventListener('change',syncCountry);
 field(filters,'country','Two-letter country code, e.g. GB, BR','text',cfg.country).maxLength=2;syncCountry();
 const selections=group(filters,'Choose sports or matches');sportBox=select(selections,'sports','Sports: none selected means all',[],null);sportBox.multiple=true;sportBox.size=4;
 eventBox=select(selections,'events','Matches: none selected means all',[],null);eventBox.multiple=true;eventBox.size=4;
 selections.append(button('Use all sports and matches',()=>{for(const box of [sportBox,eventBox])for(const o of box.options)o.selected=false;}));
 filterStatusBox=el('p');filterStatusBox.setAttribute('role','status');const saveButton=button('Save filters',()=>void saveFilters());saveButton.id='twsl-save-filters';filters.append(saveButton,button('Reset filters',resetFilters),filterStatusBox);
 journalGroup=group(settings,'Local performance journal');journalGroup.id='twsl-journal';
 const track=field(journalGroup,'trackPaper','Auto-save positive two-way paper plans','checkbox','');track.checked=cfg.trackPaper;track.parentElement.className='twsl-check';
 track.addEventListener('change',async()=>{cfg.trackPaper=track.checked;await savePrefs();render();});
 journalGroup.append(el('p','Paper plans are hypothetical. Enter results after settlement; actual totals are recorded separately. Nothing reads or places your bets. First snapshot per event/market only. Up to 200 records; oldest settled records are replaced when full. Export for longer history.','twsl-muted'));
 journalStatusBox=el('p');journalStatusBox.setAttribute('role','status');journalBox=el('div');
 journalGroup.append(button('Export journal',exportJournal),button('Clear journal',async()=>{if(!window.confirm('Clear all local paper plans and manually reported totals? Export first to keep them.'))return;journal=[];cfg.trackPaper=false;fields.trackPaper.checked=false;const [ok]=await Promise.all([saveJournal(),savePrefs()]);journalSignature='';renderJournal();text(journalStatusBox,ok?'Journal cleared; auto-recording paused.':'Could not clear saved history.');}),journalStatusBox,journalBox);
 journalGroup.addEventListener('toggle',()=>{if(journalGroup.open)renderJournal();});
 const diagnostics=group(settings,'Diagnostics and support'),debugActions=el('div',undefined,'twsl-actions twsl-debug-actions');debugActions.append(button('🪲',()=>MyDebug.toggleView()),button('📋 Copy Logs to Clipboard',function(){void MyDebug.copy(this);}));diagnostics.append(debugActions,button('Reset ticket position',()=>{uiTouched=true;cfg.collapsed=true;syncView();placeTicket(true);void savePrefs();}));
 const host=el('div');host.id='tw-shortlist-support-host';diagnostics.append(host);
 const privacy=group(settings,'Storage and privacy');storageBox=el('p','Checking storage');storageBox.id='twsl-storage';
 privacy.append(storageBox,el('p','Preferences and up to 200 journal entries stay on this device. TornPDA uses native storage where available. Other installations use manager storage or a browser fallback. Existing data is copied on first native use. Clearing the journal removes its active copy. No bets are placed or betting history sent.'));
 body.append(home,settings);root.append(token,bar,body);document.body.append(root);
 diagnostics.addEventListener('toggle',()=>{
  if(!diagnostics.open)return;
  try{
   if(!support)support=new SupportModule({containerId:'tw-shortlist-support',styleId:'tw-shortlist-support-css',getParent:()=>host});
   else if(!support.isContainerConnected())support.injectUI();
  }catch(error){reportRuntime('support module',error);}
 });
 syncView();
}
function relevantMutation(m){
 const n=m.target.nodeType===1?m.target:m.target.parentElement;
 if(n?.closest('#tw-shortlist,[id^="tw-debug-"],[id^="twsl-"],[data-twsl-owned]'))return false;
 if(m.type==='childList'){
  if(!m.addedNodes.length&&!m.removedNodes.length)return false;
  let own=true;
  for(const node of m.addedNodes)if(node.nodeType!==1||!node.hasAttribute('data-twsl-owned')){own=false;break;}
  if(own)for(const node of m.removedNodes)if(!selfRemoved.has(node)){own=false;break;}
  if(own)return false;
 }
 if(m.type==='attributes'&&m.attributeName==='class'){
  const withoutOwn=s=>String(s||'').split(/\s+/).filter(x=>x&&x!=='twsl-inline-target').sort().join(' ');
  if(withoutOwn(m.oldValue)===withoutOwn(n.className)&&ownClassState.get(n)===n.className)return false;
 }
 const native='.matchName,[class*="matchName___"],ul.pop-game,ul.bets-wrap,ul.pop-list,li.c-pointer,li.disabled';
 // Countdown-only text and unrelated widgets do not need another price parse.
 if(n?.closest('.countdown'))return false;
 // Multiple tick changes to the same connected subtree share one frame.
 if(m.type==='characterData'&&dirtyCards.size&&dirtyCards.has(n?.closest(CARD_SELECTOR)))return false;
 if(!n?.closest(native)){
  if(m.type!=='childList')return false;
  let found=false;
  for(const nodes of [m.addedNodes,m.removedNodes]){
   for(const x of nodes)if(x.nodeType===1&&(x.matches(native)||(x.firstElementChild&&x.querySelector(native)))){found=true;break;}
   if(found)break;
  }
  if(!found)return false;
 }
 const card=n?.closest(CARD_SELECTOR);
 if(card&&cardStates.has(card)){
  dirtyCards.add(card);const heading=cardStates.get(card).heading;
  if(!heading.isConnected||!heading.matches(HEADING_SELECTOR)||!card.contains(heading))discoverCards=true;
 }else discoverCards=true;
 return true;
}
let ready=false,bootStarted=false,uiTouched=false,runtimeStatus,recoveryUI,bodyObserver,mainObserver;
const readState=new Map(),runtimeErrors=new Set(),STORAGE_READ_MS=1800;
function boundedRead(value){
 if(!value||typeof value.then!=='function')return Promise.resolve(value);
 // Deadline for an asynchronous STORAGE bridge, never for finding page DOM.
 return new Promise((resolve,reject)=>{const timer=setTimeout(()=>reject(new Error('Storage deadline')),STORAGE_READ_MS);
  Promise.resolve(value).then(v=>{clearTimeout(timer);resolve(v);},e=>{clearTimeout(timer);reject(e);});});
}
function syncView(){
 if(!root)return;const view=cfg.collapsed?'collapsed':'expanded';if(root.dataset.twslView!==view)root.dataset.twslView=view;
 root.style.setProperty('display','block','important');root.style.setProperty('visibility','visible','important');
 clamp();
}
function reportRuntime(stage,error){
 const kind=error&&typeof error.name==='string'?error.name:'Error',id=stage+'|'+kind;
 if(!runtimeErrors.has(id)){runtimeErrors.add(id);log('Runtime stage failed',{stage,kind,version:VERSION},'ERROR');}
 if(runtimeStatus){runtimeStatus.hidden=false;text(runtimeStatus,'A '+stage+' error occurred. The ticket and diagnostics remain available. Copy logs in Diagnostics and support.');}
 if(!root?.isConnected)rescue();
}
function rescue(){
 if(!document.body)return;
 if(recoveryUI?.isConnected)return;
 recoveryUI=el('section');recoveryUI.id='twsl-rescue';recoveryUI.style.cssText='position:fixed!important;right:12px!important;top:150px!important;z-index:2147483646!important;max-width:calc(100vw - 24px);background:#152236;color:white;padding:8px;border:2px solid #81cfff;border-radius:12px;font:14px/1.5 Arial';
 const panel=el('div');panel.hidden=true;
 panel.append(el('p','Bookie startup needs attention. Copy the logs, then reload.'),button('🪲',()=>MyDebug.toggleView()),button('📋 Copy Logs to Clipboard',function(){void MyDebug.copy(this);}),button('Reload Bookie',()=>location.reload()));
 recoveryUI.append(button('🎟️ Bookie recovery',()=>{panel.hidden=!panel.hidden;}),panel);document.body.append(recoveryUI);
}
function syncFields(){
 for(const [name,node]of Object.entries(fields)){
  if(!Object.prototype.hasOwnProperty.call(cfg,name)||name==='sports'||name==='events')continue;
  if(node.type==='checkbox')node.checked=!!cfg[name];else node.value=String(cfg[name]??'');
 }
 syncCountry();
}
function loadingControls(loading){
 for(const node of root.querySelectorAll('input,select,button')){
  if(node.id==='tw-shortlist-token'||node.closest('.twsl-bar,.twsl-debug-actions'))continue;
  if(loading&&!node.disabled){node.dataset.twslLoading='';node.disabled=true;}
  else if(!loading&&node.hasAttribute('data-twsl-loading')){node.disabled=false;node.removeAttribute('data-twsl-loading');}
 }
 if(!loading){syncCountry();rememberBox.disabled=!canRemember;}
}
function safeScan(force=false){try{scanDOM(force);return true;}catch(error){events.clear();rosterChanged=true;domMarkets=[];discoverCards=true;reportRuntime('market capture',error);return false;}}
function render(){
 if(!ready){syncView();return;}
 if(!isActivePage())return;
 try{renderContent();syncView();}catch(error){reportRuntime('calculation display',error);}
}
function viewportBounds(){
 const v=window.visualViewport,w=v?.width||innerWidth||360,h=v?.height||innerHeight||640;
 return {left:Math.max(0,v?.offsetLeft||0),top:Math.max(0,v?.offsetTop||0),width:w,height:h};
}
function ticketObstructed(x,y){
 if(typeof document.elementsFromPoint!=='function')return false;
 for(const [dx,dy]of [[8,8],[24,24],[40,40]]){
  for(const hit of document.elementsFromPoint(x+dx,y+dy).slice(0,12)){
   if(hit===root||root?.contains(hit)||hit.closest('[id^="twsl-"],[id^="tw-debug-"]'))continue;
   for(let node=hit;node&&node!==document.body;node=node.parentElement){
    const position=getComputedStyle(node).position;
    if(position==='fixed'||position==='sticky')return true;
   }
  }
 }return false;
}
function placeTicket(reset=false){
 if(!root)return;const v=viewportBounds(),maxX=v.left+Math.max(0,v.width-56),maxY=v.top+Math.max(0,v.height-56);
 if(reset||!Number.isFinite(cfg.x)||!Number.isFinite(cfg.y))Object.assign(cfg,{x:maxX,y:Math.min(maxY,v.top+150)});
 clamp();if(!cfg.collapsed||!ticketObstructed(cfg.x,cfg.y))return;
 const candidates=[[maxX,v.top+150],[v.left+8,v.top+150],[maxX,v.top+v.height*.6],[v.left+8,v.top+v.height*.6],[maxX,v.top+v.height-160],[v.left+8,v.top+v.height-160]];
 for(const [x,y]of candidates){const px=Math.max(v.left+4,Math.min(x,maxX)),py=Math.max(v.top+4,Math.min(y,maxY));if(!ticketObstructed(px,py)){Object.assign(cfg,{x:px,y:py});clamp();log('Ticket repositioned',{reason:'overlapping floating control'});break;}}
}
// Observe page structure cheaply. Restrict noisy attributes and text to the
// native Bookie lists (or the card itself on alternate layouts).
function pageAway(){
 return document.hidden||(!onPDA&&typeof document.hasFocus==='function'&&!document.hasFocus());
}
let marketObserver,watchedLists=new Set(),inactive=pageAway(),routeEpoch=0;
let bookieSearch=location.search,onBookie=true;
function isActivePage(){
 if(document.hidden||inactive||location.pathname!=='/page.php')return false;
 if(location.search!==bookieSearch){
  bookieSearch=location.search;onBookie=new URLSearchParams(bookieSearch).get('sid')==='bookie';
 }
 return onBookie;
}
function observeMarketLists(cards){
 if(!marketObserver)return;
 const next=new Set(document.querySelectorAll('ul.pop-list'));
 for(const card of cards.keys())if(!card.closest('ul.pop-list'))next.add(card);
 if(next.size===watchedLists.size&&[...next].every(n=>watchedLists.has(n)))return;
 marketObserver.disconnect();watchedLists=next;
 const options={subtree:true,characterData:true,attributes:true,attributeOldValue:true,attributeFilter:['disabled','aria-disabled','class','title','data-start-timestamp','data-start-time','data-start','datetime','href','value','placeholder']};
 for(const n of next)marketObserver.observe(n,options);
}
function observePage(){
 if(mainObserver)return;
 const onChanges=ms=>{
  if(!isActivePage())return;
  let changed=!root?.isConnected||!uiStyle?.isConnected||!!(planHeader&&!planOverlay?.isConnected);
  for(const m of ms){
   try{if(relevantMutation(m))changed=true;}catch(error){reportRuntime('page observer',error);}
  }
  if(changed)schedule();
 };
 marketObserver=new MutationObserver(onChanges);mainObserver=new MutationObserver(onChanges);
 mainObserver.observe(document.documentElement,{childList:true,subtree:true});
 const pause=()=>{
  if(inactive)return;
  inactive=true;routeEpoch++;cancelExternal();
  clearTimeout(expiryTimer);expiryAt=0;
  if(frame){cancelAnimationFrame(frame);frame=0;}
 };
 const resume=()=>{
  if(pageAway()){pause();return;}
  const wasInactive=inactive;inactive=false;
  if(!isActivePage())return;
  if(wasInactive)for(const card of cardStates.keys())dirtyCards.add(card);
  if(!root?.isConnected||!uiStyle?.isConnected)mount();
  placeTicket();schedule(true);
 };
 const navigate=()=>{
  routeEpoch++;cancelExternal();
  if(!isActivePage())return;
  for(const [card,state]of cardStates)if(card.classList.contains('active')||state.expanded||!state.r)dirtyCards.add(card);
  schedule(true);
 };
 window.addEventListener('hashchange',navigate);
 window.addEventListener('popstate',navigate);
 window.addEventListener('resize',()=>{if(isActivePage())placeTicket();});
 window.visualViewport?.addEventListener('resize',clamp);
 window.addEventListener('pageshow',resume);
 window.addEventListener('pagehide',pause);
 window.addEventListener('blur',pause);
 window.addEventListener('focus',()=>{if(inactive)resume();});
 document.addEventListener('visibilitychange',()=>{if(document.hidden)pause();else resume();});
}
async function boot(){
 log('Startup begun',{version:VERSION,bodyPresent:!!document.body,readyState:document.readyState});
 try{
  mount();syncView();placeTicket();loadingControls(true);text(runtimeStatus,'Loading saved settings...');runtimeStatus.hidden=false;observePage();
  log('Interface mounted',{version:VERSION});
  const [{settings:raw,journal:history},savedKey]=await Promise.all([loadPreferences(),loadSavedKey()]);
  const earlyUI={x:cfg.x,y:cfg.y,collapsed:cfg.collapsed},stored=raw;
  cfg={...defaults};
  if(stored&&typeof stored==='object'&&!Array.isArray(stored))for(const k of Object.keys(defaults))if(Object.prototype.hasOwnProperty.call(stored,k))cfg[k]=stored[k];
  if(!Array.isArray(cfg.sports))cfg.sports=[];if(!Array.isArray(cfg.events))cfg.events=[];
  cfg.sports=cfg.sports.filter(x=>typeof x==='string');cfg.events=cfg.events.filter(x=>typeof x==='string');
  if(![cfg.min,cfg.max,cfg.dog].every(x=>Number.isFinite(x)&&x>1&&x<=1e6)||cfg.min>cfg.max)Object.assign(cfg,{min:1.3,max:2.5,dog:4});
  if(!['both','men','women'].includes(cfg.sex))cfg.sex='both';if(!['all','us','country','international'].includes(cfg.region))cfg.region='all';
  if(!['eu','us','uk','au'].includes(cfg.providerRegion))cfg.providerRegion='eu';cfg.country=String(cfg.country||'').toUpperCase();
  if(!Number.isSafeInteger(cfg.budget)||cfg.budget<2||cfg.budget>1000000000)cfg.budget=defaults.budget;
  if(stored?.planVersion!==2||!['balanced','protect'].includes(cfg.splitMode))cfg.splitMode='protect';cfg.planVersion=2;
  if(!['all','top5'].includes(cfg.inlineScope))cfg.inlineScope='all';
  cfg.inline=cfg.inline!==false;cfg.indicators=cfg.indicators!==false;cfg.oddsFilters=cfg.oddsFilters===true;cfg.collapsed=cfg.collapsed!==false;
  cfg.marketScope=cfg.marketScope==='all'?'all':'twoWay';cfg.trackPaper=cfg.trackPaper===true;delete cfg.includeDraw;
  if(!Number.isInteger(cfg.externalLimit)||cfg.externalLimit<1||cfg.externalLimit>20)cfg.externalLimit=5;
  if(uiTouched)Object.assign(cfg,earlyUI);
  try{journal=loadJournal(history);}catch(error){readState.set('journal','failed');reportRuntime('saved journal',error);}
  if(readState.get('journal')==='failed')cfg.trackPaper=false;
  key=savedKey;keyStatus=key?'Saved key loaded. Tap Save & test key to verify it.':canRemember?'No key saved.':'The external key stays in memory until you reload.';
  if(readState.get('key')==='failed')keyStatus='Could not read saved key. External odds remain optional; reload to retry.';
  ready=true;mount();syncFields();rememberBox.checked=canRemember&&!!key;syncKeyField();loadingControls(false);syncView();placeTicket();
  const failed=[...readState].filter(([,state])=>state==='failed').map(([name])=>name);
  runtimeStatus.hidden=!failed.length;text(runtimeStatus,failed.length?'Could not load '+failed.join(', ')+'. Defaults apply for this session. Unread preferences and journal will not be overwritten; reload to retry.':'');
  text(storageBox,'Settings and journal · '+(failed.some(k=>k!=='key')?'Read problem, see warning':backends.get('settings')));
  for(const k of migrateKeys)if(k!=='journal'||history.length===journal.length)void enqueueSave(k);
  if(isActivePage()){safeScan(true);render();}log('Ready',{version:VERSION,mode:'partial-coverage',keyPresent:!!key,storage:backends.get("settings")||"session",storageFailures:failed});
 }catch(error){reportRuntime('startup',error);if(root){syncView();loadingControls(true);}rescue();}
}
function startWhenBodyExists(){
 if(bootStarted||!document.body)return;bootStarted=true;bodyObserver?.disconnect();
 // Run after the entire IIFE has initialized the embedded SupportModule class.
 Promise.resolve().then(boot).catch(error=>reportRuntime('startup',error));
}
hook();
if(document.body)startWhenBodyExists();
else {bodyObserver=new MutationObserver(startWhenBodyExists);bodyObserver.observe(document,{childList:true,subtree:true});startWhenBodyExists();}

/*
 * Donation UI Module
 * Version 1.4
 *
 * Reusable support/donation UI for Torn.com userscripts.
 *
 * Features:
 *   - Animated Buy Me a Coffee button
 *   - Animated coffee cup with squash-and-stretch movement
 *   - Animated steam
 *   - Animated coffee fill
 *   - Hover-to-fill coffee effect
 *   - Periodic diagonal button gleam
 *   - Animated liquid-style label transition
 *   - Torn Xanax-tip button
 *   - MutationObserver persistence against Torn/React DOM changes
 *   - TornPDA/mobile-compatible DOM implementation
 *   - Reduced-motion accessibility support
 *
 * License: BSD-3-Clause
 *
 * Copyright (c) 2026 ShavedW00kie
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * 1. Redistributions of source code must retain the above copyright notice,
 *    this list of conditions and the following disclaimer.
 *
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 *
 * 3. Neither the name of the copyright holder nor the names of its
 *    contributors may be used to endorse or promote products derived from
 *    this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 * "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 * LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
 * A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
 * HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 * SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 * LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

// Embedded in the Bookie settings. The host manages attachment and styling.

    /* ============================================================
     * CONFIGURATION
     * ============================================================ */

    const DEFAULT_CONFIG = Object.freeze({
        bmcId: "bittick1c",
        tornUserId: "2954173",

        containerId: "thawookie-support-module",
        styleId: "thawookie-support-module-style"
    });

    /*
     * Unique counter used for SVG clipPath IDs.
     *
     * SVG IDs are document-global. If multiple instances of this
     * module are ever created, sharing a clipPath ID can cause one
     * SVG to reference another SVG's clipping path.
     */
    let coffeeInstanceCount = 0;

    /* ============================================================
     * SUPPORT MODULE
     * ============================================================ */

    class SupportModule {
        constructor(config = {}) {
            this.config = {
                ...DEFAULT_CONFIG,
                ...config
            };

            this.observer = null;
            this.observerAttached = false;
            this.isInjecting = false;
            this.destroyed = false;

            this.init();
        }

        /* ========================================================
         * INITIALIZATION
         * ======================================================== */

        init() {
            if (this.destroyed) {
                return;
            }

            if (!this.getBody()) {
                if (document.readyState === "loading") {
                    document.addEventListener(
                        "DOMContentLoaded",
                        () => this.init(),
                        { once: true }
                    );
                }

                return;
            }

            this.injectStyles();
            this.injectUI();
            // The host reattaches this settings panel.
        }

        /* ========================================================
         * DOM HELPERS
         * ======================================================== */

        getBody() {
            return this.config.getParent?.() || null;
        }

        getContainer() {
            return document.getElementById(
                this.config.containerId
            );
        }

        isContainerConnected() {
            const container = this.getContainer();

            return Boolean(
                container &&
                container.isConnected
            );
        }

        /* ========================================================
         * STYLE INJECTION
         * ======================================================== */

        injectStyles() {
            if (this.destroyed) {
                return;
            }

            if (document.getElementById(this.config.styleId)) {
                return;
            }

            const styles = `
                /* =================================================
                 * DONATION CONTAINER
                 * ================================================= */

                #${this.config.containerId} {
                    position: fixed;
                    bottom: 20px;
                    right: 20px;
                    z-index: 2147483640;
                    display: flex;
                    flex-direction: column;
                    gap: 10px;
                    font-family: Arial, sans-serif;
                    box-sizing: border-box;
                    touch-action: manipulation;
                }

                /* =================================================
                 * GENERIC SUPPORT BUTTON
                 * ================================================= */

                #${this.config.containerId} .tw-support-btn {
                    box-sizing: border-box;
                    display: flex;
                    align-items: center;
                    justify-content: center;
                    min-height: 40px;
                    padding: 10px 15px;
                    border-radius: 8px;
                    font-size: 13px;
                    font-weight: bold;
                    line-height: 1.2;
                    text-align: center;
                    text-decoration: none !important;
                    cursor: pointer;
                    user-select: none;
                    -webkit-tap-highlight-color: transparent;
                    touch-action: manipulation;
                }

                #${this.config.containerId} .tw-support-btn:focus-visible {
                    outline: 2px solid #ffffff;
                    outline-offset: 2px;
                }

                /* =================================================
                 * BUY ME A COFFEE BUTTON
                 *
                 * Visual design ported from the supplied animated
                 * coffee-button implementation:
                 *
                 *   #FFDD00 yellow
                 *   black foreground
                 *   6px radius
                 *   6px 12px compact padding
                 *   11px / 600 typography
                 *   animated glare
                 *   animated cup
                 * ================================================= */

                #${this.config.containerId} .tw-bmc {
                    position: relative;
                    overflow: hidden;
                    isolation: isolate;

                    display: flex;
                    align-items: center;
                    justify-content: center;
                    gap: 6px;

                    width: 100%;
                    min-width: 170px;
                    min-height: 40px;

                    padding: 6px 12px;

                    background: #FFDD00;
                    color: #000000 !important;

                    border: 1px solid #FFDD00;
                    border-radius: 6px;

                    font-size: 11px;
                    font-weight: 600;
                    line-height: 1.2;

                    text-decoration: none !important;

                    box-sizing: border-box;

                    transition:
                        opacity 0.15s ease,
                        transform 0.15s ease;
                }

                /*
                 * Keep all actual button contents above the
                 * animated specular highlight.
                 */
                #${this.config.containerId} .tw-bmc > * {
                    position: relative;
                    z-index: 1;
                }

                /*
                 * Subtle interaction feedback.
                 *
                 * Hover is deliberately opacity-based rather than
                 * relying on desktop-only behavior for functionality.
                 * The button remains fully usable through touch.
                 */
                #${this.config.containerId} .tw-bmc:hover {
                    opacity: 0.9;
                }

                #${this.config.containerId} .tw-bmc:active {
                    transform: scale(0.97);
                }

                /* =================================================
                 * COFFEE CUP - SQUASH & STRETCH
                 * ================================================= */

                @keyframes tw-coffee-cup-hop {
                    0% {
                        transform:
                            translateY(0)
                            scale(1, 1);
                    }

                    18% {
                        transform:
                            translateY(0.5px)
                            scale(1.08, 0.9);
                    }

                    32% {
                        transform:
                            translateY(-2px)
                            scale(0.94, 1.08);
                    }

                    50% {
                        transform:
                            translateY(-3px)
                            scale(1, 1);
                    }

                    68% {
                        transform:
                            translateY(0)
                            scale(1.1, 0.88);
                    }

                    84% {
                        transform:
                            translateY(0)
                            scale(0.97, 1.03);
                    }

                    100% {
                        transform:
                            translateY(0)
                            scale(1, 1);
                    }
                }

                #${this.config.containerId} .tw-coffee-cup {
                    position: relative;
                    display: inline-flex;
                    flex-shrink: 0;

                    transform-origin: 50% 100%;

                    animation:
                        tw-coffee-cup-hop
                        2.4s
                        cubic-bezier(0.4, 0, 0.5, 1)
                        infinite;
                }

                /*
                 * Cup outline remains above the steam.
                 */
                #${this.config.containerId} .tw-coffee-cup > svg {
                    position: relative;
                    z-index: 1;
                    display: block;
                }

                /* =================================================
                 * STEAM
                 * ================================================= */

                #${this.config.containerId} .tw-coffee-cup::before,
                #${this.config.containerId} .tw-coffee-cup::after {
                    content: "";

                    position: absolute;

                    bottom: 74%;

                    width: 2px;
                    height: 4px;

                    border-radius: 999px;

                    background:
                        linear-gradient(
                            to top,
                            rgba(90, 58, 36, 0.5),
                            rgba(90, 58, 36, 0)
                        );

                    opacity: 0;

                    pointer-events: none;

                    will-change:
                        transform,
                        opacity;
                }

                #${this.config.containerId} .tw-coffee-cup::before {
                    left: 27%;

                    animation:
                        tw-coffee-steam
                        2.8s
                        ease-out
                        infinite;
                }

                #${this.config.containerId} .tw-coffee-cup::after {
                    left: 45%;

                    animation:
                        tw-coffee-steam
                        2.8s
                        ease-out
                        infinite;

                    animation-delay: -1.4s;
                }

                @keyframes tw-coffee-steam {
                    0% {
                        opacity: 0;

                        transform:
                            translateY(2px)
                            scale(0.6, 0.5)
                            skewX(0deg);
                    }

                    30% {
                        opacity: 0.7;

                        transform:
                            translateY(0)
                            scale(1, 0.9)
                            skewX(4deg);
                    }

                    65% {
                        opacity: 0.4;

                        transform:
                            translateY(-3px)
                            scale(0.85, 1.2)
                            skewX(-5deg);
                    }

                    100% {
                        opacity: 0;

                        transform:
                            translateY(-5px)
                            scale(0.5, 1.5)
                            skewX(6deg);
                    }
                }

                /* =================================================
                 * COFFEE FILL
                 * ================================================= */

                #${this.config.containerId} .tw-coffee-fill {
                    transform: scaleY(0.15);
                    transform-origin: 50% 100%;

                    animation:
                        tw-coffee-refill
                        7s
                        cubic-bezier(0.45, 0, 0.55, 1)
                        infinite;
                }

                @keyframes tw-coffee-refill {
                    0% {
                        transform: scaleY(0.15);
                    }

                    30% {
                        transform: scaleY(0.95);
                    }

                    55% {
                        transform: scaleY(0.75);
                    }

                    80% {
                        transform: scaleY(0.3);
                    }

                    100% {
                        transform: scaleY(0.15);
                    }
                }

                /*
                 * Hover overrides the normal coffee cycle and fills
                 * the cup completely.
                 */
                #${this.config.containerId}
                .tw-bmc:hover
                .tw-coffee-fill {
                    animation:
                        tw-coffee-fill-to-full
                        0.45s
                        cubic-bezier(0.4, 0, 0.2, 1)
                        forwards;
                }

                @keyframes tw-coffee-fill-to-full {
                    to {
                        transform: scaleY(1);
                    }
                }

                /* =================================================
                 * SPECULAR GLEAM
                 * ================================================= */

                /*
                 * A soft diagonal highlight sweeps across the
                 * yellow button every five seconds.
                 */
                #${this.config.containerId} .tw-bmc::after {
                    content: "";

                    position: absolute;

                    top: 0;
                    bottom: 0;
                    left: -60%;

                    width: 45%;

                    pointer-events: none;

                    background:
                        linear-gradient(
                            100deg,
                            transparent 0%,
                            rgba(255, 255, 255, 0.15) 35%,
                            rgba(255, 255, 255, 0.75) 50%,
                            rgba(255, 255, 255, 0.15) 65%,
                            transparent 100%
                        );

                    transform: skewX(-18deg);

                    will-change: transform;

                    animation:
                        tw-coffee-glare
                        5s
                        cubic-bezier(0.5, 0, 0.5, 1)
                        infinite;
                }

                @keyframes tw-coffee-glare {
                    0% {
                        transform:
                            translateX(0)
                            skewX(-18deg);
                    }

                    22%,
                    100% {
                        transform:
                            translateX(400%)
                            skewX(-18deg);
                    }
                }

                /* =================================================
                 * LIQUID LABEL TRANSITION
                 * ================================================= */

                #${this.config.containerId} .tw-coffee-label {
                    display: grid;
                    align-items: center;
                    justify-items: center;

                    min-width: 0;
                }

                #${this.config.containerId} .tw-coffee-label > span {
                    grid-area: 1 / 1;

                    white-space: nowrap;

                    transform-origin: 50% 50%;

                    will-change:
                        opacity,
                        transform,
                        filter;

                    animation:
                        tw-coffee-label-drip
                        7s
                        cubic-bezier(0.65, 0, 0.35, 1)
                        infinite;
                }

                /*
                 * The second label is exactly 50% out of phase,
                 * creating the alternating liquid transition.
                 */
                #${this.config.containerId}
                .tw-coffee-label
                > span:nth-child(2) {
                    animation-delay: -3.5s;
                }

                @keyframes tw-coffee-label-drip {
                    0%,
                    34% {
                        opacity: 1;

                        transform:
                            translateY(0)
                            scale(1, 1);

                        filter: blur(0);
                    }

                    38% {
                        opacity: 0.5;

                        transform:
                            translateY(2px)
                            scale(0.94, 1.08);

                        filter: blur(1.2px);
                    }

                    42% {
                        opacity: 0;

                        transform:
                            translateY(9px)
                            scale(1.06, 0.5);

                        filter: blur(4px);
                    }

                    42.01%,
                    92% {
                        opacity: 0;

                        transform:
                            translateY(-9px)
                            scale(1.06, 0.5);

                        filter: blur(4px);
                    }

                    96% {
                        opacity: 1;

                        transform:
                            translateY(1px)
                            scale(1.05, 0.9);

                        filter: blur(0);
                    }

                    98% {
                        opacity: 1;

                        transform:
                            translateY(0)
                            scale(0.99, 1.03);

                        filter: blur(0);
                    }

                    100% {
                        opacity: 1;

                        transform:
                            translateY(0)
                            scale(1, 1);

                        filter: blur(0);
                    }
                }

                /* =================================================
                 * TORN TIP BUTTON
                 * ================================================= */

                #${this.config.containerId} .tw-torn-tip {
                    background-color: #8ab63d;
                    color: #ffffff !important;

                    border: 1px solid #6a8c2f;

                    box-shadow:
                        0 4px 6px rgba(0, 0, 0, 0.3);

                    transition:
                        transform 0.2s ease,
                        background-color 0.2s ease;
                }

                #${this.config.containerId} .tw-torn-tip:active {
                    transform: scale(0.95);
                }

                /* =================================================
                 * REDUCED MOTION
                 * ================================================= */

                @media (prefers-reduced-motion: reduce) {
                    #${this.config.containerId}
                    .tw-coffee-cup {
                        animation: none;
                    }

                    #${this.config.containerId}
                    .tw-coffee-cup::before,
                    #${this.config.containerId}
                    .tw-coffee-cup::after {
                        animation: none;
                        opacity: 0;
                    }

                    #${this.config.containerId}
                    .tw-coffee-fill {
                        animation: none;
                        transform: scaleY(0.8);
                    }

                    #${this.config.containerId}
                    .tw-coffee-label > span {
                        animation: none;
                        opacity: 0;
                        filter: none;
                        transform: none;
                    }

                    #${this.config.containerId}
                    .tw-coffee-label
                    > span:nth-child(2) {
                        opacity: 1;
                    }

                    #${this.config.containerId}
                    .tw-bmc::after {
                        animation: none;
                        opacity: 0;
                    }
                }

                /* =================================================
                 * MOBILE / TORN PDA
                 * ================================================= */

                @media (max-width: 480px) {
                    #${this.config.containerId} {
                        right: 10px;
                        bottom: 10px;
                        left: 10px;

                        width: auto;
                    }

                    #${this.config.containerId}
                    .tw-support-btn {
                        width: 100%;
                    }

                    #${this.config.containerId}
                    .tw-bmc {
                        min-width: 0;
                    }
                }
            `;

            this.injectStyleElement(styles);
        }

        injectStyleElement(styles) {
            if (document.getElementById(this.config.styleId)) {
                return;
            }

            const styleNode =
                document.createElement("style");

            styleNode.id =
                this.config.styleId;

            styleNode.type =
                "text/css";

            styleNode.textContent =
                styles;

            if (document.head) {
                document.head.appendChild(styleNode);
                return;
            }

            const body = this.getBody();

            if (body) {
                body.appendChild(styleNode);
            }
        }

        /* ========================================================
         * COFFEE BUTTON
         * ======================================================== */

        buildCoffeeButton() {
            coffeeInstanceCount += 1;

            const clipId =
                `tw-coffee-clip-${coffeeInstanceCount}`;

            const bmcLink =
                document.createElement("a");

            bmcLink.className =
                "tw-support-btn tw-bmc";

            bmcLink.href =
                `https://www.buymeacoffee.com/${encodeURIComponent(
                    this.config.bmcId
                )}`;

            bmcLink.target = "_blank";

            bmcLink.rel =
                "noopener noreferrer";

            bmcLink.title =
                "Support ThaWookie";

            bmcLink.setAttribute(
                "aria-label",
                "Buy me a coffee - support ThaWookie"
            );

            /*
             * ----------------------------------------------------
             * Animated coffee cup
             * ----------------------------------------------------
             */

            const cup =
                document.createElement("span");

            cup.className =
                "tw-coffee-cup";

            cup.setAttribute(
                "aria-hidden",
                "true"
            );

            const svg =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "svg"
                );

            svg.setAttribute(
                "width",
                "16"
            );

            svg.setAttribute(
                "height",
                "16"
            );

            svg.setAttribute(
                "viewBox",
                "0 0 24 24"
            );

            svg.setAttribute(
                "fill",
                "none"
            );

            svg.setAttribute(
                "stroke",
                "currentColor"
            );

            svg.setAttribute(
                "stroke-width",
                "1.5"
            );

            svg.setAttribute(
                "aria-hidden",
                "true"
            );

            /*
             * SVG clip path.
             *
             * This is intentionally generated through DOM APIs
             * rather than innerHTML so the only dynamic value,
             * clipId, cannot become an HTML injection vector.
             */

            const defs =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "defs"
                );

            const clipPath =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "clipPath"
                );

            clipPath.setAttribute(
                "id",
                clipId
            );

            const clipShape =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "path"
                );

            clipShape.setAttribute(
                "d",
                "M5 8h11v5a4 4 0 0 1-4 4H9a4 4 0 0 1-4-4V8z"
            );

            clipPath.appendChild(
                clipShape
            );

            defs.appendChild(
                clipPath
            );

            svg.appendChild(
                defs
            );

            /*
             * Coffee liquid.
             *
             * The CSS transform animation controls its visible
             * fill level.
             */
            const coffeeFill =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "rect"
                );

            coffeeFill.setAttribute(
                "class",
                "tw-coffee-fill"
            );

            coffeeFill.setAttribute(
                "x",
                "5"
            );

            coffeeFill.setAttribute(
                "y",
                "8"
            );

            coffeeFill.setAttribute(
                "width",
                "11"
            );

            coffeeFill.setAttribute(
                "height",
                "9"
            );

            coffeeFill.setAttribute(
                "fill",
                "#6f4e37"
            );

            coffeeFill.setAttribute(
                "stroke",
                "none"
            );

            coffeeFill.setAttribute(
                "clip-path",
                `url(#${clipId})`
            );

            svg.appendChild(
                coffeeFill
            );

            /*
             * Cup body outline.
             */
            const cupBody =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "path"
                );

            cupBody.setAttribute(
                "stroke-linecap",
                "round"
            );

            cupBody.setAttribute(
                "stroke-linejoin",
                "round"
            );

            cupBody.setAttribute(
                "d",
                "M5 8h11v5a4 4 0 0 1-4 4H9a4 4 0 0 1-4-4V8z"
            );

            svg.appendChild(
                cupBody
            );

            /*
             * Cup handle.
             */
            const cupHandle =
                document.createElementNS(
                    "http://www.w3.org/2000/svg",
                    "path"
                );

            cupHandle.setAttribute(
                "stroke-linecap",
                "round"
            );

            cupHandle.setAttribute(
                "stroke-linejoin",
                "round"
            );

            cupHandle.setAttribute(
                "d",
                "M16 9h2.5a2.5 2.5 0 0 1 0 5H16"
            );

            svg.appendChild(
                cupHandle
            );

            cup.appendChild(
                svg
            );

            bmcLink.appendChild(
                cup
            );

            /*
             * ----------------------------------------------------
             * Animated label
             * ----------------------------------------------------
             */

            const label =
                document.createElement("span");

            label.className =
                "tw-coffee-label";

            label.setAttribute(
                "aria-hidden",
                "true"
            );

            const supportLabel =
                document.createElement("span");

            supportLabel.textContent =
                "Support the project?";

            const coffeeLabel =
                document.createElement("span");

            coffeeLabel.textContent =
                "Buy me a coffee";

            label.appendChild(
                supportLabel
            );

            label.appendChild(
                coffeeLabel
            );

            bmcLink.appendChild(
                label
            );

            return bmcLink;
        }

        /* ========================================================
         * UI INJECTION
         * ======================================================== */

        injectUI() {
            if (
                this.destroyed ||
                this.isInjecting
            ) {
                return;
            }

            const body =
                this.getBody();

            if (!body) {
                return;
            }

            if (this.isContainerConnected()) {
                return;
            }

            this.isInjecting = true;

            try {
                /*
                 * Remove stale disconnected node, if present.
                 */
                const existingContainer =
                    this.getContainer();

                if (existingContainer) {
                    existingContainer.remove();
                }

                const container =
                    document.createElement("div");

                container.id =
                    this.config.containerId;

                container.setAttribute(
                    "role",
                    "complementary"
                );

                container.setAttribute(
                    "aria-label",
                    "Support ThaWookie"
                );

                /*
                 * Animated Buy Me a Coffee button.
                 */
                const bmcLink =
                    this.buildCoffeeButton();

                /*
                 * ------------------------------------------------
                 * Torn Xanax Tip
                 * ------------------------------------------------
                 */

                const tipLink =
                    document.createElement("a");

                tipLink.href =
                    "https://www.torn.com/item.php";

                tipLink.target =
                    "_blank";

                tipLink.rel =
                    "noopener noreferrer";

                tipLink.className =
                    "tw-support-btn tw-torn-tip";

                tipLink.title =
                    `Opens Items - search "Xanax", ` +
                    `tap Send, enter ThaWookie ` +
                    `[${this.config.tornUserId}]`;

                tipLink.setAttribute(
                    "aria-label",
                    `Send a Xanax tip to ThaWookie ` +
                    `[${this.config.tornUserId}]`
                );

                tipLink.textContent =
                    "💊 Send a Xanax Tip";

                /*
                 * Assemble donation controls.
                 */
                container.appendChild(
                    bmcLink
                );

                container.appendChild(
                    tipLink
                );

                /*
                 * Append directly to settings so React does not own
                 * the donation UI's DOM subtree.
                 */
                body.appendChild(
                    container
                );
            } finally {
                this.isInjecting = false;
            }
        }

        /* ========================================================
         * MUTATION OBSERVER
         * ======================================================== */

        attachObserver() {
            if (
                this.destroyed ||
                this.observerAttached ||
                typeof MutationObserver === "undefined"
            ) {
                return;
            }

            const body =
                this.getBody();

            if (!body) {
                return;
            }

            this.observer =
                new MutationObserver(
                    (mutationList) => {
                        if (
                            this.destroyed ||
                            this.isInjecting
                        ) {
                            return;
                        }

                        let relevantMutation =
                            false;

                        for (
                            const mutation
                            of mutationList
                        ) {
                            if (
                                mutation.type !==
                                "childList"
                            ) {
                                continue;
                            }

                            if (
                                mutation.removedNodes
                                    .length > 0
                            ) {
                                relevantMutation =
                                    true;

                                break;
                            }
                        }

                        if (
                            !relevantMutation
                        ) {
                            return;
                        }

                        if (
                            !this.isContainerConnected()
                        ) {
                            this.injectStyles();
                            this.injectUI();
                        }
                    }
                );

            this.observer.observe(
                body,
                {
                    childList: true,
                    subtree: true
                }
            );

            this.observerAttached = true;
        }

        /* ========================================================
         * CLEANUP
         * ======================================================== */

        destroy() {
            this.destroyed = true;

            if (this.observer) {
                try {
                    this.observer.disconnect();
                } catch (_) {
                    /*
                     * Nothing further required.
                     */
                }
            }

            this.observer = null;
            this.observerAttached = false;

            const container =
                this.getContainer();

            if (container) {
                container.remove();
            }
        }
    }

/**
 * File: userscript-debugger-module.js
 * Version: 1.0.4
 * Advanced Modular Userscript Debugger with optional DOM Inspector
 * Author: ShavedW00kie (Torn: ThaWookie [2954173] )
 * Namespace: https://github.com/ShavedW00kie/
 * Target: Embedded inside a Torn.com userscript IIFE (desktop and TornPDA).
 * License: BSD-3-Clause
 *
 * Copyright (c) 2026 ShavedW00kie
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 * 1. Redistributions of source code must retain the above copyright notice,
 *    this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright notice,
 *    this list of conditions and the following disclaimer in the documentation
 *    and/or other materials provided with the distribution.
 * 3. Neither the name of the copyright holder nor the names of its contributors
 *    may be used to endorse or promote products derived from this software
 *    without specific prior written permission.
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
 * LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
 * CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
 * SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
 * INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
 * CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
 * ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
 * POSSIBILITY OF SUCH DAMAGE.
 *
 * Integration inside the host userscript's IIFE, AFTER this function definition:
 *   const MyDebug = initializeModularDebugger(GM_info.script.name);
 *   MyDebug.log("Ready");
 *   bugButton.addEventListener("click", () => MyDebug.toggleView());
 *   copyButton.addEventListener("click", function () { void MyDebug.copy(this); });
 *   // Optional: MyDebug.inspect(), MyDebug.inspectElement(element),
 *   // MyDebug.watchElement(element), MyDebug.stopInspection(), MyDebug.destroy().
 *
 * This file is a source module, not an independently installable userscript.
 * The host userscript supplies its own ==UserScript== metadata and IIFE.
 */
function initializeModularDebugger(scriptNamespace) {
    "use strict";
    if (scriptNamespace === undefined) scriptNamespace = "App";

    const randomId = (() => {
        try {
            if (typeof crypto !== "undefined" && crypto.randomUUID) {
                return crypto.randomUUID().replace(/-/g, "");
            }
        } catch (_) { /* WebView fallback. */ }
        return Math.random().toString(36).slice(2) + Date.now().toString(36);
    })();
    const id = `tw-debug-${randomId}`;
    const LIMITS = Object.freeze({
        buffer: (10 * 1024 * 1024) - (900 * 1024),
        entry: 64 * 1024,
        renderEntries: 180,
        renderChars: 128 * 1024,
        report: 15000,
        html: 6000,
        parents: 6,
        children: 12,
        nodes: 65,
        mutations: 40
    });
    const state = {
        logs: [], head: 0, length: 0, destroyed: false, 
        frames: new Set(), statuses: new Map(), resizeObserver: null,
        root: null, logArea: null, inspector: null, inspectorText: null,
        style: null, statusBar: null, highlight: null,
        panelMode: "logs", selected: null, picking: false,
        watching: false, changeLog: [],
        observer: null, parentObserver: null, uiObserver: null,
        observedBody: null, renderPending: false,
        pendingMutations: 0, mutationLogPending: false,
        viewportListeners: false, highlightPending: false
    };
    const SENSITIVE = /(?:^key$|api[_-]?key|apikey|token|auth|authorization|cookie|secret|passwd|password|csrf|session|bearer|credential|client[_-]?secret|refresh[_-]?token|access[_-]?token)/i;
    const SAFE_ATTRIBUTES = new Set([
        "id", "class", "role", "type", "aria-expanded",
        "aria-hidden", "data-testid", "data-test", "data-role", "data-state"
    ]);

    /* ---------- Redacted, bounded logging ---------- */
    function redact(value) {
        return String(value)
            .replace(/\b(?:Authorization|Proxy-Authorization)\s*:\s*[^\r\n]+/gi, "Authorization: [REDACTED]")
            .replace(/\b[A-Za-z0-9]{16}\b/g, "[POSSIBLE KEY REDACTED]")
            // Bearer tokens and known secret-bearing URL parameters.
            .replace(/(\bBearer\s+)[A-Za-z0-9._~+/-]+/gi, "$1[REDACTED]")
            .replace(/([?&](?:key|api_key|token|access_token|refresh_token|secret|session|csrf)=)[^&#\s\"'<>}\]]+/gi, "$1[REDACTED]")
            // Quoted property values, including embedded spaces.
            .replace(/(["']?(?:api[_-]?key|apikey|token|authorization|cookie|password|passwd|secret|csrf|session|access[_-]?token|refresh[_-]?token)["']?\s*[:=]\s*)(["'])([^"']*)\2/gi,
                (_, prefix, quote) => `${prefix}${quote}[REDACTED]${quote}`)
            // Unquoted key=value patterns.
            .replace(/(["']?(?:api[_-]?key|apikey|token|authorization|cookie|password|passwd|secret|csrf|session|access[_-]?token|refresh[_-]?token)["']?\s*[:=]\s*)(?!["'])([^\s"',;}&\]]+)/gi,
                (_, prefix) => `${prefix}[REDACTED]`);
    }

    // Does not call getters or toJSON. Proxies can still execute traps; never
    // deliberately pass hostile proxies to an in-process diagnostic function.
    function safeSerialize(value) {
        let remaining = 240;
        const path = new WeakSet();
        function visit(item, depth) {
            if (--remaining < 0) return "[Traversal limit]";
            if (typeof item === "string") return redact(item.slice(0, 8192));
            if (item === null || typeof item === "boolean" || typeof item === "number") return item;
            if (typeof item === "undefined") return "[undefined]";
            if (typeof item === "bigint" || typeof item === "symbol") return String(item);
            if (typeof item === "function") return "[Function]";
            if (path.has(item)) return "[Circular]";
            if (depth >= 5) return "[Depth limit]";
            path.add(item);
            try {
                const result = Object.create(null);
                let count = 0;
                if (item instanceof Error) {
                    for (const key of ["name", "message", "stack"]) {
                        const descriptor = Object.getOwnPropertyDescriptor(item, key);
                        result[key] = descriptor && "value" in descriptor
                            ? visit(descriptor.value, depth + 1) : "[Unavailable/accessor]";
                    }
                }
                // for-in permits early exit without allocating Object.keys for
                // every property. Reflection itself is not a hard time limit.
                for (const key in item) {
                    if (!Object.prototype.hasOwnProperty.call(item, key)) continue;
                    if (++count > 40 || remaining <= 0) { result["[Truncated]"] = true; break; }
                    const descriptor = Object.getOwnPropertyDescriptor(item, key);
                    result[redact(key.slice(0, 160))] = SENSITIVE.test(key) ? "[REDACTED]"
                        : descriptor && "value" in descriptor ? visit(descriptor.value, depth + 1) : "[Accessor omitted]";
                }
                return result;
            } catch (_) { return "[Unserializable]"; }
            finally { path.delete(item); }
        }
        try {
            if (typeof value === "string") return redact(value.slice(0, LIMITS.entry));
            return JSON.stringify(visit(value, 0));
        } catch (_) { return "[Unserializable]"; }
    }
    function scheduleFrame(callback) {
        if (state.destroyed) return;
        if (typeof requestAnimationFrame !== "function") { callback(); return; }
        const handle = requestAnimationFrame(() => {
            state.frames.delete(handle);
            if (!state.destroyed) callback();
        });
        state.frames.add(handle);
    }
    function trim(text, max) {
        text = String(text);
        return text.length > max ? `${text.slice(0, Math.max(0, max - 17))}[TRUNCATED]` : text;
    }
    function log(message, level = "INFO") {
        if (state.destroyed) return;
        const label = typeof level === "string" && /^(INFO|WARN|ERROR|DEBUG)$/i.test(level) ? level.toUpperCase() : "INFO";
        const timestamp = new Date().toISOString();
        const entry = trim(`[${timestamp}] [${label}] ${safeSerialize(message)}`, LIMITS.entry);
        const size = entry.length + 1;
        while (state.head < state.logs.length && state.length + size > LIMITS.buffer) {
            state.length -= state.logs[state.head].length + 1;
            state.logs[state.head++] = null; // Release pruned strings immediately.
        }
        if (state.head > 2048) { state.logs = state.logs.slice(state.head); state.head = 0; }
        state.logs.push(entry);
        state.length += size;
        queueRender();
    }
    const info = message => log(message, "INFO");
    const warn = message => log(message, "WARN");
    const error = message => log(message, "ERROR");
    function clear() {
        state.logs.length = 0;
        state.head = 0;
        state.length = 0;
        renderLogs();
    }
    function queueRender() {
        if (!state.logArea || !state.root || state.root.hidden || state.panelMode !== "logs") return;
        if (state.renderPending) return;
        state.renderPending = true;
        scheduleFrame(() => { state.renderPending = false; renderLogs(); });
    }
    function renderLogs() {
        if (state.destroyed || !state.root || state.root.hidden || !state.logArea || !state.logArea.isConnected || state.panelMode !== "logs") return;
        const subset = [];
        let chars = 0;
        for (let i = state.logs.length - 1; i >= state.head && subset.length < LIMITS.renderEntries; i--) {
            if (chars + state.logs[i].length + 1 > LIMITS.renderChars) break;
            subset.unshift(state.logs[i]); chars += state.logs[i].length + 1;
        }
        const skipped = state.logs.length - state.head - subset.length;
        state.logArea.textContent = (skipped ? `[${skipped} earlier entries retained for copying]\n` : "") + subset.join("\n");
        state.logArea.scrollTop = state.logArea.scrollHeight;
    }

    /* ---------- Clipboard (Tampermonkey, TornPDA, browser) ---------- */
    function copyFallback(text) {
        if (!document.body) return false;
        const input = document.createElement("textarea");
        const previousFocus = document.activeElement;
        const selection = typeof window.getSelection === "function" ? window.getSelection() : null;
        const ranges = [];
        if (selection) for (let i = 0; i < selection.rangeCount; i++) ranges.push(selection.getRangeAt(i).cloneRange());
        let caret = null;
        try { if (previousFocus && typeof previousFocus.selectionStart === "number") caret = [previousFocus.selectionStart, previousFocus.selectionEnd, previousFocus.selectionDirection]; } catch (_) {}
        input.value = text;
        input.readOnly = true;
        input.style.cssText = "position:fixed;left:0;top:0;width:1px;height:1px;opacity:0;z-index:-1";
        try {
            document.body.appendChild(input);
            input.focus();
            input.select();
            input.setSelectionRange(0, text.length);
            return Boolean(document.execCommand("copy"));
        } catch (_) { return false; }
        finally {
            input.remove();
            try { if (previousFocus && previousFocus.isConnected) previousFocus.focus({ preventScroll: true });
                if (caret) previousFocus.setSelectionRange(...caret);
                if (selection) { selection.removeAllRanges(); ranges.forEach(range => selection.addRange(range)); } } catch (_) { /* Non-focusable element. */ }
        }
    }
    async function writeClipboard(text) {
        try {
            if (typeof GM_setClipboard === "function") {
                await Promise.resolve(GM_setClipboard(text, "text"));
                return true;
            }
            if (typeof GM !== "undefined" && typeof GM.setClipboard === "function") {
                await GM.setClipboard(text, "text");
                return true;
            }
        } catch (_) { /* Try browser APIs. */ }
        if (typeof navigator !== "undefined" && navigator.clipboard && navigator.clipboard.writeText) {
            try { await navigator.clipboard.writeText(text); return true; }
            catch (_) { /* Restricted WebView. */ }
        }
        return copyFallback(text);
    }
    function showCopyResult(button, result) {
        if (state.destroyed || !button || !button.isConnected) return;
        let saved = state.statuses.get(button);
        if (saved) clearTimeout(saved.timer);
        else saved = { nodes: Array.from(button.childNodes), timer: null };
        button.textContent = result;
        // This timer is only UI feedback, never element discovery or polling.
        saved.timer = setTimeout(() => {
            button.replaceChildren(...saved.nodes);
            state.statuses.delete(button);
        }, 1300);
        state.statuses.set(button, saved);
    }
    async function copy(button = null) {
        if (state.destroyed) return false;
        const text = state.logs.slice(state.head).join("\n");
        if (!text) { showCopyResult(button, "Empty"); return false; }
        const success = await writeClipboard(text);
        showCopyResult(button, success ? "Copied!" : "Failed");
        if (!success) warn("Clipboard unavailable. Open debugger to select and copy manually.");
        return success;
    }

    /* ---------- Safe DOM descriptions ---------- */
    function isElement(node) { return Boolean(node && node.nodeType === 1 && node.tagName); }
    function tag(node) { return isElement(node) ? node.tagName.toLowerCase() : "(none)"; }
    function describe(node) {
        if (!isElement(node)) return "(none)";
        let text = tag(node);
        const nodeId = node.getAttribute("id");
        if (nodeId && !SENSITIVE.test(nodeId)) text += `#${trim(redact(nodeId), 50)}`;
        const classes = Array.from(node.classList || []).filter(name => !SENSITIVE.test(name)).slice(0, 3);
        if (classes.length) text += "." + classes.map(name => trim(redact(name), 48)).join(".");
        return trim(text, 180);
    }
    function selectorSegment(node) {
        if (!isElement(node)) return "";
        const nodeId = node.getAttribute("id");
        if (nodeId && /^[A-Za-z_][\w-]{0,60}$/.test(nodeId) && !SENSITIVE.test(nodeId)) {
            return `#${nodeId}`;
        }
        let part = tag(node);
        const classNames = Array.from(node.classList || [])
            .filter(name => /^[A-Za-z_][\w-]{0,45}$/.test(name) && !SENSITIVE.test(name))
            .slice(0, 2);
        part += classNames.map(name => `.${name}`).join("");
        if (node.parentElement) {
            const same = Array.from(node.parentElement.children).filter(sibling => sibling.tagName === node.tagName);
            if (same.length > 1) part += `:nth-of-type(${same.indexOf(node) + 1})`;
        }
        return part;
    }
    function makeSelector(element) {
        const segments = [];
        let current = element;
        for (let step = 0; step < LIMITS.parents && isElement(current); step++) {
            const segment = selectorSegment(current);
            segments.unshift(segment);
            if (segment.startsWith("#")) break;
            current = current.parentElement;
        }
        const selector = segments.join(" > ");
        if (selector.length > 500) return "(selector exceeds safe length)";
        if (redact(selector) !== selector) return "(selector omitted: possible credential)";
        return selector;
    }
    function safeAttributeText(element) {
        const result = [];
        if (!isElement(element)) return "";
        for (const attr of Array.from(element.attributes || [])) {
            if (!SAFE_ATTRIBUTES.has(attr.name) || SENSITIVE.test(attr.name)) continue;
            if (SENSITIVE.test(attr.value)) continue;
            result.push(`${attr.name}="${escapeHTML(trim(redact(attr.value), 90))}"`);
            if (result.length >= 8) break;
        }
        return result.length ? ` ${result.join(" ")}` : "";
    }
    function escapeHTML(value) {
        return String(value).replace(/[&<>"']/g, character => ({
            "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
        })[character]);
    }
    function structuralHTML(element) {
        let budget = LIMITS.nodes;
        const skip = /^(script|style|noscript|template|iframe|object|embed)$/i;
        function recurse(node, depth) {
            if (!isElement(node) || budget-- <= 0) return "";
            const name = tag(node);
            const open = `<${name}${safeAttributeText(node)}>`;
            if (skip.test(name)) return `${open}[contents omitted]</${name}>`;
            if (depth >= 2) return `${open}[descendants omitted]</${name}>`;
            const kids = Array.from(node.children).slice(0, LIMITS.children);
            const nested = kids.map(child => recurse(child, depth + 1)).join("\n");
            const note = node.children.length > LIMITS.children ? "\n[additional children omitted]" : "";
            return `${open}${nested ? `\n${nested}${note}\n` : "[text omitted]"}</${name}>`;
        }
        return trim(recurse(element, 0), LIMITS.html);
    }
    function reactRootHint(element) {
        let node = element;
        for (let i = 0; i < LIMITS.parents && isElement(node); i++, node = node.parentElement) {
            const candidateId = node.getAttribute("id") || "";
            if (/^(?:react-root|root|__next)$/i.test(candidateId) || node.hasAttribute("data-reactroot")) {
                return `${describe(node)} (heuristic only)`;
            }
        }
        return "Not detected (does not rule out React)";
    }
    function getInspectionReport() {
        const element = state.selected;
        if (!isElement(element)) return "No element selected.";
        const ancestors = [];
        let ancestor = element.parentElement;
        for (let i = 0; i < LIMITS.parents && isElement(ancestor); i++, ancestor = ancestor.parentElement) {
            ancestors.push(`  ${i + 1}. ${describe(ancestor)}`);
        }
        const children = Array.from(element.children).slice(0, LIMITS.children)
            .map((child, index) => `  ${index + 1}. ${describe(child)}`);
        const page = typeof location !== "undefined"
            ? (location.origin === "null" ? "(local document)" : `${location.origin}${location.pathname}`)
            : "(unknown)";
        return trim(redact([
            `DOM INSPECTION | ${redact(String(scriptNamespace))}`,
            `Time: ${new Date().toISOString()}`,
            `Page (query omitted): ${redact(page)}`,
            `Selected: ${describe(element)}`,
            `Connected: ${element.isConnected}`,
            `Selector (best effort): ${makeSelector(element)}`,
            `React container hint: ${reactRootHint(element)}`,
            `Parent chain:\n${ancestors.join("\n") || "  (none)"}`,
            `Immediate children (${element.children.length}):\n${children.join("\n") || "  (none)"}`,
            `Sibling context: previous=${describe(element.previousElementSibling)}, next=${describe(element.nextElementSibling)}`,
            `Structural preview (text nodes, form values, URLs and scripts omitted; review attributes before sharing):\n${structuralHTML(element)}`,
            `Recent observed mutations (${state.changeLog.length}):\n${state.changeLog.join("\n") || "  (none)"}`
        ].join("\n\n")), LIMITS.report);
    }

    /* ---------- On-demand DOM selection and mutation watch ---------- */
    function isOurUI(node) {
        return Boolean(isElement(node) && (
            (state.root && state.root.contains(node)) ||
            (state.highlight && state.highlight.contains(node))
        ));
    }
    function ensureHighlight() {
        if (state.destroyed || !state.selected || !state.root || state.root.hidden || state.panelMode !== "inspect") return null;
        if (state.highlight && state.highlight.isConnected) return state.highlight;
        if (!document.body) return null;
        const node = document.createElement("div");
        node.setAttribute("aria-hidden", "true");
        node.style.cssText = "position:fixed;pointer-events:none;z-index:2147483646;border:2px solid #00dbff;box-shadow:0 0 0 1px #001e28;box-sizing:border-box;display:none";
        document.body.appendChild(node);
        state.highlight = node;
        return node;
    }
    function updateHighlight() {
        const marker = ensureHighlight();
        if (!marker) return;
        const node = state.selected;
        if (!isElement(node) || !node.isConnected || !state.root || state.root.hidden || state.panelMode !== "inspect") {
            marker.style.display = "none";
            return;
        }
        const rect = node.getBoundingClientRect();
        marker.style.display = "block";
        marker.style.top = `${rect.top}px`;
        marker.style.left = `${rect.left}px`;
        marker.style.width = `${rect.width}px`;
        marker.style.height = `${rect.height}px`;
    }
    function onViewportChanged() {
        if (state.destroyed || !state.selected || state.highlightPending || state.panelMode !== "inspect") return;
        state.highlightPending = true;
        scheduleFrame(() => {
            state.highlightPending = false;
            updateHighlight();
        });
    }
    function setViewportListeners(enable) {
        if (typeof window === "undefined" || enable === state.viewportListeners) return;
        state.viewportListeners = enable;
        const method = enable ? "addEventListener" : "removeEventListener";
        window[method]("scroll", onViewportChanged, true);
        window[method]("resize", onViewportChanged);
    }
    function removeHighlight() {
        if (state.highlight) { state.highlight.remove(); state.highlight = null; }
    }
    function updateInspector() {
        if (!state.inspectorText) return;
        state.inspectorText.textContent = state.selected ? trim([
            `Selected: ${describe(state.selected)}`,
            `Parent: ${describe(state.selected.parentElement)}`,
            `Children: ${state.selected.children.length}`,
            `Selector: ${makeSelector(state.selected)}`,
            `Connected: ${state.selected.isConnected}`,
            `Watch: ${state.watching ? "ON" : "OFF"} | Changes: ${state.changeLog.length}`
        ].join("\n"), 1100) : "Tap Pick, then tap a Torn page element.\nNo page data is collected until inspection is used.";
        if (state.statusBar) state.statusBar.textContent = state.picking ? "PICK MODE: tap a page element or press Esc" : "Inspector idle";
        updateHighlight();
    }
    function suppressPickAction(event) {
        if (isOurUI(event.target)) return;
        event.stopImmediatePropagation();
        // Preserve the browser synthetic click needed for tap selection.
    }
    function onPickClick(event) {
        if (isOurUI(event.target)) return;
        // Capture before Torn/React click handlers so selecting a link does not navigate.
        event.preventDefault();
        event.stopImmediatePropagation();
        if (isElement(event.target)) inspectElement(event.target);
        stopPicker();
    }
    function onPickKey(event) {
        if (event.key === "Escape") {
            event.preventDefault();
            stopPicker();
            updateInspector();
        }
    }
    function startPicker() {
        if (state.destroyed || !state.root || !state.root.isConnected || state.root.hidden || state.picking) return;
        state.picking = true;
        document.addEventListener("click", onPickClick, true);
        ["pointerdown", "pointerup", "touchstart", "touchend", "mousedown", "mouseup"].forEach(type => document.addEventListener(type, suppressPickAction, { capture: true, passive: false }));
        document.addEventListener("keydown", onPickKey, true);
        updateInspector();
    }
    function stopPicker() {
        if (!state.picking) return;
        state.picking = false;
        document.removeEventListener("click", onPickClick, true);
        ["pointerdown", "pointerup", "touchstart", "touchend", "mousedown", "mouseup"].forEach(type => document.removeEventListener(type, suppressPickAction, true));
        document.removeEventListener("keydown", onPickKey, true);
        updateInspector();
    }
    function stopWatch() {
        if (state.observer) state.observer.disconnect();
        if (state.parentObserver) state.parentObserver.disconnect();
        state.observer = null;
        state.parentObserver = null;
        state.watching = false;
        state.pendingMutations = 0;
        updateInspector();
    }
    function handleMutations(mutations) {
        if (!state.watching) return;
        const stamp = new Date().toISOString();
        let changed = 0;
        for (const mutation of mutations) {
            if (changed >= 8) break;
            const detail = mutation.type === "characterData" ? "text node changed (content omitted)" : mutation.type === "attributes"
                ? `attribute ${mutation.attributeName} on ${describe(mutation.target)}`
                : `childList (+${mutation.addedNodes.length}/-${mutation.removedNodes.length}) on ${describe(mutation.target)}`;
            state.changeLog.push(`[${stamp}] ${detail}`);
            changed++;
        }
        while (state.changeLog.length > LIMITS.mutations) state.changeLog.shift();
        if (changed) {
            state.pendingMutations += changed;
            if (!state.mutationLogPending) {
                state.mutationLogPending = true;
                scheduleFrame(() => {
                    state.mutationLogPending = false;
                    const count = state.pendingMutations;
                    state.pendingMutations = 0;
                    if (count && state.watching) log(`DOM watch: ${count} sampled change(s) near ${describe(state.selected)}`, "DEBUG");
                });
            }
        }
        if (state.selected && !state.selected.isConnected) {
            warn(`DOM watch: selected element detached: ${describe(state.selected)}`);
            stopWatch();
        }
        updateInspector();
    }
    function watchElement(element = state.selected) {
        if (state.destroyed || !isElement(element) || !element.isConnected || element === document.documentElement || element === document.body) {
            warn("DOM watch requires a specific element, not the document root/body.");
            return false;
        }
        if (typeof MutationObserver === "undefined") {
            warn("MutationObserver is unavailable in this WebView.");
            return false;
        }
        stopWatch();
        if (element !== state.selected && !inspectElement(element)) return false;
        state.changeLog.length = 0;
        // Observe the chosen subtree and direct child lists along its ancestor chain.
        state.observer = new MutationObserver(handleMutations);
        state.observer.observe(element, {
            attributes: true, childList: true, characterData: true, subtree: true,
            attributeFilter: ["class", "id", "role", "aria-expanded", "hidden", "disabled", "data-state"]
        });
        if (element.parentElement) {
            state.parentObserver = new MutationObserver(handleMutations);
            let ancestor = element.parentElement;
            while (ancestor) {
                state.parentObserver.observe(ancestor, { childList: true });
                ancestor = ancestor.parentNode;
            }
        }
        state.watching = true;
        info(`DOM watch enabled: ${describe(element)}`);
        updateInspector();
        return true;
    }
    function moveSelection(direction) {
        const selected = state.selected;
        if (!isElement(selected)) return;
        const next = direction === "parent" ? selected.parentElement : selected.firstElementChild;
        if (next && next !== document.body && next !== document.documentElement) inspectElement(next);
    }
    function inspectElement(element) {
        if (state.destroyed || !isElement(element) || isOurUI(element) || !ensureUI()) return false;
        if (state.watching && state.selected !== element) stopWatch();
        state.selected = element;
        if (state.resizeObserver) state.resizeObserver.disconnect();
        if (typeof ResizeObserver === "function") {
            state.resizeObserver = new ResizeObserver(onViewportChanged);
            state.resizeObserver.observe(element);
        }
        state.changeLog.length = 0;
        showPanel("inspect");
        updateInspector();
        info(`DOM selected: ${describe(element)} | ${makeSelector(element)}`);
        return true;
    }
    function inspect() {
        if (!showPanel("inspect")) return false;
        startPicker();
        return true;
    }
    function stopInspection() {
        stopPicker();
        stopWatch();
        state.selected = null;
        if (state.resizeObserver) state.resizeObserver.disconnect();
        state.resizeObserver = null;
        state.changeLog.length = 0;
        removeHighlight();
        setViewportListeners(false);
        if (state.root && !state.root.hidden) showPanel("logs");
    }
    async function copyInspection(button = null) {
        if (state.destroyed) return false;
        if (!state.selected) { showCopyResult(button, "No selection"); return false; }
        const result = await writeClipboard(getInspectionReport());
        showCopyResult(button, result ? "Copied!" : "Failed");
        return result;
    }

    /* ---------- Compact UI, created on first use ---------- */
    function createButton(text, label, handler) {
        const button = document.createElement("button");
        button.type = "button";
        button.textContent = text;
        button.title = label;
        button.setAttribute("aria-label", label);
        button.className = `${id}-btn`;
        button.addEventListener("click", handler);
        return button;
    }
    function ensureStyles() {
        if (state.destroyed) return;
        if (state.style && state.style.isConnected) return;
        if (!document.head && !document.body) return;
        const style = document.createElement("style");
        style.id = `${id}-styles`;
        style.textContent = `
          @keyframes ${id}-reset {from{opacity:.7}to{opacity:1}}
          .${id}-flash{animation:${id}-reset 1.3s ease 1}
          #${id}{position:fixed;right:12px;bottom:12px;width:min(430px,calc(100vw - 24px));
            height:320px;max-height:70vh;display:flex;flex-direction:column;gap:8px;padding:10px;
            background:#191919;color:#e2ffe7;border:1px solid #46db85;border-radius:8px;
            box-shadow:0 6px 25px #0009;box-sizing:border-box;font:12px/1.45 monospace;
            z-index:2147483647;touch-action:manipulation}
          #${id}[hidden],#${id} [hidden]{display:none!important}
          #${id} button{font:11px/1.2 sans-serif;min-height:30px;cursor:pointer}
          #${id} .${id}-btn{border:1px solid #616161;border-radius:4px;background:#292929;
            color:#fff;padding:6px;touch-action:manipulation}
          #${id} .${id}-toolbar{display:flex;flex-wrap:wrap;align-items:center;gap:4px}
          #${id} .${id}-title{font-weight:bold;flex:1 1 120px;min-width:0;overflow:hidden;text-overflow:ellipsis}
          #${id} .${id}-body{flex:1;min-height:0;overflow:auto;white-space:pre-wrap;
            overflow-wrap:anywhere;user-select:text}
          #${id} .${id}-actions{display:flex;flex-wrap:wrap;gap:5px;margin-bottom:5px}
          #${id} .${id}-status{font-size:11px;color:#ace3fc}
          #${id} button:focus-visible{outline:2px solid #91dfff;outline-offset:2px}
          @media(max-width:480px){#${id}{right:8px;bottom:8px;width:calc(100vw - 16px);
            height:290px;font-size:11px}}
          @media(prefers-reduced-motion:reduce){.${id}-flash{animation:none}}
        `;
        (document.head || document.body).appendChild(style);
        state.style = style;
    }
    function ensureUI() {
        if (state.destroyed) return false;
        if (state.root && state.root.isConnected) { ensureStyles(); return true; }
        if (!document.body) return false;
        ensureStyles();
        const root = document.createElement("section");
        root.id = id;
        root.hidden = true;
        root.setAttribute("aria-label", `Debug console: ${String(scriptNamespace)}`);
        const toolbar = document.createElement("div");
        toolbar.className = `${id}-toolbar`;
        const title = document.createElement("span");
        title.className = `${id}-title`;
        title.textContent = `🪲 ${String(scriptNamespace)}`;
        toolbar.append(title,
            createButton("Copy", "Copy logs", function () { void copy(this); }),
            createButton("Clear", "Clear logs", clear),
            createButton("🔍", "Inspect Torn DOM element", inspect),
            createButton("Hide", "Hide debugger", () => toggleView()));
        const logArea = document.createElement("pre");
        logArea.className = `${id}-body`;
        logArea.style.margin = "0";
        const inspector = document.createElement("div");
        inspector.className = `${id}-body`;
        inspector.hidden = true;
        const actions = document.createElement("div");
        actions.className = `${id}-actions`;
        actions.append(
            createButton("Pick", "Pick element by tapping it", startPicker),
            createButton("↑ Parent", "Inspect parent element", () => moveSelection("parent")),
            createButton("↓ Child", "Inspect first child element", () => moveSelection("child")),
            createButton("Watch", "Watch selected element for DOM mutations", () => { watchElement(); }),
            createButton("Stop watch", "Disconnect mutation observers", stopWatch),
            createButton("Copy DOM", "Copy sanitized DOM report", function () { void copyInspection(this); }),
            createButton("Exit", "Close inspector", stopInspection));
        const status = document.createElement("div");
        status.className = `${id}-status`;
        const details = document.createElement("pre");
        details.style.cssText = "white-space:pre-wrap;overflow-wrap:anywhere;margin:5px 0;font:inherit";
        inspector.append(actions, status, details);
        root.append(toolbar, logArea, inspector);
        document.body.appendChild(root);
        Object.assign(state, { root, logArea, inspector, inspectorText: details, statusBar: status });
        attachUIObserver();
        return true;
    }
    function attachUIObserver() {
        if (typeof MutationObserver === "undefined" || !document.body) return;
        if (state.uiObserver) state.uiObserver.disconnect();
        // Only direct children of body, not the constantly changing React subtree.
        state.uiObserver = new MutationObserver(() => {
            if (state.root && (!state.root.isConnected || state.observedBody !== document.body)) {
                stopPicker();
                stopWatch();
                removeHighlight();
                setViewportListeners(false);
                if (state.root) state.root.remove();
                if (state.resizeObserver) state.resizeObserver.disconnect();
                state.resizeObserver = null;
                state.selected = null;
                state.root = state.logArea = state.inspector = state.inspectorText = state.statusBar = null;
                state.uiObserver.disconnect();
            }
        });
        state.uiObserver.observe(document.body, { childList: true });
        if (document.documentElement) state.uiObserver.observe(document.documentElement, { childList: true });
        state.observedBody = document.body;
    }
    function showPanel(panel) {
        if (!ensureUI()) return false;
        state.root.hidden = false;
        state.panelMode = panel;
        setViewportListeners(panel === "inspect");
        state.logArea.hidden = panel !== "logs";
        state.inspector.hidden = panel !== "inspect";
        if (panel === "logs") renderLogs();
        else updateInspector();
        return true;
    }
    function toggleView() {
        if (!ensureUI()) return false;
        if (!state.root.hidden) {
            // A hidden debugger must not keep an active DOM picker or watch.
            stopInspection();
            state.root.hidden = true;
            return false;
        }
        showPanel("logs");
        return true;
    }

    function destroy() {
        if (state.destroyed) return;
        state.destroyed = true;
        stopInspection();
        if (state.uiObserver) state.uiObserver.disconnect();
        if (state.resizeObserver) state.resizeObserver.disconnect();
        for (const handle of state.frames) {
            if (typeof cancelAnimationFrame === "function") cancelAnimationFrame(handle);
        }
        state.frames.clear();
        for (const [button, saved] of state.statuses) {
            clearTimeout(saved.timer);
            button.replaceChildren(...saved.nodes);
        }
        state.statuses.clear();
        if (state.root) state.root.remove();
        if (state.style) state.style.remove();
        removeHighlight();
        state.root = state.logArea = state.inspector = state.inspectorText = state.statusBar = state.style = null;
        clear();
    }

    return Object.freeze({
        log, info, warn, error, copy, clear, toggleView,
        inspect, inspectElement, watchElement, stopInspection,
        getInspectionReport, copyInspection, destroy
    });
}

})(typeof GM_info !== 'undefined' ? GM_info : null);
