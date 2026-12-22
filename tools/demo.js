// Each frame is recomputed by applying the prefix to the identity.
const repo="https://github.com/Ox24/quail-lean";
const colors=["#00675e","#ac431c","#405c96","#745170"];
const current=(b,on)=>on?b.setAttribute("aria-current","true"):b.removeAttribute("aria-current");
const numbers=s=>s.split("").map(Number);
const array=a=>"["+a.join(", ")+"]";
const digits=(n)=>Array.from({length:n},(_,i)=>i);
const pressed=(root,key,value)=>$(root).querySelectorAll("[data-"+key+"]").forEach(b=>b.setAttribute("aria-pressed",b.dataset[key]===value));
function act(n,arcs,stop){
  let x=digits(n);
  for(const [a,b] of arcs.slice(0,stop))x=x.map(t=>t===a?b:t);
  return x
}
const ids=(x,site)=>digits(x.length).filter(i=>x[i]===site);
const dest=t=>[...new Set(t)].sort((a,b)=>a-b);
const paint=(t,i)=>colors[dest(t).indexOf(t[i])];
const cell=(label,items,cls="")=>`<div class="row ${cls}"><span>${label}</span>${items.join("")}</div>`;
const numrow=(label,x,cls="")=>cell(label,x.map(t=>`<div>${t}</div>`),cls);
const nowrow=(x,t)=>cell("Now",x.map((a,i)=>`<div class="${a===t[i]?"yes":"no"}" aria-label="Input ${i} is at ${a}${a===t[i]?", correct":""}">${a}</div>`));
function player(kind,redraw){
  const host=$(kind+"Playback");
  host.innerHTML='<button data-act="prev" aria-label="Previous move">Back</button><button data-act="play">Play</button><input type="range" min="0" step="1" value="0" aria-label="Move number"><button data-act="next" aria-label="Next move">Next</button>';
  const [back,play,slider,next]=host.children;
  let timer=null,at=0,size=0;
  function pause(){clearInterval(timer);timer=null;play.textContent=at===size?"Replay":"Play"}
  function draw(){
    back.disabled=at===0;next.disabled=at===size;slider.max=size;slider.value=at;
    if(at===size||!timer)pause();
    show(kind+"Step","Move "+at+" / "+size);
    $(kind+"Word").querySelectorAll("button").forEach((b,i)=>{
      current(b,i+1===at);b.dataset.done=i<at
    });
    redraw(at)
  }
  function jump(pos){at=Math.min(size,Math.max(0,+pos));pause();draw()}
  back.onclick=()=>jump(at-1);
  next.onclick=()=>jump(at+1);
  slider.oninput=()=>jump(slider.value);
  play.onclick=()=>{
    if(timer){pause();return}
    if(at===size)at=0;
    play.textContent="Pause";timer=setInterval(()=>{at++;draw()},1050);
    at++;draw()
  };
  return {pause,load(labels,split){
    size=labels.length;
    const timeline=$(kind+"Word");
    timeline.replaceChildren();
    labels.forEach((v,i)=>{
      const b=document.createElement("button");
      b.textContent=v;
      b.className=i>=split?"tail":"";
      b.setAttribute("aria-label","Move "+(i+1)+", "+String(v).replace("→"," to "));
      b.onclick=()=>jump(i+1);timeline.append(b)
    });
    jump(0)
  }}
}
function lab(key,title,description){
  const panel=document.querySelector('[data-lab="'+key+'"]');
  panel.innerHTML=`<h2>${title}</h2><p>${description}</p>
  <div class="labrow"><code></code><button>Copy command</button></div>
  <p>Download <a href="${repo}/releases/download/v__VERSION__/quail.pyz">the portable CLI</a> and use Python 3.12 with Lean 4.19.0. The browser replays the mathematics. Run the command locally to generate and check the Lean proof.</p>`;
  const code=panel.querySelector(".labrow code"), button=panel.querySelector("button");
  button.onclick=async()=>{
    try{await navigator.clipboard.writeText(code.textContent);button.textContent="Copied"}
    catch{const selection=getSelection();selection.removeAllRanges();selection.selectAllChildren(code);button.textContent="Text selected"}
    setTimeout(()=>button.textContent="Copy command",2400)
  };
  return next=>{code.textContent="python quail.pyz prove '"+next+"'"}
}
const setRouteGoal=lab("route","Count shortest words in Lean","The command asks for a shortest word <code>w</code> and the exact number <code>k</code> of shortest words. Lean checks both. The ending comparison uses <code>--example Horizon</code>. For the infinite theorem, run <code>python quail.pyz prove --example RankTwo</code>. The optional <code>--codex</code> flag requests three fresh proposals from a signed-in Codex CLI and can consume account usage. <a href='"+repo+"/blob/v__VERSION__/data/goals/RankTwoReplay.lean'>Read the checked worker proof</a>.");
const setMapGoal=lab("cycle","Ask for this exact map","The flag <code>true</code> requires all letters. A proof compares the word with every legal competitor, including much longer words. For an impossible target the tool can prove the negation.");
const setProfileGoal=lab("profile","Prove the minimum for this profile","The goal requests a shortest full word with the selected number of cycles and period. The budget slider is a comparison, so it does not change this minimum.");
function updateProfileGoal(){setProfileGoal("∃ w, Optimal 17 12 "+selected.a+" "+selected.q+" w")}
updateProfileGoal();
grid.addEventListener("click",updateProfileGoal);

let routeKey="41144",sourceKind="worker",route,target;
const routePlayer=player("route",routeFrame);
function pos(i,r=123){const a=Math.PI*2*i/5;return [250+r*Math.sin(a),183-r*Math.cos(a)]}
const arrow=(x,y,r,s,shade,width,marker)=>{
  const dx=y[0]-x[0],dy=y[1]-x[1],d=Math.hypot(dx,dy);
  return `<line x1="${x[0]+r*dx/d}" y1="${x[1]+r*dy/d}" x2="${y[0]-s*dx/d}" y2="${y[1]-s*dy/d}" stroke="${shade}" stroke-width="${width}" marker-end="url(#${marker})"/>`
};
function markers(){
  return '<defs>'+[["aim","#344f57"],["faint","#8da29c"],["focus","#b7461b"]].map(([key,c])=>
    `<marker id="${key}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0 0 L10 5 L0 10 Z" fill="${c}"/></marker>`).join("")+'</defs>'
}
function svgText(x,y,t,size=15,fill="#18363c",bold=600){
  return `<text x="${x}" y="${y}" fill="${fill}" font-size="${size}" font-family="Segoe UI,Arial,sans-serif" font-weight="${bold}" text-anchor="middle" dominant-baseline="central">${t}</text>`
}
// Manual mode explores the actual transformation graph without a lookup table.
const legal=digits(5).flatMap(x=>[1,2].map(d=>[x,(x+d)%5]));
function shortestFinish(state,goal,extra=null){
  const first=state.join(""),win=goal.join("");
  const queue=[[state,[]]],seen=new Map([[first,{depth:0,count:1}]]);
  for(let k=0;k<queue.length;k++){
    const [image,word]=queue[k], key=image.join(""),info=seen.get(key);
    const ok=key===win,other=extra&&image.map(x=>x===extra[0]?extra[1]:x).join("")===win;
    if(extra?ok!==other:ok)return {word,visited:k+1,count:info.count,first:ok};
    for(const [a,b] of legal){
      const next=image.map(x=>x===a?b:x),id=next.join(""),node=seen.get(id);
      if(node){
        if(node.depth===info.depth+1)node.count+=info.count;
      }else{
        queue.push([next,word.concat([[a,b]])]);seen.set(id,{depth:info.depth+1,count:info.count})
      }
    }
  }
  return {word:null,visited:seen.size,count:0}
}
for(const [i,[a,b]] of legal.entries()){
  $("ending").append(new Option(a+" → "+b,String(i)))
}
function views(){
  const extra=legal[+$("ending").value], d=dest(target);
  const a=digits(5),b=act(5,[extra],1);
  function marked(label,state){
    return cell(label,state.map(x=>d.includes(x)?
      '<div style="background:'+paint(target,x)+';color:white">'+x+'</div>':"<div>–</div>"))
  }
  $("views").innerHTML=numrow("Site",a)+marked("Stop",a)+marked("Extra",b);
  const same=!d.includes(extra[0])&&!d.includes(extra[1]);
  const dead=d.includes(extra[0]);
  const diff=same?null:shortestFinish(a,target,extra);
  if(!same&&!diff.word)throw Error("Missing distinguishing prefix");
  show("viewTitle",same?"Both endings accept the same prefixes":dead?"The extra arrow loses site "+extra[0]:"Both can work, on different prefixes");
  const why=same?"The arrow only moves tokens between two non-target sites. Merge these endings and keep the cheaper one.":
    (dead?"No token can end at "+extra[0]+" with that arrow last. ":"The extra arrow can deliver tokens to "+extra[1]+". ")+
    "The shortest prefix that distinguishes these endings takes "+diff.word.length+" moves. "+
    (diff.first?"Stopping succeeds.":"Only the extra arrow succeeds.");
  show("viewReason",why);
  show("viewWord",same?"":diff.word.map(([x,y])=>x+"→"+y).join("  ·  "))
}
function chooseEnd(test){
  const d=dest(target);
  $("ending").value=String(legal.findIndex(([i,j])=>test(d.includes(i),d.includes(j))));
  views()
}
$("ending").onchange=views;
$("sameEnd").onclick=()=>chooseEnd((x,y)=>!x&&!y);
$("liveEnd").onclick=()=>chooseEnd((x,y)=>!x&&y);
$("deadEnd").onclick=()=>chooseEnd(x=>x);
let hand=null,hint=null;
function manualUpdate(){
  const k=hand.length;
  const state=act(5,hand,k);
  const result=shortestFinish(state,target),left=result.word;
  hint=left&&left[0];
  const solved=left&&left.length===0;
  routeFrame(k);
  show("routeStep",k+" move"+(k===1?"":"s")+" used");
  show("routeActual",k);show("actualLabel","Your moves");
  $("manualArcs").querySelectorAll("button").forEach((b,i)=>b.disabled=solved||!state.includes(legal[i][0]));
  $("hint").disabled=!hint;$("undo").disabled=$("restart").disabled=!k;
  const best=dataset.routes[routeKey].best;
  show("routeHeadline",!left?"These groups cannot separate":solved?(k===best?"A shortest solution":"All targets reached"):left.length+" move"+(left.length===1?"":"s")+" still needed");
  show("routeReason",!left?"Two tokens with different destinations now share a site. Every remaining move keeps them together. Undo the last merge or reset.":solved?"You used "+k+" moves. The minimum from the original position is "+best+".":
    "From here, "+result.count.toLocaleString("en-US")+(result.count===1?" shortest finish exists. ":" shortest finishes exist. ")+"The search examined "+result.visited.toLocaleString("en-US")+" maps. "+(k+left.length===best?"A shortest route is still possible.":"Your best possible finish now costs "+(k+left.length)+" moves in total."));
  const path=hand.map(([x,y])=>x+"→"+y);
  show("routeAccounting",path.length?"Your route so far   "+path.join("  ·  "):"Choose an arrow below the diagram. Each button moves every token at its source. Select Make a best move for a step from the shortest remaining route.");
  show("moveText",!k?"Try to reach the colored sites without merging tokens of different colors.":solved?"All five tokens now match the target.":!left?"This position cannot reach the requested map.":"Last move   "+path.at(-1)+". Follow the token colors to their destinations.")
}
function toggleManual(active){
  routePlayer.pause();
  hand=active?[]:null;
  $("manual").hidden=!active;$("routePlayback").hidden=active;
  $("routeWord").hidden=active;
  $("manualSwitch").setAttribute("aria-pressed",active);
  show("manualSwitch",active?"Back to the replay":"Try your own moves");
  if(active){$("solverToggle").hidden=true;manualUpdate()}
  else{show("actualLabel","This route");routeShow()}
}
for(const edge of legal){
  const b=document.createElement("button");
  b.textContent=edge.join("→");
  b.setAttribute("aria-label","Send tokens from "+edge[0]+" to "+edge[1]);
  b.onclick=()=>{hand.push(edge);manualUpdate()};
  $("manualArcs").append(b)
}
$("manualSwitch").onclick=()=>toggleManual(hand===null);
$("hint").onclick=()=>{if(hint){hand.push(hint);manualUpdate()}};
$("undo").onclick=()=>{hand.pop();manualUpdate()};
$("restart").onclick=()=>{hand=[];manualUpdate()};

function routeFrame(k){
  const steps=hand||route.prefix.concat(route.suffix), current=act(5,steps,k);
  const last=steps[k-1],svg=$("routeGraph");
  let g=markers();
  for(const d of [2,1])for(const i of digits(5)){
    const j=(i+d)%5;
    g+=arrow(pos(i),pos(j),34,37,d===1?"#6a8484":"#9faeaa",d===1?2:1.55,d===1?"aim":"faint")
  }
  if(last)g+=arrow(pos(last[0]),pos(last[1]),34,37,"#b7461b",4,"focus");
  for(const i of digits(5)){
    const [x,y]=pos(i),[u,v]=pos(i,169),tokens=ids(current,i);
    const color=colors[dest(target).indexOf(i)];
    g+=`<circle cx="${x}" cy="${y}" r="31" fill="#fcfbf7" stroke="${color||"#9baca6"}" stroke-width="${color?3:1.5}"/>`;
    g+=svgText(u,v,i,19,color||"#172e35",700);
    if(!tokens.length)g+=svgText(x,y,"–",18,"#85968e");
    tokens.forEach((j,k)=>{
      const a=2*Math.PI*k/tokens.length-Math.PI/2,r=tokens.length===1?0:tokens.length===2?13:16;
      const xx=x+r*Math.cos(a),yy=y+r*Math.sin(a);
      g+=`<circle cx="${xx}" cy="${yy}" r="${tokens.length===1?15:11}" fill="${paint(target,j)}"/>`;
      g+=svgText(xx,yy,j,tokens.length===1?17:14,"#fff")
    })
  }
  svg.innerHTML=g;svg.setAttribute("aria-label","Token locations in input order "+array(current)+". Target "+array(target)+".");
  $("routeTable").style.setProperty("--n",5);
  $("routeTable").innerHTML=numrow("Input",digits(5))+cell("Target",target.map((v,i)=>
    `<div style="background:${paint(target,i)}">${v}</div>`),"goal")+nowrow(current,target);
  if(hand)return;
  if(!k)show("moveText","Large numbers label sites. Small numbers identify tokens. Press Next to move the first group along an arrow.");
  else{
    const carried=ids(act(5,steps,k-1),last[0]);
    const phase=k<=route.prefix.length?"Gather":"Finish";
    show("moveText",phase+". "+(carried.length===1?"Token ":"Tokens ")+carried.join(", ")+(carried.length===1?" moves":" move")+" from "+last[0]+" to "+last[1]+". "+(k===steps.length?"All five tokens now match the target.":""))
  }
}
function routeShow(){
  if(hand)hand=[];
  target=numbers(routeKey);
  const row=dataset.routes[routeKey];
  route=row[sourceKind]||row.local;
  const size=route.prefix.length+route.suffix.length;
  $("solverToggle").hidden=!row.worker;
  pressed("routeCases","target",routeKey);pressed("solverToggle","source",sourceKind);
  $("chooseRoute").value=routeKey;
  $("destinations").innerHTML=dest(target).map((a,i)=>`<span><i style="--dest:${colors[i]}"></i>Tokens for site ${a}</span>`).join("");
  show("routeMin",row.best);show("routeActual",size);
  show("routeHeadline",row.best===6?"Five moves fall short":row.best===size?"A shortest route":"A shorter route exists");
  const why=row.best===6?"An exhaustive search reaches this map for the first time at move six.":row.best===size?"This route attains the exact minimum found by exhaustive search.":"The general construction uses one extra move here. It guarantees a bound for every map.";
  show("routeReason",why+" "+row.count.toLocaleString("en-US")+(row.count===1?" word attains the minimum. ":" words attain the minimum. ")+(row.worker?"Compare the saved proposal with the shortest ending found by search.":"At least one root can finish directly, so no worker puzzle is needed."));
  const end=route.suffix.length,pre=route.prefix.length;
  show("routeAccounting","The last "+end+" moves alone solve "+route.seeds.length+" inputs "+array(route.seeds)+", including roots "+array(route.roots)+". "+(pre?"Gathering "+pre+" more input"+(pre===1?"":"s")+" first gives "+pre+" + "+end+" = "+size+" moves.":"No gathering is needed."));
  setRouteGoal("∃ w k, Directed.Optimum ["+legal.map(([x,y])=>"("+x+","+y+")").join(", ")+"] "+array(target)+" w k");
  chooseEnd(x=>x);
  if(hand){$("solverToggle").hidden=true;manualUpdate();return}
  routePlayer.load(route.prefix.concat(route.suffix).map(([x,y])=>x+"→"+y),pre)
}
for(const key of Object.keys(dataset.routes).sort()){
  const opt=document.createElement("option");opt.value=key;opt.textContent=array(numbers(key));$("chooseRoute").append(opt)
}
$("chooseRoute").onchange=e=>{routeKey=e.target.value;routeShow()};
document.querySelectorAll("[data-target]").forEach(b=>b.onclick=()=>{routeKey=b.dataset.target;routeShow()});
document.querySelectorAll("[data-source]").forEach(b=>b.onclick=()=>{sourceKind=b.dataset.source;routeShow()});
routeShow();

let cycle="1123",full=true,letters=[];
const mapPlayer=player("map",mapFrame);
function mapFrame(k){
  const n=cycle.length,t=numbers(cycle);
  const x=act(n,letters.map(v=>[v,(v+1)%n]),k), svg=$("mapGraph");
  const coord=i=>48+404*(i/(n-1));
  let g=svgText(250,14,"INPUT TOKENS",13,"#516465",600);
  for(const i of digits(n)){
    const c=paint(t,i),xx=coord(i),jj=coord(x[i]);
    g+='<path d="M'+xx+' 64 C'+xx+' 108 '+jj+' 110 '+jj+' 150" fill="none" stroke="'+c+'" stroke-width="2.7" opacity=".8"/>';
    g+='<circle cx="'+xx+'" cy="48" r="17" fill="'+c+'"/>';
    g+=svgText(xx,48,i,18,"white")
  }
  for(const i of digits(n)){
    const c=colors[dest(t).indexOf(i)]||"#879b96";
    g+='<circle cx="'+coord(i)+'" cy="165" r="17" fill="#fcfbf7" stroke="'+c+'" stroke-width="2.7"/>';
    g+=svgText(coord(i),165,i,18)
  }
  g+=svgText(250,205,"CURRENT SITES",13,"#516465",600);
  svg.innerHTML=g;svg.setAttribute("aria-label","Map after "+k+" moves "+array(x));
  $("editMap").querySelector(".now").innerHTML=nowrow(x,t);
  let txt="Each line follows one input to its current site. Use Next to apply one letter.";
  if(k){
    const src=letters[k-1],dest=(src+1)%n;
    txt="Letter "+src+" sends all tokens at "+src+" to "+dest+". ";
    if(k===letters.length)txt+="The target is reached in the minimum number of moves.";
    else if(x.join("")===cycle)txt+="The map matches already, but some required letters have not been used.";
    else txt+="Current map "+array(x)+"."
  }
  show("mapText",txt)
}
function mapShow(rebuild=true){
  mapPlayer.pause();
  const t=numbers(cycle),n=t.length,r=dest(t).length,row=dataset.maps[cycle];
  const editor=$("editMap");
  editor.style.setProperty("--n",n);
  $("cycleSize").value=n;
  if(rebuild){
    editor.innerHTML=numrow("Input",digits(n))+cell("Target",t.map((v,i)=>
      '<select aria-label="Target for input '+i+'">'+digits(n).map(j=>'<option '+(j===v?'selected':'')+'>'+j+'</option>').join("")+'</select>'))+'<div class="now"></div>';
    editor.querySelectorAll("select").forEach(s=>s.onchange=()=>{
      cycle=[...editor.querySelectorAll("select")].map(e=>e.value).join("");mapShow(false)
    })
  }
  pressed("mapCases","map",cycle);pressed("fullCases","full",full?"1":"0");
  setMapGoal("∃ w, MapCost.Best "+array(t)+" "+full+" w");
  $("mapReplay").hidden=!!row.error;
  $("mapObstruction").hidden=!row.error;
  editor.querySelector(".now").hidden=!!row.error;
  if(row.error){
    const [i,j]=row.error.indices;
    show("mapObstruction",row.error.reason==="two cyclic descents"?
      "Reading around the circle, the outputs drop after inputs "+i+" and "+j+". A clockwise word can cross the wrap point at most once in output order.":
      "The first letter merges two neighboring inputs. No neighboring pair in this target, including the last and first, has the same output.");
    for(const id of ["plainCost","fullCost","premium"])show(id,"—");
    show("mapMessage","No such word");
    show("mapInsight","The requested map cannot be made from these letters. Asking to use every letter cannot fix it.");
    show("minCounts","");show("whyCounts","Edit a target or select a different example. The Lean command below proves the obstruction.");
    return
  }
  letters=full?row.all:row.any;
  const delta=row.all.length-row.any.length;
  show("plainCost",row.any.length);show("fullCost",row.all.length);show("premium","+"+delta);
  show("mapMessage",r===1?"One group, one exception":delta?"Each group pays for a turn":"Every letter is already used");
  const reason=r===1?"All inputs end at "+t[0]+". Every other site must move once. Using "+t[0]+" as well adds just one letter.":delta?
    "There are "+r+" output groups. Requiring a missing letter sends each group through all "+n+" sites again. That costs "+r+" × "+n+" = "+delta+" extra moves.":
    "The shortest word already covers every site. The full-alphabet requirement leaves its length unchanged.";
  show("mapInsight",reason);
  const counts=digits(n).map(j=>letters.filter(i=>i===j).length);
  $("minCounts").innerHTML='<div class="overline">Minimum uses per letter</div>'+counts.map((c,i)=>
    '<div class="bar"><span>Letter '+i+'</span><i style="--fill:'+100*c/Math.max(...counts)+'%"></i><strong>'+c+'</strong></div>').join("");
  show("whyCounts","No competing word for this target and requirement can use fewer copies of any displayed letter.");
  mapPlayer.load(letters,letters.length)
}
$("cycleSize").onchange=e=>{cycle=e.target.value==="4"?"1123":"001";mapShow()};
document.querySelectorAll("[data-map]").forEach(b=>b.onclick=()=>{cycle=b.dataset.map;mapShow()});
document.querySelectorAll("[data-full]").forEach(b=>b.onclick=()=>{full=b.dataset.full==="1";mapShow(false)});
mapShow();

// Share an input, never a local file path or a record of manual moves.
function activePanel(){
  const key=location.hash.slice(1);
  return ["profiles","routes","maps"].includes(key)?key:"routes"
}
function goalLink(){
  const url=new URL("https://ox24.github.io/quail/explorer.html");
  const key=activePanel();
  const params=key==="routes"?{target:routeKey,source:dataset.routes[routeKey].worker?sourceKind:"local"}:
    key==="maps"?{map:cycle,full:full?"1":"0"}:
    {length:$("length").value,a:selected.a,q:selected.q};
  url.search=new URLSearchParams(params);
  url.hash=key;
  return url.href
}
function restoreInput(){
  const p=new URLSearchParams(location.search);
  const own=(data,key)=>Object.prototype.hasOwnProperty.call(data,key);
  const key=activePanel();
  if(key==="routes"&&own(dataset.routes,p.get("target"))){
    routeKey=p.get("target");
    sourceKind=p.get("source")==="local"?"local":"worker";
    routeShow()
  }else if(key==="maps"&&own(dataset.maps,p.get("map"))){
    cycle=p.get("map");
    full=p.get("full")!=="0";
    mapShow()
  }else if(key==="profiles"){
    const option=dataset.profiles.find(r=>String(r.a)===p.get("a")&&String(r.q)===p.get("q"));
    if(option)selected=option;
    const value=p.get("length");
    if(/^\d{1,3}$/.test(value)&&Number(value)<=204)setLength(Number(value));
    else render();
    updateProfileGoal()
  }
}
let shareTimer;
function resetLink(){
  clearTimeout(shareTimer);
  $("shareBox").hidden=true;
  $("linkGoal").querySelector("span").textContent="Copy link"
}
$("linkGoal").onclick=async()=>{
  resetLink();
  const url=goalLink();
  try{
    await navigator.clipboard.writeText(url);
    $("linkGoal").querySelector("span").textContent="Copied";
    shareTimer=setTimeout(resetLink,2200)
  }catch{
    $("shareBox").hidden=false;
    $("shareText").value=url;
    $("shareText").focus();
    $("shareText").select()
  }
};
document.addEventListener("input",resetLink);
document.querySelectorAll(".demo").forEach(panel=>panel.addEventListener("click",resetLink));
function tabs(){
  const key=activePanel();
  resetLink();
  routePlayer.pause();mapPlayer.pause();
  document.querySelectorAll("[data-panel]").forEach(a=>{
    const yes=a.dataset.panel===key;
    current(a,yes);$(a.dataset.panel).hidden=!yes
  })
}
restoreInput();
window.addEventListener("hashchange",tabs);tabs();
