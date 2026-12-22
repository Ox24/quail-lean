"""Original vector artwork. Layout units are printer's points at final width."""
import json
from pathlib import Path
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle, FancyArrowPatch
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.domain import Task, canonical, expand, optimum, spectrum, tasks

OUT = ROOT / "paper/figures"
OUT.mkdir(exist_ok=True, parents=True)
mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":8.1,"mathtext.fontset":"dejavusans",
    "pdf.fonttype":42,"ps.fonttype":42,"svg.fonttype":"path","svg.hashsalt":"witness-census-1",
    "axes.spines.top":False,"axes.spines.right":False,"axes.linewidth":0.65,
    "xtick.labelsize":7.6,"ytick.labelsize":7.6,"xtick.major.width":0.6,"ytick.major.width":0.6,
    "xtick.major.size":2.4,"ytick.major.size":2.4,"axes.unicode_minus":False,"savefig.facecolor":"white"})
I,G,L,P = "#171717","#555555","#aeaeae","#f2f2f2"
W = 494

def data(name):
    return json.loads((ROOT / "data" / (name+".json")).read_text(encoding="utf-8"))

def page(h):
    fig = plt.figure(figsize=(W/72,h/72))
    ax = fig.add_axes((0,0,1,1),xlim=(0,W),ylim=(h,0))
    ax.axis("off")
    return fig,ax

def lab(ax,x,y,t,s=8.1,bold=False,anchor="left",color=I,**kwargs):
    return ax.text(x,y,t,ha=anchor,va="center",color=color,size=s,weight="bold" if bold else "normal",
                   zorder=6,**kwargs)

def box(ax,x,y,w,h,fill="white",stroke=L):
    ax.add_patch(Rectangle((x,y),w,h,facecolor=fill,edgecolor=stroke,lw=0.65,zorder=2))

def line(ax,x1,y1,x2,y2,c=G,lw=.7,style="-"):
    ax.add_line(Line2D([x1,x2],[y1,y2],color=c,lw=lw,ls=style,zorder=1))

def arrow(ax,x,y,xx,yy,curve=0,c=G,style="-",lw=.85):
    ax.add_patch(FancyArrowPatch((x,y),(xx,yy),arrowstyle="-|>",mutation_scale=7,color=c,
                 connectionstyle=f"arc3,rad={curve}",linestyle=style,lw=lw,shrinkA=0,shrinkB=0,zorder=3))

def node(ax,x,y,t,filled=False,r=7.6):
    ax.add_patch(Circle((x,y),r,facecolor=I if filled else "white",edgecolor=I,lw=.8,zorder=4))
    lab(ax,x,y,t,7.7,True,"center","white" if filled else I)

def save(fig,key):
    fig.canvas.draw()
    for fmt in ("pdf","svg","png"):
        meta={"CreationDate":None,"ModDate":None} if fmt=="pdf" else ({"Date":None} if fmt=="svg" else {})
        file = OUT/(key+"."+fmt)
        fig.savefig(file,dpi=300,metadata=meta)
        if fmt == "svg":
            lines = file.read_text(encoding="utf-8").splitlines()
            file.write_text("".join(line.rstrip()+"\n" for line in lines),encoding="utf-8",newline="\n")
    plt.close(fig)

def quotient():
    fig,ax=page(149)
    live=data("live")["proposals"]
    lab(ax,3,9,"(a)   Three valid words",9,True)
    lab(ax,201,9,"(b)   Two transformations",9,True)
    lab(ax,384,9,"(c)   One profile",9,True)
    for x1,x2 in [(3,168),(201,343),(384,491)]:
        line(ax,x1,21,x2,21,I,.95)
    for key,name,y in [("codex_1","Codex",41),("balanced","Balanced",75),("induced","Cut",116)]:
        w=live[key]["word"]
        lab(ax,3,y,name,8.0,True)
        for j,i in enumerate(w):
            x=51+13*j
            box(ax,x,y-7,12,14,P if key=="induced" else "white",G)
            lab(ax,x+6,y+.2,i,8,False,"center")
        lab(ax,168,y,str(len(w)),8.7,True,"right")
        arrow(ax,173,y,202,58 if y<100 else 116)
    for top,im in [(58,[0,0,0,1]),(116,[0,0,1,1])]:
        a=top-13
        for j in range(4):
            x=218+36*j
            arrow(ax,x,a+6,218+36*im[j],a+22,0,I if j<2 else G)
            node(ax,x,a,j,False,6.6)
        for j in range(2):
            node(ax,218+36*j,a+30,j,True,6.6)
        lab(ax,340,a+30,"rank 2",7.8,False,"right",G)
        arrow(ax,348,top,386,84)
    box(ax,387,40,103,87,P,G)
    lab(ax,438.5,55,r"$a=1,\quad q=1$",9.1,True,"center")
    lab(ax,438.5,75,r"$F(k)=1$",12,True,"center")
    lab(ax,438.5,91,"all positive iterates",7.4,False,"center")
    line(ax,397,101,481,101,L)
    lab(ax,438.5,114,"Minimum  6",8.7,True,"center")
    save(fig,"quotient")

def lifts():
    # r=8, q=3, a=2, n=11. Rows of X and Y in the sharp construction.
    fig,ax=page(169)
    lab(ax,3,9,"(a)   A lift of the shortest word",9,True)
    lab(ax,491,9,r"$n=11,\quad r=8,\quad a=2,\quad q=3$",8.8,False,"right")
    X=[0,1,5,6,7,8,9,10]; Y=[5,6,8,9,10,11,12,13]
    periodic={0,1,5,6,8,9}
    def cx(i): return 72+30.4*i
    for i in range(14):
        line(ax,cx(i),46,cx(i),110,"#dedede",.55)
    for x1,x2,label in [(0,1,"2 starts"),(5,7,"3 starts"),(8,10,"3 starts")]:
        line(ax,cx(x1)-11,36,cx(x2)+11,36,I,1.1)
        lab(ax,(cx(x1)+cx(x2))/2,27,label,7.6,True,"center")
    lab(ax,3,51,r"$X_i$",9,True)
    lab(ax,3,109,r"$Y_i$",9,True)
    for x,y in zip(X,Y):
        a,b=cx(x),cx(y)
        arrow(ax,a+7,55,b-7,105,c=I if x in periodic else G,style="-" if x in periodic else "--",lw=1)
        node(ax,a,51,x,x in periodic)
        node(ax,b,109,y,x in periodic)
    for x in (2,3,4):
        ax.add_patch(Circle((cx(x),51),6.6,facecolor=P,edgecolor=L,lw=.6,zorder=4))
        lab(ax,cx(x),51,x,7.4,False,"center",G)
    lab(ax,cx(3),27,"Same fiber as 1",7.6,False,"center",G)
    line(ax,cx(10.5),39,cx(10.5),125,G,.7,"--")
    lab(ax,cx(12),45,"Next turn",7.9,False,"center",G)
    lab(ax,3,137,"(b)   Cost",9,True)
    lab(ax,72,137,"Six periodic starts",8.1,True)
    lab(ax,226,137,"Two other starts",8.1,True)
    lab(ax,374,137,"Total length",8.1,True)
    lab(ax,72,155,r"$5+5+3+3+3+3=22$",9)
    lab(ax,226,155,r"$3+3=6$",9)
    lab(ax,374,155,r"$22+6=28$",9)
    save(fig,"lifts")

def budget():
    fig=plt.figure(figsize=(W/72,179/72))
    left=fig.add_axes([.075,.20,.38,.63])
    right=fig.add_axes([.58,.20,.4,.63])
    fig.text(.004,.925,"(a)   Classes at length 60",weight="bold",size=9)
    fig.text(.515,.925,"(b)   Coverage by length",weight="bold",size=9)
    ts=[t for t in tasks(17) if t.r==12]
    for t in ts:
        left.scatter(t.q,t.a,marker="o",s=21,facecolor=I if optimum(t)<=60 else "white",
                     edgecolor=I,lw=.75)
    left.set(xticks=[1,2,4,6,8,10,12],yticks=[1,3,6,9,12],xlim=(.35,12.65),ylim=(.3,12.7),
             xlabel="Period  $q$",ylabel="Cycles  $a$")
    left.text(5,10,"15 feasible",weight="bold",size=8)
    left.text(5,8.4,"20 require more moves",size=7.7)
    m=list(range(0,211))
    exact=[spectrum(17,12,i)["count"] for i in m]
    cut=[sum(len(expand(t,*canonical(t)))<=i for t in ts) for i in m]
    right.step(m,exact,where="post",color=I,lw=1.25,label="Minimum")
    right.step(m,cut,where="post",color=G,lw=1.0,ls="--",label="Cut rule")
    right.plot([60,60],[0,15],ls=":",color=G,lw=.7)
    right.plot([60,204],[15,35],"o",color=I,ms=3.0)
    right.annotate("All 35 at 204",(204,35),(96,36),fontsize=7.7,
                   arrowprops={"arrowstyle":"-","lw":.6,"color":G})
    right.legend(loc="lower right",frameon=False,fontsize=7.5,handlelength=2.3)
    right.set(xticks=[0,60,120,180,204],yticks=[0,10,20,30,35],xlim=(0,211),ylim=(0,40),
              xlabel="Exact word length  $m$",ylabel="Distinct profiles")
    save(fig,"budget")


def architecture():
    fig,ax=page(241)
    lab(ax,3,10,"(a)   Mathematical contract",9,True)
    lab(ax,181,10,"(b)   Proposal processes",9,True)
    lab(ax,357,10,"(c)   Evidence",9,True)
    for x1,x2 in [(3,148),(181,322),(357,491)]:
        line(ax,x1,21,x2,21,I,.95)
    def block(x,y,w,name,body,shade=False):
        box(ax,x,y,w,35,P if shade else "white",G)
        lab(ax,x+7,y+10,name,8.1,True)
        lab(ax,x+7,y+24,body,7.7)
    block(3,36,145,"Fixed target",r"States $n$, rank $r$, cycles $a,q$")
    block(3,86,145,"Equality of answers","All positive return counts")
    block(3,136,145,"Objective",r"Least full word length $L$")
    block(181,36,141,"Rule learner","Fit thresholds on small ranks",True)
    block(181,86,141,"Exhaustive search","Map and alphabet seen",True)
    block(181,136,141,"Balanced routing","Move ordered representatives",True)
    block(181,184,141,"Codex CLI  /  optional","Propose an integer list",True)
    block(357,36,134,"Independent replay","Full support, rank, returns")
    block(357,86,134,"Lean certificate","Literal word and lower bound")
    block(357,136,134,"Count by equivalence","Words, maps, profiles")
    for y in (53.5,103.5,153.5):
        line(ax,148,y,164,y)
        arrow(ax,164,y,181,y)
        line(ax,322,y,338,y)
    line(ax,164,53.5,164,201.5)
    arrow(ax,164,201.5,181,201.5)
    line(ax,322,201.5,338,201.5)
    line(ax,338,53.5,338,201.5)
    arrow(ax,338,53.5,357,53.5)
    arrow(ax,424,71,424,86)
    arrow(ax,424,121,424,136)
    line(ax,491,53,493,53,G,.7,"--")
    line(ax,493,53,493,232,G,.7,"--")
    line(ax,493,232,251,232,G,.7,"--")
    arrow(ax,251,232,251,219,style="--")
    lab(ax,242,232,"One optional retry with a diagnostic",7.6,False,"right",G)
    save(fig,"architecture")

def evidence():
    fig=plt.figure(figsize=(W/72,182/72))
    fig.text(.004,.925,"(a)   Possible counts after eight probes",weight="bold",size=9)
    fig.text(.52,.925,"(b)   Effect of equality evidence",weight="bold",size=9)
    d=data("pilot")["policies"]
    a=fig.add_axes((.074,.21,.37,.605))
    b=fig.add_axes((.591,.21,.382,.605))
    for k,color,marker,size in [("none","white","o",31),("identical",I,"s",34)]:
        xs,ys=zip(*d[k][8]["pairs"])
        a.scatter(xs,ys,marker=marker,s=size,facecolor=color,edgecolor=I,lw=.8,zorder=3)
    a.annotate("Actual (20, 3)",(20,3),(21.2,3.8),fontsize=8,
               arrowprops={"arrowstyle":"-","lw":.7})
    a.set(xlim=(18.5,24.5),ylim=(-.4,4.6),xticks=range(19,25),yticks=range(5),
          xlabel="Distinct functions  $d$",ylabel="Shared functions  $b$")
    a.grid(color="#e1e1e1",lw=.6)
    for k,ls,name,mark in [("none","--","No merges","o"),("identical","-","Identical encodings","s")]:
        b.plot(range(13),[x["cardinality"] for x in d[k]],marker=mark,color=I,ls=ls,
               markerfacecolor="white" if k=="none" else I,lw=.95,ms=3,label=name)
    b.set(xlim=(-.2,12.35),ylim=(.7,245),yscale="log",xticks=range(0,13,2),
          xlabel="Number of prefix probes",ylabel="Feasible pairs (log scale)")
    b.set_yticks([1,3,10,30,100],[1,3,10,30,100])
    b.minorticks_off()
    b.legend(loc="upper right",frameon=False,fontsize=7.3)
    save(fig,"evidence")

def probes():
    fig,ax=page(220)
    run=data("probes")
    chosen=set(run["schedule"]["probes"])
    rows=run["observed"]
    lab(ax,3,9,"(a)   Fifteen profiles at length 60",9,True)
    lab(ax,278,9,"(b)   Five high periods must be probed",9,True)
    line(ax,3,20,251,20,I,.9)
    line(ax,278,20,491,20,I,.9)
    lab(ax,18,31,r"$a, q$",8.3,True,"center")
    for k in range(1,13):
        x=44+18*(k-1)
        if k in chosen:
            box(ax,x-8,24,16,14,I,I)
            box(ax,x-8,39,16,166,"#eeeeee","#eeeeee")
        lab(ax,x,31,k,7.8,True,"center","white" if k in chosen else G)
        for j,row in enumerate(rows):
            y=45+11*j
            v=row["full"][k-1]
            if v:
                lab(ax,x,y,v,7.6,k in chosen,"center",I if k in chosen else "#777777")
            else:
                ax.add_patch(Circle((x,y),.63,facecolor="#b7b7b7",edgecolor="none",zorder=4))
    for j,row in enumerate(rows):
        a,q=row["code"]
        lab(ax,18,45+11*j,f"{a}, {q}",7.8,False,"center")
    line(ax,3,206,251,206,G,.6)
    lab(ax,3,214,"Dark headers mark probes. Dots denote zero.",7.6,False,"left",G)
    for k in range(7,13):
        x=295+(k-7)*36
        box(ax,x-13,30,26,19,I if k in chosen else "white",I)
        lab(ax,x,39.5,k,8.5,True,"center","white" if k in chosen else I)
    lab(ax,278,62,"Period 11 is the only one with no positive",8)
    lab(ax,278,74,"response in the seven selected columns.",8)
    lab(ax,278,101,"(c)   Two more probes are forced",9,True)
    line(ax,278,112,491,112,I,.9)
    for idx,q in enumerate([5,6]):
        x=278+idx*112
        lab(ax,x+18,125,r"$a, q$",8.2,True,"center")
        for j,k in enumerate([q,2*q]):
            lab(ax,x+55+34*j,125,f"k = {k}",7.7,True,"center")
        box(ax,x+40,135,30,36,P,L)
        for j,code in enumerate([[2,q],[1,2*q]]):
            row=next(row for row in rows if row["code"]==code)
            lab(ax,x+18,144+18*j,f"{code[0]}, {code[1]}",8,False,"center")
            for i,k in enumerate([q,2*q]):
                lab(ax,x+55+34*i,144+18*j,row["full"][k-1],8.3,i==0,"center")
    line(ax,278,178,491,178,G,.6)
    lab(ax,278,191,"Each pair agrees everywhere except in its",8)
    lab(ax,278,203,"shaded column. Seven probes suffice.",8)
    save(fig,"probes")

def swarm():
    """Column counts are derived from complete first-response logs."""
    from collections import Counter
    fig,ax=page(174)
    for start,step,key,title in [(40,23,"swarm","(a)   Seven states"),(178,20.3,"stress","(b)   Seventeen states")]:
        d=data(key)
        rows=[r for r in d["assessments"] if "code" in r]
        counts=Counter((r["source"],*r["code"]) for r in rows)
        accepted=d["model_counts"]["profiles"]
        target=d["target"]["count"]
        end=start+target*step
        lab(ax,start,10,title,9,True)
        line(ax,start,20,end,20,I,.85)
        for i,(a,q,_) in enumerate(d["catalogue"]):
            x=start+(i+.5)*step
            if i and d["catalogue"][i-1][1]!=q:
                line(ax,x-.5*step,24,x-.5*step,142,"#d1d1d1",.45)
            lab(ax,x,31,a,7.8,False,"center",G)
            lab(ax,x,44,q,8.2,True,"center")
            for j,src in enumerate("ABC"):
                y=64+19*j
                v=counts[src,a,q]
                if v:
                    box(ax,x-7.6,y-7.6,15.2,15.2,I,I)
                    lab(ax,x,y,v,8.5,True,"center","white")
                else:
                    ax.add_patch(Circle((x,y),.8,facecolor=L,edgecolor="none",zorder=4))
            if [a,q] in d["missing_before_repair"]:
                box(ax,x-7.6,121,15.2,15.2,"white",I)
                lab(ax,x,128.6,1,8.5,True,"center")
            else:
                ax.add_patch(Circle((x,128.6),.8,facecolor=L,edgecolor="none",zorder=4))
        line(ax,start,115,end,115,G,.6)
        line(ax,start,144,end,144,I,.85)
        lab(ax,start,155,f"{accepted} of {target} from agents",8.0,True)
        lab(ax,start,167,f"{target-accepted} from repair",7.9,False,"left",G)
    for y,key in [(31,"a"),(44,"q"),(64,"A"),(83,"B"),(102,"C"),(128.6,"Repair")]:
        lab(ax,32,y,key,7.9,True,"right")
    lab(ax,317,155,"Filled cells count valid model submissions.",7.7,False,"left",G)
    lab(ax,317,167,"An outline marks a constructed answer.",7.7,False,"left",G)
    save(fig,"swarm")

def chronology():
    fig,ax=page(142)
    lab(ax,3,9,"(a)   The first strict improvement",9,True)
    lab(ax,273,9,"(b)   The return count survives",9,True)
    entry=data("discovery")["summary"]["first"]
    w=entry["alternative"]
    for row,(s,name) in enumerate([(w,"Shortest"),(entry["cut"],"Cut")]):
        y=41+row*56
        lab(ax,3,y,name,8.3,True)
        for j,k in enumerate(s):
            box(ax,50+j*22,y-9,19,18,P,G)
            lab(ax,59.5+j*22,y,k,9.3,True,"center")
        lab(ax,50,y+22,f"{len(s)} letters",7.7,False,"left",G)
        arrow(ax,207,y,251,y)
        for i in range(4):
            x=280+60*i
            node(ax,x,y,i,i==0,9.1)
            if i:
                goal=(0 if i<=2 else 1) if row==0 else (0 if i==1 else 1)
                if i-goal==1:
                    arrow(ax,x-10,y,280+60*goal+10,y)
                else:
                    arrow(ax,x-7,y+7,280+60*goal+7,y+7,curve=-.36 if i==2 else -.44)
        ax.add_patch(FancyArrowPatch((273,y-6),(287,y-6),connectionstyle="arc3,rad=-1.85",
                     arrowstyle="-|>",mutation_scale=7,color=I,lw=.8,shrinkA=0,shrinkB=0))
    save(fig,"counterexample")

def tournament():
    from math import cos, sin, pi, hypot
    from census.tournament import circle_word
    fig,ax=page(177)
    lab(ax,3,9,"(a)   Five-site tournament",8.6,True)
    lab(ax,155,9,"(b)   A six-move realization",8.6,True)
    lab(ax,345,9,"(c)   All 300 rank-two maps",8.6,True)
    for x1,x2 in [(3,140),(155,329),(345,491)]:
        line(ax,x1,20,x2,20,I,.85)
    xy=[(71+56*sin(2*pi*i/5),87-56*cos(2*pi*i/5)) for i in range(5)]
    table=[4,1,1,4,4]
    for i,(x,y) in enumerate(xy):
        for d in [1,2]:
            xx,yy=xy[(i+d)%5]
            length=hypot(xx-x,yy-y)
            dx,dy=(xx-x)/length,(yy-y)/length
            arrow(ax,x+11*dx,y+11*dy,xx-12.5*dx,yy-12.5*dy,c=G if d==2 else I,
                  lw=.75 if d==2 else 1.08)
        node(ax,x,y,i,table[i]==4,9.2)
    for x,t,c in [(4,"Target 4",True),(75,"Target 1",False)]:
        ax.add_patch(Circle((x+7,157),3.7,facecolor=I if c else "white",edgecolor=I,lw=.8))
        lab(ax,x+16,157,t,7.8)
    plans={k:v["word"] for k,v in data("routing.replies").items()}
    solution=circle_word(table,plans)
    word=solution["word"]
    assert len(word)==6 and len(solution["prefix"])==2
    image=list(range(5))
    lab(ax,157,31,"Move",7.6,True)
    lab(ax,268,31,"Sites of tokens 0 to 4",7.6,True,"center")
    for step in range(7):
        y=47+step*17
        if step==2:
            line(ax,155,y+8.5,329,y+8.5,G,.65,"--")
        if step:
            i,j=word[step-1]
            prev=image
            image=[j if a==i else a for a in image]
            label=f"{i}  →  {j}"
        else:
            label="Start"
        if step>=3:
            box(ax,155,y-7,37,14,P,"white")
        lab(ax,157,y,label,7.8,step==0)
        for k,pos in enumerate(image):
            x=215+k*25
            if step and prev[k]!=pos:
                box(ax,x-7,y-6,14,12,I,I)
                lab(ax,x,y,pos,7.9,True,"center","white")
            else:
                lab(ax,x,y,pos,7.9,False,"center")
    assert image==table
    line(ax,155,159,329,159,G,.6)
    lab(ax,155,169,"Two gathering moves, four final moves",7.6)
    counts=data("tournaments")["circulants"][1]["distances"]
    lab(ax,346,31,"Minimum",7.6,True)
    lab(ax,393,31,"Number of targets",7.6,True)
    for j in range(3,7):
        val=counts[str(j)]
        y=51+(j-3)*20
        lab(ax,356,y,j,8.0,True,"center")
        box(ax,376,y-5.8,val*.8,11.6,I if j==6 else "#cccccc",I if j==6 else "#cccccc")
        lab(ax,381+val*.8,y,val,7.7,True)
    line(ax,345,126,491,126,G,.6)
    example=data("goals/Shortest")["evidence"]
    assert example["table"]==table and example["length"]==6
    lab(ax,346,138,"The target in (b)",7.9,True)
    lab(ax,346,152,str(example["count"])+" shortest words",8.0)
    lab(ax,346,166,"No word of length five or less",7.7)
    save(fig,"tournament")


def fixed():
    from census.maps import solve_map
    fig,ax=page(139)
    lab(ax,3,9,"(a)   A map made with one letter",8.6,True)
    lab(ax,245,9,"(b)   The cost of requiring all four letters",8.6,True)
    for x1,x2 in [(3,222),(245,491)]:
        line(ax,x1,20,x2,20,I,.85)
    lab(ax,3,34,"Input",7.7,True)
    lab(ax,3,92,"Output",7.7,True)
    for i,j in enumerate([1,1,2,3]):
        x=63+46*i
        node(ax,x,34,i,i==0)
        node(ax,x,92,i,i==1)
        if i==0:
            arrow(ax,x+6,42,x+39,83,c=I,lw=1.1)
        else:
            arrow(ax,x,44,x,82)
    lab(ax,3,114,"The one-letter word 0 already sends",7.95)
    lab(ax,3,128,"all four inputs to the prescribed outputs.",7.95)
    lab(ax,246,33,"Input block",7.7,True)
    for x in range(9):
        xx=321+x*20.8
        lab(ax,xx,33,x,7.7,False,"center")
        line(ax,xx,42,xx,99,"#d4d4d4",.5)
    for i,(label,start,end) in enumerate([("0 and 1",0,1),("2",2,2),("3",3,3)]):
        y=51+i*21
        lab(ax,246,y,label,8)
        x=321+start*20.8
        xx=321+end*20.8
        if start!=end:
            arrow(ax,x,y,xx-2,y,c=I,lw=1.4)
        ax.add_patch(Circle((x,y),2.3,facecolor=I,edgecolor=I,zorder=4))
        arrow(ax,xx+2,y,xx+4*20.8,y,c=G,lw=1.05,style="--")
    a,b=[solve_map([1,1,2,3],q)["counts"] for q in (False,True)]
    assert a==[1,0,0,0] and b==[4,3,3,3]
    lab(ax,246,114,"Ordinary counts",7.9,True)
    lab(ax,337,114,"(1, 0, 0, 0)",7.9)
    lab(ax,427,114,"Length 1",7.9)
    lab(ax,246,128,"Full counts",7.9,True)
    lab(ax,337,128,"(4, 3, 3, 3)",7.9)
    lab(ax,427,128,"Length 13",7.9)
    save(fig,"fixed-map")


def residuals():
    fig,ax=page(151)
    lab(ax,3,9,"(a)   Endings tested against target (4, 1, 1, 4, 4)",8.6,True)
    lab(ax,310,9,"(b)   Backward search",8.6,True)
    for x1,x2 in [(3,291),(310,491)]:
        line(ax,x1,20,x2,20,I,.85)
    for x,label in [(3,"Ending"),(59,"Projected outputs"),(186,"Prefix comparison")]:
        lab(ax,x,32,label,7.7,True)
    labels=["Empty","0 → 2","0 → 1","4 → 1"]
    states=[list(range(5)),[2,1,2,3,4],[1,1,2,3,4],[0,1,2,3,1]]
    notes=["Reference","Same completions","Adds completions","Loses target 4"]
    for row,(name,xs,note) in enumerate(zip(labels,states,notes,strict=True)):
        y=49+row*20
        lab(ax,3,y,name,7.9)
        for j,v in enumerate(xs):
            x=65+23*j
            if v in (1,4):
                box(ax,x-8,y-7,16,14,I if v==4 else "white",I)
                lab(ax,x,y,v,8.0,True,"center","white" if v==4 else I)
            else:
                lab(ax,x,y,"–",8.2,True,"center",G)
        lab(ax,186,y,note,7.8)
    line(ax,3,121,291,121,G,.55)
    lab(ax,3,136,"3,006 maps reduce to 181 continuation classes.",7.9)
    row=data("goals/Shortest")["evidence"]
    widths=row["widths"]
    assert sum(widths)==172
    lab(ax,310,32,"New live states at each depth",7.7,True)
    for j,h in enumerate(widths):
        x=321+26.2*j
        box(ax,x-7,109-h,14,h,I if j==6 else "#bdbdbd",I if j==6 else "#bdbdbd")
        lab(ax,x,102-h,h,7.7,True,"center")
        lab(ax,x,118,j,7.5,False,"center")
    line(ax,310,109,490,109,G,.65)
    lab(ax,310,136,"172 states seen by the first hit at six",7.9)
    save(fig,"continuations")


if __name__=="__main__":
    tournament()
    fixed()
    residuals()
    quotient()
    lifts()
    budget()
    architecture()
    evidence()
    chronology()
    probes()
    swarm()
