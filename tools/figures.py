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

if __name__=="__main__":
    quotient()
    lifts()
    budget()
    architecture()
    evidence()
    chronology()
    probes()
    swarm()
