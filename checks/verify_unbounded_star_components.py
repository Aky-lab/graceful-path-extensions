"""Check signed width balancing and, on small inputs, every actual target edge."""
from itertools import accumulate
from math import ceil
from random import Random
from verify_decorated_close_connectors import extend,reverse_bands,wing,check

def low_seed(seed):
    ed,f,cut,mark=seed
    if f[mark]>=cut:f=[len(f)-1-z for z in f];cut=len(f)-cut
    return ed,f,cut,mark

def layout(center,branches,lengths,parents,full):
    center=low_seed(center)
    branches=list(map(low_seed,branches))
    h=len(lengths)
    assert all(L%2 for L in lengths)
    size=[L-1+len(seed[1])+(len(center[1]) if i==0 else 0)
          for i,(L,seed) in enumerate(zip(lengths,branches))]
    half=size[0]//2
    c=max(len(z[1]) for z in [center,*branches])
    spread=(max(size)-min(size))/2
    E=ceil(13*spread+3*c+1)
    high_parent=[center[1][v]<center[2] for v in parents] # old low -> final high
    others=sorted(range(1,h),key=size.__getitem__)
    singleton=[others.pop(len(others)//2)] if len(others)%2 else []
    pairs=list(zip(others[:len(others)//2],others[::-1][:len(others)//2]))
    total=sum(size[i] for i in others)
    def deviation(pair):return len(others)*sum(size[i] for i in pair)-2*total
    pos=[v for v in pairs if deviation(v)>=0];neg=[v for v in pairs if deviation(v)<0]
    running=0;bias=0;order=[0]
    def sign(i):
        k=2*branches[i][2]-len(branches[i][1])
        return -k if high_parent[i] else k
    while pos or neg:
        pair=(neg if neg and (running>0 or not pos) else pos).pop()
        running+=deviation(pair)
        a,b=pair
        change=-sign(a)+sign(b)
        if abs(bias+change)>abs(bias-change):a,b=b,a;change=-change
        bias+=change
        order.extend((a,b))
    order+=singleton
    width=[0]*(2*h);start_depth={}
    for i,v in enumerate(order):
        start_depth[v]=i
        if v==0:
            width[i]=len(center[1])-center[2]+branches[0][2]+(lengths[0]-1)//2
            width[-1-i]=size[0]-width[i]
        else:
            even=i if i%2==0 else 2*h-1-i
            port=2*h-1-even if high_parent[v] else even
            width[port]=branches[v][2]+(lengths[v]-1)//2
            width[-1-port]=size[v]-width[port]
    start=[0,*accumulate(width)]
    slots=sum(size)
    assert slots==start[-1]
    inside=[0,*accumulate(size[i] for i in order[::-1])]
    entries=[]
    for t in range(1,h):
        e=2*t;v=order[min(e,2*h-1-e)]
        beginnings=(slots-start[-1-e],start[e])
        assert all(abs(b-inside[t])<=E for b in beginnings)
        entries.append((v,t,e))
    x=center[1][center[3]];y=center[2]-1-x
    B=branches[0];xb=B[1][B[3]];yb=B[2]-1-xb
    candidates=range(c,half) if full else [E+3*c+3]
    for s in candidates:
        p=s-y;z=s-yb;r=(lengths[0]-1)//2-p-z
        if p<=x or z<=xb or r<=s:continue
        targets={}
        for v,t,e in entries:
            low=not high_parent[v]
            block=e if low else 2*h-1-e
            old=center[1][parents[v]]
            out=p+(old if old<center[2] else len(center[1])-1-old)
            raw=out+inside[t] if low else slots-1-out-inside[t]
            residue=raw-start[block]
            margin=min(residue,width[block]-1-residue)
            ed,f,cut,mark=branches[v]
            xx=f[mark]; yy=cut-1-xx
            if margin-yy<=xx or width[block]-1-margin-xx<=margin:break
            targets[v]=(block,residue,raw)
        else:break
    else:raise AssertionError('no admissible margin')
    if not full:return
    ed,f,cut,tip=extend(*center,p)
    f=reverse_bands(f,cut)
    ed,f,cut,tip=extend(ed,f,cut,tip,r)
    f=[len(f)-1-v for v in reverse_bands(f,cut)];cut=len(f)-cut
    ei,fi,ci,ti=extend(*B,z);fi=reverse_bands(fi,ci)
    assert fi[ti]==s and f[tip]==cut+s
    size_outer=len(f)
    root_labels=[a+(len(fi) if a>=cut else 0) for a in f]+[cut+a for a in fi]
    ed=ed+[(size_outer+a,size_outer+b) for a,b in ei]+[(tip,size_outer+ti)]
    cut+=ci
    assert cut==width[0]
    coords=[v if v<cut else start[-2]+v-cut for v in root_labels]
    all_edges=[(coords[a],coords[b]) for a,b in ed]
    for v,t,e in entries:
        b,idx,raw=targets[v];lo=start_depth[v]
        ei,fi,ci,ti=wing(branches[v],(lengths[v]-1)//2,b==lo,idx)
        ranks=[start[lo]+x if x<ci else start[-2-lo]+x-ci for x in fi]
        assert ranks[ti]==raw and abs(raw-coords[parents[v]])==inside[t]
        all_edges.extend((ranks[a],ranks[b]) for a,b in ei)
        all_edges.append((coords[parents[v]],ranks[ti]))
    assert {v for e in all_edges for v in e}==set(range(slots))
    check(all_edges,list(range(slots)))

if __name__=='__main__':
    rng=Random(808)
    seeds=[([(0,1)],[0,1],1,0), ([(0,1),(0,2)],[0,1,2],1,0),
           ([(0,1),(0,2)],[0,1,2],1,2)]
    center=seeds[1]
    for h in (1,2,5,6,12,31):
        layout(center,[rng.choice(seeds) for _ in range(h)],
               [35+2*rng.randrange(2) for _ in range(h)],
               [rng.randrange(3) for _ in range(h)],True)
    for h in (3,20,501,10000):
        layout(center,[rng.choice(seeds) for _ in range(h)],
               [10001+2*rng.randrange(50) for _ in range(h)],
               [rng.randrange(3) for _ in range(h)],False)
    print('Six full constructions; four port/interval stress tests through 10,000 arms.')
