"""Realize and check actual index sums, including both parities and skipped connector pieces."""
from functools import lru_cache
from itertools import permutations,product
from random import Random


@lru_cache(None)
def path_order(n,start):
    sizes=((n+1)//2,n//2)
    if start>=sizes[0]:return None
    def visit(path,used,sums):
        if len(path)==n:return path
        side=len(path)%2
        for x in range(sizes[side]):
            if used[side]>>x&1 or sums>>(x+path[-1])&1:continue
            if len(path)==n-1 and x!=sizes[0]-1-start:continue
            update=list(used);update[side]|=1<<x
            got=visit(path+(x,),update,sums|1<<(x+path[-1]))
            if got is not None:return got
        return None
    return visit((start,),[1<<start,0],0)


def check(side,connect,left,right,t):
    pieces=[]
    def add(n,entry,exit_tip):
        seq=path_order(n,entry)
        if seq is None:return False
        pieces.append((seq,exit_tip))
        return True
    if left and not add(left,t,True):return False
    for i,d in enumerate(side):
        if not add(d+1,t,False):return False
        t=d//2-t
        if i<len(connect) and connect[i]>1 and not add(connect[i]-1,t,True):return False
    if right and not add(right,t,True):return False
    starts=[0,0];vertices=[];edges=[];prev=None
    for seq,exit_tip in pieces:
        base=len(vertices)
        initial=0 if prev is None else 1-vertices[prev][0]
        local=[(initial^(j%2),a) for j,a in enumerate(seq)]
        vertices.extend((c,starts[c]+a) for c,a in local)
        for c,a in local:starts[c]+=1
        if prev is not None:edges.append((prev,base))
        edges.extend((j-1,j) for j in range(base+1,len(vertices)))
        prev=(len(vertices)-1 if exit_tip else base)
    n=len(vertices)
    f=[x if c==0 else n-1-x for c,x in vertices]
    assert sorted(f)==list(range(n))
    assert all(vertices[u][0]!=vertices[v][0] for u,v in edges)
    assert sorted(abs(f[u]-f[v]) for u,v in edges)==list(range(1,n))
    return True


def extreme_spider(legs):
    edges=[];classes=[[0],[]];tips=[]
    for length in legs:
        v=0
        for i in range(length):
            w=sum(map(len,classes));classes[(i+1)%2].append(w);edges.append((v,w));v=w
        tips.append(v)
    for px in permutations(range(len(classes[0]))):
        for py in permutations(range(len(classes[1]))):
            indices=dict(zip(classes[0],px))|dict(zip(classes[1],py))
            if indices[tips[0]] or indices[tips[1]]!=len(classes[legs[1]%2])-1:continue
            if len({indices[u]+indices[v] for u,v in edges})==len(edges):return True
    return False


if __name__=='__main__':
    rng=Random(10);good=0
    for _ in range(1000):
        r=rng.randrange(1,15);side=[rng.randrange(1,12) for _ in range(r)]
        conn=[rng.randrange(1,13) for _ in range(r-1)]
        good+=any(check(side,conn,8,9,t) for t in range(4))
    for r in range(1,25):
        for v in (7,8,9,10,11):
            assert check([v]*r,[v]*(r-1),v,v,1)
            good+=1
    for a,b,c in product(range(1,5),repeat=3):
        if a+b+c<=9:assert extreme_spider((a,b,c))==(c==1)
    print(good,'constructed graceful chain orders; all designated extreme-tip cases through 9 edges with each leg at most 4 checked')
