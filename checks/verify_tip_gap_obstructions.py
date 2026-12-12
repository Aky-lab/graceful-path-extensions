from itertools import permutations
from collections import Counter

def good(f,e):
    return sorted(abs(f[a]-f[b]) for a,b in e)==list(range(1,len(f)))

def add(f,h):
    return tuple(v+(v>=h) for v in f)+(h,)

def verify(e,r,expected):
    n=len(e)+1
    e1=e+((r,n),)
    e2=e1+((n,n+1),)
    counts=Counter()
    for f in permutations(range(n)):
        if not good(f,e):continue
        counts['orders']+=1
        first=[add(f,h) for h in range(n+1) if good(add(f,h),e1)]
        counts['first']+=len(first)
        counts['sequential']+=any(good(add(g,t),e2) for g in first for t in range(n+2))
        works=set()
        for x,y in permutations(range(n+2),2):
            slots=[v for v in range(n+2) if v!=x and v!=y]
            if good(tuple(slots[v] for v in f)+(x,y),e2):works.add(abs(x-y))
        counts['joint']+=bool(works)
        counts['adjacent']+=1 in works
    for k,v in expected.items():assert counts[k]==v,(k,counts,v)
    print(n,dict(counts))
if __name__=='__main__':
    verify(((0,1),(0,2),(0,3),(1,4),(4,5)),1,
           dict(orders=12,first=16,sequential=0))
    verify(((0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(6,8)),8,
           dict(orders=360,joint=36,sequential=12,adjacent=0))
    verify(((0,1),(1,2),(1,3),(2,4),(3,5),(0,6),(0,7),(0,8),(0,9)),5,
           dict(orders=1152,first=384,sequential=0,joint=144,adjacent=0))
