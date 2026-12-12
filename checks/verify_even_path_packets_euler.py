"""Compare the Euler criterion with exact interval insertions on named parents."""
from collections import Counter
from itertools import combinations_with_replacement,permutations
from test_bipath_search import alpha

def test(n,b,demand):
    core=[i//2 if not i%2 else n-1-i//2 for i in range(n)]
    h=(n+1)//2 if n%2 else n//2
    # Odd-order Walecki starts low and ends low, so low is the larger band.
    old=list(zip(core,core[1:]))
    g=Counter()
    for p in demand:
        x=p if p<h else 2*h-1-p
        g[(x-h+2*b)//b]+=1
    nodes={v for j in g for v in (j-1,j)}
    odd={v for v in nodes if (g[v]+g[v+1])%2}
    theory=not g or (0 in nodes and len(g)==max(g)-min(g)+1 and
                       (not odd or len(odd)==2 and 0 in odd))
    def actual(K,H,edges,order):
        if not order:return True
        p=order[0]
        if p>=h:p+=2*b*K
        shifted=lambda i:i+2*b if i>=H else i
        es=[(shifted(u),shifted(v)) for u,v in edges]
        ds={abs(u-v) for u,v in es}|set(range(1,2*b))
        missing=set(range(1,n+2*b*(K+1)))-ds
        if len(missing)!=1:return False
        d,=missing
        for port in (shifted(p)+d,shifted(p)-d):
            idx=port-H
            if not 0<=idx<2*b:continue
            row=alpha(b,0,idx-b if idx>=b else b-1-idx)
            if idx<b:row=[2*b-1-x for x in row]
            row=[H+x for x in row]
            nxt=es+[(shifted(p),port)]+list(zip(row,row[1:]))
            assert row[0]==port and sorted(abs(a-c) for a,c in nxt)==list(range(1,len(nxt)+1))
            if actual(K+1,H+b,nxt,order[1:]):return True
        return False
    assert theory==any(actual(0,h,old,seq) for seq in set(permutations(demand)))

if __name__=='__main__':
    count=0
    for n in range(2,8):
        for b in range(1,5):
            for k in range(1,5):
                for demand in combinations_with_replacement(range(n),k):
                    test(n,b,demand);count+=1
    print(count,'Euler predictions checked by independent insertion-order search.')
