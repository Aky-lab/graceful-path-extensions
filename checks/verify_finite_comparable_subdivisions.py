"""Test the boundary-flow choice, then check ports and all color intervals."""
from itertools import accumulate
from random import Random
from verify_unequal_path_packet_lift import assemble
from verify_nested_gap_witness import orders

def corrected_sizes(g, names, totals):
    q=len(g)
    depth=lambda v:min(2*g[v],2*q-1-2*g[v])
    by_depth=sorted(range(q),key=depth)
    parity=[0]*q
    for name,total in enumerate(totals):
        parity[names.index(name)]=total%2
    W,extra=divmod((sum(totals)-sum(parity))//2,q)
    size=[2*W+parity[v]+2*(v<extra) for v in range(q)]
    needs=[(total-sum(n for n,c in zip(size,names) if c==name))//2
           for name,total in enumerate(totals)]
    D=sum(abs(d) for d in needs)
    adj=[[] for _ in totals]
    for u,v in zip(by_depth,by_depth[1:]):
        if names[u]!=names[v]:
            adj[names[u]].append((names[v],u,v))
            adj[names[v]].append((names[u],v,u))
    order=[0]
    parent={0:None}
    for u in order:
        for v,a,b in adj[u]:
            if v not in parent:
                parent[v]=(u,a,b)
                order.append(v)
    assert len(order)==len(needs)
    correction=[0]*q
    for v in reversed(order[1:]):
        u,a,b=parent[v]
        correction[a]-=needs[v]
        correction[b]+=needs[v]
        needs[u]+=needs[v]
    assert needs[0]==0
    prefix=list(accumulate(correction[v] for v in by_depth))
    assert sum(x!=0 for x in prefix)<len(totals) and max(map(abs,prefix))<=D
    size=[a+2*b for a,b in zip(size,correction)]
    assert all(sum(n for n,c in zip(size,names) if c==i)==v for i,v in enumerate(totals))
    return size,W,D

def quotient(groups, links):
    # Every group is a chain; intergroup connections specify its left or right end.
    first=[0,*accumulate(groups)]
    edges=[(v,1,v+1,0) for a,b in zip(first,first[1:]) for v in range(a,b-1)]
    for x,i,y,j in links:
        a,b=(first[x+1]-1 if i else first[x]),(first[y+1]-1 if j else first[y])
        edges.append((a,i,b,j))
    return edges

def run():
    rng=Random(117)
    cases=0
    for groups in ([1,2,3,2],[2,2,2,1,2],[3,1,2,2,2]):
        links=[(0,0,i,0) for i in range(1,len(groups))]
        edges=quotient(groups,links)
        g=next(orders(tuple((a,b) for a,_,b,_ in edges)))
        names=[i for i,k in enumerate(groups) for _ in range(k)]
        for _ in range(30):
            totals=[2*10**7*k+rng.randrange(-60,61) for k in groups]
            sizes,W,D=corrected_sizes(g,names,totals)
            assert W>=100*(len(g)+1)**2+200*(len(groups)+1)**2*D
            assert assemble(g,edges,sizes,W//4)
            cases+=1
    # Direct expanded labels on a small example, outside the loose size guarantee.
    g=[0,2,1]; edges=[(0,1,1,0),(1,1,2,0)]
    sizes,_,_=corrected_sizes(g,[0,1,0],[10,6])
    assert assemble(g,edges,sizes,None,concrete=True)
    groups=[1,1,2,3,4,5]
    g=(13,2,5,6,3,12,9,1,14,0,15,8,10,4,11,7)
    edges=quotient(groups,[(0,0,i,0) for i in range(1,6)])
    names=[i for i,k in enumerate(groups) for _ in range(k)]
    for totals,full in [([10,8,16,22,32,40],True),
                        ([100000,99997,200002,299999,400001,500001],False)]:
        sizes,_,_=corrected_sizes(g,names,totals)
        assert assemble(g,edges,sizes,None,concrete=full)
    print(cases+1,'large exact interval and port checks; two full small labelings')

if __name__=='__main__':run()
