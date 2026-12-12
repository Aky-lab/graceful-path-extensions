"""Test unequal complementary path blocks and reproduce all ranks when requested."""
from itertools import product
from test_bipath_search import alpha


def assemble(g, links, sizes, root_residue, concrete=False):
    # Each link specifies the two path packets and endpoint numbers 0 or 1.
    n = len(g)
    assert sorted(g)==list(range(n))
    assert sorted(abs(g[u]-g[v]) for u,_,v,_ in links)==list(range(1,n))
    adj = [[] for _ in g]
    for u,end_u,v,end_v in links:
        adj[u].append((v,end_u,end_v))
        adj[v].append((u,end_v,end_u))
    root = 0
    bit = {root:0}
    order = [root]
    parent = {}
    def port_bit(v,e):
        return bit[v] ^ (e*((sizes[v]-1)%2))
    for u in order:
        for v,eu,ev in adj[u]:
            if v in bit:
                continue
            parent[v]=(u,eu,ev)
            bit[v]=port_bit(u,eu) ^ (ev*((sizes[v]-1)%2))
            order.append(v)
    def block(v,e):
        return (2*g[v] if port_bit(v,e)==0 else 2*n-1-2*g[v])
    widths = [0]*(2*n)
    pair = []
    for v,k in enumerate(sizes):
        b = block(v,0)
        widths[b]=(k+1)//2
        widths[2*n-1-b]=k//2
        pair.append(min(b,2*n-1-b))
    start = [0]
    for w in widths:
        start.append(start[-1]+w)
    inside = sorted(range(n),key=lambda v:-pair[v])
    missing = [0]
    for v in inside:
        missing.append(missing[-1]+sizes[v])
    if root_residue is None:
        # Propagate port ranks symbolically as slope*R+intercept.
        affine = {}
        lower,upper = 0,widths[block(root,0)]-1
        excluded = set()
        for v in order:
            if v==root:
                ev,slope,intercept = 0,1,0
            else:
                u,eu,ev=parent[v]
                old,new=block(u,eu),block(v,ev)
                slope,intercept=affine[u][eu]
                delta=missing[abs(g[u]-g[v])]
                intercept += start[old]-start[new]+(delta if new>old else -delta)
            top=widths[block(v,ev)]-1
            if slope==1:
                lower,upper=max(lower,-intercept),min(upper,top-intercept)
            else:
                lower,upper=max(lower,intercept-top),min(upper,intercept)
            if sizes[v]%2 and top%2==0:
                excluded.add(slope*(top//2-intercept))
            affine[v]=[None,None]
            affine[v][ev]=(slope,intercept)
            affine[v][1-ev]=(-slope,top-intercept) if sizes[v]%2 else (slope,intercept)
        root_residue=lower
        while root_residue in excluded:
            root_residue+=1
        if root_residue>upper:
            return None
    edges = []
    ends = {}
    spans = []
    for v in order:
        k = sizes[v]
        if v==root:
            ev=0
            r=root_residue
        else:
            u,eu,ev=parent[v]
            b,c=block(u,eu),block(v,ev)
            d=abs(g[v]-g[u])
            r=ends[u][eu]+(missing[d] if c>b else -missing[d])-start[c]
        b=block(v,ev)
        upper=widths[b]-1
        assert 0<=r<=upper and not(k%2 and 2*r==upper)
        ends[v]=[0,0]
        ends[v][ev]=start[b]+r
        ends[v][1-ev]=start[block(v,1-ev)]+(upper-r if k%2 else r)
        low=pair[v]
        high=2*n-1-low
        gap=start[high]-start[low+1]
        spans.append((gap+1,gap+k-1))
        if concrete:
            low_port = b==low
            z=upper-r if low_port else r
            path=alpha(k//2,k%2,z)
            if low_port:
                path=tuple(k-1-x for x in path)
            seq=[start[low]+x if x<widths[low] else start[high]+x-widths[low] for x in path]
            assert seq[0]==ends[v][ev] and seq[-1]==ends[v][1-ev]
            edges.extend(zip(seq,seq[1:]))
    bridges=[(ends[u][eu],ends[v][ev]) for u,eu,v,ev in links]
    assert sorted(abs(x-y) for x,y in bridges)==missing[1:-1]
    intervals=sorted(spans+[(d,d) for d in missing[1:-1]])
    cursor=1
    for low,high in intervals:
        assert low==cursor
        cursor=high+1
    assert cursor==sum(sizes)
    if concrete:
        edges.extend(bridges)
        assert {x for e in edges for x in e}==set(range(cursor))
        assert sorted(abs(x-y) for x,y in edges)==list(range(1,cursor))
    return ends


if __name__=='__main__':
    from random import Random
    rng=Random(4)
    checks=0
    for mask in product((0,1),repeat=4):
        links=[(0,mask[0],1,mask[1]),(0,mask[2],2,mask[3])]
        for sizes in ([14,15,14],[15,14,15],[15,15,15],[14,14,14]):
            assemble([0,2,1],links,sizes,2,True)
            checks+=1
    for n in range(2,45):
        # Build a branching graceful quotient by successive leaf insertion.
        from verify_iterated_leaf_insertion import insert
        q=()
        for b in range(1,n):
            q=rng.choice(list(insert(q,b)))
        links=[(u,rng.randrange(2),v,rng.randrange(2)) for u,v in q]
        a=8*n*(2*n+1)*12+16
        sizes=[2*a+rng.randrange(21) for _ in range(n)]
        assemble(list(range(n)),links,sizes,a//4)
    exact=0
    for sizes in product(range(2,8),repeat=3):
        for mask in product((0,1),repeat=2):
            links=[(0,0,1,mask[0]),(1,mask[1],2,0)]
            found=assemble([0,2,1],links,sizes,None) is not None
            brute=False
            for candidate in range((sizes[0]+1)//2):
                try:
                    assemble([0,2,1],links,sizes,candidate,True)
                except AssertionError:
                    continue
                brute=True
                break
            assert found==brute
            exact+=1
    print(checks,'full labelings, 43 branching block-interval checks,',exact,'exact feasibility checks')
