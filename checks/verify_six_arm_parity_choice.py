"""Check the six-arm construction by direct rank and length arithmetic."""
from itertools import accumulate,combinations_with_replacement
from test_bipath_search import alpha
from verify_nested_gap_witness import orders

def short_case(widths,full=False):
    a,b,f,d,c,e=widths
    w=[a,b,c,d,e,f]
    start=[0,*accumulate(w+w[::-1])]
    drops=[2*sum(w[j:]) for j in range(1,6)]
    ports={0:0}
    for z,block in zip(drops,[10,8,6,4,2]):
        assert start[block]<=z<start[block+1]
        ports[min(block,11-block)]=z
    assert len(ports)==6
    if full:
        edges=[]
        for i,t in enumerate(w):
            port=ports[i]
            low=port<start[i+1]
            idx=port-start[i if low else 11-i]
            row=alpha(t,0,t-1-idx if low else idx)
            if low:row=[2*t-1-x for x in row]
            path=[start[i]+x if x<t else start[11-i]+x-t for x in row]
            assert path[0]==port
            edges.extend(zip(path,path[1:]))
            if i:edges.append((0,port))
        assert {x for edge in edges for x in edge}==set(range(start[-1]))
        assert sorted(abs(a-b) for a,b in edges)==list(range(1,start[-1]))

def spider(legs):
    edges=[]
    for length in legs:
        parent=0
        for _ in range(length):
            v=len(edges)+1;edges.append((parent,v));parent=v
    return tuple(edges)

def boundary_example():
    # Smallest width 2; other widths 2,2,2,2,4. Equality of largest and smallest sum.
    path=spider([3,4]);cut=4
    f=next(f for f in orders(path) if f[0]==0 and all((f[a]<cut)!=(f[b]<cut) for a,b in path))
    added=8;row=alpha(4,0,0) # desired actual attachment rank 8 = 4+4
    labels=[z+(added if z>=cut else 0) for z in f]+[cut+x for x in row]
    es=[*path,(0,len(f)),*((i,i+1) for i in range(len(f),len(labels)-1))]
    assert labels[len(f)]==added
    cut+=4
    assert all((labels[a]<cut)!=(labels[b]<cut) for a,b in es)
    rev=[cut-1-z if z<cut else cut+len(labels)-1-z for z in labels]
    inner=spider([4]*3)
    g=next(g for g in orders(inner) if g[0]==0)
    ranks=[z+(len(inner) if z>=cut else 0) for z in rev]+[cut-1+z for z in g[1:]]
    index=[0]+list(range(len(rev),len(ranks)))
    es.extend((index[a],index[b]) for a,b in inner)
    assert sorted(ranks)==list(range(len(ranks)))
    assert sorted(abs(ranks[a]-ranks[b]) for a,b in es)==list(range(1,len(ranks)))

if __name__=='__main__':
    count=0
    for w in combinations_with_replacement(range(2,19),6):
        if w[-1]<w[0]+w[1]:
            short_case(w,max(w)<=6);count+=1
    boundary_example()
    print(count,'small-spread width vectors; all through width six expanded; equality example verified.')
