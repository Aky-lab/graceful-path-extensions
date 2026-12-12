"""Check actual tree-terminated connectors using the two-extension endpoint formula."""
from test_bipath_search import alpha


def check(edges, labels):
    assert sorted(labels)==list(range(len(labels)))
    assert sorted(abs(labels[u]-labels[v]) for u,v in edges)==list(range(1,len(labels)))


def validate_alpha(edges, labels, cut):
    check(edges,labels)
    assert all((labels[u]<cut)!=(labels[v]<cut) for u,v in edges)


def extend(edges, labels, cut, root, half):
    m = len(edges)
    parent_low = labels[root]<cut
    offset = labels[root] if parent_low else m-labels[root]
    path = [x+(m+1 if x>=half else 0) for x in alpha(half,0,offset)]
    if not parent_low:
        path = [m+2*half-x for x in path]
    order = len(labels)
    edges = edges+[(root,order)]+[(v-1,v) for v in range(order+1,order+2*half)]
    labels = [x+half for x in labels]+path
    validate_alpha(edges,labels,cut+half)
    return edges,labels,cut+half,len(labels)-1


def reverse_bands(labels,cut):
    return [cut-1-x if x<cut else cut+len(labels)-1-x for x in labels]


def wing(seed, n, want_low, residue):
    edges,labels,cut,root = seed
    if labels[root]>=cut:
        labels = [len(labels)-1-x for x in labels]
        cut = len(labels)-cut
    x = labels[root]
    y = cut-1-x
    width = cut+n
    margin = min(residue,width-1-residue)
    p = margin-y
    q = n-p
    assert p>x and q>margin
    edges,labels,cut,tip = extend(edges,labels,cut,root,p)
    labels = reverse_bands(labels,cut)
    edges,labels,cut,tip = extend(edges,labels,cut,tip,q)
    assert labels[tip]==margin
    if not want_low:
        labels = [len(labels)-1-x for x in labels]
        cut = len(labels)-cut
    if labels[tip] % len(labels) != (0 if want_low else cut)+residue:
        labels = reverse_bands(labels,cut)
    assert labels[tip]==(0 if want_low else cut)+residue
    return edges,labels,cut,tip


def run(parents):
    cut = 8
    core = [v for i in range(cut) for v in (i,2*cut-1-i)]
    seeds = [([(0,1)],[0,1],1,0), ([(0,1),(0,2)],[0,1,2],1,0),
             ([(0,1),(0,2)],[0,1,2],1,1)]
    halves = [14,14,14]
    sizes = [len(seed[1])+2*n for seed,n in zip(seeds,halves)]
    total = sum(sizes)
    coords = [x+(total if x>=cut else 0) for x in core]
    result = list(zip(coords,coords[1:]))
    left = right = 0
    for i,(seed,n,k,parent) in enumerate(zip(seeds,halves,sizes,parents)):
        original_width = seed[2] if seed[1][seed[3]]<seed[2] else len(seed[1])-seed[2]
        near_left = parent<cut
        want_low = near_left != (i%2==0)
        width = original_width+n
        low = width if want_low else k-width
        high_start = cut+total-right-(k-low)
        target = sum(sizes[(i//2 if i%2==0 else len(seeds)-(i+1)//2):])
        current_parent = parent if near_left else parent+total
        port = current_parent+(target if near_left else -target)
        residue = port-(cut+left if want_low else high_start)
        edges,labels,split,tip = wing(seed,n,want_low,residue)
        assert split==low
        labels = [(cut+left+x if x<low else high_start+x-low) for x in labels]
        assert labels[tip]==port
        result.extend((labels[u],labels[v]) for u,v in edges)
        result.append((current_parent,port))
        left += low
        right += k-low
    m = len(result)
    assert {v for e in result for v in e}==set(range(m+1))
    assert sorted(abs(u-v) for u,v in result)==list(range(1,m+1))


if __name__=='__main__':
    from itertools import product
    for parents in product((3,12),repeat=3):
        run(parents)
    print('Verified eight full assemblies of three unequal decorated connectors.')
