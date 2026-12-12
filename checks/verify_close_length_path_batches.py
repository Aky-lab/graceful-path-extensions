"""Check simultaneous path insertions; sizes, ports and path order are explicit."""
from fractions import Fraction
from itertools import accumulate
from random import Random

from test_bipath_search import alpha


def order_arms(arms, cut):
    groups = [[] for _ in range(4)]
    for size, parent in arms:
        groups[2*(parent >= cut) + size%2].append((size,parent))
    pairs, leftovers = [], []
    for group in groups:
        if len(group)%2:
            leftovers.append(group.pop())
        pairs.extend(zip(group[::2],group[1::2]))
    if not pairs:
        return leftovers
    count = len(pairs)
    total = sum(s1+s2 for (s1,_),(s2,_) in pairs)
    positive, negative = [], []
    for pair in pairs:
        increment = count*(pair[0][0]+pair[1][0])-total
        (positive if increment>=0 else negative).append((increment,pair))
    error, result = 0, []
    while positive or negative:
        if (error>0 and negative) or not positive:
            change,pair = negative.pop()
        else:
            change,pair = positive.pop()
        result.extend(pair)
        error += change
    return result+leftovers


def layout(arms, cut):
    ordered = order_arms(arms,cut)
    sizes = [k for k,_ in ordered]
    prefix = [0,*accumulate(sizes)]
    total = prefix[-1]
    width_range = max(sizes)-min(sizes)
    low_so_far = high_so_far = 0
    plans = []
    for i,(k,parent) in enumerate(ordered,1):
        left = parent<cut
        far = i%2 == 1
        low_port = left != far
        low_size = k//2 + int(k%2 and low_port)
        high_size = k-low_size
        high_start = cut+total-high_so_far-high_size
        low_start = cut+low_so_far
        j = (i+1)//2
        target = total-prefix[j-1 if far else len(ordered)-j]
        actual_parent = parent if left else parent+total
        port = actual_parent+target if left else actual_parent-target
        start,width = (low_start,low_size) if low_port else (high_start,high_size)
        offset = port-start
        inward = cut-1-parent if left else parent-cut
        v = width-1-offset if left else offset
        assert abs(v-inward)<=11*width_range+3
        assert 0<=offset<width and not (k%2 and 2*offset==k//2)
        low_so_far += low_size
        high_so_far += high_size
        assert abs(low_so_far-high_so_far)<=4
        assert abs(prefix[i]-i*Fraction(total,len(sizes)))<=7*width_range
        plans.append((k,actual_parent,port,low_start,low_size,high_start,low_port,offset))
    assert sorted(abs(parent-port) for _,parent,port,*_ in plans)==sorted(total-p for p in prefix[:-1])
    return plans


def full_check(n,cut,old_edges,arms):
    total = sum(k for k,_ in arms)
    raise_old = lambda x: x if x<cut else x+total
    edges = [(raise_old(u),raise_old(v)) for u,v in old_edges]
    for k,parent,port,low,width,high,low_port,residue in layout(arms,cut):
        a,odd = divmod(k,2)
        z = width-1-residue if low_port else residue
        path = alpha(a,odd,z)
        if low_port:
            path = tuple(k-1-r for r in path)
        path = [low+r if r<width else high+r-width for r in path]
        assert path[0]==port
        edges.append((parent,port))
        edges.extend(zip(path,path[1:]))
    m = n+total-1
    assert {z for e in edges for z in e} == set(range(m+1))
    assert sorted(abs(x-y) for x,y in edges)==list(range(1,m+1))


if __name__ == '__main__':
    rng = Random(9881)
    full = 0
    # Adjacent lengths with two opposite-side parents, both inward offset 2.
    for count in range(1,31):
        for _ in range(3):
            arms = [(rng.choice((14,15)),rng.choice((1,6))) for _ in range(count)]
            full_check(8,4,[(0,7),(1,7),(1,6),(2,6),(2,5),(3,5),(3,4)],arms)
            full += 1
    for trial in range(100):
        d = rng.randint(0,45)
        cut = 20*d+40
        low = 100*(d+2)
        sites = [cut-1-e for e in range(11*d+4,11*d+10)]
        sites += [cut+e for e in range(11*d+4,11*d+10)]
        arms = [(rng.randint(low,low+d),rng.choice(sites)) for _ in range(rng.randint(1,800))]
        layout(arms,cut)
    # Start with the three-legged, length-two spider. Five edges of
    # its first new arm give the following alpha seed.
    from verify_decorated_close_connectors import validate_alpha as check, extend, reverse_bands
    edges = [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(0,7),(7,8),(8,9),(9,10),(10,11)]
    ranks = [1,11,0,10,2,8,3,7,4,6,5,9]
    check(edges,ranks,6)
    edges,ranks,cut,tip = extend(edges,ranks,6,11,3)
    ranks = reverse_bands(ranks,cut)
    edges,ranks,cut,tip = extend(edges,ranks,cut,tip,7)
    arms = [(24,ranks[1]),(25,ranks[0]),(25,ranks[2]),
            (24,ranks[3]),(25,ranks[1]),(24,ranks[2])]
    full_check(len(ranks),cut,[(ranks[u],ranks[v]) for u,v in edges],arms)
    print('Full rank/edge checks:',full+1,'; large block and bridge checks: 100')
