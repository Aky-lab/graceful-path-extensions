"""Enumerate exact reassemblies of two smaller graceful orders into one interval."""
from verify_iterated_leaf_insertion import shape


def normalize(edges):
    m = len(edges)
    direct = tuple(sorted((min(x,y),max(x,y)) for x,y in edges))
    reflected = tuple(sorted((m-y,m-x) for x,y in direct))
    return min(direct,reflected)


def cuts(outer, size):
    b = len(outer)+1
    for gap in range(b+1):
        flat = sorted(y-x for x,y in outer if not x < gap <= y)
        if flat != list(range(size,(len(flat)+1)*size,size)):
            continue
        bridge = (len(flat)+1)*size
        raised = tuple((x+size*(x>=gap),y+size*(y>=gap)) for x,y in outer)
        for j in range(size):
            inner_rank = gap+j
            for outer_rank in (inner_rank-bridge,inner_rank+bridge):
                if 0 <= outer_rank < b+size and not gap <= outer_rank < gap+size:
                    yield raised,gap,tuple(sorted((inner_rank,outer_rank)))


def grow(states,n):
    out = set()
    for size in range(1,n):
        b = n-size
        for outer in states[b]:
            for outside,gap,bridge in cuts(outer,size):
                for inside in states[size]:
                    common = outside+(bridge,)
                    out.add(normalize(common+tuple((gap+x,gap+y) for x,y in inside)))
                    out.add(normalize(common+tuple((gap+size-1-y,gap+size-1-x)
                                                   for x,y in inside)))
    return out


if __name__ == '__main__':
    import sys
    states = [set(),{()}]
    trees = {'()':()}
    for n in range(2,int(sys.argv[1])+1):
        states.append(grow(states,n))
        extended = {}
        for edges in trees.values():
            for vertex in range(n-1):
                child = edges+((vertex,n-1),)
                extended[shape(child,n)] = child
        trees = extended
        missing = set(trees)
        for e in states[n]:
            missing.discard(shape(e,n))
            if not missing:
                break
        print(n,len(states[n]),len(trees),len(missing),next(iter(missing),''),flush=True)
