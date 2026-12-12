"""Construct a bipartite graceful path with specified endpoints for finite audits."""
from functools import lru_cache


@lru_cache(None)
def alpha(half, odd, offset):
    n = 2*half+odd
    start = half+offset
    end = 2*half-offset if odd else offset
    assert start != end
    demand = [1 if i in (start,end) else 2 for i in range(n)]
    component = list(range(n))
    chosen = []

    def select(length):
        if not length:
            return True
        for low in range(max(0,half-length),min(half,n-length)):
            high = low+length
            first,second = component[low],component[high]
            if not demand[low] or not demand[high] or first == second:
                continue
            if length>1 and demand[low]==demand[high]==1:
                remaining = sum(demand[i] for i in range(n) if component[i] in (first,second))
                if remaining == 2:
                    continue
            moved = [v for v in range(n) if component[v]==second]
            for v in moved:
                component[v] = first
            demand[low] -= 1
            demand[high] -= 1
            chosen.append((low,high))
            if select(length-1):
                return True
            chosen.pop()
            demand[low] += 1
            demand[high] += 1
            for v in moved:
                component[v] = second
        return False

    assert select(n-1)
    seq = [start]
    seen = {start}
    while len(seq)<n:
        u = seq[-1]
        v = next(x+y-u for x,y in chosen if u in (x,y) and x+y-u not in seen)
        seq.append(v)
        seen.add(v)
    assert seq[-1] == end and sorted(abs(x-y) for x,y in zip(seq,seq[1:]))==list(range(1,n))
    return tuple(seq)
