"""Exhaust every graceful labeling of the specified tree by descending edge length."""
from functools import lru_cache

EDGES = ((0,1),(1,2),(1,3),(3,4),(2,5),(0,6),(6,7),(7,8),(8,9),(9,10),(9,11))

def orders(edges):
    n = len(edges) + 1
    ranks = {}
    used = set()
    def search(d, remaining):
        if not d:
            yield tuple(ranks[i] for i in range(n))
            return
        for edge in remaining:
            for u, v in (edge, edge[::-1]):
                for a in range(n-d):
                    fresh = []
                    for w, k in ((u,a),(v,a+d)):
                        if w in ranks:
                            if ranks[w] != k:
                                break
                        elif k in used:
                            break
                        else:
                            fresh.append((w,k))
                            ranks[w] = k
                            used.add(k)
                    else:
                        yield from search(d-1, remaining - {edge})
                    for w,k in fresh:
                        del ranks[w]
                        used.remove(k)
    yield from search(n-1, set(edges))

def deletions(edges):
    n = len(edges)+1
    for h in range(n):
        if sum(h in edge for edge in edges) != 1:
            continue
        reduced = tuple(sorted((a-(a>h), b-(b>h)) for a,b in edges if h not in (a,b)))
        if sorted(b-a for a,b in reduced) == list(range(1,n-1)):
            yield h,reduced

@lru_cache(None)
def depth(edges):
    return max((1+depth(e) for _,e in deletions(edges)),default=0)

if __name__ == '__main__':
    from collections import Counter
    hist = Counter()
    best = None
    for ranks in orders(EDGES):
        edges = tuple(sorted(tuple(sorted((ranks[a],ranks[b]))) for a,b in EDGES))
        assert sorted(b-a for a,b in edges) == list(range(1,12))
        k = depth(edges)
        hist[k] += 1
        if best is None or k>best[0]:
            best = (k,ranks,list(deletions(edges)))
    print(sorted(hist.items()), best)
    assert 0 < max(hist) < 11
