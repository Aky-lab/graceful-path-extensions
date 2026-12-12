"""Check every rooted tree through nine vertices for one of the two insertion rules."""
from itertools import product
from verify_tip_gap_obstructions import good, add


def rooted_key(graph, root, parent=-1):
    return tuple(sorted(rooted_key(graph, w, root) for w in graph[root] if w != parent))


def adjacency(n, edges):
    g = [[] for _ in range(n)]
    for a,b in edges:
        g[a].append(b)
        g[b].append(a)
    return g


def check(n, shapes):
    pending = {rooted_key(adjacency(n,e),r) for e in shapes.values() for r in range(n)}
    total = len(pending)
    for edges in product(*[[(a,a+d) for a in range(n-d)] for d in range(1,n)]):
        g = adjacency(n,edges)
        seen = {0}
        queue = [0]
        for u in queue:
            for w in g[u]:
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
        if len(seen) != n:
            continue
        order = tuple(range(n))
        for r in range(n):
            key = rooted_key(g,r)
            if key not in pending:
                continue
            one = edges + ((r,n),)
            two = one + ((n,n+1),)
            ok = False
            for h in range(n+1):
                f = add(order,h)
                if good(f,one) and any(good(add(f,j),two) for j in range(n+2)):
                    ok = True
                    break
                old = tuple(v+2*(v>=h) for v in order)
                if good(old+(h,h+1),two) or good(old+(h+1,h),two):
                    ok = True
                    break
            if ok:
                pending.remove(key)
        if not pending:
            break
    assert not pending,(n,pending)
    return total


if __name__ == '__main__':
    shapes = {():()}
    for n in range(1,10):
        print(n,check(n,shapes),flush=True)
        if n < 9:
            larger = {}
            for e in shapes.values():
                for r in range(n):
                    f = e+((r,n),)
                    g = adjacency(n+1,f)
                    larger[min(rooted_key(g,v) for v in range(n+1))] = f
            shapes = larger
