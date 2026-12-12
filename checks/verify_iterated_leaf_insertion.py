"""Exhaustively generate graceful orders obtainable by single leaf insertions."""


def shape(edges, n):
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)

    def rooted(u, parent):
        branches = sorted(rooted(v, u) for v in neighbors[u] if v != parent)
        return "(" + "".join(branches) + ")"

    return min(rooted(root, -1) for root in range(n))


def insert(edges, n):
    for hole in range(n + 1):
        shifted = [(u + (u >= hole), v + (v >= hole)) for u, v in edges]
        lengths = {v - u for u, v in shifted}
        if len(lengths) != n - 1:
            continue
        missing, = set(range(1, n + 1)) - lengths
        for parent in (hole - missing, hole + missing):
            if 0 <= parent <= n:
                edge = tuple(sorted((hole, parent)))
                yield tuple(sorted(shifted + [edge]))


if __name__ == "__main__":
    orders = {()}
    trees = {"()": ()}
    for n in range(1, 12):
        orders = {child for edges in orders for child in insert(edges, n)}
        children = {}
        for edges in trees.values():
            for parent in range(n):
                child = edges + ((parent, n),)
                children[shape(child, n + 1)] = child
        trees = children
        absent = trees.keys() - {shape(order, n + 1) for order in orders}
        print(n + 1, len(orders), len(trees), len(absent))
        assert len(absent) == (4 if n == 11 else 0)
