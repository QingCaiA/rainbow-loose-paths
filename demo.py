"""Independent integer and small-graph checks. Not used by Lean."""
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random
from collections import Counter

rng = Random(7819)


def allocate(e, r, n):
    k = len(e)
    assert sum(e) == comb(n, 2) and min(e) >= 0
    assert k <= r**5 <= 32*k and n >= 100*k*r
    bal, booked = list(e), [0]*k
    N, u, v = 4*k*r, r**4, r**3
    x = n - u - 4*N
    assert x >= N
    def pay(d):
        i = max(range(k), key=bal.__getitem__)
        assert 0 <= d <= bal[i]
        bal[i] -= d
        booked[i] += d
        return i
    pay(comb(v, 2) + v*(u-v))
    widths = [u]*x + [r**3]*N + [r**2]*N + [r]*N + [1]*N
    for y in reversed(range(len(widths))):
        pay(u + y - widths[y])
    for z in reversed(range(u-v)):
        pay(z)
    # Assign the outstanding row payments in descending size.
    for t in widths:
        pay(t)
    assert sum(bal) == 0 and booked == e


def schedule_checks():
    count = 0
    for k in (1, 2, 7, 17, 32, 33, 50, 81):
        r = next(t for t in range(1, k+1) if k <= t**5)
        for n in (100*k*r, 100*k*r+13):
            m = comb(n, 2)
            q, l = divmod(m, k)
            split = sorted([0, m] + [rng.randrange(m+1) for _ in range(k-1)])
            cases = [[m]+[0]*(k-1), [q+int(i < l) for i in range(k)],
                     [b-a for a,b in zip(split, split[1:])],
                     [m-sum(range(k))]+list(range(1, k))]
            for e in cases:
                allocate(e, r, n)
                count += 1
    print("Exact row accounts checked:", count)


def build(u, v, widths):
    # Use separate colour IDs even for payments that could be merged.
    n = u+len(widths)
    edge = {}
    for a, b in combinations(range(n), 2):
        if b < u:
            edge[a, b] = 0 if a < v else -b
        else:
            edge[a, b] = 2*b if a < widths[b-u] else 2*b+1
    return lambda a,b: edge[min(a,b),max(a,b)]


def examples():
    trials, blades = 0, 0
    for u,v in [(2,1), (3,2), (4,2), (5,3)]:
        for widths in combinations_with_replacement([u]+list(range(v, -1, -1)), 6):
            trials += 1
            c = build(u, v, widths)
            for tri in combinations(range(u+len(widths)), 3):
                if len({c(a,b) for a,b in combinations(tri, 2)}) != 3:
                    continue
                blades += 1
                for b in tri:
                    if b >= u:
                        assert any(a != b and c(a,b) == 2*b for a in tri)
                for a,b in combinations(tri, 2):
                    if b < u:
                        assert c(a,b) == 0
    print("Nested prefix instances:", trials, "rainbow triangles checked:", blades)


def labelled(edges, m):
    used = [edges[a,b] for a,b in combinations(range(2*m+1), 2)
            if any(2*i <= a < b <= 2*i+2 for i in range(m))]
    assert len(used) == 3*m
    return len(set(used)) == len(used)


def longest():
    c = build(2, 1, [2, 2, 2, 1, 1, 1, 1])
    n = 9
    triangles = []
    for t in combinations(range(n), 3):
        colours = {c(a,b) for a,b in combinations(t, 2)}
        if len(colours) == 3:
            triangles.append((set(t), colours))
    counts = Counter()
    def extend(path, occupied, colours):
        if path and len(path) >= 2:
            counts[len(path)] += 1
        for t,p in triangles:
            if p & colours:
                continue
            if path and (len(t & path[-1]) != 1 or len(t & occupied) != 1 or
                         (len(path)>1 and t & set.union(*path[:-1]))):
                continue
            extend(path+[t], occupied | t, colours | p)
    extend([],set(),set())
    assert counts[3] and not counts[4]
    f = [2,3,1,5,0,6,7]
    assert labelled({(a,b):c(f[a],f[b]) for a,b in combinations(range(7),2)},3)
    print("One small marked colouring, ordered paths of lengths 2, 3, 4:",
          [counts[m] for m in (2,3,4)])
    print("Seven-label witness in order:", f)
    rainbow = {p:i for i,p in enumerate(combinations(range(9),2))}
    assert labelled(rainbow,4)
    rainbow[4,6] = rainbow[2,4]
    assert not labelled(rainbow,4)
    print("Nine-label full rainbow and repeated middle edge checks passed")


if __name__ == "__main__":
    schedule_checks()
    examples()
    longest()
