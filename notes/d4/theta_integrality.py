# Is theta = (W_K/4) L(0,chiQ) L(0,chiQ psi) in Z[i]?  chiQ: primitive odd character of order 4,
# conductor f; psi: Kronecker character of a real quadratic field Q(sqrt D), gcd(f, D) = 1.
# L(0,chi) = -B_{1,chi} = -(1/f) sum a chi(a). Values in Z[i] as Fractions pairs.
from fractions import Fraction as Fr
from math import gcd
import sys, itertools

def factor(n):
    out = {}; p = 2
    while p * p <= n:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def kron(D, a):  # Kronecker symbol (D/a) for a > 0
    res = 1; a0 = a
    while a % 2 == 0:
        a //= 2
        if D % 2 == 0: return 0
        res *= 1 if D % 8 in (1, 7) else -1
    # Jacobi (D/a) for odd a
    x, n = D % a if a > 1 else 0, a
    if a == 1: return res
    j = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5): j = -j
        x, n = n, x
        if x % 4 == 3 and n % 4 == 3: j = -j
        x %= n
    return res * j if n == 1 else 0

def chars4(f):
    """all characters mod f with values in mu_4, as dicts a -> exponent of i."""
    units = [a for a in range(1, f) if gcd(a, f) == 1] if f > 1 else [1]
    # generate the group of characters by brute force on a generating set via Smith-free method:
    # find generators of (Z/f)^* greedily and the relations: use discrete log in the abstract group
    gens = []; sub = {1}
    for a in units:
        if a in sub: continue
        gens.append(a)
        new = set(sub)
        frontier = list(sub)
        # closure
        while True:
            added = {(x * y) % f for x in new for y in gens} - new
            if not added: break
            new |= added
        sub = new
    # express every unit as product of gens^e: BFS
    rep = {1: tuple([0] * len(gens))}
    queue = [1]
    while queue:
        x = queue.pop()
        for j, g in enumerate(gens):
            y = (x * g) % f
            if y not in rep:
                e = list(rep[x]); e[j] += 1; rep[y] = tuple(e); queue.append(y)
    orders = []
    for g in gens:
        o, y = 1, g
        while y != 1: y = (y * g) % f; o += 1
        orders.append(o)
    res = []
    for vals in itertools.product(range(4), repeat=len(gens)):
        if any((v * o) % 4 for v, o in zip(vals, orders)): continue
        chi = {a: sum(v * e for v, e in zip(vals, rep[a])) % 4 for a in units}
        # well-definedness check (relations among gens)
        ok = True
        for a in units:
            for j, g in enumerate(gens):
                if chi[(a * g) % f] != (chi[a] + vals[j]) % 4: ok = False; break
            if not ok: break
        if ok: res.append(chi)
    return res

def primitive(chi, f):
    for p in factor(f):
        m = f // p
        if not any(chi[a] != 0 for a in chi if a % m == 1 % m): return False
    return True

def B1(vals, f):  # vals: a -> exponent of i (only units); returns (re, im)
    re = im = Fr(0)
    for a, e in vals.items():
        if e == 0: re += a
        elif e == 1: im += a
        elif e == 2: re -= a
        else: im -= a
    return re / f, im / f

def mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

F = int(sys.argv[1]); DM = int(sys.argv[2])
def fund(D):
    if D % 4 == 1: return all(D % (p * p) for p in range(3, int(D ** .5) + 1, 2)) and D > 1
    if D % 4 == 0:
        d = D // 4
        return d % 4 in (2, 3) and all(d % (p * p) for p in range(2, int(d ** .5) + 1))
    return False
Ds = [D for D in range(5, DM + 1) if fund(D)]
n = n10 = 0; bad = []
for f in range(3, F + 1):
    for chi in chars4(f):
        if not primitive(chi, f): continue
        if chi[f - 1] != 2: continue                         # odd
        if all(e % 2 == 0 for e in chi.values()): continue    # order 4
        if min(a for a in chi if chi[a] == 1) > min(a for a in chi if chi[a] == 3): continue  # one of chi, chi^3
        b1 = B1(chi, f)
        # conductor of chi^2: the quadratic subfield of L
        for D in Ds:
            if all((2 * chi[a]) % 4 == (0 if kron(D, a) == 1 else 2) for a in chi): continue  # Q(sqrt D) inside L
            m = f * D // gcd(f, D)
            full = {a: (chi[a % f] + (0 if kron(D, a) == 1 else 2)) % 4 for a in range(1, m) if gcd(a, m) == 1}
            if all(e % 2 == 0 for e in full.values()) and all(e == 0 for e in full.values()): continue
            # conductor and primitive values
            c = min(d for d in range(1, m + 1) if m % d == 0 and all(full[a] == full[b] for a in full for b in full if (a - b) % d == 0 and a < b + 1 and a <= b) ) if False else None
            c = next(d for d in sorted(x for x in range(1, m + 1) if m % x == 0)
                     if all(full[a] == full[a % d if a % d else d] if False else True for a in full) and
                        len({(a % d, full[a]) for a in full}) == len({a % d for a in full}))
            if c <= 2: continue
            cp = {}
            for a in full: cp.setdefault(a % c, full[a])
            if (c - 1) % c not in cp or cp[(c - 1) % c] != 2: continue   # must stay odd
            # chiQ^2 = psi means L contains Q(sqrt D): excluded (L and k2 must be disjoint)
            if all(full[a] % 2 == 0 for a in full) : continue
            W = 10 if (f == 5 or c == 5) else 2
            th = mul(b1, B1(cp, c)); th = (th[0] * W / 4, th[1] * W / 4)
            if (f, D) in [(13, 5), (5, 8)]: print("check", f, D, c, W, [str(x) for x in th])
            n += 1; n10 += (W == 10)
            if th[0].denominator != 1 or th[1].denominator != 1:
                bad.append((f, D, W, th, b1, c))
print(f"pairs {n} (W=10: {n10}); non-integral: {len(bad)}")
from collections import Counter
print("by f:", sorted(Counter(b[0] for b in bad).items())[:40])
for b in bad[:12]: print(b[0], b[1], b[2], [str(x) for x in b[3]], [str(x) for x in b[4]])
