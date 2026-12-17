"""Certify, with rigorous ball arithmetic, that a polynomial P in O_F[X]
recognised numerically by StarkCharPoly (stark_unit.m) is exactly the
characteristic polynomial Q(X) = prod_c (X - E(c)) of Stark's elliptic
units over the imaginary quadratic field F.

What is certified is relative to the exported data: the script proves that
P is the characteristic polynomial of the Phi-products described by the
(u, v, theta) in the JSON file. It does not re-derive the ray class cosets,
the subgroup J or the triples (u, v, theta) from K; those come from
StarkCosetData and StarkERCFData in stark_unit.m, and that they match
Stark's construction must be checked separately. The script only checks
that the data is consistent: [K:F] cosets of equal size, 12 | exponent,
f u and f v integral for f = exponent / 12, and Im(theta) > 0.

Input: the JSON file written by WriteStarkCertificateData in stark_unit.m.

    python3 certify_stark.py data.json

Requires python-flint (pip install python-flint), which wraps Arb/FLINT.
Every number below is a ball that is guaranteed to contain the true value.

The argument. Write iota for the embedding of F used by stark_unit.m: it
sends F.1 to the root of its defining polynomial whose imaginary part has
the sign "F1_im_sign" recorded in the JSON file.
  * The E(c) are conjugate algebraic integers in K (Stark, L-functions at
    s = 1. IV, Adv. Math. 35 (1980), Lemmas 7 and 8, pp. 222-224, with
    E(c) defined by eq. (45) p. 223 and Phi by eqs. (9), (10) p. 207), so
    Q has coefficients in O_F.
  * P has coefficients in Z[F.1], which lies in O_F (checked below).
  * A nonzero x in O_F has |iota(x)|^2 = N(x) >= 1.
So if |Q_i - iota(P_i)| < 1 for every coefficient, then Q = P.

E(c) is prod_{j in J} Phi(u, v, theta)^(12 f) with
    Phi(u, v, z) = exp(pi i u (u z + v)) theta_1(u z + v, z) / eta(z),
where theta_1 and eta are as in Arb (acb_modular_theta, acb_modular_eta):
    theta_1(g, z) = 2 q^(1/4) sum_n (-1)^n q^(n(n+1)) sin((2n+1) pi g),
q = exp(pi i z). By the Jacobi triple product this is the function Theta1 of
stark_unit.m (Stark, (9) p. 207). Before evaluating, (u, v) is moved into
[0, 1)^2 with the exact identities
    Phi(u, v + n, z) = (-1)^n exp( pi i n u) Phi(u, v, z),
    Phi(u + n, v, z) = (-1)^n exp(-pi i n v) Phi(u, v, z),
which follow from theta_1(g + 1) = -theta_1(g) and
theta_1(g + z) = -exp(-pi i z - 2 pi i g) theta_1(g). This is the same
reduction as TruncatedPhiNew in stark_unit.m.
"""

import json
import math
import sys
from fractions import Fraction

from flint import acb, acb_poly, arb, ctx, fmpq

# The coefficients of P can have more than 4300 digits (8194 for
# F = Q(sqrt -11), conductor 29 p_5), past Python's default limit on
# converting long integer strings.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def rat(s):
    fr = Fraction(s)
    return fmpq(fr.numerator, fr.denominator)


def exp_pi_i(z):
    """exp(pi i z) for a ball z (or an exact rational)."""
    return (acb(z) * acb(0, 1) * arb.pi()).exp()


def phi(u, v, theta):
    """Stark's Phi(u, v, theta) for exact rationals u, v and a ball theta."""
    factor = acb(1)
    n_v = math.floor(Fraction(int(v.p), int(v.q)))
    if n_v != 0:
        factor *= (-1) ** (n_v % 2) * exp_pi_i(arb(n_v * u))
        v = v - n_v
    n_u = math.floor(Fraction(int(u.p), int(u.q)))
    if n_u != 0:
        factor *= (-1) ** (n_u % 2) * exp_pi_i(arb(-n_u * v))
        u = u - n_u
    g = acb(arb(u)) * theta + acb(arb(v))
    theta1 = g.modular_theta(theta)[0]
    return factor * exp_pi_i(acb(arb(u)) * g) * theta1 / theta.modular_eta()


def certify(data, prec_bits):
    ctx.prec = prec_bits
    c0, c1, c2 = (rat(c) for c in data["F"])
    assert c2 == 1 and c0.q == 1 and c1.q == 1, "F.1 must be an algebraic integer"
    # the root of X^2 + c1 X + c0 with Im of the recorded sign
    # (acb(disc).sqrt() is the principal root, with Im > 0)
    disc = arb(c1) ** 2 - 4 * arb(c0)
    assert disc < 0
    sign = int(data["F1_im_sign"])
    assert sign in (1, -1)
    g = (acb(-arb(c1)) + sign * acb(disc).sqrt()) / 2
    assert g.imag * sign > 0

    exponent = int(data["exponent"])
    assert exponent % 12 == 0, "exponent must be 12 f"
    f = exponent // 12
    cosets = data["cosets"]
    assert len(cosets) == int(data["degree"]), "need one coset per element of Gal(K/F)"
    assert len({len(c) for c in cosets}) == 1, "all cosets of J have the same size"
    for coset in cosets:
        for u, v, _, _ in coset:
            assert (f * rat(u)).q == 1 and (f * rat(v)).q == 1, "f u and f v must be integers"
    E = []
    for coset in data["cosets"]:
        val = acb(1)
        for u, v, t0, t1 in coset:
            theta = acb(arb(rat(t0))) + acb(arb(rat(t1))) * g
            assert theta.imag > 0, "theta must lie in the upper half plane"
            val *= phi(rat(u), rat(v), theta) ** exponent
        E.append(val)

    Q = acb_poly.from_roots(E)
    P = data["P"]
    assert Q.degree() == len(P) - 1
    for a, b in P:
        assert rat(a).q == 1 and rat(b).q == 1, "P must have coefficients in Z[F.1]"

    worst = arb(0)
    decided = True
    for i, (a, b) in enumerate(P):
        d = abs(Q[i] - (acb(arb(rat(a))) + acb(arb(rat(b))) * g))
        worst = max(worst, d, key=lambda x: x.upper())
        if d > 0:
            # provably nonzero, so P != Q whatever the precision
            return "refuted", d, E
        if not d < 1:
            decided = False
    return ("certified" if decided else "undecided"), worst, E


def main():
    data = json.load(open(sys.argv[1]))
    prec = 128
    while prec <= 2 ** 16:
        status, worst, E = certify(data, prec)
        if status == "refuted":
            print(f"REFUTED at {prec} bits: some |Q_i - P_i| lies in {worst.str(5)}, "
                  f"so P is not the characteristic polynomial of the E(c)")
            return 1
        if status == "certified":
            print(f"CERTIFIED at {prec} bits: max |Q_i - P_i| <= {worst.upper().str(5)}")
            if all(abs(e) > 0 for e in E):
                rel = max((abs(e).rad() / abs(e).lower() for e in E), key=float)
                print(f"max radius of the E(c) balls: {rel.str(3)} (relative)")
            else:
                rad = max((abs(e).rad() for e in E), key=float)
                print(f"max radius of the E(c) balls: {rad.str(3)} (absolute)")
            return 0
        print(f"{prec} bits: not enough (max |Q_i - P_i| <= {worst.upper().str(5)})")
        prec *= 2
    print("FAILED to certify")
    return 1


if __name__ == "__main__":
    sys.exit(main())
