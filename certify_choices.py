"""Certify the embeddings and automorphisms that thm_a.m chooses numerically.

ThmAUnit and ThmBUnits pick several objects by comparing floating-point
numbers: the place iota above the complex place of k, the embedding iotaR
above the real place, the complex conjugation c, the generator tau of
Gal(K/L), and the cyclotomic unit uR. Each choice is a statement about the
complex roots of the defining polynomial f_K of K. This script proves each
one with ball arithmetic (python-flint / Arb), from the exact data written by
WriteChoiceCertificate in thm_a.m:

  1. Isolate the roots of f_K (fmpq_poly.complex_roots: rigorous, disjoint
     balls). The embedding iota0 of StarkUnitInK is the root whose ball
     contains the recorded approximation.
  2. An automorphism s with s(K.1) = p_s(K.1) permutes the roots: s sends
     the root r_i to the root r_j with p_s(r_i) = r_j. p_s(ball_i) meets
     exactly one ball_j, which identifies j. Complex conjugation of the
     roots is identified the same way.
  3. With these permutations, each choice is checked:
     - iota = iota0 o g^-1 lies above the complex place of k: the ball of
       iota(beta) has nonzero imaginary part;
     - iotaR = iota o h lies above the real place of k: k has exactly one
       real embedding (recorded from Magma's exact Signature, and checked
       here: exactly one root of f_k has a ball meeting the real line), and
       the ball of iotaR(beta) meets the ball of that root and no other;
     - c is complex conjugation at iotaR: the permutation of c sends the
       root of iotaR to its complex conjugate;
     - tau: iota o c^-1 and iota o tau^-1 define the same place, i.e. their
       roots are equal or complex conjugate;
     - uR (Theorem B): the ball of iota(uR) meets the ball of
       prod_{a in H} (1 - exp(2 pi i a/f)) and the balls of iota(x) for the
       other candidates x do not;
     - E, the root of the characteristic polynomial P of Stark's elements
       chosen in StarkUnitInK, has iota0(E) = E(trivial class). Given the
       Stark certificate of the same field (certify_stark.py), the E(c) are
       balls; they must be pairwise disjoint, and the ball of iota0(E) must
       meet the trivial class's and no other. iota0 must also induce the
       embedding of F that the Stark certificate uses.

Usage: python3 certify_choices.py certificates/choices_<n>.json certificates/table_<n>.json
Exit status 0 if every check passes.
"""

import json
import os
import sys
from fractions import Fraction

from flint import acb, arb, ctx, fmpq, fmpq_poly

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify_stark  # noqa: E402


def rat(s):
    fr = Fraction(s)
    return fmpq(fr.numerator, fr.denominator)


def poly(coeffs):
    return fmpq_poly([rat(c) for c in coeffs])


def ev(coeffs, z):
    """the rational polynomial with these coefficients at the ball z"""
    res = acb(0)
    for c in reversed(coeffs):
        res = res * z + acb(rat(c))
    return res


class CheckFailed(Exception):
    pass


def require(cond, msg):
    """an explicit check: unlike assert, it is not removed by python -O"""
    if not cond:
        raise CheckFailed(msg)


def unique_match(z, balls, what):
    js = [j for j, b in enumerate(balls) if z.overlaps(b)]
    if len(js) != 1:
        raise CheckFailed(f"{what}: meets {len(js)} root balls")
    return js[0]


def check(data, stark):
    msgs = []
    fK = poly(data["fK"])
    roots = [r for r, m in fK.complex_roots()]
    require(all(m == 1 for _, m in fK.complex_roots()), "f_K is not squarefree")
    n = len(roots)
    approx = acb(data["root0"][0], data["root0"][1])
    # the recorded approximation of iota0(K.1) is far more precise than the
    # root separation, so a small ball around it picks the root
    d = [abs(approx - r).mid() for r in roots]
    i0 = min(range(n), key=lambda i: d[i])
    sep = min(abs(roots[i] - roots[j]).mid() for i in range(n) for j in range(i))
    require(d[i0] < sep / 4, "the root of iota0 is not identified")

    conj = [unique_match(r.conjugate(), roots, "conjugate") for r in roots]
    perm = {}
    for name, p in data["auts"].items():
        perm[name] = [unique_match(ev(p, r), roots, name) for r in roots]
        require(sorted(perm[name]) == list(range(n)), name)

    # beta: the generator of k; its conjugates are the roots of f_k
    fk = poly(data["fk"])
    kroots = [r for r, _ in fk.complex_roots()]
    real_k = [j for j, r in enumerate(kroots) if r.imag.overlaps(arb(0))]
    require(len(real_k) == 1 and data["k_real_places"] == 1, "k does not have exactly one real place")
    kr = real_k[0]
    beta = data["beta"]

    iota = perm["ginv"][i0]
    b = ev(beta, roots[iota])
    require(not b.imag.overlaps(arb(0)), "iota(beta) is not certified non-real")
    msgs.append("iota lies above the complex place of k")

    iotaR = perm["h"][iota]
    bR = ev(beta, roots[iotaR])
    require(unique_match(bR, kroots, "iotaR(beta)") == kr, "iotaR(beta) is not the real root of f_k")
    msgs.append("iotaR lies above the real place of k")

    require(perm["c"][iotaR] == conj[iotaR], "c is not complex conjugation at iotaR")
    msgs.append("c is complex conjugation at iotaR")

    z1 = perm["cinv"][iota]
    z2 = perm["tauinv"][iota]
    require(z1 == z2 or z1 == conj[z2], "iota o c^-1 and iota o tau^-1 differ")
    msgs.append("iota o c^-1 and iota o tau^-1 define the same place")

    if data.get("uR"):
        u = data["uR"]
        f = int(u["f"])
        two_pi_i = acb(0, 2) * arb.pi()
        std = acb(1)
        for a in u["H"]:
            std *= 1 - (two_pi_i * fmpq(int(a), f)).exp()
        require(ev(u["value"], roots[iota]).overlaps(std), "iota(uR) is not the standard unit")
        for x in u["others"]:
            require(not ev(x, roots[iota]).overlaps(std), "another candidate meets the standard unit")
        msgs.append("uR is the cyclotomic unit at iota")

    # E: Stark's elements E(c) as balls, from the Stark certificate
    status, _, E = certify_stark.certify(stark, ctx.prec)
    require(status == "certified", f"Stark certificate {status} at {ctx.prec} bits")
    for i in range(len(E)):
        for j in range(i):
            require(not E[i].overlaps(E[j]), "the E(c) balls are not disjoint")
    f1 = ev(data["F1"], roots[i0])
    require(f1.imag * int(stark["F1_im_sign"]) > 0, "iota0 induces the other embedding of F")
    j = unique_match(ev(data["E"], roots[i0]), E, "iota0(E)")
    require(j == int(data["trivial_coset"]) - 1, "iota0(E) is not E(trivial class)")
    msgs.append("iota0(E) = E(trivial class)")
    return msgs


def main():
    with open(sys.argv[1]) as fp:
        data = json.load(fp)
    with open(sys.argv[2]) as fp:
        stark = json.load(fp)
    for prec in [128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]:
        ctx.prec = prec
        try:
            msgs = check(data, stark)
        except (CheckFailed, ValueError) as err:
            print(f"{prec} bits: not enough ({err})")
            continue
        for m in msgs:
            print(m)
        print(f"CERTIFIED at {prec} bits")
        return 0
    print("FAILED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
