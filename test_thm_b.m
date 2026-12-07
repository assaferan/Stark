// Theorem B (Zhang, arXiv:2611.33349): the rank-2 units uR, uC of
// ThmBUnits (thm_a.m), checked against Magma's Hecke L-series with
// HeckeCheckRankTwo (check_hecke.m).

import "thm_a.m" : ThmBUnits;
import "check_hecke.m" : HeckeCheckRankTwo;

SetColumns(0);
_<x> := PolynomialRing(Rationals());

procedure CheckThmB(K, k, SigmaQ, N)
  ok, embk := IsSubfield(k, K);
  assert ok;
  uR, uC, gamma, eps, data := ThmBUnits(K, embk(k.1), SigmaQ);
  worst, biggest, nchi := HeckeCheckRankTwo(K, embk, uR, uC, data`iota, data`act, data`Gk, data`c, SigmaQ, N);
  printf "k: %o, [K:Q] = %o, S above %o: uR of degree %o, uC of degree %o, max |L''_S(0, chi)| = %o, error %o over %o characters\n",
    DefiningPolynomial(k), Degree(K), SigmaQ, Degree(MinimalPolynomial(uR)),
    Degree(MinimalPolynomial(uC)), ChangePrecision(biggest, 6), ChangePrecision(worst, 3), nchi;
  assert worst lt 10^-20;
end procedure;

// Dasgupta's example: K = k(zeta_3, zeta_7 + zeta_7^-1), K^+ = H_k
t := x^3 - x^2 + 5*x + 1;
k := NumberField(t);
L := sub<CyclotomicField(7) | CyclotomicField(7).1 + CyclotomicField(7).1^-1>;
K := OptimizedRepresentation(AbsoluteField(NumberField([t, DefiningPolynomial(L), x^2 + 3])));
CheckThmB(K, k, [2, 3, 7], 21);

// K = kF, so L^+ = Q and K^+ = k: uR = 1 and L''_S(0, 1) = 0
t := x^3 - 2;
k := NumberField(t);
K := OptimizedRepresentation(AbsoluteField(NumberField([t, x^2 + 3])));
CheckThmB(K, k, [2, 3], 3);
print "Theorem B units match L''_S(0, chi)";
