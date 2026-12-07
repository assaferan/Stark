// Theorem A for cyclotomic K/k ramified over Q at a single prime p
// (Zhang, arXiv:2611.33349, Lemma 3.10, with the descent of Lemma 3.5 when
// F is not in K).
//
// The unit is checked against Magma's Hecke L-series with HeckeCheck
// (check_hecke.m), independently of the elliptic units.

import "thm_a.m" : ThmAUnitDescent;
import "check_hecke.m" : HeckeCheck;

SetColumns(0);
_<X> := PolynomialRing(Rationals());

// K = kL with L the subfield of degree d of Q(zeta_N), N a power of p
procedure CheckOnePrime(fk, p, N, d)
  C := CyclotomicField(N);
  G, _, mG := AutomorphismGroup(C);
  H := [h : h in Subgroups(G) | h`order eq EulerPhi(N) div d][1]`subgroup;
  L := OptimizedRepresentation(AbsoluteField(FixedField(C, [mG(h) : h in H])));
  K := OptimizedRepresentation(AbsoluteField(NumberField([fk, DefiningPolynomial(L)])));
  k := NumberField(fk);
  ok, embk := IsSubfield(k, K);
  assert ok;
  beta := embk(k.1);
  t := Cputime();
  eps, iota, act, Gk := ThmAUnitDescent(K, beta, [p]);
  time_eps := Cputime(t);
  worst, biggest, nchi := HeckeCheck(K, embk, eps, iota, act, Gk, [p], N);
  printf "k: %o, K = kL with [L:Q] = %o, S above %o: [K:Q] = %o, eps of degree %o in %o s, max |L'_S(0, chi)| = %o, max error %o over %o characters\n",
    fk, d, p, Degree(K), Degree(MinimalPolynomial(eps)), time_eps, ChangePrecision(biggest, 6), ChangePrecision(worst, 3), nchi;
  assert worst lt 10^-20;
end procedure;

// k = Q(x^3 + x + 1) of discriminant -31, L the subfield of Q(zeta_31) of
// degree 6, which contains F = Q(sqrt -31)
CheckOnePrime(X^3 + X + 1, 31, 31, 6);
// k = Q(3^(1/3)) of discriminant -243, L = Q(zeta_9), F = Q(sqrt -3)
CheckOnePrime(X^3 - 3, 3, 9, 6);
// the same k with L = F = Q(zeta_3): K/F is still ramified above 3
CheckOnePrime(X^3 - 3, 3, 3, 2);
// K = kF the Hilbert class field of F = Q(sqrt -31), unramified over F:
// eps = 1 and every L'_S(0, chi) vanishes
CheckOnePrime(X^3 + X + 1, 31, 31, 2);
// The descent case is vacuous here: if F is not in K, then L has odd degree
// (the even degree subfields of Q(zeta_N) contain F), so L is totally real,
// every chi is trivial at the real place of k, L_S(s, chi) vanishes to
// order >= 2 and eps is a root of unity. This checks the code path only.
CheckOnePrime(X^3 + X + 1, 31, 31, 3);
print "Lemma 3.10 units match L'_S(0, chi)";
