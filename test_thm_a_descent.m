// Theorem A (Zhang, arXiv:2611.33349) for quadratic cyclotomic extensions K = k(sqrt m)
// of complex cubic fields k that do not contain the quadratic resolvent F,
// so that ThmAUnitDescent needs the descent of Lemma 3.5.
//
// Each unit is checked against Magma's Hecke L-series, independently of the
// elliptic units: for the nontrivial character chi of Gal(K/k) = <rho>,
//     L'_S(0, chi) = -(1/W_K) (log|eps|_w - log|rho(eps)|_w),
// with |x|_w = |iota(x)|^2 at the complex place w, and
// L'_S(0, chi) = L'(0, chi) prod_{p in S, p prime to the conductor} (1 - chi(p)),
// since L(0, chi) = 0 (the complex place of k splits in K).

import "thm_a.m" : ThmAUnitDescent;

SetColumns(0);
_<X> := PolynomialRing(Rationals());

procedure CheckQuadratic(fk, m, SigmaQ)
  K := AbsoluteField(NumberField([fk, X^2 - m]));
  beta := Roots(fk, K)[1][1];
  eps, iota, act, Gk := ThmAUnitDescent(K, beta, SigmaQ);
  rho := [g : g in Gk | not IsIdentity(g)][1];
  W := #TorsionUnitGroup(K);
  reg := 2*(Log(Abs(iota(eps))) - Log(Abs(iota(act(rho, eps)))));

  // fk has a single root in K (K is not Galois over Q), so this embedding
  // of k is the one given by beta
  k := NumberField(fk);
  assert #Roots(fk, K) eq 1;
  _ := IsSubfield(k, K);
  Krel := RelativeField(k, K);
  k := BaseField(Krel);
  Ok := Integers(k);
  cond, cinf := Conductor(AbelianExtension(Krel));
  H := HeckeCharacterGroup(cond, cinf);
  prs := &cat[[p[1] : p in Factorization(q*Ok)] : q in PrimesUpTo(200) | q notin SigmaQ];
  split := [#Decomposition(Integers(Krel), p) eq 2 : p in prs];
  chis := [chi : chi in Elements(H) | Order(chi) eq 2 and
           &and[(chi(prs[i]) eq 1) eq split[i] : i in [1..#prs]]];
  assert #chis eq 1;
  L := LSeries(AssociatedPrimitiveCharacter(chis[1]));
  LSetPrecision(L, 30);
  efac := &*([1] cat [1 - chis[1](p[1]) : p in &cat[Factorization(q*Ok) : q in SigmaQ]
                       | Valuation(cond, p[1]) eq 0]);
  LS := Evaluate(L, 0 : Derivative := 1)*efac;
  err := Abs(LS + reg/W);
  printf "k: %o, K = k(sqrt %o), S above %o: eps of degree %o, L'_S(0, chi) = %o, error %o\n",
    fk, m, SigmaQ, Degree(MinimalPolynomial(eps)), ChangePrecision(Real(LS), 15), ChangePrecision(err, 3);
  assert err lt 10^-20;
end procedure;

CheckQuadratic(X^3 - 2, -1, [2, 3]);
CheckQuadratic(X^3 - 2, -7, [2, 3, 7]);
CheckQuadratic(X^3 - X^2 + 5*X + 1, -1, [2, 3, 7]);
CheckQuadratic(X^3 - X - 1, -1, [2, 23]);
print "Theorem A units after descent match L'_S(0, chi)";
