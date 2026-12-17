// The conjecture of Bergeron-Charollois-Garcia (arXiv:2311.04110, Section
// 2.3; Zhang, arXiv:2611.33349, Conjecture 5.7) beyond cyclotomic
// extensions: for two of the fields of Dummit-Tangedal-van Wamelen
// (Math. Comp. 73, 2004), K = H_k(sqrt -eta), with eta a fundamental unit
// positive at the real place, is the ray class field k(f) of its conductor
// f (of norm 4), and K/k is not cyclotomic. The values Gamma_a(f b^-1) over
// the six classes b should then be iota of the conjugates of a unit of K.
// For each field and two ideals a this recognises
// prod_b (X - Gamma_a(f b^-1)) as a polynomial P over O_k (GammaCharPoly)
// and checks that P is irreducible with stem field K, that its constant
// term is a unit, and that its roots have absolute value 1 at the real
// place (Conjecture 5.7(ii)). A numerical check, not a proof.
//
// First, on a cyclotomic modulus where Proposition 5.10 holds, it checks
// that the recognised polynomial has a root r in K with
// r^W = eps^(N(a) - sigma_a), eps the Theorem A unit.

import "elliptic_gamma.m" : GammaCharPoly;
import "thm_a.m" : ThmAUnitDescent, FrobeniusAt;
SetColumns(0);
_<x> := PolynomialRing(Rationals());
CC := ComplexField(40);

function Embeddings(t)
  rts := Roots(t, CC);
  return [r[1] : r in rts | Im(r[1]) gt 10^-30][1], [r[1] : r in rts | Abs(Im(r[1])) lt 10^-30][1];
end function;

// the cyclotomic check: d_k = -108, f = p2 p3, [K:k] = 2
t := x^3 + 3*x^2 + 3*x + 3;
k := NumberField(t); Ok := Integers(k);
f := &*[P[1] : P in Factorization(2*Ok) cat Factorization(3*Ok)];
xk, xR := Embeddings(t);
aa := [Q[1] : Q in Factorization(5*Ok) | Norm(Q[1]) eq 5][1];
ok, P, err := GammaCharPoly(f, aa, xk, xR);
assert ok and err lt 10^-30;
_, mR := RayClassGroup(f, [1]);
K := OptimizedRepresentation(AbsoluteField(NumberField(AbelianExtension(mR))));
OK := Integers(K);
ok, embk := IsSubfield(k, K); assert ok;
eps, iota, act, Gk := ThmAUnitDescent(K, embk(k.1), [2, 3]);
W := #TorsionUnitGroup(K);
sa := FrobeniusAt(Gk, act, OK, Factorization(ideal<OK | [OK!embk(k!g) : g in Generators(aa)]>)[1][1], 5);
rs := [r[1] : r in Roots(PolynomialRing(K)![embk(c) : c in Coefficients(P)])];
assert exists{r : r in rs | r^W eq eps^5 / act(sa, eps)};
print "d_k = -108: the recognised polynomial has a root r with r^W = eps^(N - sigma_a)";

// Dummit-Tangedal-van Wamelen's fields with K = k(f)
for t in [x^3 - x^2 + 5*x - 6, x^3 - x^2 - 6*x - 12] do
  k := NumberField(t); Ok := Integers(k);
  xk, xR := Embeddings(t);
  U, mU := UnitGroup(Ok);
  eta := k!mU(U.2);
  if Real(Evaluate(Polynomial(Eltseq(eta)), xR)) lt 0 then eta := -eta; end if;
  _<y> := PolynomialRing(k);
  H := HilbertClassField(k);
  f := Conductor(AbelianExtension(ext<k | y^2 + eta>) * AbelianExtension(H));
  assert #RayClassGroup(f, [1]) eq 6;
  aas := [Q[1] : Q in &cat[Factorization(p*Ok) : p in PrimesUpTo(20) | GCD(p, 6*Norm(f)) eq 1] | IsPrime(Norm(Q[1]))];
  for aa in aas[1..2] do
    ok, P, err := GammaCharPoly(f, aa, xk, xR);
    assert ok and err lt 10^-25;
    L := ext<k | P>;
    PL := PolynomialRing(L);
    assert IsIrreducible(P) and HasRoot(PL!(y^2 + eta)) and HasRoot(PL![L!c : c in Eltseq(DefiningPolynomial(H))]);
    assert IsUnit(Ok!Coefficient(P, 0));
    PR := Polynomial([Evaluate(Polynomial([CC | c : c in Eltseq(e)]), xR) : e in Coefficients(P)]);
    assert Max([Abs(Abs(r[1]) - 1) : r in Roots(PR)]) lt 10^-25;
    printf "d_k = %o, N(a) = %o: a unit of K = H_k(sqrt -eta) of degree 6 over k, residual %o\n",
      Discriminant(Ok), Norm(aa), ChangePrecision(err, 3);
  end for;
end for;
print "BCG's conjecture holds numerically for two non-cyclotomic K = k(f)";
quit;
