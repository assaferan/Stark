// Theorem A in Dasgupta's example (Zhang, arXiv:2611.33349, Appendix 1), for
// S = the places of k above 2, 3, 7 and infinity.
//
// thm_a.m builds the Stark unit eps for (K/k, S, w) from eps_F as in the
// proof of Proposition 3.4. Dasgupta's unit eps_w is the Stark unit for the
// smaller set S_0 = {infinity_R, infinity_C, p1} (Theorem 1.2 of Appendix 1), and removing
// the Euler factors at the primes p in S - S_0, all unramified in K/k, gives
//     eps = zeta * eps_w^A,   A = prod_{p in S - S_0} (1 - [p, K/k]^-1),
// for some root of unity zeta, as in the proof of Theorem A. We check
// this identity exactly, for exactly one root eps_w of Dasgupta's f.

import "thm_a.m" : ThmAUnit, FrobeniusAt, GroupRingApply, GroupRingMult;

SetColumns(0);
F<w> := CyclotomicField(3);
Fy<y> := PolynomialRing(F);
K := OptimizedRepresentation(AbsoluteField(ext<F | [y^3 - y^2 + 5*y + 1, y^3 + y^2 - 2*y - 1]>));
OK := Integers(K);
_<X> := PolynomialRing(Rationals());
beta := Roots(X^3 - X^2 + 5*X + 1, K)[1][1];

eps, data := ThmAUnit(K, beta, [2, 3, 7]);
act := data`act;
printf "eps has minimal polynomial %o over Q\n", MinimalPolynomial(eps);

// the primes of k above 2, 3, 7 other than p1 = (3, beta + 1)
k<b> := NumberField(X^3 - X^2 + 5*X + 1);
Ok := Integers(k);
tok := func<x | &+[Eltseq(k!x)[i]*beta^(i-1) : i in [1..3]]>;
p1 := ideal<Ok | 3, b + 1>;
G, _, mG := AutomorphismGroup(K);
Gk := [g : g in G | act(g, beta) eq beta];
A := [<Id(G), 1>];
for p in [2, 3, 7] do
  for pp in Factorization(p*Ok) do
    if pp[1] eq p1 then continue; end if;
    PK := Factorization(ideal<OK | [OK!tok(x) : x in Generators(pp[1])]>)[1][1];
    fr := FrobeniusAt(Gk, act, OK, PK, Norm(pp[1]));
    A := GroupRingMult(A, [<Id(G), 1>, <fr^-1, -1>]);
  end for;
end for;

Ky<Y> := PolynomialRing(K);
f := Y^6 - (beta^2 - 4*beta + 1)*Y^5 + (-7*beta^2 + 10*beta + 5)*Y^4 - (22*beta^2 + 17*beta + 6)*Y^3
     + (-7*beta^2 + 10*beta + 5)*Y^2 - (beta^2 - 4*beta + 1)*Y + 1;
rts := [r[1] : r in Roots(f)];
assert #rts eq 6;
e := data`e;
hits := [j : j -> r in rts | (eps / GroupRingApply(act, r, A))^e eq 1];
printf "roots eps_w of f with eps = zeta * eps_w^A: %o\n", hits;
assert #hits eq 1;
print "Theorem A unit for S above {2, 3, 7} agrees with Dasgupta's unit, up to the Euler factors";

// Regression: L = Q(sqrt -3, sqrt -2) has conductor 24 but degree 4, so two
// values of a give each sigma_a, and both primes of SigmaQ divide 24.
K2 := OptimizedRepresentation(AbsoluteField(NumberField([X^3 - 2, X^2 + X + 1, X^2 + 2])));
eps2 := ThmAUnit(K2, Roots(X^3 - 2, K2)[1][1], [2, 3]);
assert IsUnit(Integers(K2)!eps2) and eps2 ne 1;
// Regression: here e Theta_{S_Q}(0) = 0 (L'_S(0, chi) = 0 for every chi),
// so the Stark unit is 1.
K3 := OptimizedRepresentation(AbsoluteField(NumberField([X^3 - 2, X^2 + X + 1, X^2 + 7])));
eps3 := ThmAUnit(K3, Roots(X^3 - 2, K3)[1][1], [2, 3, 7]);
assert eps3 eq 1;
print "regressions: Theta with repeated sigma_a, and Theta = 0";
