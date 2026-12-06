// Theorem A in Dasgupta's example (Zhang, Section 5.3), for
// S = the places of k above 2, 3, 7 and infinity.
//
// thm_a.m builds the Stark unit eps for (K/k, S, w) from eps_F as in the
// proof of Theorem 3.4. Dasgupta's unit eps_w is the Stark unit for the
// smaller set S_0 = {infinity_R, infinity_C, p1} (Theorem 5.12), and removing
// the Euler factors at the primes p in S - S_0, all unramified in K/k, gives
//     eps = zeta * eps_w^A,   A = prod_{p in S - S_0} (1 - [p, K/k]^-1),
// for some root of unity zeta, as in the proof of Corollary 3.9. We check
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
