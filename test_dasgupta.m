// Dasgupta's example (Zhang, "Stark units and cyclotomic Iwasawa theory over
// complex cubic fields", arXiv:2611.33349, Appendix 1).
//
// k = Q(beta), beta^3 - beta^2 + 5 beta + 1 = 0, a complex cubic field with
// quadratic resolvent F = Q(sqrt(-3)), and K = k(zeta3, zeta7 + zeta7^-1),
// cyclic of degree 6 over k and abelian of degree 9 over F.
//
// We compute the elliptic Stark unit eps_F for (K/F, S_F) of Theorem 3.9
// exactly in K (S_F = places above 2 and 7, which is the conductor of K/F),
// form
//     u18 = eps_F^((7 + 5 gamma^-1 + gamma^-2)(1 - c)),
//     gamma = [(2, beta - 1), K/k],  c = gamma^3,
// as in Proposition 1.1, and check the identity u18 = eps_w^18 of
// Theorem 1.2 exactly, where eps_w runs over the roots of Dasgupta's
// polynomial f. This replaces the Mahler measure bound used in the proof
// of Theorem 1.2 by an exact computation in K.
//
// Of the 9 conjugates of eps_F over F, 6 give u18 = eps_w^18 for some root
// eps_w of f, and these 6 match the 6 roots of f one-to-one. The other 3
// give u18 = 1 exactly. Each conjugate is attached to the place of K where
// |log|eps|| is largest; the 6 matched ones lie above the complex place of
// k and the 3 with u18 = 1 above the real place. That attachment is made
// numerically (the gap between the log sizes is large), the rest is exact.

import "stark_unit.m" : StarkUnitInK;

F<w> := CyclotomicField(3);
Fy<y> := PolynomialRing(F);
Kabs := OptimizedRepresentation(AbsoluteField(ext<F | [y^3 - y^2 + 5*y + 1, y^3 + y^2 - 2*y - 1]>));
K := RelativeField(F, Kabs);
assert IsAbelian(K);
frakf := Conductor(AbelianExtension(K));
assert {Norm(p[1]) : p in Factorization(frakf)} eq {4, 7};

epsF, m, P := StarkUnitInK(K);
assert m eq 28;
eps := Kabs!epsF;
OK := Integers(Kabs);
assert IsUnit(OK!eps);
printf "eps_F has minimal polynomial %o over F\n", MinimalPolynomial(epsF, F);

// k = Q(beta) inside K, and Gal(K/k)
_<X> := PolynomialRing(Rationals());
beta := Roots(X^3 - X^2 + 5*X + 1, Kabs)[1][1];
G, _, mG := AutomorphismGroup(Kabs);
act := func<g, x | mG(g)(x)>;
Gk := [g : g in G | act(g, beta) eq beta];
assert #Gk eq 6;

// gamma = Frobenius at p3 = (2, beta - 1) in Gal(K/k)
P3 := Factorization(ideal<OK | 2, OK!(beta - 1)>)[1][1];
gams := [g : g in Gk | &and[OK!act(g, Kabs!b) - (OK!b)^2 in P3 : b in Basis(OK)]];
assert #gams eq 1;
gam := gams[1];
assert Order(gam) eq 6;
c := gam^3;

// the group ring element (7 + 5 gamma^-1 + gamma^-2)(1 - c)
theta := [<Id(G), 7>, <gam^-1, 5>, <gam^-2, 1>, <c, -7>, <c*gam^-1, -5>, <c*gam^-2, -1>];

// Dasgupta's polynomial, with the same beta
Ky<Y> := PolynomialRing(Kabs);
b := beta;
f := Y^6 - (b^2 - 4*b + 1)*Y^5 + (-7*b^2 + 10*b + 5)*Y^4 - (22*b^2 + 17*b + 6)*Y^3
     + (-7*b^2 + 10*b + 5)*Y^2 - (b^2 - 4*b + 1)*Y + 1;
rts := [r[1] : r in Roots(f)];
assert #rts eq 6;

wK := Roots(X^2 + X + 1, Kabs)[1][1];
places := InfinitePlaces(Kabs);
matched := [];
trivial := 0;
for h in G do
  if act(h, wK) ne wK then continue; end if;   // conjugates of eps_F over F
  e := act(h, eps);
  u18 := &*[act(t[1], e)^t[2] : t in theta];
  hits := [j : j -> r in rts | u18 eq r^18];
  assert #hits le 1;
  matched cat:= hits;
  if #hits eq 0 then
    assert u18 eq 1;
    trivial +:= 1;
  end if;
  // the place where this conjugate is largest, and whether it lies above
  // the real place of k (beta real there)
  _, imax := Max([Abs(Log(Abs(Evaluate(e, pl)))) : pl in places]);
  above_real := Abs(Im(Evaluate(beta, places[imax]))) lt 10^-10;
  assert above_real eq (#hits eq 0);
end for;
assert trivial eq 3;
print "the other 3 conjugates, above the real place of k, give u18 = 1 exactly";
printf "conjugates of eps_F over F with u18 = eps_w^18: %o of 9\n", #matched;
assert #matched eq 6;
assert Set(matched) eq {1..6};
print "Theorem 1.2 of Appendix 1 verified: u18 = eps_w^18 exactly, for every root eps_w of f";
