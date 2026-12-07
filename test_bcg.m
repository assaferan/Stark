// The Bergeron-Charollois-Garcia conjecture in Dasgupta's example
// (Zhang, arXiv:2611.33349, Appendix 1 and Proposition 5.7;
// BCG = arXiv:2311.04110, Section 2.4).
//
// k = Q(beta), beta^3 - beta^2 + 5 beta + 1 = 0, H = K = k(p1) with
// p1 = (3, beta + 1), a = the prime of norm N = 5, b = (2, beta - 1).
// BCG compute the elliptic gamma values Gamma_{a,h}(p1 b^-j) to 1000 digits
// and find that they are roots of the sextic fB below.
//
// We check exactly in K that for every root eps_w of Dasgupta's polynomial
// fD (a Stark unit for (K/k, S, w) by test_dasgupta.m and Theorem 1.2 of Appendix 1)
// and v with v^6 = eps_w^(N - sigma_a) (Proposition 5.5), there is exactly
// one xi in mu_6 with xi * v a root of fB, and that its sigma_b-orbit is all
// roots of fB. We then check, using the values of Gamma_{a,h}(p1 b^-j)^-1
// for j = 0, 1, 2 that BCG print to 10 digits, that
//     Gamma_{a,h}(p1 b^-j) = iota(sigma_b^j(xi v)),
// in the order required by Conjecture 5.2(iii), for every embedding iota
// with Im(iota(beta)) > 0. (j = 3, 4, 5 follow from BCG's observation
// Gamma(p1 b^-(j+3)) = Gamma(p1 b^-j)^-1, since sigma_b^3 = c.)
//
// So Proposition 5.7's condition (a single xi) holds in this example,
// up to BCG's numerical identification of the Gamma values with the roots
// of fB, which is not a proof.

SetColumns(0);
F<w> := CyclotomicField(3);
Fy<y> := PolynomialRing(F);
Kabs := OptimizedRepresentation(AbsoluteField(ext<F | [y^3 - y^2 + 5*y + 1, y^3 + y^2 - 2*y - 1]>));
OK := Integers(Kabs);
_<X> := PolynomialRing(Rationals());
G, _, mG := AutomorphismGroup(Kabs);
act := func<g, x | mG(g)(x)>;
mu, mmu := TorsionUnitGroup(Kabs);
z6 := Kabs!mmu(mu.1);
assert #mu eq 6;
Ky<Y> := PolynomialRing(Kabs);

// Frobenius in Gal(K/k) at a prime P of K above a prime of k of norm q
Frob := function(Gk, P, q)
  fr := [g : g in Gk | &and[OK!act(g, Kabs!t) - (OK!t)^q in P : t in Basis(OK)]];
  assert #fr eq 1;
  return fr[1];
end function;

k := NumberField(X^3 - X^2 + 5*X + 1);
ps5 := [p[1] : p in Factorization(5*Integers(k)) | Norm(p[1]) eq 5];
assert #ps5 eq 1;
N := 5;

CC<I> := ComplexField(40);
targets := [CC | -1.3795863226 + 2.0250077123*I,
                  1.3269203008 - 1.2639106201*I,
                 -4.8390562074 - 7.5167566542*I];

for beta in [r[1] : r in Roots(X^3 - X^2 + 5*X + 1, Kabs)] do
  b := beta;
  Gk := [g : g in G | act(g, beta) eq beta];
  gens := [Eltseq(k!g) : g in Generators(ps5[1])];
  Pa := Factorization(ideal<OK | [OK!(&+[c[i]*beta^(i-1) : i in [1..3]]) : c in gens]>)[1][1];
  sig_a := Frob(Gk, Pa, N);
  sig_b := Frob(Gk, Factorization(ideal<OK | 2, OK!(beta - 1)>)[1][1], 2);
  assert Order(sig_b) eq 6;
  fD := Y^6 - (b^2 - 4*b + 1)*Y^5 + (-7*b^2 + 10*b + 5)*Y^4 - (22*b^2 + 17*b + 6)*Y^3
        + (-7*b^2 + 10*b + 5)*Y^2 - (b^2 - 4*b + 1)*Y + 1;
  fB := Y^6 + (3+3*b)*Y^5 + (2+b-b^2)*Y^4 + (1+3*b+7*b^2)*Y^3 + (2+b-b^2)*Y^2 + (3+3*b)*Y + 1;
  rD := [r[1] : r in Roots(fD)];
  rB := [r[1] : r in Roots(fB)];
  assert #rD eq 6 and #rB eq 6;
  for eps in rD do
    ok, v := IsPower(eps^N / act(sig_a, eps), 6);
    assert ok;
    xis := [j : j in [0..5] | z6^j*v in rB];
    assert #xis eq 1;
    orbit := {act(sig_b^i, z6^xis[1]*v) : i in [0..5]};
    assert orbit eq Set(rB);
  end for;
  // the order of the values: Gamma(p1 b^-j) = iota(sigma_b^j(rho))
  embs := [hom<Kabs -> CC | r[1]> : r in Roots(DefiningPolynomial(Kabs), CC)];
  embs := [e : e in embs | Im(e(beta)) gt 0.1];
  assert #embs eq 6;
  for e in embs do
    rhos := [rho : rho in rB | Abs(1/e(rho) - targets[1]) lt 10^-8];
    assert #rhos eq 1;
    assert &and[Abs(1/e(act(sig_b^j, rhos[1])) - targets[j+1]) lt 10^-8 : j in [0..2]];
  end for;
end for;
print "BCG values are iota((xi v)^(sigma_b^j)) with a single xi, for every choice of beta and iota";
