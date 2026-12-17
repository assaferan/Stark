// Elliptic gamma values (elliptic_gamma.m) and Proposition 5.10 of
// Zhang, arXiv:2611.33349.
//  - BCG's three values Gamma_{a,h}(p1 b^-j)^-1 for Dasgupta's example
//    (arXiv:2311.04110, Section 2.4), to the 10 digits printed there.
//  - Felder-Varchenko's modular identity and its SL_3(Z) cocycle form at
//    random points, and the reduction against direct evaluation.
//  - Proposition 5.10: for k = Q(x^3 + 3x^2 + 3x + 3) and f the product of
//    the primes above 2 and 3, K = k(f) is cyclotomic and
//    Gamma_a(f b^-1) = iota((xi u)^sigma_b) for one xi in mu(K) and every
//    class b, with u^W = eps^(N(a) - sigma_a) and eps the Theorem A unit.
//    This is a numerical check, not a proof.

import "elliptic_gamma.m" : EllipticGammaValue, LogEllipticGamma, LogEllipticGammaDirect, FVQ,
  PairLogGammaDirect, LogGammaAnyHalf;
import "thm_a.m" : ThmAUnitDescent, FrobeniusAt;
SetColumns(0);
_<x> := PolynomialRing(Rationals());
CC<I> := ComplexField(40);

k<b> := NumberField(x^3 - x^2 + 5*x + 1); Ok := Integers(k);
rts := [r[1] : r in Roots(DefiningPolynomial(k), CC)];
xk := [r : r in rts | Im(r) gt 0][1]; xR := [r : r in rts | Abs(Im(r)) lt 10^-30][1];
f := ideal<Ok | 3, b + 1>;
aa := [p[1] : p in Factorization(5*Ok) | Norm(p[1]) eq 5][1];
bb := ideal<Ok | 2, b - 1>;
targets := [CC | -1.3795863226 + 2.0250077123*I, 1.3269203008 - 1.2639106201*I,
                 -4.8390562074 - 7.5167566542*I];
for j in [0..2] do
  g := EllipticGammaValue(f, bb^j, aa, xk, xR);
  assert Abs(1/g - targets[j+1]) lt 10^-9;
end for;
print "BCG's values for Dasgupta's example reproduced";

pi := Pi(RealField(CC));
LG := LogGammaAnyHalf;
for tr in [<0.3+0.2*I, 0.4+0.9*I, -0.2+0.7*I>, <0.1+0.5*I, 0.7+1.1*I, 0.3+0.6*I>] do
  z, t, s := Explode(tr);
  d := LG(z/t, s/t, -1/t) - pi*I*FVQ(z, t, s) - LG((z-t)/s, -t/s, -1/s) - LG(z, t, s);
  assert Abs(d) lt 10^-25;
end for;
// the cocycle for unimodular triples (a, b, c) with x in U_a, U_b, U_c:
// log G_ab + log G_bc + log G_ca = pi i det Q(-w/x(u3) + t + s; t, s) mod 2 pi i
nu := func<x | [Im(x[2]*Conjugate(x[3])), Im(x[3]*Conjugate(x[1])), Im(x[1]*Conjugate(x[2]))]>;
SetSeed(1);
for trial in [1..4] do
  repeat g := Matrix(Integers(), 3, 3, [Random(-3, 3) : i in [1..9]]); until Abs(Determinant(g)) eq 1;
  xx := [CC | Random(-100, 100)/50 + Random(-100, 100)/50*I : i in [1..3]];
  n := nu(xx);
  T := [Eltseq(g[i]) : i in [1..3]];
  T := [[(&+[t[i]*n[i] : i in [1..3]] gt 0 select 1 else -1)*t[i] : i in [1..3]] : t in T];
  a, b, c := Explode(T);
  w := CC!(Random(-100, 100)/100 + Random(-100, 100)/100*I);
  M := Matrix(Integers(), [a, b, c]);
  xp := [&+[u[i]*xx[i] : i in [1..3]] : u in [Eltseq(Transpose(M^-1)[l]) : l in [1..3]]];
  t := xp[1]/xp[3]; s := xp[2]/xp[3];
  r := (PairLogGammaDirect(a, b, w, xx) + PairLogGammaDirect(b, c, w, xx) + PairLogGammaDirect(c, a, w, xx)
        - pi*I*Determinant(M)*FVQ(-w/xp[3] + t + s, t, s)) / (2*pi*I);
  assert Abs(r - Round(Real(r))) lt 10^-25;
end for;
// the SL_3(Z) reduction against direct evaluation, including a pair with
// tau1/tau2 nearly real (where a single Felder-Varchenko step cycles)
for tr in [<0.3+0.05*I, 0.58724990+0.074875454*I, 2.6086734+0.0031858453*I>,
           <0.1+0.002*I, 0.086403470+0.027802911*I, 0.0065835907+0.0025328164*I>] do
  z, t1, t2 := Explode(tr);
  assert Abs(Exp(LogEllipticGamma(z, t1, t2) - LogEllipticGammaDirect(z, t1, t2)) - 1) lt 10^-25;
end for;
print "Felder-Varchenko identity, its SL_3(Z) cocycle form and the reduction checked";

procedure CheckProp57(t, Sigma, exps)
  T0 := Cputime();
  k := NumberField(t); Ok := Integers(k);
  Ps := &cat[[P[1] : P in Factorization(p*Ok)] : p in Sigma];
  f := &*[Ps[i]^exps[i] : i in [1..#Ps]];
  R, mR := RayClassGroup(f, [1]);
  A := AbelianExtension(mR);
  K := OptimizedRepresentation(AbsoluteField(NumberField(A)));
  OK := Integers(K);
  ok, embk := IsSubfield(k, K); assert ok;
  eps, iota, act, Gk := ThmAUnitDescent(K, embk(k.1), Sigma);
  printf "k = %o, f of norm %o, [K:k] = %o, eps of degree %o, %o s\n", t, Norm(f), #R, Degree(MinimalPolynomial(eps)), Cputime(T0);
  CC := ComplexField(40);
  xk := CC!iota(embk(k.1));
  xR := [r[1] : r in Roots(t, CC) | Abs(Im(r[1])) lt 10^-30][1];
  mu, mmu := TorsionUnitGroup(K); W := #mu; z := K!mmu(mu.1);
  // Frobenius at a prime P of k coprime to f
  sig := function(P)
    gens := [OK!embk(k!g) : g in Generators(P)];
    PP := Factorization(ideal<OK | gens>)[1][1];
    return FrobeniusAt(Gk, act, OK, PP, Norm(P));
  end function;
  // a: a degree-1 prime of odd prime norm coprime to 6 N(f)
  aa := [Q[1] : Q in &cat[Factorization(p*Ok) : p in PrimesUpTo(200) | GCD(p, 6*Norm(f)) eq 1] | IsPrime(Norm(Q[1]))][1];
  Na := Norm(aa);
  sa := sig(aa);
  ok, u := IsPower(eps^Na / act(sa, eps), W); assert ok;
  // b: Ok and one prime of k per nontrivial class of Cl^+(f)
  seen := {R!0};
  idG := [g : g in Gk | &and[act(g, K!b) eq K!b : b in Basis(OK)]][1];
  bs := [<1*Ok, idG>];
  for p in PrimesUpTo(500) do
    if #seen eq #R then break; end if;
    for P in Factorization(p*Ok) do
      if GCD(Norm(P[1]), Norm(f)) eq 1 and not ((P[1] @@ mR) in seen) then
        Include(~seen, P[1] @@ mR);
        Append(~bs, <P[1], sig(P[1])>);
      end if;
    end for;
  end for;
  assert #seen eq #R;
  rs := [];
  for bsb in bs do
    g := EllipticGammaValue(f, bsb[1], aa, xk, xR);
    Append(~rs, g / CC!iota(act(bsb[2], u)));
  end for;
  printf "  |Gamma_a(f b^-1)| / |u_b| - 1: %o\n", Max([Abs(Abs(r) - 1) : r in rs]);
  xis := [j : j in [0..W-1] | Abs(CC!iota(z^j) - rs[1]) lt 10^-20];
  if #xis eq 0 then
    error "Gamma_a(f)/iota(u) is not a root of unity in K", rs[1];
  else
    xi := z^xis[1];
    err := Max([Abs(CC!iota(act(bs[i][2], xi)) - rs[i]) : i in [1..#bs]]);
    printf "  xi = zeta_%o^%o, max |Gamma_a(f b^-1) - iota((xi u)^sigma_b)| = %o over %o classes, a of norm %o, %o s\n",
      W, xis[1], ChangePrecision(err, 3), #bs, Na, Cputime(T0);
    assert err lt 10^-30;
  end if;
end procedure;


CheckProp57(x^3 + 3*x^2 + 3*x + 3, [2, 3], [1, 1]);
print "Proposition 5.10 holds numerically with a single xi";
