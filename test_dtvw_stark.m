// The elliptic gamma values of Bergeron-Charollois-Garcia give the Stark
// units of Dummit-Tangedal-van Wamelen (Math. Comp. 73, 2004) for
// extensions K = H_k(sqrt -eta) that are not cyclotomic over k, so that
// Zhang's Theorem A (arXiv:2611.33349) does not reach them. Here K is the
// ray class field k(f) of its conductor f = p^e, with p above 2: p2^2 for
// d_k = -931, -1083, p2^4 for d_k = -648, and for d_k = -891 p4^2, where p4
// has norm 4, 2 = p2 p4 and p2 is unramified in K. S is the infinite places
// of k and p.
//
// d_k = -931 and -1083 take seconds. d_k = -891 (N(a) = 17, a large unit
// eta) takes about 3.5 hours and d_k = -648 (N(a) = 53, 145 digits) about 6;
// run them with  magma -b slow:=1 test_dtvw_stark.m
//
// For a prime a in the trivial class of Cl_k^+(f), BCG's conjecture
// (Zhang, Conjecture 5.2) gives Gamma_a(f) = iota(u') with
// u'^W = eps^(N(a) - 1). We recognise the polynomial prod_b (X - Gamma_a(f b^-1))
// over O_k (GammaCharPoly), take its root r in K with iota(r) = Gamma_a(f),
// and check exactly in K that r^W is an (N(a) - 1)-th power, eps. Then:
//   - exactly: a conjugate of +-eps is a root of DTvW's
//     g(x) = x^3 - B x^2 + tau(B) D x - D over M = k(beta), beta^2 = -eta,
//     with D, B, eta from their table (Section 7), so eps is their Stark
//     unit eps0 up to sign and Gal(K/Q);
//   - exactly: DTvW's h(x) = x^3 + b1 x^2 + (c1 - 3) x + (d1 - 2 b1), from
//     the characteristic polynomial x^6 + b1 x^5 + c1 x^4 + d1 x^3 + ... of
//     eps over k, defines the Hilbert class field H_k (their Section 6);
//   - numerically: eps satisfies Stark's formula
//     L'_S(0, chi) = -(1/W) sum_sigma chi(sigma) log|sigma(eps)|_w for every
//     character of Gal(K/k), against Magma's Hecke L-series at 30 digits,
//     and a conjugate of eps is DTvW's tabulated z to the 6 digits printed.
// Only the recognition uses the Gamma values numerically.

import "elliptic_gamma.m" : GammaCharPoly, EllipticGammaValue;
import "check_hecke.m" : HeckeCheck;
SetColumns(0);
if not assigned slow then slow := "0"; end if;
_<x> := PolynomialRing(Rationals());
CC := ComplexField(70);   // for DTvW's z; each field has its own precision

// the fields, with DTvW's z, eta (in gamma = k.1), D and B (in beta)
// from their table of Section 7, whether the field is slow, and the working
// precision. Recognition needs about 1.7 D digits plus a margin, where D is
// the number of digits of the largest coefficient; Gamma_a(f) for N(a) = 41
// also loses about 26 digits.
_<g> := PolynomialRing(Rationals());
_<b> := PolynomialRing(Rationals());
fields := [<x^3 - x^2 + 5*x - 6, CC!0.352044 - 0.311576*CC.1, g - 1,
            (b^5 + b^4 + b^2 + 5*b)/2, (-b^5 + 3*b^3 + b^2 - 6*b + 1)/2, false, 70>,
           <x^3 - x^2 - 6*x - 12, CC!0.176504 + 0.0380955*CC.1, (g^2 + 3*g + 4)/2,
            (4*b^5 + 3*b^4 + 57*b^3 + 42*b^2 + 23*b + 3)/6,
            (-7*b^5 + b^4 - 96*b^3 + 15*b^2 + 13*b + 14)/6, false, 70>,
           <x^3 + 6*x - 1, CC!0.0101587 - 0.158227*CC.1, g,
            2*b^5 + 7*b^4 + 11*b^3 + 8*b^2 + 3*b + 2,
            (-b^5 - b^4 + b^3 + 5*b^2 + 3*b - 1)/2, true, 70>,
           <x^3 - 3*x - 10, CC!-0.0743044 - 0.411254*CC.1, (g^2 - g - 4)/2,
            (b^5 - b^4 - 2*b^3 + 2*b^2 + 7*b - 3)/4,
            (2*b^5 + b^4 - 6*b^3 + 8*b + 3)/2, true, 145>];
for d in fields do
  t, z, etaD, Dp, Bp, isslow, digits := Explode(d);
  if isslow and slow eq "0" then continue; end if;
  k := NumberField(t); Ok := Integers(k);
  rts := Roots(t, ComplexField(digits));
  xk := [r[1] : r in rts | Im(r[1]) gt 10^-30][1];
  xR := [r[1] : r in rts | Abs(Im(r[1])) lt 10^-30][1];
  U, mU := UnitGroup(Ok);
  eta := k!mU(U.2);
  if Real(Evaluate(Polynomial(Eltseq(eta)), xR)) lt 0 then eta := -eta; end if;
  _<y> := PolynomialRing(k);
  H := HilbertClassField(k);
  f := Conductor(AbelianExtension(ext<k | y^2 + eta>) * AbelianExtension(H));
  R, mR := RayClassGroup(f, [1]);
  assert #R eq 6 and #Factorization(f) eq 1 and Minimum(Factorization(f)[1][1]) eq 2;
  aa := [Q[1] : Q in &cat[Factorization(p*Ok) : p in PrimesUpTo(300) | GCD(p, 6*Norm(f)) eq 1]
         | IsPrime(Norm(Q[1])) and (Q[1] @@ mR) eq R!0][1];
  Na := Norm(aa);

  ok, P, err := GammaCharPoly(f, aa, xk, xR);
  assert ok and err lt 10^-30;
  g1 := EllipticGammaValue(f, 1*Ok, aa, xk, xR);

  // K from the recognised polynomial; AbsoluteField(ext<k | P>) itself
  // defeats Magma's MaximalOrder for d_k = -1083, so pass through the
  // minimal polynomial of its generator over Q
  Krel := ext<k | P>;
  K := OptimizedRepresentation(NumberField(MinimalPolynomial(AbsoluteField(Krel)!Krel.1)));
  ok, embk := IsSubfield(k, K); assert ok;
  G, _, mG := AutomorphismGroup(K);
  act := func<g, w | mG(g)(w)>;
  Gk := [g : g in G | act(g, embk(k.1)) eq embk(k.1)];
  assert #Gk eq 6;
  ok, emb := IsSubfield(H, K); assert ok;
  assert HasRoot(Polynomial([embk(eta), 0, 1]));

  // iota: K -> CC above x with iota(r) = Gamma_a(f)
  rs := [r[1] : r in Roots(PolynomialRing(K)![embk(c) : c in Coefficients(P)])];
  assert #rs eq 6;
  cands := [];
  for i in [1..Degree(K)] do
    io := func<w | Conjugates(w : Precision := 40)[i]>;
    if Abs(io(embk(k.1)) - xk) lt 10^-20 then
      cands cat:= [<io, r> : r in rs | Abs(io(r) - g1) lt 10^-20];
    end if;
  end for;
  assert #cands ge 1;
  iota, r := Explode(cands[1]);

  W := #TorsionUnitGroup(K);
  ok, eps := IsPower(r^W, Na - 1);
  assert ok and IsUnit(Integers(K)!eps);

  SP := [Q[1] : Q in Factorization(f)];
  worst, biggest, nchi := HeckeCheck(K, embk, eps, iota, act, Gk, PrimeDivisors(Norm(f)), Integers()!Norm(f) : SPrimes := SP);
  assert nchi eq 6 and worst lt 10^-20 and biggest gt 1;

  dz := Min([Abs(s*iota(act(g, eps)) - w) : g in Gk, w in [z, ComplexConjugate(z)], s in [1, -1]]);
  assert dz lt 10^-6;

  // the characteristic polynomial of eps over k, prod_g (X - g(eps))
  c := [ck @@ embk : ck in Coefficients(&*[PolynomialRing(K).1 - act(g, eps) : g in Gk])];
  assert c[1] eq 1 and c[2] eq c[6] and c[3] eq c[5];
  hx := Polynomial([k | c[4] - 2*c[6], c[5] - 3, c[6], 1]);
  assert IsIrreducible(hx) and IsIsomorphic(AbsoluteField(ext<k | hx>), AbsoluteField(H));

  // DTvW's g: either root beta of X^2 + eta will do (the other gives
  // tau(g), and g tau(g) is the characteristic polynomial over k)
  beta := Roots(Polynomial([Evaluate(etaD, embk(k.1)), 0, 1]))[1][1];
  DK := Evaluate(Dp, beta);
  gK := Polynomial([-DK, Evaluate(Bp, -beta)*DK, -Evaluate(Bp, beta), 1]);
  hits := #[s : s in G, sg in [1, -1] | Evaluate(gK, sg*act(s, eps)) eq 0];
  assert hits eq 3;

  printf "d_k = %o, N(a) = %o: eps^(N(a)-1) = r^%o and g(eps0) = 0 exactly; h(x) defines H_k; L'_S(0, chi) to %o over %o characters; DTvW's z to %o\n",
    Discriminant(Ok), Na, W, ChangePrecision(worst, 3), nchi, ChangePrecision(dz, 3);
end for;
print "The Gamma values give Dummit-Tangedal-van Wamelen's Stark units";
quit;
