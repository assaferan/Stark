// The Stark units of Zhang's Theorems A and B, as in R. Zhang, "Stark units
// and cyclotomic Iwasawa theory over complex cubic fields", arXiv:2611.33349
// (all numbering below is from that version). The Theorem A unit is built as
// in Proposition 3.4 from the elliptic Stark unit eps_F of Theorem 3.9.
//
// Input: an absolute field K, Galois over Q, a complex cubic field
// k = Q(beta) inside K with K/k cyclotomic (K = kL, L = K cap Q^ab), and a
// nonempty set SigmaQ of rational primes containing every prime ramified in
// K/Q. S, S_F and S_Q are the places of k, F and Q above SigmaQ and
// infinity, F the quadratic resolvent of k.
//
// ThmAUnit handles the case F in K: Proposition 3.4 with k_0 = Q when SigmaQ
// has at least two primes, and Lemma 3.10 when SigmaQ = {p} (then K/Q is
// ramified only at p, and eps_F is an S_F-unit but not a unit).
// ThmAUnitDescent below handles F not in K by the descent of Lemma 3.5.
// ThmBUnits gives the rank-2 units of Theorem B (Proposition 4.14).
//
// Notation: for x in K and a = sum n_g g in Z[Gal(K/k)], x^a is
// prod g(x)^n_g; group ring elements are lists of <g, n_g>.

import "stark_unit.m" : StarkUnitInK, StarkCosetData;

function GroupRingApply(act, x, a)
  // the empty product (a = 0) is 1
  return &*([Parent(x)!1] cat [act(t[1], x)^(Integers()!t[2]) : t in a | t[2] ne 0]);
end function;

// the product of two group ring elements, with coefficients collected
function GroupRingMult(a, b)
  res := [];
  for s in a do
    for t in b do
      g := s[1]*t[1];
      i := Index([r[1] : r in res], g);
      if i eq 0 then
        Append(~res, <g, s[2]*t[2]>);
      else
        res[i][2] +:= s[2]*t[2];
      end if;
    end for;
  end for;
  return [r : r in res | r[2] ne 0];
end function;

// The element g of gs with g(t) = t^q mod P for every t in O_K, i.e. the
// Frobenius at P when P is unramified and q is the norm of the prime below P
// in the fixed field of gs.
function FrobeniusAt(gs, act, OK, P, q)
  // compare in the residue field, so that t^q is never formed in O_K
  K := NumberField(OK);
  kP, red := ResidueClassField(P);
  fr := [g : g in gs | &and[red(OK!act(g, K!t)) eq red(OK!t)^q : t in Basis(OK)]];
  assert #fr eq 1;
  return fr[1];
end function;

// The data ThmAUnit returns with eps: see there. g, h, beta_k and emb are
// what WriteChoiceCertificate needs (iota = emb o g^-1, iotaR = iota o h).
ThmAData := recformat<iota, e, c, tau, eTheta, epsF, beta, act, G, mG, Gk,
                      g, h, beta_k, emb, E, triv, rF>;

// Returns eps, the Stark unit for (K/k, S, w), and a record of the data:
// iota (an embedding K -> CC defining w, above the complex place of k),
// e = W_K, c, tau, the group ring element e Theta_Q(0) and eps_F.
function ThmAUnit(K, beta, SigmaQ : prec := 50)
  OK := Integers(K);
  G, _, mG := AutomorphismGroup(K);
  act := func<g, x | mG(g)(x)>;
  assert #G eq Degree(K);
  fk := MinimalPolynomial(beta);
  assert Degree(fk) eq 3;
  dk := Discriminant(Integers(NumberField(fk)));
  assert dk lt 0;
  ram := PrimeDivisors(Integers()!Discriminant(OK));
  error if not Set(ram) subset Set(SigmaQ), "SigmaQ must contain the primes ramified in K/Q", ram;
  error if #SigmaQ eq 0, "SigmaQ must contain a prime";

  // the quadratic resolvent F = Q(sqrt(disc k)), which must lie in K
  F := QuadraticField(dk);
  error if not IsSubfield(F, K), "F is not in K: use ThmAUnitDescent";
  Krel := RelativeField(F, K);
  rF := K!(Krel!F.1);
  Gk := [g : g in G | act(g, beta) eq beta];
  GF := [g : g in G | act(g, rF) eq rF];
  assert IsAbelian(sub<G | Gk>);

  // eps_F for (K/F, S_F, w): StarkUnitInK gives it for the primes dividing
  // the conductor; the other places of S_F add the factors 1 - Frob_q^-1
  // (as in the proof of Theorem A)
  frakf := Conductor(AbelianExtension(Krel));
  OF := Integers(F);
  if #SigmaQ eq 1 then
    // Lemma 3.10: p ramifies in F, and S_F = {q, infinity} for the prime q
    // of F above p. StarkUnitInK takes S_F to be the primes dividing the
    // conductor, so q must divide it. It does unless K/F is unramified
    // (L = F with K/F ramified, as for k = Q(3^(1/3)), K = k(zeta_3), is
    // fine).
    q := Factorization(SigmaQ[1]*OF);
    assert #q eq 1 and q[1][2] eq 2;
    if Valuation(frakf, q[1][1]) eq 0 then
      // K/F unramified: K lies in the Hilbert class field of F, so
      // L = F (F has prime discriminant, so its genus field is F) and
      // K = kF = k(sqrt d_k). Then eps = 1. Indeed q = (sqrt d_k) is
      // principal, so it splits completely in K/F, and some prime P of k
      // above p splits in K/k. For the character chi of order 2 of
      // Gal(K/k) the Euler factor 1 - chi(P) = 0, so L'_S(0, chi) = 0;
      // for the trivial character L_S vanishes to order |S| - 1 >= 2.
      // So eps = 1 satisfies Definition 2.1 (see also Remark 3.12), and
      // the factors in the proof of Theorem A for further places keep it 1.
      assert Degree(K) eq 6 and #Gk eq 2;
      rho := [g : g in Gk | g ne Id(G)][1];
      PK := [P[1] : P in Factorization(SigmaQ[1]*OK)];
      error if not exists{P : P in PK |
          ideal<OK | [OK!act(rho, K!x) : x in Generators(P)]> ne P},
        "no prime of k above p splits in K/k";
      CC := ComplexField(prec);
      rts := [r[1] : r in Roots(DefiningPolynomial(K), CC)];
      iota := hom<K -> CC | [r : r in rts |
        Abs(Im(hom<K -> CC | r>(beta))) gt 10^-10][1]>;
      return K!1, rec<ThmAData |
        iota := iota, e := #TorsionUnitGroup(K), act := act, G := G, mG := mG, Gk := Gk>;
    end if;
  end if;
  epsF, _, _, emb, Estark := StarkUnitInK(Krel : prec := prec);
  // the coset of the trivial class, for WriteChoiceCertificate
  frakfS, cosetsS, JS := StarkCosetData(Krel);
  rcgS, mS := RayClassGroup(frakfS);
  JsubS := sub<rcgS | [j @@ mS : j in JS]>;
  trivS := [i : i in [1..#cosetsS] | (cosetsS[i] @@ mS) in JsubS];
  assert #trivS eq 1;
  epsF := K!epsF;
  for p in SigmaQ do
    for q in Factorization(p*OF) do
      if Valuation(frakf, q[1]) gt 0 then continue; end if;
      PK := Factorization(ideal<OK | [OK!(K!(Krel!(F!x))) : x in Generators(q[1])]>)[1][1];
      fr := FrobeniusAt(GF, act, OK, PK, Norm(q[1]));
      epsF := epsF / act(fr^-1, epsF);
    end for;
  end for;

  // iota defines the place for which epsF is the Stark unit; move it to a
  // place above the complex place of k: g(eps_F) is the Stark unit for the
  // embedding iota o g^-1
  iota0 := func<x | emb(Krel!x)>;
  g := [g : g in GF | Abs(Im(iota0(act(g^-1, beta)))) gt 10^-10][1];
  epsF := act(g, epsF);
  iota := func<x | iota0(act(g^-1, x))>;

  // c: complex conjugation at the places above the real place of k
  h := [h : h in G | Abs(Im(iota(act(h, beta)))) lt 10^-10][1];
  iotaR := func<x | iota(act(h, x))>;
  cs := [g : g in Gk | Abs(iotaR(act(g, K.1)) - ComplexConjugate(iotaR(K.1))) lt 10^-10];
  assert #cs eq 1;
  c := cs[1];

  // tau generates Gal(K/L), L = K cap Q^ab the fixed field of [G, G],
  // chosen with c w = tau w, i.e. iota o c^-1 and iota o tau^-1 define the
  // same place
  D := DerivedSubgroup(G);
  assert #D eq 3;
  tau := [d : d in D | d ne Id(G)][1];
  same := function(t)
    z1 := iota(act(c^-1, K.1));
    z2 := iota(act(t^-1, K.1));
    return Abs(z1 - z2) lt 10^-10 or Abs(z1 - ComplexConjugate(z2)) lt 10^-10;
  end function;
  if not same(tau) then tau := tau^-1; end if;
  assert same(tau);

  // sigma_a in Gal(K/k), restricting to zeta_f -> zeta_f^a on L
  L := FixedField(K, [mG(d) : d in D]);
  fL := Minimum(Conductor(AbelianExtension(RelativeField(Rationals(), L))));
  sigma := AssociativeArray();
  for a in [a : a in [1..fL-1] | GCD(a, fL) eq 1] do
    ell := a;
    while not IsPrime(ell) or ell in SigmaQ do ell +:= fL; end while;
    PK := Factorization(ell*OK)[1][1];
    frQ := FrobeniusAt([g : g in G], act, OK, PK, ell);
    sigma[a] := [g : g in Gk | g^-1*frQ in D][1];
  end for;
  // Theta_{S_Q}(0) = sum_a (1/2 - a/f) sigma_a^-1 * prod_{p | SigmaQ, p not | f} (1 - sigma_p^-1)
  // several a can give the same sigma_a (when L is smaller than Q(zeta_f)),
  // so the terms are collected by multiplying by 1
  Theta := GroupRingMult([<sigma[a]^-1, 1/2 - a/fL> : a in Keys(sigma)], [<Id(G), 1>]);
  for p in SigmaQ do
    if fL mod p ne 0 then
      Theta := GroupRingMult(Theta, [<Id(G), 1>, <sigma[p mod fL]^-1, -1>]);
    end if;
  end for;
  e := #TorsionSubgroup(UnitGroup(OK));
  eTheta := [<t[1], e*t[2]> : t in Theta];
  error if not &and[IsIntegral(t[2]) : t in eTheta], "e Theta is not integral";
  // (1 + c) Theta = 0 and e Theta = (1 - c) a, as in the proof of
  // Proposition 3.4
  assert GroupRingMult(Theta, [<Id(G), 1>, <c, 1>]) eq [];
  GkF := [g : g in Gk | act(g, rF) eq rF];
  a := [t : t in eTheta | t[1] in GkF];
  assert Set(GroupRingMult(a, [<Id(G), 1>, <c, -1>])) eq Set(eTheta);

  // Lemma 3.10: eps_F has equal valuations at the primes of K above q (Tate's
  // normalisation), so eps_F^(1 - tau) and c(eps_F)/tau(eps_F) are units
  if #SigmaQ eq 1 then
    QK := Factorization(ideal<OK | [OK!(K!(Krel!(F!x))) : x in Generators(q[1][1])]>);
    error if #{Valuation(epsF*OK, P[1]) : P in QK} ne 1,
      "eps_F has unequal valuations above q";
    x := act(c, epsF) / act(tau, epsF);
    assert IsIntegral(x) and IsIntegral(1/x);
  end if;

  // Proposition 3.4: beta^e = eps_F^(1 - tau), c(beta) = beta^-1, eps = beta^a
  u := GroupRingApply(act, epsF, eTheta);
  ok, bt := IsPower(epsF / act(tau, epsF), e);
  error if not ok, "eps_F^(1 - tau) is not an e-th power in K";
  assert act(c, bt)*bt eq 1;
  eps := GroupRingApply(act, bt, a);
  assert IsUnit(OK!eps);
  assert act(c, eps)*eps eq 1;
  assert (u / eps^e)^e eq 1;   // u = xi^-a eps^e
  return eps, rec<ThmAData |
    iota := iota, e := e, c := c, tau := tau, eTheta := eTheta, epsF := epsF, beta := bt, act := act,
    G := G, mG := mG, Gk := Gk, g := g, h := h, beta_k := beta, emb := iota0,
    E := K!Estark, triv := trivS[1], rF := rF>;
end function;

// Writes to filename (as JSON) the exact data with which certify_choices.py
// proves, in ball arithmetic, the choices ThmAUnit and ThmBUnits make by
// comparing floating-point numbers: iota above the complex place of k, iotaR
// above the real place, c complex conjugation at iotaR, tau with
// c w = tau w, and uR the cyclotomic unit at iota. Elements of K are written
// as polynomials in K.1, automorphisms by the image of K.1. uRdata is false,
// or <uR, the other candidates, f, H> as in ThmBUnits. The choice of the
// root E of the characteristic polynomial in StarkUnitInK is checked against
// the Stark certificate of StarkUnitInK's field (WriteStarkCertificateData).
procedure WriteChoiceCertificate(K, data, uRdata, filename)
  q := func<x | Sprintf("\"%o\"", x)>;
  pol := func<x | "[" cat Join([q(c) : c in Eltseq(K!x)], ", ") cat "]">;
  act := data`act;
  autimg := func<g | pol(act(g, K.1))>;
  z := data`emb(K.1);
  json := "{\n";
  json cat:= " \"fK\": [" cat Join([q(c) : c in Eltseq(DefiningPolynomial(K))], ", ") cat "],\n";
  json cat:= Sprintf(" \"root0\": [%o, %o],\n", q(Real(z)), q(Imaginary(z)));
  json cat:= " \"auts\": {" cat Join([Sprintf("\"%o\": %o", t[1], autimg(t[2])) :
    t in [<"ginv", data`g^-1>, <"h", data`h>, <"c", data`c>, <"cinv", data`c^-1>,
          <"tauinv", data`tau^-1>]], ", ") cat "},\n";
  json cat:= " \"beta\": " cat pol(data`beta_k) cat ",\n";
  fk := MinimalPolynomial(data`beta_k);
  json cat:= " \"fk\": [" cat Join([q(c) : c in Eltseq(fk)], ", ") cat "],\n";
  json cat:= Sprintf(" \"k_real_places\": %o,\n", Signature(NumberField(fk)));
  // the root E of the characteristic polynomial chosen in StarkUnitInK, the
  // index (from 1) of the trivial class among the cosets of the Stark
  // certificate, and F.1, whose image fixes the embedding of F
  json cat:= " \"E\": " cat pol(data`E) cat ",\n";
  json cat:= Sprintf(" \"trivial_coset\": %o,\n", data`triv);
  json cat:= " \"F1\": " cat pol(data`rF) cat ",\n";
  if Type(uRdata) eq BoolElt then
    json cat:= " \"uR\": null\n";
  else
    json cat:= Sprintf(" \"uR\": {\"value\": %o, \"others\": [%o], \"f\": %o, \"H\": %o}\n",
      pol(uRdata[1]), Join([pol(x) : x in uRdata[2]], ", "), uRdata[3], uRdata[4]);
  end if;
  json cat:= "}\n";
  Write(filename, json : Overwrite := true);
end procedure;

// Tate's criterion: for eps in K, with K/k abelian, mu_W in K and gs the
// elements of Gal(K/k), K(eps^(1/W))/k is abelian if and only if there are
// alpha_s in K with eps^(s - kappa_s) = alpha_s^W and
// alpha_s^(t - kappa_t) = alpha_t^(s - kappa_s) for all s, t, where
// s(z) = z^kappa_s on mu_W. The alpha_s are unique up to mu_W, and the
// condition does not depend on that choice.
function IsAbelianKummer(act, gs, eps, W)
  K := Parent(eps);
  mu, mmu := TorsionUnitGroup(K);
  z := K!mmu(mu.1)^(#mu div W);
  kappa := AssociativeArray();
  alpha := AssociativeArray();
  for s in gs do
    ks := [j : j in [0..W-1] | act(s, z) eq z^j];
    assert #ks eq 1;
    kappa[s] := ks[1];
    ok, al := IsPower(act(s, eps) / eps^kappa[s], W);
    if not ok then return false; end if;
    alpha[s] := al;
  end for;
  for s in gs do
    for t in gs do
      if act(t, alpha[s]) / alpha[s]^kappa[t] ne act(s, alpha[t]) / alpha[t]^kappa[s] then
        return false;
      end if;
    end for;
  end for;
  return true;
end function;

// Theorem A when F is not in K: construct the Stark unit for K' = KF with
// ThmAUnit, then descend to K as in Lemma 3.5 (Tate, Les conjectures de
// Stark, Ch. IV, Prop. 3.5): eps^(W_K'/W_K) = zeta N_{K'/K}(eps') for
// some zeta in mu(K). K is an absolute field with K/k abelian; the result
// is checked with Tate's criterion. Returns eps, the embedding of K
// defining w, the action of Aut(K) and the elements of Gal(K/k).
function ThmAUnitDescent(K, beta, SigmaQ : prec := 50)
  fk := MinimalPolynomial(beta);
  dk := Discriminant(Integers(NumberField(fk)));
  F := QuadraticField(dk);
  G, _, mG := AutomorphismGroup(K);
  act := func<g, x | mG(g)(x)>;
  Gk := [g : g in G | act(g, beta) eq beta];
  assert IsAbelian(sub<G | Gk>);
  if IsSubfield(F, K) then
    eps, data := ThmAUnit(K, beta, SigmaQ : prec := prec);
    return eps, data`iota, act, Gk;
  end if;
  _<X> := PolynomialRing(K);
  Kp := OptimizedRepresentation(AbsoluteField(ext<K | X^2 - dk>));
  ok, emb := IsSubfield(K, Kp);
  assert ok;
  epsp, data := ThmAUnit(Kp, emb(beta), SigmaQ : prec := prec);
  Krel := RelativeField(K, Kp);
  N := K!Norm(Krel!epsp);
  mu, mmu := TorsionUnitGroup(K);
  WK := #mu;
  r := data`e div WK;
  assert r*WK eq data`e;
  iota := func<x | data`iota(emb(x))>;
  z := K!mmu(mu.1);
  for j in [0..WK-1] do
    ok, eps := IsPower(z^j*N, r);
    if ok and IsAbelianKummer(act, Gk, eps, WK) then
      assert IsUnit(Integers(K)!eps);
      return eps, iota, act, Gk;
    end if;
  end for;
  error "no root of zeta N(eps') satisfies Tate's criterion";
end function;

// Theorem B (rank 2) when F is in K and SigmaQ has at least two primes:
// the units uR in L^+ and uC in K^+ of eq:rank-two-unit-definition, for
// (K^+/k, S), S the places above SigmaQ and infinity, K^+ and L^+ the fixed
// fields of the complex conjugation c at the real place of k.
//  - uR is Stark's cyclotomic unit for (L^+/Q, S_Q) at the real place of
//    L^+ below iota (Theorem 3.8): with f the conductor of L^+ times the
//    other primes of SigmaQ (so f is not a prime power) and H the subgroup
//    of (Z/f)^* fixing L^+, uR = prod_{a in H} (1 - zeta_f^a), and
//    L'_{S_Q}(0, chi) = -(1/2) sum_a chi(a) log|1 - zeta_f^a| gives
//    Definition 2.1(i) at the embedding zeta_f -> exp(2 pi i/f).
//  - uC = N_{K/K^+}(eps_F)^3 / N_{K/L^+}(eps_F), with eps_F the Stark unit
//    for (K/F, S_F) at the place iota (Proposition 4.14).
// Also checks N_{K^+/L^+}(uC) = 1 and that gamma = N_{K/K^+}(beta^(2 + tau))
// satisfies gamma^W_K = uC (Lemma 4.15), where beta^W_K = eps_F^(1 - tau).
// Returns uR, uC, gamma, the Theorem A unit eps and the data record of
// ThmAUnit.
function ThmBUnits(K, beta, SigmaQ : prec := 50, cert := "")
  error if #SigmaQ lt 2, "Theorem B needs S above at least two rational primes";
  eps, data := ThmAUnit(K, beta, SigmaQ : prec := prec);
  act := data`act;
  c := data`c;
  tau := data`tau;
  iota := data`iota;
  G := data`G;
  mG := data`mG;
  D := DerivedSubgroup(G);
  GLp := sub<G | D, c>;
  OK := Integers(K);

  // uC and gamma
  epsF := data`epsF;
  NKp := func<x | x*act(c, x)>;
  uC := NKp(epsF)^3 / &*[act(g, epsF) : g in GLp];
  assert &*[act(d, uC) : d in D] eq 1;
  bt := data`beta;
  gamma := NKp(bt^2*act(tau, bt));
  assert gamma^data`e eq uC;
  assert act(c, uC) eq uC and IsUnit(OK!uC);

  // uR: L^+ is the fixed field of <D, c>
  Lp := FixedField(K, [mG(g) : g in GLp]);
  if Type(Lp) eq FldRat or Degree(Lp) eq 1 then
    // L^+ = Q (e.g. K = kF): f is the product of the primes in SigmaQ, not
    // a prime power, and uR = prod_{a in (Z/f)^*} (1 - zeta_f^a) =
    // Phi_f(1) = 1
    uR := K!1;
  else
    Lp := OptimizedRepresentation(Lp);
    fL := Minimum(Conductor(AbelianExtension(Lp)));
    f := fL*&*[Integers() | p : p in SigmaQ | fL mod p ne 0];
    C<z> := CyclotomicField(f);
    r0 := Roots(DefiningPolynomial(Lp), C)[1][1];
    units := [a : a in [1..f-1] | GCD(a, f) eq 1];
    // r0 is a polynomial in z; sigma_a fixes it iff it fixes L^+
    H := [a : a in units | Evaluate(Polynomial(Eltseq(r0)), z^a) eq r0];
    assert #H*Degree(Lp) eq #units;
    e0 := &*[1 - z^a : a in H];
    CC := ComplexField(prec);
    std := &*[1 - Exp(2*Pi(CC)*CC.1*a/f) : a in H];
    m := MinimalPolynomial(e0);
    cands := [r[1] : r in Roots(ChangeRing(m, K))];
    uRs := [x : x in cands | Abs(iota(x) - std) lt 10^-20];
    assert #uRs eq 1;
    uR := uRs[1];
    uRdata := <uR, [x : x in cands | x ne uR], f, H>;
  end if;
  if cert ne "" then
    WriteChoiceCertificate(K, data, assigned uRdata select uRdata else false, cert);
  end if;
  assert IsUnit(OK!uR) and &and[act(g, uR) eq uR : g in GLp];
  return uR, uC, gamma, eps, data;
end function;
