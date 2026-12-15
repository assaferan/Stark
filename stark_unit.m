// size of the torsion part of the unit group
function W(K)
  possible_cyc := &join{Set(EulerPhiInverse(m)) : m in Divisors(Degree(K))};
  K_cyc := 1;
  for c in possible_cyc do
    print "checking ", c, "...";
    if HasRoot(CyclotomicPolynomial(c), K) then
      K_cyc := LCM(K_cyc, c);
    end if;
  end for;
  return K_cyc;
end function;

// Stark's Phi(u, v, z) = exp(pi i u (u z + v)) theta_1(u z + v, z) / eta(z),
// [Stark, L-functions at s = 1. IV, Adv. Math. 35 (1980)], eq. (10) p. 207,
// with theta_1 as in eq. (9) p. 207.
function SiegelPhi(u, v, z)
  CC<i> := Parent(z);
  assert CC eq Parent(u) and CC eq Parent(v);
  pi := Pi(CC);
  eta := DedekindEta(z);
  gamma := u*z + v;
  // We use transformation properties to make it more accurate
  // Otherwise we get Infs for large values of u and v
  // !! TODO - add the general version to Magma's implementation
  n_v := Floor(v);
  if n_v ne 0 then
    return (-1)^n_v*Exp(pi*i*u*n_v)*SiegelPhi(u, v - n_v, z);
  end if;
  n_u := Floor(u);
  if n_u ne 0 then
    // Phi(u+n, v, z) = (-1)^n exp(-pi i n v) Phi(u, v, z)
    return (-1)^n_u*Exp(-pi*i*v*n_u)*SiegelPhi(u - n_u, v, z);
  end if;
  // Now both u and v are in [0,1)
  // Q : Should we also bring z to the fundamental domain?
  theta1 := Theta(Matrix([[1/2],[-1/2]]), Matrix([[gamma]]), Matrix([[z]]));
  ret := Exp(pi*i*u*gamma)*theta1/eta;
  return ret;
end function;

// Here F_{r,s}(z) \in M_0(Gamma(N))
// is the function Stark constructs in p. 209
function StarkF(r, s, z, N)
  CC := Parent(z);
  return SiegelPhi(CC!r/N, CC!s/N, z)^(12*N);
end function;

function embed_quad(tau, CC : Sign := 1)
  t := CC!Trace(tau);
  n := CC!Norm(tau);
  tau_CC := 1/2*(t+Sqrt(t^2 - 4*n));
  if Im(tau_CC)*Sign lt 0 then
    tau_CC := ComplexConjugate(tau_CC);
  end if;
  return tau_CC;
end function;

// following Stark original paper p.223: E(c) = Phi(u, v, theta)^(12 f)
// is eq. (45) in the proof of [Stark, Lemma 7], where b is integral, prime
// to f, with ab principal, bf = [mu, nu], theta = mu/nu in the upper half
// plane and alpha_0/nu = u theta + v.
// Here, fraka = fraka_0 is representing the
// ray class frakc
// and frakf is the conductor.
// Exact data for E(frakc) = Phi(u, v, theta)^(12 f): returns u, v in Q,
// theta in F with Im(emb_CC(theta)) > 0, and f = Minimum(frakf).
function StarkERCFData(fraka, frakf, emb_CC)
  O := Order(fraka);
  F := NumberField(O);
  // Should this be norm or minimum? check
  frakb := O!!(Norm(fraka)*fraka^(-1));
  // Point of frakb is to be an integral ideal relatively prime to
  // frakf such that ab is principal.
  assert IsIntegral(frakb);
  assert IsCoprime(frakb,frakf);
  is_principal, alpha := IsPrincipal(fraka*frakb);
  assert is_principal;
  mu, nu := Explode([F!x : x in Basis(frakb*frakf)]);
  // Gauss-reduce the basis, exactly in F, so that theta = mu/nu lies in the
  // fundamental domain (|Re theta| <= 1/2, |theta| >= 1). E(c) does not
  // depend on the basis (the Klein forms change by roots of unity under
  // SL_2(Z), which the power 12 f kills), but Magma's basis can give
  // Im(theta) ~ 10^-5, where the theta series is useless and the values are
  // huge (d_k = -1960, F = Q(sqrt -10), conductor of norm 49).
  if Norm(mu) lt Norm(nu) then mu, nu := nu, mu; end if;
  repeat
    q := Round(Trace(mu/nu)/2);
    mu := mu - q*nu;
    done := Norm(mu) ge Norm(nu);
    if not done then mu, nu := nu, mu; end if;
  until done;
  theta := mu/nu;
  // Im(theta) is bounded away from 0 (theta is not real), so the sign
  // test is reliable at any working precision.
  // (negating nu keeps theta in the fundamental domain)
  if Im(emb_CC(theta)) lt 0 then
    nu := -nu;
    theta := -theta;
  end if;
  mat_bf := Matrix(Rationals(), [Eltseq(bb) : bb in [mu,nu]]);
  sol := Solution(mat_bf, Vector(Rationals(),Eltseq(alpha)));
  u,v := Explode(Eltseq(sol));
  assert alpha eq u*mu + v*nu;
  f := Minimum(frakf);
  assert IsIntegral(f*u);
  assert IsIntegral(f*v);
  assert alpha/nu eq u*theta + v;
  return u, v, theta, f;
end function;

function StarkERCF(fraka, frakf, emb_CC)
  u, v, theta, f := StarkERCFData(fraka, frakf, emb_CC);
  theta_CC := emb_CC(theta);
  assert Im(theta_CC) gt 0;
  // Reduce u, v modulo 1 exactly, before they become floating point. The ray
  // class representatives can have norm above 10^60, and then so can u and v;
  // SiegelPhi's own reduction, done in floating point, would lose their
  // fractional parts (for F = Q(sqrt -11), conductor 13 p_5, StarkCharPoly
  // returned X^4). Each shift by an integer n multiplies Phi by
  // (-1)^n exp(+-pi i n w) with w = u or v, and f w is an integer, so the
  // factor is killed by the power 12 f. certify_stark.py reduces the same way.
  u -:= Floor(u);
  v -:= Floor(v);
  return StarkF(f*u, f*v, theta_CC, f);
end function;

// This is E(c') for an arbitrary abelian extension: E(c') = prod_{c in c'} E(c)
// for K inside the ray class field K(f) [Stark, p. 224, before Lemma 8].
// By [Stark, Lemma 8] the E(c') are conjugate algebraic integers in K with
//   L'(0, chi) = -1/(6 f w(f)) sum_{c'} chi(c') log|E(c')|,
// f the least positive integer in frakf and w(f) the number of roots of
// unity congruent to 1 mod frakf, and E(c')^p = E(c' p) (mod P) for
// first degree primes p of norm p prime to f.
function StarkE(frakc_prime, frakf, emb_CC, J)
  return &*[StarkERCF(frakc_prime*j, frakf, emb_CC) : j in J];
end function;

// The conductor frakf of K/F, a list of ideals representing the cosets of
// J in the ray class group mod frakf, and the ideals of J, where J is the
// kernel of the Artin map to Gal(K/F).
function StarkCosetData(K)
  F := BaseField(K);
  // Verifying that F is imaginary quadratic
  QQ := Rationals();
  assert Degree(F) eq 2;
  assert BaseField(F) eq QQ;
  r, s := Signature(F);
  assert (r eq 0) and (s eq 1);
  // verifying that K is an abelian extension of F
  assert IsAbelian(K);
  AK := AbelianExtension(K);
  frakf := Conductor(AK);
  rcgf, m_rcgf := RayClassGroup(frakf);
  nm_gp_map := NormGroup(AK);
  nm_gp := Domain(nm_gp_map);
  quo := hom<rcgf -> nm_gp | [m_rcgf(rcgf.i)@@nm_gp_map : i in [1..Ngens(rcgf)]]>;
  J := Kernel(quo);
  J_idls := [m_rcgf(j) : j in J];
  coset_reps := Transversal(rcgf, J);
  return frakf, [m_rcgf(c) : c in coset_reps], J_idls;
end function;

// An embedding of K into CC (fixing the embedding of F used throughout)
function StarkEmbedding(K, CC)
  has_root, root := HasRoot(DefiningPolynomial(K), CC);
  assert has_root;
  return hom<K -> CC | root>;
end function;

// computes all the E(c) from [Stark, Lemma 7]
function AllStarks(K : prec := Precision(GetDefaultRealField()))
  frakf, coset_idls, J_idls := StarkCosetData(K);
  CC<i> := ComplexField(prec);
  emb_CC := StarkEmbedding(K, CC);
  starks := [StarkE(c, frakf, emb_CC, J_idls) : c in coset_idls];
  // emb_CC is returned too, so that callers recognising elements of F
  // use the same embedding of F as the values
  return starks, emb_CC;
end function;

// Recognise z in CC as an element of the imaginary quadratic field F,
// where g in CC is the image of F.1. Returns the element and the error.
function RecogniseInImagQuad(z, F, g : denom_bd := 10^6)
  CC := Parent(z);
  b := Im(z)/Im(g);
  a := Re(z) - b*Re(g);
  // a value too large for the working precision is not recognised
  if Max(Abs(a), Abs(b)) gt 10^(Precision(CC) - 10) then
    return F!0, Abs(z) + 1;
  end if;
  ra := BestApproximation(Re(a), denom_bd);
  rb := BestApproximation(Re(b), denom_bd);
  x := ra + rb*F.1;
  return x, Abs(z - (ra + rb*g));
end function;

// The characteristic polynomial over F of the Stark element E = StarkE(c),
// i.e. prod_c (X - E(c)) over the cosets c of rcgf / J, recognised exactly.
// The working precision is raised until the coefficients (whose size is about
// prod max(1,|E(c)|)) are resolved. Errors if recognition fails.
function StarkCharPoly(K : prec := 50)
  F := BaseField(K);
  // Digits needed to see every coefficient to the units place, plus a
  // margin. The size is estimated from the E(c) themselves, which at low
  // precision can be wrong by hundreds of digits (each E(c) is a product of
  // Siegel values raised to the power 12 f), so it is re-estimated at the
  // precision it implies until it is stable. Cancellation between large and
  // small E(c) can also cost more than the margin (67 digits for
  // d_k = -2888, F = Q(sqrt -2), conductor of norm 361), so when the
  // coefficients are not recognised the margin is doubled.
  margin := prec + 30;
  cur := prec;
  for attempt in [1..10] do
    s, emb_CC := AllStarks(K : prec := cur);
    size := &+[Max(0, Log(10, Abs(z))) : z in s];
    need := Ceiling(size) + margin;
    if need gt cur then
      cur := need;
      continue;
    end if;
    CC := Parent(s[1]);
    g := emb_CC(K!F.1);
    CCX<X> := PolynomialRing(CC);
    P := &*[X - z : z in s];
    coeffs := [];
    worst := 0;
    for c in Coefficients(P) do
      x, err := RecogniseInImagQuad(c, F, g);
      worst := Max(worst, err);
      Append(~coeffs, x);
    end for;
    // the denominators allowed are <= 10^6, so a spurious match would leave
    // an error of about 10^-12; we ask for 10^-30
    if worst lt 10^(-30) then
      // emb_CC is the embedding the values were computed with
      return PolynomialRing(F)!coeffs, emb_CC;
    end if;
    margin *:= 2;
    cur := Ceiling(size) + margin;
  end for;
  error "could not recognise the coefficients over F";
end function;

// Whether x is an m-th power in K, and an m-th root, found one prime
// factor l of m at a time (IsPower(x, m) directly is far slower for large m:
// 50 minutes against a second for m = 186 in degree 18). zeta generates the
// W roots of unity in K; every l-th root is tried, since only some of them
// may be further powers.
function IsPowerByPrimes(x, m, zeta, W)
  if m eq 1 then return true, x; end if;
  l := Min(PrimeDivisors(m));
  ok, y := IsPower(x, l);
  if not ok then return false, x; end if;
  zs := W mod l eq 0 select [zeta^(j*(W div l)) : j in [0..l-1]] else [Parent(x)!1];
  for z in zs do
    ok, r := IsPowerByPrimes(y*z, m div l, zeta, W);
    if ok then return true, r; end if;
  end for;
  return false, x;
end function;

// Returns eps in K and the exponent m such that zeta * E = eps^m for
// a root of unity zeta in K, where E is a root of StarkCharPoly(K) and
// m = 12 f w_f / W_K is the normalisation in testStarkUnit, so that
//   L'_S(0, chi) = -(1/W_K) sum_sigma chi(sigma) log|eps^sigma|_w.
// Here S = primes dividing the conductor f, so eps is an S-unit, and a
// global unit when S has at least two finite places.
// The fourth return value is the embedding emb_CC of K, i.e. the place w
// above, for which eps is the Stark unit.
function StarkUnitInK(K : prec := 50)
  F := BaseField(K);
  P, emb_CC := StarkCharPoly(K : prec := prec);
  AK := AbelianExtension(K);
  frakf := Conductor(AK);
  UF, mUF := UnitGroup(F);
  w_f := #[u : u in UF | mUF(u) - 1 in frakf];
  f := Minimum(frakf);
  mu, mmu := TorsionUnitGroup(AbsoluteField(K));
  WK := #mu;
  m := 12*f*w_f / WK;
  error if not IsIntegral(m), "12 f w_f / W_K is not an integer", m;
  m := Integers()!m;
  rts := [r[1] : r in Roots(P, K)];
  error if #rts eq 0, "the characteristic polynomial of E has no root in K", P;
  // E is the root whose image under emb_CC is E(trivial class), so that eps
  // is the Stark unit for the place of emb_CC (the roots are distinct
  // conjugates, far apart compared to the precision)
  frakf, _, J_idls := StarkCosetData(K);
  E1 := StarkE(1*Integers(F), frakf, emb_CC, J_idls);
  _, i1 := Min([Abs(emb_CC(r) - E1) : r in rts]);
  E := rts[i1];
  error if Abs(emb_CC(E) - E1) gt 10^-20*Max(1, Abs(E1)),
    "no root of the characteristic polynomial matches E(trivial class)";
  zeta := K!mmu(mu.1);
  for k in [0..WK-1] do
    ok, eps := IsPowerByPrimes(zeta^k*E, m, zeta, WK);
    if ok then return eps, m, P, emb_CC; end if;
  end for;
  error "Stark element is not a root of unity times an m-th power in K", m;
end function;

// Writes to filename (as JSON) the exact data needed to certify, with
// rigorous ball arithmetic (certify_stark.py), that StarkCharPoly(K) is the
// characteristic polynomial prod_c (X - E(c)) of Stark's elements:
//   "F": coefficients of the defining polynomial of F (constant term first),
//   "F1_im_sign": the sign of Im of the image of F.1 under the embedding used,
//   "degree": [K : F],
//   "exponent": 12 f,
//   "cosets": for each coset c, a list over j in J of [u, v, theta_0, theta_1]
//             with E(c) = prod_j Phi(u, v, theta)^(12 f),
//             theta = theta_0 + theta_1 F.1,
//   "P": the coefficients of StarkCharPoly(K) (constant term first), each
//        as [a_0, a_1] meaning a_0 + a_1 F.1.
// Rationals are written as strings "p/q".
procedure WriteStarkCertificateData(K, filename : prec := 50)
  F := BaseField(K);
  frakf, coset_idls, J_idls := StarkCosetData(K);
  P := StarkCharPoly(K : prec := prec);
  // the same embedding as StarkCharPoly (AllStarks) uses; only the sign of
  // Im(theta) and of Im(F.1) depend on it, and those are far from 0
  emb_CC := StarkEmbedding(K, ComplexField(30));
  im_sign := Sign(Im(emb_CC(K!F.1)));
  assert im_sign ne 0;
  // otherwise Write breaks long integers across lines with a backslash;
  // the previous setting is restored after writing
  cols := GetColumns();
  SetColumns(0);
  q := func<x | Sprintf("\"%o\"", Rationals()!x)>;
  pair := func<x | Sprintf("[%o, %o]", q(Eltseq(x)[1]), q(Eltseq(x)[2]))>;
  f := Minimum(frakf);
  cosets := [];
  for c in coset_idls do
    terms := [];
    for j in J_idls do
      u, v, theta, f := StarkERCFData(c*j, frakf, emb_CC);
      Append(~terms, Sprintf("[%o, %o, %o, %o]", q(u), q(v), q(Eltseq(theta)[1]), q(Eltseq(theta)[2])));
    end for;
    Append(~cosets, "[" cat Join(terms, ", ") cat "]");
  end for;
  json := Sprintf("{\"F\": [%o],\n \"F1_im_sign\": %o,\n \"degree\": %o,\n \"exponent\": %o,\n \"cosets\": [\n  %o\n ],\n \"P\": [%o]\n}\n",
    Join([q(c) : c in Eltseq(DefiningPolynomial(F))], ", "), im_sign, Degree(K), 12*f,
    Join(cosets, ",\n  "),
    Join([pair(c) : c in Coefficients(P)], ", "));
  Write(filename, json : Overwrite := true);
  SetColumns(cols);
end procedure;
