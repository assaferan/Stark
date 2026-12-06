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

// following Stark original paper p.223
// Here, fraka = fraka_0 is representing the
// ray class frakc
// and frakf is the conductor
// At the moment only works for the Ray class field
function StarkERCF(fraka, frakf, emb_CC)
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
  mu, nu := Explode(Basis(frakb*frakf));
  theta := (F!mu)/(F!nu);
  theta_CC := emb_CC(theta);
  if Im(theta_CC) lt 0 then
    mu, nu := nu, mu;
    theta := theta^(-1);
    theta_CC := theta_CC^(-1);
  end if;
  mat_bf := Matrix(Rationals(), [Eltseq(bb) : bb in [mu,nu]]);
  sol := Solution(mat_bf, Vector(Rationals(),Eltseq(alpha)));
  u,v := Explode(Eltseq(sol));
  assert alpha eq u*mu + v*nu;
  f := Minimum(frakf);
  assert IsIntegral(f*u);
  assert IsIntegral(f*v);
  assert alpha/nu eq u*theta + v;
  ret := StarkF(f*u, f*v, theta_CC, f);
  return ret;
end function;

// This is E(c') for an arbitrary abelian extension
function StarkE(frakc_prime, frakf, emb_CC, J)
  return &*[StarkERCF(frakc_prime*j, frakf, emb_CC) : j in J];
end function;

// computes all the E(c) from [Stark, Lemma 7]
function AllStarks(K : prec := Precision(GetDefaultRealField()))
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
  // gens := [nm_gp_map(x)@@m_rcgf : x in Generators(nm_gp)];
  // J := sub<rcgf | gens>;
  J_idls := [m_rcgf(j) : j in J];
  coset_reps := Transversal(rcgf, J);
  UF, mUF := UnitGroup(F);
  w_frakf := #[u : u in UF | mUF(u) - 1 in frakf];
  f := Minimum(frakf);
  CC<i> := ComplexField(prec);
  has_root, root := HasRoot(DefiningPolynomial(K), CC);
  assert has_root;
  emb_CC := hom<K -> CC | root>;
  starks := [StarkE(m_rcgf(c),frakf, emb_CC, J_idls) : c in coset_reps];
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
  s := AllStarks(K : prec := prec);
  CC := Parent(s[1]);
  // digits needed to see every coefficient to the units place, plus margin
  size := &+[Max(0, Log(10, Abs(z))) : z in s];
  prec := Ceiling(size) + prec + 30;
  s, emb_CC := AllStarks(K : prec := prec);
  CC := Parent(s[1]);
  g := emb_CC(K!F.1);
  CCX<X> := PolynomialRing(CC);
  P := &*[X - z : z in s];
  coeffs := [];
  for c in Coefficients(P) do
    x, err := RecogniseInImagQuad(c, F, g);
    // the denominators allowed are <= 10^6, so a spurious match would leave an
    // error of about 10^-12; the coefficients have absolute accuracy roughly
    // 10^(size - prec), so we cannot ask for much more than 10^-30.
    error if err gt 10^(-30), "could not recognise a coefficient over F", err;
    Append(~coeffs, x);
  end for;
  return PolynomialRing(F)!coeffs;
end function;

// Returns eps in K and the exponent m such that zeta * E = eps^m for
// a root of unity zeta in K, where E is a root of StarkCharPoly(K) and
// m = 12 f w_f / W_K is the normalisation in testStarkUnit, so that
//   L'_S(0, chi) = -(1/W_K) sum_sigma chi(sigma) log|eps^sigma|_w.
// Here S = primes dividing the conductor f, so eps is an S-unit, and a
// global unit when S has at least two finite places.
function StarkUnitInK(K : prec := 50)
  F := BaseField(K);
  P := StarkCharPoly(K : prec := prec);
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
  rts := Roots(P, K);
  error if #rts eq 0, "the characteristic polynomial of E has no root in K", P;
  E := rts[1][1];
  zeta := K!mmu(mu.1);
  for k in [0..WK-1] do
    ok, eps := IsPower(zeta^k*E, m);
    if ok then return eps, m, P; end if;
  end for;
  error "Stark element is not a root of unity times an m-th power in K", m;
end function;
