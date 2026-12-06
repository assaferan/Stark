// This function computes the Siegel function Phi(tau,z) (as in A.3)
// taking the product up to the M-th factor
function TruncatedSiegel(tau, z, M)
  CC<i> := Parent(tau);
  assert CC eq Parent(z);
  pi := Pi(CC);
  u := Im(z)/Im(tau);
  assert Abs(Im(z - u*tau)) lt 10^(-Precision(CC) div 2);
  ret := Exp(pi*i*(tau/6 + u*z))*(Exp(pi*i*z) - Exp(-pi*i*z));
  for m in [1..M] do 
    ret *:= (1 - Exp(2*pi*i*(m*tau+z)))*(1-Exp(2*pi*i*(m*tau-z)));
  end for;
  return ret;
end function;

function Siegel_ga(CC, tau, a1, a2, M)
  _<i> := CC;
  pi := Pi(CC);
  ret := -Exp(pi*i*a2*(a1-1));
  q := Exp(2*pi*i*tau);
  B2 := a1^2 - a1 + 1/6;
  ret *:= q^(1/2*B2);
  ret *:= 1 - q^a1 * Exp(2*pi*i*a2);
  for m in [1..M] do
    ret *:= (1 - q^(m+a1)*Exp(2*pi*i*a2))*(1- q^(m-a1)*Exp(-2*pi*i*a2));
  end for;
  return ret;
end function;
procedure other_code_I_ran()
  _<x> := PolynomialRing(Rationals());
  k<beta> := NumberField(x^3 - x^2 + 5*x + 1);
  assert ClassNumber(k) eq 3;
  assert Discriminant(Integers(k)) eq -588;
  H := HilbertClassField(k);
  Q7<zeta7> := CyclotomicField(7);
  Q7plus<lambda7> := sub<Q7 | zeta7 + zeta7^(-1)>;
  k7plus := Compositum(Q7plus, k);
  assert IsIsomorphic(k7plus, H);
  Q3<zeta3> := CyclotomicField(3);
  // Denoted F in Robin's notes
  F := Q3;
  K := CompositeFields(Q3, H)[1];
  _<x> := PolynomialRing(K);
  f := x^6 - (beta^2 - 4*beta + 1)*x^5 + (-7*beta^2 + 10*beta + 5)*x^4 -
       (22*beta^2 + 17*beta + 6)*x^3 + (-7*beta^2 + 10*beta + 5)*x^2 -
       (beta^2 - 4*beta + 1)*x + 1;
  // v is the complex place of k;
  assert exists(v){pl : pl in InfinitePlaces(k) | not IsReal(pl)};
  // w is a place of K above v
  assert exists(w){pl : pl in InfinitePlaces(K) | Extends(pl, v)};
  K_over_k := RelativeField(k,K);
  // Disc(K/k) = p3^3
  // p3 is denoted frakp in Robin's notes
  p3 := Factorization(Discriminant(Integers(K_over_k)))[1][1];
  assert Norm(p3) eq 3;
  S := InfinitePlaces(k) cat [Place(p3)];
  p2 := ideal<Integers(k) | [2, beta - 1]>;
  is_isom, k7plus_to_H := IsIsomorphic(k7plus, H);
  assert is_isom;
  L := sub< K | [K | zeta3, k7plus_to_H(lambda7)]>;
  // verifying (*) is satisfied for p2
  assert IsRamified(p2);
  assert IsPrime(2*Integers(L));
  // E = kF
  E := sub< K | zeta3, beta>;
  // verifying E is Galois with Galois group S3
  assert IsNormal(E);
  assert IsIsomorphic(GaloisGroup(E),Sym(3));
  L_has_cc, cc := HasComplexConjugate(L);
  assert L_has_cc;
  // totally real subfield
  Lplus := sub<L | L.1 + cc(L.1)>;
  // K+ = kL+
  Kplus := sub<K | [K!(L.1 + cc(L.1)), beta]>;
  K_over_L := RelativeField(L,K);
  Gal_K_L, _, Gal_K_L_to_aut := AutomorphismGroup(K_over_L);
  eps := 10^(-15);
  for g in Gal_K_L do
    tau := Gal_K_L_to_aut(g);
    found := exists(tau_w){pl : pl in InfinitePlaces(K) | Extends(pl, v) and Abs(Evaluate(K_over_L.1, pl) - Evaluate((K_over_L.1)@@tau, w)) lt eps};
    if not found then
      found := exists(tau_w){pl : pl in InfinitePlaces(K) | Extends(pl, v) and Abs(Evaluate(K_over_L.1, pl) - ComplexConjugate(Evaluate((K_over_L.1)@@tau, w))) lt eps};
    end if;
    if found then break; end if;
  end for;
  K_over_Kplus := RelativeField(Kplus, K);
  K_over_E := RelativeField(E,K);
  Gplus, _, Gplus_to_aut := AutomorphismGroup(K_over_E);
  Gal_K_Kplus, _, Gal_K_Kplus_to_aut := AutomorphismGroup(K_over_Kplus);
  eta := hom<Gal_K_Kplus -> GL(1, Rationals()) | [Matrix([[Sign(Gal_K_Kplus.i)]]) : i in [1..Ngens(Gal_K_Kplus)]]>;
  // !! TODO - this depends on choice of generators, change it
  omega := hom<Gal_K_L -> GL(1,F) | [Matrix([[zeta3^(i-1)]]) : i in [1..Ngens(Gal_K_L)]]>;
  Gal_K_k, _, Gal_K_k_to_aut := AutomorphismGroup(K_over_k);
  // Verifying cyclotomic 
  is_isom, Gal_K_k_to_Z7x := IsIsomorphic(Gal_K_k, GL(1, Integers(7)));
  assert is_isom;
  chars_Z7x := [hom<GL(1,Integers(7)) -> GL(1, Q7) | Matrix([[zeta7^j]])> : j in [0..6]];
  chars_Gal_K_k := [Gal_K_k_to_Z7x * chi : chi in chars_Z7x];
  Gal_L_Q, _, Gal_L_Q_to_aut := AutomorphismGroup(L);
  images_K_k_to_L_Q := [];
  for i in [1..Ngens(Gal_K_k)] do
    assert exists(g){g : g in Gal_L_Q | (Gal_K_k_to_aut(Gal_K_k.i))(L.1) eq Gal_L_Q_to_aut(g)(L.1)};
    Append(~images_K_k_to_L_Q, g);
  end for;
  res_K_k_to_L_Q := hom<Gal_K_k -> Gal_L_Q | images_K_k_to_L_Q>;
  // verify surjective
  assert Image(res_K_k_to_L_Q) eq Gal_L_Q;
  // verify injective
  assert #Kernel(res_K_k_to_L_Q) eq 1;
  E_over_F := RelativeField(F,E);
  Gal_E_F, _, Gal_E_F_to_aut := AutomorphismGroup(E_over_F);
  images_K_L_to_E_F := [];
  for i in [1..Ngens(Gal_K_L)] do
    assert exists(g){g : g in Gal_E_F | (Gal_K_L_to_aut(Gal_K_L.i))(E.1) eq Gal_E_F_to_aut(g)(E.1)};
    Append(~images_K_L_to_E_F, g);
  end for;
  res_K_L_to_E_F := hom<Gal_K_L -> Gal_E_F | images_K_L_to_E_F>;
  assert Image(res_K_L_to_E_F) eq Gal_E_F;
  assert #Kernel(res_K_L_to_E_F) eq 1;
  chi_to_chi_Q := func<chi | res_K_k_to_L_Q^(-1) * chi>;
  omega_F := res_K_L_to_E_F^(-1) * omega;
  L_over_F := RelativeField(F,L);
  Gal_L_F, _, Gal_L_F_to_aut := AutomorphismGroup(L_over_F);
  images_L_F_to_L_Q := [];
  for i in [1..Ngens(Gal_L_F)] do
    assert exists(g){g : g in Gal_L_Q | (Gal_L_F_to_aut(Gal_L_F.i))(L.1) eq Gal_L_Q_to_aut(g)(L.1)};
    Append(~images_L_F_to_L_Q, g);
  end for;
  L_F_to_L_Q := hom<Gal_L_F -> Gal_L_Q | images_L_F_to_L_Q>;
  // some character
  chi := chars_Gal_K_k[3];
  chi_Q := chi_to_chi_Q(chi);
  chi_F :=  L_F_to_L_Q * chi_Q;
  // Denoted G is Robin's notes
  G := Gal_K_k;
  A := AbelianExtension(K_over_k);
  art_A := ArtinMap(A);
  A := NumberField(A);
  _, K_over_k_to_A := IsIsomorphic(K_over_k, A);
  idl_bd := 100;
  idls := IdealsUpTo(idl_bd,k);
  // Choosing only ideals coprime to S
  idls := [a : a in idls | not exists{p : p in Factorization(a) |
	                              Place(p[1]) in S}];
  L_S := func<s, sigma | &+[Norm(a)^(-s) : a in idls |
			  art_A(a)(K_over_k_to_A(K_over_k.1)) eq
			  K_over_k_to_A(Gal_K_k_to_aut(sigma)(K_over_k.1))]>;
  L_S_chi := func<s | &+[chi(sigma)*L_S(s, sigma) : sigma in G]>;
end procedure;

function embed_quad(tau, CC : Sign := 1)
  t := CC!Trace(tau);
  n := CC!Norm(tau);
  tau_CC := 1/2*(t+Sqrt(t^2 - 4*n));
  if Im(tau_CC)*Sign lt 0 then
    tau_CC := ComplexConjugate(tau_CC);
  end if;
  return tau_CC;
end function;

// The fixed embedding of an imaginary quadratic field F into CC:
// F.1 goes to the root of its minimal polynomial with Im > 0.
// (Unlike embed_quad, this is a field embedding: it does not
// choose a root separately for each element.)
function EmbedImagQuad(x, CC)
  F := Parent(x);
  gen_CC := embed_quad(F.1, CC);
  return &+[CC | (CC!c)*gen_CC^(j-1) : j -> c in Eltseq(x)];
end function;

// Here, a is an ideal in an imaginary quadratic field,
// we find c in Q_>0, tau in H (upper half plane) 
// such that 
// a = c (Z + Z tau)
function find_c_tau(fraka, CC)
  assert ISA(Type(fraka), RngOrdIdl);
  assert Degree(NumberField(Order(fraka))) eq 2;
  c_a := Minimum(fraka);
  // Basis for a
  B := Basis(fraka);
  M := Matrix(Integers(), [Eltseq(bb) : bb in B]);
  // finding a different basis where c_a is a basis element
  a, b := Explode(Eltseq(Solution(M, Vector([c_a,0]))));
  assert a*B[1]+b*B[2] eq c_a;
  // lifting
  g, d, minus_c := XGCD(a,b);
  assert g eq 1;
  assert a*d+b*minus_c eq 1;
  c := -minus_c;
  assert a*d-b*c eq 1;
  // the other element is then c tau
  tau := c_a^(-1)*(c*B[1]+d*B[2]);
  assert c_a*ideal<Order(fraka) | [1,tau]> eq fraka;
  // a = c_a (Z + Z tau) = c_a (Z + Z (-tau)), so we may orient tau to lie in
  // the upper half plane under the fixed embedding of F.
  tau_CC := EmbedImagQuad(tau, CC);
  if Im(tau_CC) lt 0 then tau_CC := -tau_CC; end if;
  return CC!c_a, tau_CC;
end function;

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

function StarkUnitImaginaryQuadratic(K_over_F, M, prec)
  CC := ComplexField(prec);
  frakN := Conductor(AbelianExtension(K_over_F));
  rcgN, m_rcgN := RayClassGroup(frakN);
  // For our example, W(K) = 6, W(FN) = 42
  FN := AbsoluteField(NumberField(RayClassField(frakN)));
  w := W(K_over_F) / W(FN);
  s := 1;
  for rcg_elt in rcgN do
    a := m_rcgN(rcg_elt);
    c, tau := find_c_tau(a, CC);
    s *:= TruncatedSiegel(tau, c, M);
  end for;
  return s^w;
end function;

// This is Dedekind Eta function up to precision M
function Eta(z : M := 10)
  CC<i> := Parent(z);
  pi := Pi(CC);
  eta := Exp(2*pi*i*z/24);
  for m in [1..M] do
    eta *:= 1 - Exp(2*pi*i*m*z);
  end for;
  return eta;
end function;

// This is Theta1 as defined in Stark (9) p. 207
// This is an infinite product, so M is the 
// truncation bound
function Theta1(gamma, z : M := 10)
  CC<i> := Parent(z);
  assert CC eq Parent(gamma);
  pi := Pi(CC);
  ret := -i*Exp(pi*i*z/4)*(Exp(pi*i*gamma)-Exp(-pi*i*gamma));
  for m in [1..M] do
    ret *:= 1 - Exp(2*pi*i*(m*z+gamma));
    ret *:= 1 - Exp(2*pi*i*(m*z-gamma));
    ret *:= 1 - Exp(2*pi*i*m*z);
  end for;
  return ret;
end function;

// This is the function Phi as defined in Stark (10) p. 207
function TruncatedPhi(u, v, z : M := 10)
  CC<i> := Parent(z);
  assert CC eq Parent(u) and CC eq Parent(v);
  pi := Pi(CC);
  eta := DedekindEta(z);
  // my_eta := Eta(z : M := M);
  // assert Abs(my_eta - eta) lt 10^(-Precision(CC)/4);
  ret := Exp(pi*i*u*(u*z+v))*Theta1(u*z+v, z : M := M)/eta;
  return ret;
end function;

// We try to use transformation properties to amke it more accurate
function TruncatedPhiNew(u, v, z : M := 10)
  CC<i> := Parent(z);
  pi := Pi(CC);
  n_v := Floor(v);
  if n_v ne 0 then
    return (-1)^n_v*Exp(pi*i*u*n_v)*TruncatedPhiNew(u, v - n_v, z : M := M);
  end if;
  n_u := Floor(u);
  if n_u ne 0 then
    // Phi(u+n, v, z) = (-1)^n exp(-pi i n v) Phi(u, v, z)
    return (-1)^n_u*Exp(-pi*i*v*n_u)*TruncatedPhiNew(u - n_u, v, z : M := M);
  end if;
  // Now both u and v are in [0,1)
  // Q : Should we also bring z to the fundamental domain?
  return TruncatedPhi(u,v,z : M := M);
end function;

function F(r,s,z, N : M := 10)
  return TruncatedPhi(r/N, s/N, z)^(12*N);
end function;

// following Stark original paper p.223
// Here, fraka = fraka_0 is representing the
// ray class frakc
// and frakf is the conductor
// At the moment only works for the Ray class field
// Exact data for Stark's E(C) = Phi(u, v, theta)^(12 f): returns u, v in Q
// and theta in F with Im(theta) > 0 under the fixed embedding EmbedImagQuad,
// and f = Minimum(frakf).
function StarkERCFData(fraka, frakf)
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
  mat_bf := Matrix(Rationals(), [Eltseq(bb) : bb in [mu,nu]]);
  sol := Solution(mat_bf, Vector(Rationals(),Eltseq(alpha)));
  u,v := Explode(Eltseq(sol));
  assert alpha eq u*mu + v*nu;
  f := Minimum(frakf);
  assert IsIntegral(f*u);
  assert IsIntegral(f*v);
  assert alpha/nu eq u*theta + v;
  // We need Im(theta) > 0 under the *fixed* embedding of F (the one sending
  // F.1 to the root with positive imaginary part), so that
  // Im(a + b F.1) has the sign of b. Replacing mu by -mu replaces
  // (u, theta) by (-u, -theta), so we flip according to that sign and let
  // TruncatedPhiNew deal with a negative u.
  // (Previously we flipped when u < 0 and then embedded theta with embed_quad,
  // which picks whichever root has Im > 0, i.e. silently uses the conjugate
  // embedding of F when Im(theta) < 0. That left |E| correct but made the
  // phase depend on the representative of the ray class.)
  assert Degree(F) eq 2 and BaseField(F) eq Rationals();
  // Eltseq is then in the power basis 1, F.1
  b := Eltseq(theta)[2];
  assert b ne 0;
  if b lt 0 then
    u := -u;
    theta := -theta;
  end if;
  assert alpha/nu eq u*theta + v;
  return u, v, theta, f;
end function;

function StarkERCF(fraka, frakf, CC)
  u, v, theta, f := StarkERCFData(fraka, frakf);
  theta_CC := EmbedImagQuad(theta, CC);
  assert Im(theta_CC) gt 0;
  // Truncation: the omitted factors of Theta1 are 1 + O(|q|^(M+1-u)) with
  // |q| = exp(-2 pi Im theta), and raising to the 12f-th power multiplies the
  // relative error by 12f. Choose M so the error is below 10^(-Precision(CC)).
  // (A fixed M made the result stop improving past ~20 digits whatever the
  // precision of CC.)
  digits := Precision(CC) + 5 + Ceiling(Log(10, 12*f));
  M := Ceiling(digits * Log(10.0) / (2 * Pi(RealField(20)) * Im(theta_CC))) + 2;
  ret := TruncatedPhiNew(CC!u,CC!v,theta_CC : M := M)^(12*f);
  //_<i> := CC;
  //pi := Pi(CC);
  // testing modularity properties
  // assert TruncatedPhi(CC!u,CC!v+1,theta_CC) eq -Exp(pi*i*u)*ret;
  // assert TruncatedPhi(CC!u+1,CC!v+1,theta_CC) eq -Exp(-pi*i*v)*ret;
  return ret;
end function;

function Theta(t, alpha, beta, CC : M := 10)
  assert t gt 0;
  _<i> := CC;
  pi := Pi(CC);
  s := 0;
  for m in [-M..M] do
    s +:= Exp(-pi*t*(m + alpha)^2 + 2*pi*i*m*beta);
  end for;
  return s;
end function;

procedure testTheta(t, alpha, beta, prec, M)
  CC<i> := ComplexField(prec);
  pi := Pi(CC);
  // transformation formula
  theta := Theta(t,alpha, beta, CC : M := M);
  trtheta := Exp(-2*pi*i*alpha*beta)*1/Sqrt(CC!t)*Theta(t^(-1),-beta, alpha, CC : M := M);
  eps := 10^(-1);
  assert Abs(theta - trtheta) lt eps;
end procedure;

procedure testTheta1(gamma, z, prec, M)
  CC<i> := ComplexField(prec);
  pi := Pi(CC);
  theta := Theta(-i*z, CC!1/2, gamma - 1/2, CC : M := M);
  theta1 := Theta1(gamma, z : M := M);
  eps := 1; // ? This should depend on the sizes of gamma and z
  // Jacobi triple product formula
  assert Abs(theta1 + i*Exp(pi*i*gamma)*theta) lt eps;
  // another check
  sm := &+[Exp(pi*i*z*(n+1/2)^2+2*pi*i*(n+1/2)*(gamma-1/2)) : n in [-M..M]];
  assert Abs(theta1 - sm) lt eps;
end procedure;

procedure testPhi(u, v, z, CC, M)
  _<i> := CC;
  pi := Pi(CC);
  phi := TruncatedPhi(CC!u,CC!v,z+1);
  tr_phi := TruncatedPhi(CC!u,CC!u+v,z)*Exp(pi*i/6);
  eps := 10^(-Precision(CC)/2);
  assert Abs(phi - tr_phi) lt eps;
  phi := TruncatedPhi(CC!u,CC!v,-1/z : M := M*Floor(Im(z)));
  tr_phi := TruncatedPhi(CC!v,-CC!u,z)*Exp(-pi*i/2);
  assert Abs(phi - tr_phi) lt eps;
  phi := TruncatedPhi(-CC!u, -CC!v, z);
  tr_phi := -TruncatedPhi(CC!u, CC!v, z);
  assert Abs(phi - tr_phi) lt eps;
end procedure;

function StarkE(frakc_prime, frakf, CC, J)
  return &*[StarkERCF(frakc_prime*j, frakf, CC) : j in J];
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

function AllStarks(K : prec := Precision(GetDefaultRealField()))
  frakf, coset_idls, J_idls := StarkCosetData(K);
  CC<i> := ComplexField(prec);
  starks := [StarkE(c, frakf, CC, J_idls) : c in coset_idls];
  return starks;
end function;

// Recognise z in CC as an element of the imaginary quadratic field F,
// with F embedded by EmbedImagQuad. Returns the element and the error.
function RecogniseInImagQuad(z, F : denom_bd := 10^6)
  CC := Parent(z);
  g := EmbedImagQuad(F.1, CC);
  b := Im(z)/Im(g);
  a := Re(z) - b*Re(g);
  ra := BestApproximation(Re(a), denom_bd);
  rb := BestApproximation(Re(b), denom_bd);
  x := ra + rb*F.1;
  return x, Abs(z - EmbedImagQuad(x, CC));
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
  s := AllStarks(K : prec := prec);
  CC := Parent(s[1]);
  CCX<X> := PolynomialRing(CC);
  P := &*[X - z : z in s];
  coeffs := [];
  for c in Coefficients(P) do
    x, err := RecogniseInImagQuad(c, F);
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

// Writes to filename (as JSON) the exact data needed to certify, with
// rigorous ball arithmetic (certify_stark.py), that StarkCharPoly(K) is the
// characteristic polynomial prod_c (X - E(c)) of Stark's elements:
//   "F": coefficients of the defining polynomial of F (constant term first),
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
      u, v, theta, f := StarkERCFData(c*j, frakf);
      Append(~terms, Sprintf("[%o, %o, %o, %o]", q(u), q(v), q(Eltseq(theta)[1]), q(Eltseq(theta)[2])));
    end for;
    Append(~cosets, "[" cat Join(terms, ", ") cat "]");
  end for;
  json := Sprintf("{\"F\": [%o],\n \"degree\": %o,\n \"exponent\": %o,\n \"cosets\": [\n  %o\n ],\n \"P\": [%o]\n}\n",
    Join([q(c) : c in Eltseq(DefiningPolynomial(F))], ", "), Degree(K), 12*f,
    Join(cosets, ",\n  "),
    Join([pair(c) : c in Coefficients(P)], ", "));
  Write(filename, json : Overwrite := true);
  SetColumns(cols);
end procedure;
