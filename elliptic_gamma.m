// Elliptic gamma values Gamma_{a,h}(f b^-1) of Bergeron-Charollois-Garcia
// (BCG = arXiv:2311.04110, Section 2), following Definition 5.5 of Zhang,
// arXiv:2611.33349, Section 5.2.

// The elliptic gamma function (Ruijsenaars)
//   Gamma(z, t1, t2) = prod_{j, l >= 0} (1 - e((j+1) t1 + (l+1) t2 - z))
//                                     / (1 - e(j t1 + l t2 + z)),
// e(w) = exp(2 pi i w), for Im t1, Im t2 > 0. With x = e(z), p_i = e(t_i),
//   log Gamma(z, t1, t2) = sum_{m >= 1} (x^m - (p1 p2 / x)^m)
//                                     / (m (1 - p1^m) (1 - p2^m))
// for 0 < Im z < Im(t1 + t2) (Felder-Varchenko), converging fastest for
// Im z near Im(t1 + t2)/2. We move z there with Gamma(z + 1) = Gamma(z) and
//   Gamma(z + t2, t1, t2) = theta0(z, t1) Gamma(z, t1, t2),
//   theta0(z, t) = prod_{l >= 0} (1 - e((l+1) t - z)) (1 - e(l t + z)),
// with Im t1 >= Im t2 (Gamma is symmetric in t1, t2).
function LogTheta0(z, t)
  CC := Parent(z);
  pi := Pi(RealField(CC));
  e := func<w | Exp(2*pi*CC.1*w)>;
  cut := (Precision(CC) + 5) * Log(10) / (2*pi);
  y := Im(t);
  s := CC!0;
  for l in [0..Max(0, Ceiling((cut + Im(z)) / y))] do
    s +:= Log(1 - e((l+1)*t - z));
  end for;
  for l in [0..Max(0, Ceiling((cut - Im(z)) / y))] do
    s +:= Log(1 - e(l*t + z));
  end for;
  return s;
end function;

function LogEllipticGammaDirect(z, t1, t2)
  CC := Parent(z);
  pi := Pi(RealField(CC));
  e := func<w | Exp(2*pi*CC.1*w)>;
  assert Im(t1) gt 0 and Im(t2) gt 0;
  if Im(t1) lt Im(t2) then t1, t2 := Explode([t2, t1]); end if;
  // now Im t1 >= Im t2; move Im z into [mid - Im(t2)/2, mid + Im(t2)/2]
  // by shifts of t2, each costing theta0(., t1) (theta0(., t2) would need
  // about 1/Im(t2) factors)
  mid := Im(t1 + t2)/2;
  corr := CC!0;
  while Im(z) gt mid + Im(t2)/2 do
    z -:= t2; corr +:= LogTheta0(z, t1);
  end while;
  while Im(z) lt mid - Im(t2)/2 do
    corr -:= LogTheta0(z, t1); z +:= t2;
  end while;
  x := e(z - Round(Real(z)));
  p1 := e(t1); p2 := e(t2);
  r := p1*p2/x;
  rate := Max(Abs(x), Abs(r));
  M := Ceiling((Precision(CC) + 5) * Log(10) / -Log(rate)) + 5;
  s := CC!0;
  xm := CC!1; rm := CC!1; p1m := CC!1; p2m := CC!1;
  for m in [1..M] do
    xm *:= x; rm *:= r; p1m *:= p1; p2m *:= p2;
    s +:= (xm - rm) / (m * (1 - p1m) * (1 - p2m));
  end for;
  return s + corr;
end function;

// Felder-Varchenko (Theorem 4.1): for Im tau, Im sigma > 0,
//   Gamma(z/tau, sigma/tau, -1/tau)
//     = e^(pi i Q(z; tau, sigma)) Gamma((z - tau)/sigma, -tau/sigma, -1/sigma)
//       Gamma(z, tau, sigma),
//   Q = z^3/(3 tau sigma) - (tau + sigma - 1) z^2/(2 tau sigma)
//       + (tau^2 + sigma^2 + 3 tau sigma - 3 tau - 3 sigma + 1) z/(6 tau sigma)
//       + (tau + sigma - 1)(1/tau + 1/sigma - 1)/12,
// with Gamma(z, tau, sigma) = 1/Gamma(z - tau, -tau, sigma) when Im tau < 0.
FVQ := func<z, t, s | z^3/(3*t*s) - (t+s-1)/(2*t*s)*z^2
  + (t^2+s^2+3*t*s-3*t-3*s+1)/(6*t*s)*z + (t+s-1)*(1/t+1/s-1)/12>;

// Gamma(z, t1, t2) with Im t1, Im t2 nonzero, by direct evaluation
function LogGammaAnyHalf(z, t1, t2)
  if Im(t1) lt 0 then return -LogGammaAnyHalf(z - t1, -t1, t2); end if;
  if Im(t2) lt 0 then return -LogGammaAnyHalf(z - t2, t1, -t2); end if;
  return LogEllipticGammaDirect(z, t1, t2);
end function;

// The elliptic gamma functions Gamma_{a,b}(w, x; Z^3) of BCG (2.4) for
// a, b in the dual lattice Z^3 forming a unimodular pair, x in C^3 the
// values of a linear map Z^3 -> C on the standard basis. Write
// nu(x) = (Im x2 conj x3, Im x3 conj x1, Im x1 conj x2), so that
// Im(x(u) conj x(v)) = <nu, u x v>; then x is in U_a iff <a, nu> > 0.
// For (a, b), gamma = a x b, alpha and beta in Z^3 with a(alpha) = b(beta) = 1,
// b(alpha) = a(beta) = 0, and by BCG (2.7)
//   Gamma_{a,b}(w, x) = Gamma(w/x(gamma), x(alpha)/x(gamma), x(beta)/x(gamma)),
// whose parameters have imaginary parts -<b, nu>/|x(gamma)|^2 and
// <a, nu>/|x(gamma)|^2 (since alpha x gamma = -b and beta x gamma = a). Evaluating it costs about
//   |x(a x b)|^2 / min(<a, nu>, <b, nu>).
// For a unimodular triple (a, b, c) with x in U_a, U_b, U_c, with
// (u1, u2, u3) the basis dual to (a, b, c), t = x(u1)/x(u3), s = x(u2)/x(u3),
//   log G_ab + log G_bc + log G_ca
//     = pi i det(a, b, c) Q(-w/x(u3) + t + s; t, s)  mod 2 pi i,
// which is Felder-Varchenko's identity moved by SL_3(Z) (checked
// numerically to 1e-59 on random triples). So
//   log G_ab = pi i det Q + log G_ac + log G_cb,
// and we choose c to make the lines a x c and c x b short in |x|: this is
// Euclid's algorithm in the planes ker a and ker b, and the reduction of
// the parameters under SL_3(Z).
Cross := func<u, v | [u[2]*v[3]-u[3]*v[2], u[3]*v[1]-u[1]*v[3], u[1]*v[2]-u[2]*v[1]]>;
Dot := func<u, v | &+[u[i]*v[i] : i in [1..3]]>;
NuOf := func<x | [Im(x[2]*Conjugate(x[3])), Im(x[3]*Conjugate(x[1])), Im(x[1]*Conjugate(x[2]))]>;
XOf := func<x, v | &+[v[i]*x[i] : i in [1..3]]>;
PairCost := func<a, b, x, nu | Abs(XOf(x, Cross(a, b)))^2 / Min(Dot(a, nu), Dot(b, nu))>;

function PairLogGammaDirect(a, b, w, x)
  g := Cross(a, b);
  A := Matrix(Integers(), [a, b]);
  al := Eltseq(Solution(Transpose(A), Vector(Integers(), [1, 0])));
  be := Eltseq(Solution(Transpose(A), Vector(Integers(), [0, 1])));
  xg := XOf(x, g);
  vprintf User5: "leaf: z %o, t1 %o, t2 %o\n", ChangePrecision(w/xg, 6), ChangePrecision(XOf(x, al)/xg, 6), ChangePrecision(XOf(x, be)/xg, 6);
  return LogGammaAnyHalf(w/xg, XOf(x, al)/xg, XOf(x, be)/xg);
end function;

function PairLogGamma(a, b, w, x : maxCost := 20, depth := 0)
  CC := Parent(w);
  nu := NuOf(x);
  cost := PairCost(a, b, x, nu);
  if cost le maxCost or depth ge 200 then
    return PairLogGammaDirect(a, b, w, x);
  end if;
  // c0 with det(a, b, c0) = <c0, a x b> = 1, then c = c0 + i a + j b with
  // a x c = a x c0 + j gamma and c x b = c0 x b + i gamma made short
  g := Cross(a, b);
  c0 := Eltseq(Solution(Matrix(Integers(), 3, 1, g), Vector(Integers(), [1])));
  xg := XOf(x, g);
  j := Round(-Real(XOf(x, Cross(a, c0)) * Conjugate(xg)) / Abs(xg)^2);
  i := Round(-Real(XOf(x, Cross(c0, b)) * Conjugate(xg)) / Abs(xg)^2);
  c := [c0[l] + i*a[l] + j*b[l] : l in [1..3]];
  if Dot(c, nu) lt 0 then c := [-t : t in c]; end if;
  if Dot(c, nu) le 0 or Max(PairCost(a, c, x, nu), PairCost(c, b, x, nu)) ge cost then
    return PairLogGammaDirect(a, b, w, x);
  end if;
  vprintf User3: "depth %o: cost %o -> %o, %o\n", depth, RealField(5)!cost,
    RealField(5)!PairCost(a, c, x, nu), RealField(5)!PairCost(c, b, x, nu);
  M := Matrix(Integers(), [a, b, c]);
  u := [Eltseq(Transpose(M^-1)[l]) : l in [1..3]];
  xp := [XOf(x, ul) : ul in u];
  t := xp[1]/xp[3]; s := xp[2]/xp[3];
  pi := Pi(RealField(CC));
  return pi*CC.1*Determinant(M)*FVQ(-w/xp[3] + t + s, t, s)
    + PairLogGamma(a, c, w, x : maxCost := maxCost, depth := depth + 1)
    + PairLogGamma(c, b, w, x : maxCost := maxCost, depth := depth + 1);
end function;

// log Gamma(z, t1, t2) for Im t1, Im t2 > 0: with x = (-t1, t2, 1),
// Gamma(z, t1, t2) = 1/G_{e1*, e2*}(z - t1, x), reduced as above.
function LogEllipticGamma(z, t1, t2 : maxCost := 20)
  CC := Parent(z);
  assert Im(t1) gt 0 and Im(t2) gt 0;
  // Gamma is 1-periodic in z, t1 and t2; the reduction divides z by the
  // short values x(gamma'), so start from small z
  z -:= Round(Real(z)); t1 -:= Round(Real(t1)); t2 -:= Round(Real(t2));
  return -PairLogGamma([1, 0, 0], [0, 1, 0], z - t1, [-t1, t2, CC!1] : maxCost := maxCost);
end function;

function EllipticGamma(z, t1, t2)
  return Exp(LogEllipticGamma(z, t1, t2));
end function;

// coordinates of t in k with respect to the Z-basis BL of a lattice
function Coords(t, BL)
  M := Matrix(Rationals(), [Eltseq(b) : b in BL]);
  return Vector(Rationals(), Eltseq(t)) * M^-1;
end function;

// the primitive integer vector on the rational line spanned by v
function Primitive(v)
  d := LCM([Denominator(c) : c in Eltseq(v)]);
  w := [Integers()!(d*c) : c in Eltseq(v)];
  g := GCD(w);
  return Vector(Integers(), [c div g : c in w]);
end function;

// The data of Definition 5.5 for the lattice Lat = f b^-1, the ideal a
// (coprime to 6 N(f), of odd prime norm) and the complex embedding x of k,
// given as a root xk of DefiningPolynomial(k) in CC; xR is the real root.
// Returns Gamma_{a,h}(Lat) and h.
function EllipticGammaValue(f, bb, aa, xk, xR : lambda := 0, radius := 3, maxFactors := 10^5,
  subdivide := false)
  k := NumberField(Order(f));
  CC := Parent(xk);
  Ok := Integers(k);
  Lat := f * bb^-1;
  BL := [k!t : t in Basis(Lat)];
  q := Minimum(f);
  Na := Norm(aa);
  assert IsPrime(Na) and Na gt 2 and GCD(Na, 6*Norm(f)) eq 1;
  embC := func<t | &+[Eltseq(t)[i]*xk^(i-1) : i in [1..3]]>;
  embR := func<t | &+[Eltseq(t)[i]*xR^(i-1) : i in [1..3]]>;

  // eta: the generator of the units u = 1 mod f with xR(u) > 0, 0 < xR(eta) < 1
  U, mU := UnitGroup(Ok);
  e0 := k!mU(U.2);
  n := 1;
  while true do
    found := false;
    for s in [1, -1] do
      u := s * e0^n;
      if Real(embR(u)) gt 0 and (Ok!(u - 1)) in f then found := true; eta := u; end if;
    end for;
    if found then break; end if;
    n +:= 1;
  end while;
  if Real(embR(eta)) gt 1 then eta := eta^-1; end if;

  // The admissible lambda are lambda0 + q Na l, l in Lat, with lambda0 below
  // (reduced further once a reduced basis of Lat is known).
  La := Na * aa^-1 * Lat;
  mus := [k!t : t in Basis(La) | not ((k!t / Na) in Lat)];
  assert #mus gt 0;
  nn := Integers()!((Integers(q)!Na)^-1);
  lambda0 := Na*nn*q + q*mus[1];

  Z3 := RSpace(Integers(), 3);
  apply := func<v, w | &+[v[i]*w[i] : i in [1..3]]>;
  ofc := func<v | &+[v[i]*BL[i] : i in [1..3]]>;
  pt := func<t | [Real(embR(t)), Real(embC(t)), Im(embC(t))]>;
  Me := Matrix(Integers(), [Eltseq(Coords(eta^-1*t, BL)) : t in BL]);

  // The number of factors grows with the size of lambda, so search near the
  // smallest admissible lambda: take an LLL-reduced basis RB of Lat for the
  // embedding t -> (xR(t), x(t)), and subtract from lambda0 the nearest
  // element of q Na Lat (Babai rounding).
  ptm := func<t | [Real(embR(t)), Real(embC(t)), Im(embC(t))]>;
  sc := 10^20 / Max([Abs(c) : c in &cat[ptm(t) : t in BL]]);
  _, T := LLL(Matrix(Integers(), [[Round(sc*c) : c in ptm(t)] : t in BL]));
  RB := [&+[T[i][j]*BL[j] : j in [1..3]] : i in [1..3]];
  PR := Matrix(RealField(CC), [ptm(q*Na*t) : t in RB]);
  cr := Vector(RealField(CC), ptm(lambda0)) * PR^-1;
  lambda0 -:= q*Na*&+[Round(cr[i])*RB[i] : i in [1..3]];

  // The factors of Definition 5.5 for the pair of linear forms (av, bv)
  // (vanishing on the line Q gvec) and h, as triples <z_delta, tau1, tau2>,
  // with gamma = +-gvec oriented as in Definition 5.5; also returns tau1, tau2
  // (when Im tau1 <= 0 or Im tau2 <= 0, the list is empty: the other sign is
  // the right one) and the number of factors.
  pieceData := function(av, bv, gvec, h, count)
    // alpha in ker b with a(alpha) > 0 as small as possible, and likewise
    // beta in ker a, so that the index [Lat : Z alpha + Z beta + Z gamma],
    // the number of factors, is as small as possible (it is 1 when (a, b)
    // is a basis of the forms vanishing on gamma)
    minimal := function(kv, f)
      v1, v2 := Explode(kv);
      _, u1, u2 := XGCD(apply(f, v1), apply(f, v2));
      return u1*v1 + u2*v2;
    end function;
    al := minimal(Basis(Kernel(Transpose(Matrix(Integers(), 1, 3, Eltseq(bv))))), av);
    be := minimal(Basis(Kernel(Transpose(Matrix(Integers(), 1, 3, Eltseq(av))))), bv);
    if apply(av, al) lt 0 then al := -al; end if;
    if apply(bv, be) lt 0 then be := -be; end if;
    gv := gvec;
    if Determinant(Matrix([pt(ofc(al)), pt(ofc(be)), pt(ofc(gv))])) lt 0 then gv := -gv; end if;
    xa := embC(ofc(al)); xb := embC(ofc(be)); xg := embC(ofc(gv));
    t1 := -xa/xg; t2 := xb/xg;
    nz := Abs(Determinant(Matrix(Integers(), [Eltseq(al), Eltseq(be), Eltseq(gv)])));
    if count or Im(t1) le 0 or Im(t2) le 0 then return [], t1, t2, nz; end if;
    // representatives of Lat / (Z al + Z be + Z gv) with
    // 0 <= a(d) < a(al), 0 <= b(d) < b(be)
    Q, mQ := quo<Z3 | [Z3!Eltseq(al), Z3!Eltseq(be), Z3!Eltseq(gv)]>;
    A := apply(av, al); B := apply(bv, be);
    zs := [];
    for c in Q do
      d := c @@ mQ;
      d := d - (apply(av, d) div A)*(Z3!Eltseq(al)) - (apply(bv, d) div B)*(Z3!Eltseq(be));
      Append(~zs, <embC(h + ofc(d) - ofc(al))/xg, t1, t2>);
    end for;
    return zs, t1, t2, nz;
  end function;

  // For linear forms a, b vanishing on gamma, with c = s a + t b, s, t > 0,
  // C+-(a, b) is the disjoint union of C+-(a, c) and C+-(c, b), and likewise
  // C-+, so Gamma_{a,b} = Gamma_{a,c} Gamma_{c,b} by BCG (2.4) (all three
  // pairs have the same line gamma). The forms vanishing on gamma make a
  // rank-2 lattice M; we split the cone (a, b) of M into cones (c_i, c_i+1)
  // spanned by bases of M (Hirzebruch-Jung), and each has a single factor.
  chain := function(av, bv, gvec)
    Mb := Matrix(Integers(), [Eltseq(v) : v in Basis(Kernel(Matrix(Integers(), 3, 1, Eltseq(gvec))))]);
    assert Nrows(Mb) eq 2;
    co := func<v | Eltseq(Solution(Mb, Vector(Integers(), Eltseq(v))))>;
    det := func<u, v | u[1]*v[2] - u[2]*v[1]>;
    A := co(av); B := co(bv);
    sg := Sign(det(A, B));
    assert sg ne 0;
    cs := [A];
    c := A;
    while c ne B do
      // d with det(c, d) = sg, then B = p c + q d with q = det(c, B)/sg > 0
      g, u, v := XGCD(c[1], c[2]);
      assert g eq 1;
      d := [-sg*v, sg*u];
      assert det(c, d) eq sg;
      qq := det(c, B) div sg; pp := det(B, d) div sg;
      assert qq gt 0 and pp*c[1] + qq*d[1] eq B[1] and pp*c[2] + qq*d[2] eq B[2];
      kk := -((-pp) div qq);   // ceiling of pp/qq
      c := [kk*c[1] + d[1], kk*c[2] + d[2]];
      Append(~cs, c);
    end while;
    return [Vector(Integers(), Eltseq(Vector(Integers(), cc) * Mb)) : cc in cs];
  end function;

  // the factors of Definition 5.5 for an admissible lambda
  setup := function(lambda : count := false, subdivide := true)
    assert (lambda/q - 1) in Lat;
    assert lambda in La;
    assert not (lambda/Na in Lat);
    h := lambda/q;
    // a vanishes on lambda and eta^-1 lambda; b(t) = a(eta^-1 t)
    cl := Coords(lambda, BL);
    ce := Coords(eta^-1*lambda, BL);
    Kr := Kernel(Transpose(Matrix(Rationals(), [Eltseq(cl), Eltseq(ce)])));
    assert Dimension(Kr) eq 1;
    avec := Primitive(Basis(Kr)[1]);
    // a(t) = <a, coords(t)>, b(t) = a(eta^-1 t) = <a, coords(t) Me>
    bvec := avec * Transpose(Me);
    gvec := Primitive(cl);
    for sgn in [1, -1] do
      _, t1, t2, nz := pieceData(sgn*avec, sgn*bvec, gvec, h, true);
      vprintf User2: "sign %o: tau1 %o, tau2 %o, xR(eta) %o\n", sgn, ChangePrecision(t1, 5), ChangePrecision(t2, 5), ChangePrecision(Real(embR(eta)), 5);
      if Im(t1) gt 0 and Im(t2) gt 0 then
        cs := subdivide select chain(sgn*avec, sgn*bvec, gvec) else [sgn*avec, sgn*bvec];
        res := []; nzs := 0;
        for i in [1..#cs-1] do
          zs, s1, s2, n := pieceData(cs[i], cs[i+1], gvec, h, count);
          assert Im(s1) gt 0 and Im(s2) gt 0;
          if count then Append(~res, <s1, s2>); else res cat:= zs; end if;
          nzs +:= n;
        end for;
        return res, nzs;
      end if;
    end for;
    error "no sign of a gives Im tau1, Im tau2 > 0";
  end function;

  // cost of evaluating the factors: with the SL_3(Z) reduction in
  // LogEllipticGamma, a factor costs about 1 + log(1/min(Im t1, Im t2))
  cost := func<ts | &+[1 + Log(1/Min(Im(t[1]), Im(t[2]))) : t in ts]>;

  // |Gamma_{a,h}| does not depend on h (Zhang, Equation 5.1), and neither
  // does Gamma_{a,h}, conjecturally (Conjecture 5.7(i)): use the admissible
  // lambda in the box of the given radius around lambda0 that is cheapest to
  // evaluate, unless one is given. Counting is cheap, but the number of
  // factors varies a lot (from 11 to 8349 over the classes for d_k = -135,
  // and up to 1e12 before lambda0 was reduced), so lambda with more than
  // maxFactors factors are rejected before any list is built.
  if lambda eq 0 then
    best := Infinity(); fewest := Infinity();
    for l in CartesianPower([-radius..radius], 3) do
      lam := lambda0 + q*Na*&+[l[i]*RB[i] : i in [1..3]];
      if lam/Na in Lat then continue; end if;
      ts, nz := setup(lam : count := true, subdivide := subdivide);
      fewest := Min(fewest, nz);
      if nz gt maxFactors then continue; end if;
      c := subdivide select cost(ts) else nz * cost(ts);
      vprintf User2: "lambda %o: %o pieces, %o factors, cost %o\n", lam, #ts, nz, RealField(5)!c;
      if c lt best then best := c; lambda := lam; end if;
    end for;
    error if lambda eq 0, Sprintf("no admissible lambda with at most %o factors in radius %o (fewest %o)", maxFactors, radius, fewest);
  end if;
  zs := setup(lambda : subdivide := subdivide);
  vprintf User1: "%o factors, min Im tau %o\n", #zs, RealField(5)!Min([Min(Im(t[2]), Im(t[3])) : t in zs]);
  val := CC!1;
  for i in [1..#zs] do
    z, t1, t2 := Explode(zs[i]);
    T := Cputime();
    val *:= EllipticGamma(z, t1, t2)^Na / EllipticGamma(Na*z, Na*t1, Na*t2);
    vprintf User4: "factor %o: z %o, tau1 %o, tau2 %o, %o s\n", i, ChangePrecision(z, 6), ChangePrecision(t1, 6), ChangePrecision(t2, 6), Cputime(T);
  end for;
  return val, lambda/q;
end function;

// The element t of O_k with x(t) = c, for the complex embedding x given by
// the root xk: two real equations for the three coordinates of t in an
// integral basis, solved by LLL with the equations scaled by 10^digits.
// Returns false if no lattice vector has the right shape; otherwise also
// returns |x(t) - c|, which the caller should check.
function RecogniseInOk(c, Ok, xk : digits := 0)
  CC := Parent(xk);
  if digits eq 0 then digits := Precision(CC) - 8; end if;
  S := 10^digits;
  W := Ceiling(S^(1/3));
  B := Basis(Ok);
  vs := [Evaluate(Polynomial(Eltseq(NumberField(Ok)!b)), xk) : b in B];
  rows := [];
  for i in [1..3] do
    r := [0, 0, 0, 0, Round(S*Real(vs[i])), Round(S*Im(vs[i]))];
    r[i] := 1;
    Append(~rows, r);
  end for;
  Append(~rows, [0, 0, 0, W, -Round(S*Real(c)), -Round(S*Im(c))]);
  L := LLL(Matrix(Integers(), rows));
  for i in [1..4] do
    if Abs(L[i][4]) eq W then
      sg := L[i][4] div W;
      n := [sg*L[i][j] : j in [1..3]];
      return true, NumberField(Ok)!(&+[n[j]*B[j] : j in [1..3]]),
        Abs(&+[n[j]*vs[j] : j in [1..3]] - c);
    end if;
  end for;
  return false, _, _;
end function;

// BCG's conjecture predicts that the values Gamma_a(f b^-1), b over
// Cl_k^+(f), are iota of the conjugates over k of one unit of k(f). This
// returns the polynomial P over O_k with x(P) = prod_b (X - Gamma_a(f b^-1)),
// recognised from the complex embedding alone, and the largest residual
// (false if some coefficient is not recognised). It does not need K = k(f)
// to be cyclotomic over k. The options are passed to EllipticGammaValue
// (subdivide := true for fields with a large unit eta).
function GammaCharPoly(f, aa, xk, xR : radius := 3, subdivide := false)
  Ok := Order(f);
  R, mR := RayClassGroup(f, [1]);
  bs := [1*Ok]; seen := {R!0}; p := 1;
  while #seen lt #R do
    p := NextPrime(p);
    for P in Factorization(p*Ok) do
      if GCD(Norm(P[1]), Norm(f)) eq 1 and not (P[1] @@ mR) in seen then
        Include(~seen, P[1] @@ mR); Append(~bs, P[1]);
      end if;
    end for;
  end while;
  CC := Parent(xk);
  gs := [EllipticGammaValue(f, b, aa, xk, xR : radius := radius, subdivide := subdivide) : b in bs];
  Pc := &*[PolynomialRing(CC).1 - g : g in gs];
  cs := []; worst := 0;
  for c in Coefficients(Pc) do
    ok, t, err := RecogniseInOk(c, Ok, xk);
    if not ok then return false, _, _; end if;
    Append(~cs, t); worst := Max(worst, err);
  end for;
  return true, PolynomialRing(NumberField(Ok))!cs, worst;
end function;
