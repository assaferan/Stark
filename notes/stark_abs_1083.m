// Exact (under GRH for the class groups/units) value of |L'(0,chi)|^2/|R(chi)|^2
// for the order-6 characters of K/k, d_k = -1083, K = H_k(sqrt -eta).
// Q(Phi) = R_K R_k / (R_H R_M |R(chi)|^2) is constant on the space S of
// G-equivariant maps Phi: E_K -> V0 (lemma); evaluate it at rational points.
SetColumns(0);
SetClassGroupBounds("GRH");
_<x> := PolynomialRing(Rationals());
_<g> := PolynomialRing(Rationals()); _<b> := PolynomialRing(Rationals());
t := x^3 - x^2 - 6*x - 12; etaD := (g^2 + 3*g + 4)/2;
Dp := (4*b^5 + 3*b^4 + 57*b^3 + 42*b^2 + 23*b + 3)/6;
Bp := (-7*b^5 + b^4 - 96*b^3 + 15*b^2 + 13*b + 14)/6;
k := NumberField(t);
_<y> := PolynomialRing(k);
eta := k!Evaluate(etaD, k.1);
H := OptimizedRepresentation(AbsoluteField(NumberField(HilbertClassField(k))));
M := OptimizedRepresentation(AbsoluteField(ext<k | y^2 + eta>));
okH, ekH := IsSubfield(k, H);
Krel := ext<H | Polynomial([ekH(eta), 0, 1])>;
K := OptimizedRepresentation(NumberField(MinimalPolynomial(AbsoluteField(Krel)!(Krel.1 + H.1))));
OK := Integers(K);
ok, ekK := IsSubfield(k, K); ok, eHK := IsSubfield(H, K); ok, eMK := IsSubfield(M, K);
// Galois group of K/k, generator sigma
G, _, mG := AutomorphismGroup(K);
Gk := [s : s in G | mG(s)(ekK(k.1)) eq ekK(k.1)]; assert #Gk eq 6;
sg := [s : s in Gk | Order(s) eq 6][1];
sig := mG(sg);
// units of K (GRH), action of sigma on the free part
U, mU := UnitGroup(OK); r := Ngens(U) - 1; assert r eq 8;
W := #TorsionUnitGroup(K);
coords := func<u | Eltseq((OK!u) @@ mU)[2..r+1]>;
basis := [K!mU(U.(i+1)) : i in [1..r]];
A := Matrix(Rationals(), [coords(sig(u)) : u in basis]);   // sigma(u_i) = sum_j A[i,j] u_j
// places: complex embeddings up to conjugation, and sigma's permutation
prec := 60; th := K.1;
cj := Conjugates(th : Precision := prec);
pl := [i : i in [1..18] | Im(cj[i]) gt 0]; assert #pl eq 9;
which := function(zz) // index in pl of the embedding with value zz or its conjugate
  return [j : j in [1..9] | Abs(cj[pl[j]] - zz) lt 10^-40 or Abs(ComplexConjugate(cj[pl[j]]) - zz) lt 10^-40][1];
end function;
// Phi(sigma u)_p = Phi(u)_{p o sigma}: place p o sigma has embedding value e_p(sigma(theta))
pi := [which(Conjugates(sig(th) : Precision := prec)[pl[j]]) : j in [1..9]];
assert #Set(pi) eq 9;
// the space S: Phi is an r x 9 matrix; equations A*Phi = Phi o pi, row sums 0
nv := r*9; idx := func<i, p | (i-1)*9 + p>;
eqs := [];
for i in [1..r] do
  for p in [1..9] do
    v := [Rationals() | 0 : _ in [1..nv]];
    for j in [1..r] do v[idx(j, p)] +:= A[i, j]; end for;
    v[idx(i, pi[p])] -:= 1;
    Append(~eqs, v);
  end for;
  v := [Rationals() | 0 : _ in [1..nv]]; for p in [1..9] do v[idx(i, p)] := 1; end for; Append(~eqs, v);
end for;
Ssp := NullSpace(Transpose(Matrix(Rationals(), eqs)));
printf "dim S = %o\n", Dimension(Ssp);
toPhi := func<v | Matrix(Rationals(), r, 9, Eltseq(v))>;
// subfields: J-orbits on places, local degrees, unit lattices in E-coordinates
orbitsOf := function(J)
  orb := []; seen := {};
  for p in [1..9] do
    if p in seen then continue; end if;
    o := {p}; ch := true;
    while ch do ch := false;
      for q in o do for s in J do
        img := which(Conjugates(mG(s)(th) : Precision := prec)[pl[q]]);
        if not img in o then Include(~o, img); ch := true; end if;
      end for; end for;
    end while;
    Append(~orb, o); seen join:= o;
  end for;
  return orb;
end function;
subdata := [* *];
for F in [* <k, ekK, 6>, <M, eMK, 3>, <H, eHK, 2> *] do
  FF, e, ordJ := Explode(F);
  J := [s : s in Gk | forall{c : c in Basis(Integers(FF)) | mG(s)(e(FF!c)) eq e(FF!c)}];
  assert #J eq ordJ;
  UF, mUF := UnitGroup(Integers(FF));
  vF := [coords(e(FF!mUF(UF.i))) : i in [2..Ngens(UF)]];
  orb := orbitsOf(J);
  locdeg := [#J div #o : o in orb];   // |D| = |J|/|orbit|; 2 = real place of F
  Append(~subdata, <FF, vF, orb, locdeg, #ClassGroup(Integers(FF)), #TorsionUnitGroup(FF)>);
end for;
RF := function(Phi, sd)
  _, vF, orb, ld := Explode(sd);
  n := #vF; if n eq 0 then return 1; end if;
  rows := [[ (&+[vF[i][j]*Phi[j, Rep(orb[o])] : j in [1..r]]) / ld[o] : o in [1..n]] : i in [1..n]];
  return Abs(Determinant(Matrix(rows)));
end function;
RK := func<Phi | Abs(Determinant(Submatrix(Phi, 1, 1, r, r)))>;
// eps0 from DTvW's g, its coordinates; w = a place above the complex place of k
beta := Roots(Polynomial([Evaluate(etaD, ekK(k.1)), 0, 1]))[1][1];
DK := Evaluate(Dp, beta);
gK := Polynomial([-DK, Evaluate(Bp, -beta)*DK, -Evaluate(Bp, beta), 1]);
eps := Roots(gK)[1][1];
ce := Vector(Rationals(), coords(eps));
orbG := orbitsOf(Gk); wset := [o : o in orbG | #o eq 6][1];   // places above the complex place of k
lg := Matrix(RealField(prec), [[ (2*Log(Abs(Conjugates(u : Precision := prec)[pl[p]]))) : p in [1..9]] : u in basis]);
// the sign of R_{chi^3}(lambda) at w, to compare with the sign of L'(0,chi^3) = (h_M R_M/w_M)/(h_k R_k/w_k) > 0
Rchi3at := func<p | -(&+[ (-1)^j * (&+[ (ce*A^j)[i]*lg[i, p] : i in [1..r]]) : j in [0..5]])/W>;
// DTvW's distinguished place: where eps_0 takes their printed value z (6 digits), up to conjugation.
// Moving w by sigma^2 keeps the sign of R_{chi^3} but multiplies R_chi by a cube root of unity,
// so the phase statement needs this place, not just any w with R_{chi^3} > 0.
zD := ComplexField(prec)!(0.176504 + 0.0380955*ComplexField(prec).1);
epsv := Conjugates(eps : Precision := prec);
wD := [p : p in wset | Min(Abs(epsv[pl[p]] - zD), Abs(ComplexConjugate(epsv[pl[p]]) - zD)) lt 10^-5];
assert #wD eq 1;
w := wD[1];
printf "DTvW's place w: R_chi3(lambda) > 0 there: %o (places with R_chi3 > 0: %o of 6)\n", Rchi3at(w) gt 0, #[p : p in wset | Rchi3at(p) gt 0];
assert Rchi3at(w) gt 0;
C6<z> := CyclotomicField(6);
Rchi := function(Phi)
  s := C6!0; v := ce;
  for j in [0..5] do   // v = coordinates of sigma^j(eps)
    s +:= z^j * (&+[v[i]*Phi[i, w] : i in [1..r]]);
    v := v*A;
  end for;
  return -s/W;
end function;
// N_{K/k}(eps) = 1 and eps sigma^3(eps) = 1: both sides vanish for the trivial character and chi^{+-2}
orbe := [eps]; for j in [1..5] do Append(~orbe, sig(orbe[#orbe])); end for;
assert eps*orbe[4] eq 1 and &*orbe eq 1;
Rchi3 := function(Phi)
  s := 0; v := ce;
  for j in [0..5] do s +:= (-1)^j * (&+[v[i]*Phi[i, w] : i in [1..r]]); v := v*A; end for;
  return -s/W;
end function;
// a random rational point of S^o: all factors nonzero (about 5% of draws are not)
RandomPoint := function()
  repeat
    Phi := toPhi(&+[Random([-5..5]) * Ssp.i : i in [1..Dimension(Ssp)]]);
    fs := [RK(Phi), RF(Phi, subdata[1]), RF(Phi, subdata[2]), RF(Phi, subdata[3]), Norm(Rchi(Phi)), Rchi3(Phi)];
  until not 0 in fs;
  return Phi;
end function;
// order 6:  O = {chi, chi^5}, (K, k) with +1, (H, M) with -1
Q := func<Phi | RK(Phi)*RF(Phi, subdata[1]) / (RF(Phi, subdata[3])*RF(Phi, subdata[2])*Norm(Rchi(Phi)))>;
// order 2:  O = {chi^3}, M with +1, k with -1
Q3 := func<Phi | RF(Phi, subdata[2]) / (RF(Phi, subdata[1])*Abs(Rchi3(Phi)))>;
Qs := {Q(RandomPoint()) : trial in [1..5]}; Q3s := {Q3(RandomPoint()) : trial in [1..5]};
printf "Q at five random points of S^o: %o; Q3: %o\n", Qs, Q3s;
assert #Qs eq 1 and #Q3s eq 1;
Q0 := Rep(Qs); Q30 := Rep(Q3s);
hK := #ClassGroup(OK);
hk := subdata[1][5]; hM := subdata[2][5]; hH := subdata[3][5];
wk := subdata[1][6]; wM := subdata[2][6]; wH := subdata[3][6];
printf "h: K %o, k %o, M %o, H %o; w: K %o, k %o, M %o, H %o\n", hK, hk, hM, hH, W, wk, wM, wH;
printf "|L'(0,chi)|^2 / |R(chi)|^2 = %o (exact)\n", (hK*hk*wH*wM)/(hH*hM*W*wk) * Q0;
printf "L'(0,chi^3) / R(chi^3) = %o (exact, with its sign, at DTvW's place w)\n", (hM*wk)/(hk*wM) * Q30;
// the true log map lies in S: this certifies the permutation pi of the places
res := Max([Abs(c) : c in Eltseq(Matrix(RealField(prec), A)*lg - Matrix(RealField(prec), [[lg[i, pi[p]] : p in [1..9]] : i in [1..r]]))]);
printf "true log map: equation residual %o\n", res;
assert res lt 10^-40;
assert (hK*hk*wH*wM)/(hH*hM*W*wk) * Q0 eq 1 and (hM*wk)/(hk*wM) * Q30 eq 1;
quit;
