SetColumns(0);
SetClassGroupBounds("GRH");
_<x> := PolynomialRing(Rationals());
_<g> := PolynomialRing(Rationals()); _<b> := PolynomialRing(Rationals());
procedure Exact(~fails, ~tally, num, dk, t, etaD, Dp, Bp, zre, zim)
if not IsIrreducible(t) then printf "#%o: t reducible\n", num; Append(~fails, num); return; end if;
k := NumberField(t);
if Discriminant(Integers(k)) ne dk then printf "#%o: disc mismatch\n", num; Append(~fails, num); return; end if;
if not IsUnit(Integers(k)!Evaluate(etaD, k.1)) then printf "#%o: eta not a unit\n", num; Append(~fails, num); return; end if;
T0 := Cputime();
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
rts := Roots(gK);
if #rts eq 0 then printf "#%o (d_k = %o): g has no root in K\n", num, dk; Append(~fails, num); return; end if;
eps := rts[1][1];
if not IsUnit(OK!eps) then printf "#%o: root of g not a unit\n", num; Append(~fails, num); return; end if;
ce := Vector(Rationals(), coords(eps));
orbG := orbitsOf(Gk); wset := [o : o in orbG | #o eq 6][1];   // places above the complex place of k
lg := Matrix(RealField(prec), [[ (2*Log(Abs(Conjugates(u : Precision := prec)[pl[p]]))) : p in [1..9]] : u in basis]);
// the sign of R_{chi^3}(lambda) at w, to compare with the sign of L'(0,chi^3) = (h_M R_M/w_M)/(h_k R_k/w_k) > 0
Rchi3at := func<p | -(&+[ (-1)^j * (&+[ (ce*A^j)[i]*lg[i, p] : i in [1..r]]) : j in [0..5]])/W>;
// w is DTvW's distinguished place: where eps_0 takes their printed value z (6 digits), up to
// conjugation. The sign condition R_{chi^3} > 0 alone fixes w only up to sigma^2, which multiplies
// R_chi by a cube root of unity; here it is checked at DTvW's place.
CCp := ComplexField(prec); zD := CCp!zre + CCp!zim*CCp.1;
epsv := Conjugates(eps : Precision := prec);
wD := [p : p in wset | Min(Abs(epsv[pl[p]] - zD), Abs(ComplexConjugate(epsv[pl[p]]) - zD)) lt 10^-4*Abs(zD)];
if #wD eq 1 then
  w := wD[1]; chi3sign := Rchi3at(w) gt 0 select "true" else "FALSE";
else
  // DTvW's printed z for entry 57 matches none of the six values of eps_0 (a root of their own g)
  printf "#%o: %o places match DTvW's printed z; using a place with R_chi3 > 0 instead\n", num, #wD;
  w := [p : p in wset | Rchi3at(p) gt 0][1]; chi3sign := "no matching place";
end if;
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
if eps*orbe[4] ne 1 or &*orbe ne 1 then printf "#%o: N(eps) or eps sigma^3(eps) is not 1\n", num; Append(~fails, num); return; end if;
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
if #Qs ne 1 or #Q3s ne 1 then printf "#%o: Q NOT CONSTANT %o %o\n", num, Qs, Q3s; Append(~fails, num); return; end if;
Q0 := Rep(Qs); Q30 := Rep(Q3s);
hK := #ClassGroup(OK);
hk := subdata[1][5]; hM := subdata[2][5]; hH := subdata[3][5];
wk := subdata[1][6]; wM := subdata[2][6]; wH := subdata[3][6];
res := Max([Abs(c) : c in Eltseq(Matrix(RealField(prec), A)*lg - Matrix(RealField(prec), [[lg[i, pi[p]] : p in [1..9]] : i in [1..r]]))]);
ratio6 := (hK*hk*wH*wM)/(hH*hM*W*wk) * Q0; ratio3 := (hM*wk)/(hk*wM) * Q30;
printf "#%o d_k=%o dimS=%o hK=%o hM=%o | ratio6 = %o, ratio3 = %o, R_chi3 > 0 at DTvW place: %o | resid %o | %o s\n", num, dk, Dimension(Ssp), hK, hM, ratio6, ratio3, chi3sign, RealField(4)!res, Cputime(T0);
// a failed check is reported and counted, and the run continues; see the summary at the end
if Dimension(Ssp) ne 12 or ratio6 ne 1 or ratio3 ne 1 or res ge 10^-40 or chi3sign eq "FALSE" or (num eq 57) ne (chi3sign eq "no matching place") or hk ne 3 or hH ne 1 then
  printf "#%o: CHECK FAILED\n", num; Append(~fails, num); return;
end if;
Append(~tally, <hK, hM>);
end procedure;
// Entries 34/35, 44/45 and 47/48 are numbered the other way round in
// table_hilbert_cyclotomic.m and certify_table.m (for example, there 34 is
// x^3 - x^2 - 2*x - 20). One of the two numberings disagrees with DTvW's
// table; check it against the paper before citing these entries by number.
// Entry 57's z, -13.444 - 11. i, is as printed in the paper (checked on the
// rendered page) and matches no place; the check above requires that entry 57,
// and only entry 57, falls back to a place with R_chi3 > 0.
fails := []; tally := [];
Exact(~fails, ~tally, 1, -588, x^3 - x^2 + 5*x + 1, -g, 3*b^5 - 5*b^4 + 2*b^3 + 4*b^2 + b, -13*b^5 + 17*b^4 + 2*b^3 - 28*b^2 + b - 8, -0.0047943, 0.000868081);
Exact(~fails, ~tally, 2, -648, x^3 - 3*x - 10, (g^2 - g - 4)/2, (b^5 - b^4 - 2*b^3 + 2*b^2 + 7*b - 3)/4, (2*b^5 + b^4 - 6*b^3 + 8*b + 3)/2, -0.0743044, -0.411254);
Exact(~fails, ~tally, 3, -676, x^3 - x^2 - 4*x + 12, (-g^2 - g + 4)/2, -30*b^5 + 18*b^4 + 18*b^3 - 144*b^2 - 17, 2*b^5 - 10*b^4 + 18*b^3 - 16*b^2 - 3, 0.0138158, -0.1118277);
Exact(~fails, ~tally, 4, -891, x^3 + 6*x - 1, g, 2*b^5 + 7*b^4 + 11*b^3 + 8*b^2 + 3*b + 2, (-b^5 - b^4 + b^3 + 5*b^2 + 3*b - 1)/2, 0.0101587, -0.158227);
Exact(~fails, ~tally, 5, -931, x^3 - x^2 + 5*x - 6, g - 1, (b^5 + b^4 + b^2 + 5*b)/2, (-b^5 + 3*b^3 + b^2 - 6*b + 1)/2, 0.352044, -0.311576);
Exact(~fails, ~tally, 6, -980, x^3 - x^2 + 5*x - 13, -g + 2, 4*b^5 - 5*b^4 - 2*b^3 - 40*b^2 - 2*b - 4, 4*b^5 + 17*b^4 + 30*b^3 + 40*b^2 - 2*b + 4, -0.39494, 0.0609113);
Exact(~fails, ~tally, 7, -1083, x^3 - x^2 - 6*x - 12, (g^2 + 3*g + 4)/2, (4*b^5 + 3*b^4 + 57*b^3 + 42*b^2 + 23*b + 3)/6, (-7*b^5 + b^4 - 96*b^3 + 15*b^2 + 13*b + 14)/6, 0.176504, 0.0380955);
Exact(~fails, ~tally, 8, -1176, x^3 - x^2 - 2*x - 6, g^2 - 3*g + 1, (4*b^5 + 56*b^4 + 151*b^3 + 287*b^2 + b)/7, (-5*b^5 - 11*b^4 - 26*b^3 + 10*b^2 - 31*b - 29)/28, -0.0836886, -0.0543439);
Exact(~fails, ~tally, 9, -1228, x^3-x^2+x-7, g-2, 323*b^5+715*b^4-210*b^3-1064*b^2-23*b-120, 243*b^5+513*b^4-242*b^3-880*b^2-23*b-96, -0.000029021, 0.000160199);
Exact(~fails, ~tally, 10, -1228, x^3-x^2+7*x-1, g, 49*b^5-121*b^4+174*b^3-66*b^2+25*b-8, 97*b^5-227*b^4+318*b^3-94*b^2+41*b-8, 0.000321311, -0.0000551564);
Exact(~fails, ~tally, 11, -1228, x^3+4*x-6, g-1, 3507*b^5-11255*b^4+12900*b^3-4190*b^2+1677*b-360, 19*b^5-77*b^4+116*b^3-66*b^2+13*b-8, 0.00010298, 0.000713224);
Exact(~fails, ~tally, 12, -1323, x^3-7, -g+2, (b^5+b^4+3*b^3+5*b^2+5*b-1)/2, b^5+b^4+3*b^3+6*b^2+4*b+1, -0.5978, -1.10908);
Exact(~fails, ~tally, 13, -1356, x^3-x^2+x+21, (g^2+g-3)/3, 3*b^5+9*b^4+8*b^3-6*b^2-3*b, 3*b^5+3*b^4-8*b^3-26*b^2-3*b, 10.4065, 16.4696);
Exact(~fails, ~tally, 14, -1356, x^3-x^2+11*x+1, -g, (3*b^5+2*b^4-8*b^3-22*b^2-b)/2, (-b^5-2*b^4+6*b^2+3*b)/2, -0.198335, -0.368121);
Exact(~fails, ~tally, 15, -1356, x^3-x^2+3*x-15, (-g^2+2*g+1)/2, (123*b^5-245*b^4+556*b^3+70*b^2+41*b)/5, (27*b^5-55*b^4+124*b^3+10*b^2+9*b)/5, 0.175522, -0.0940394);
Exact(~fails, ~tally, 16, -1620, x^3-3*x-8, -2*g+5, (-b^5-2*b^4-10*b^3-10*b^2-9*b-4)/4, (-b^5+2*b^4-2*b^3+26*b^2+31*b+4)/4, -0.260757, -0.234339);
Exact(~fails, ~tally, 17, -1836, x^3-6*x-10, g-3, 29*b^5+51*b^4-178*b^3-340*b^2-13*b-16, 6413*b^5+14521*b^4-25298*b^3-59156*b^2-1197*b-2792, 1.23445e-6, 6.83889e-6);
Exact(~fails, ~tally, 18, -1836, x^3+6*x-6, -g+1, 35*b^5+131*b^4+230*b^3+224*b^2+29*b+24, -141*b^5-343*b^4-602*b^3-328*b^2-67*b-32, 0.000145558, -0.000124248);
Exact(~fails, ~tally, 19, -1960, x^3-x^2+5*x+15, g^2+g-1, (17*b^5+61*b^4-138*b^3-1082*b^2-1289*b-33)/116, (-8*b^5-7*b^4+82*b^3+108*b^2-666*b+19)/58, -0.0772755, 0.128167);
Exact(~fails, ~tally, 20, -2028, x^3-26, -g+3, b^5+b^4+4*b^3-2*b^2-5*b, b^5-5*b^4-12*b^3-30*b^2-5*b, -87.5183, 67.3119);
Exact(~fails, ~tally, 21, -2075, x^3-10*x-15, g^2-14, (39*b^5+115*b^4-507*b^3-1485*b^2+279*b+5)/30, (13*b^5+33*b^4-159*b^3-384*b^2+188*b-27)/15, -5.97993, 12.5444);
Exact(~fails, ~tally, 22, -2075, x^3-x^2+7*x-8, g-1, 891*b^5-512*b^4-2907*b^3+5651*b^2-368*b+692, (-9*b^5+25*b^4-23*b^3-7*b^2+7*b-1)/2, 0.0335624, -0.0240994);
Exact(~fails, ~tally, 23, -2075, x^3-x^2-3*x-8, -g+3, (5*b^5+9*b^4+23*b^3+23*b^2-7*b+1)/2, -b^3-b^2-3*b+1, 1.97387, 2.88244);
Exact(~fails, ~tally, 24, -2188, x^3-x^2+3*x+17, g+2, (b^5-6*b^4-4*b^3-30*b^2+5*b)/2, (-3*b^5+6*b^4+4*b^3+46*b^2+9*b)/2, -0.070029, -0.184207);
Exact(~fails, ~tally, 25, -2188, x^3-8*x-20, (g^2-2*g-6)/2, b^5+b^4-8*b^3+16*b^2+b, (35*b^5-71*b^4+72*b^3+72*b^2+19*b+8)/3, -58.7501, -9.90888);
Exact(~fails, ~tally, 26, -2188, x^3-x^2+7*x-19, g-2, (53*b^5+80*b^4-186*b^3-430*b^2-17*b-30)/2, (b^5-10*b^3-18*b^2-5*b-2)/2, -0.389841, -0.118699);
Exact(~fails, ~tally, 27, -2303, x^3-x^2-2*x-27, (-g^2+2*g+6)/3, 106619*b^5+121805*b^4+301012*b^3-392875*b^2+14964*b-20205, -85*b^5-405*b^4-852*b^3-1073*b^2-48*b-55, -0.0608005, -0.0214484);
Exact(~fails, ~tally, 28, -2548, x^3-x^2+12*x+8, -g^2+g+1, (21*b^5+337*b^4+482*b^3+4442*b^2+61*b+17)/8, (-7*b^5-b^4-102*b^3+38*b^2-111*b-1)/8, 0.0427048, -0.0967754);
Exact(~fails, ~tally, 29, -2695, x^3+7*x-7, -g+1, 1093*b^5-3591*b^4+6431*b^3-5342*b^2+654*b-512, -83*b^5+875*b^4-1589*b^3+2346*b^2-166*b+232, -0.0000623593, 4.05409e-6);
Exact(~fails, ~tally, 30, -2700, x^3-20, (-g^2+2*g+2)/2, (12377*b^5-38581*b^4+78638*b^3-15456*b^2+2399*b-440)/7, (1033*b^5-47*b^4-2674*b^3+16968*b^2-b+528)/7, -1.45443, 0.991771);
Exact(~fails, ~tally, 31, -2835, x^3-12*x-19, 2*g^2+8*g+9, (49*b^5-3*b^4+3668*b^3-228*b^2-377*b-213)/24, (11*b^5+6*b^4+826*b^3+450*b^2+107*b+16)/4, 3.14912, -2.05322);
Exact(~fails, ~tally, 32, -2888, x^3-x^2+13*x+7, -2*g-1, (3*b^5+b^4-26*b^3-62*b^2+59*b+1)/8, (-b^5-3*b^4-6*b^3-14*b^2-53*b-11)/16, 0.0110234, -0.0367296);
Exact(~fails, ~tally, 33, -2891, x^3-x^2+5*x+8, -g-1, 808*b^5-1521*b^4-899*b^3+3412*b^2-97*b+342, (-17*b^5+19*b^4+61*b^3-115*b^2+7*b-13)/2, 0.0316372, 0.0189916);
Exact(~fails, ~tally, 34, -2891, x^3-x^2-9*x+36, (-2*g^2-10*g-9)/3, (3*b^5+7*b^4-108*b^3-36*b^2+1257*b+125)/144, (b^4-36*b^2+72*b+131)/72, 0.267743, -0.459433);
Exact(~fails, ~tally, 35, -2891, x^3-x^2-2*x-20, (-g^2+g+8)/2, (2*b^5+b^4+19*b^3+2*b^2+59*b-3)/10, (b^4+5*b^3+12*b^2+20*b-3)/5, -0.0517534, 0.00584932);
Exact(~fails, ~tally, 36, -3020, x^3+8*x-6, -2*g^2+1, (b^5-209*b^4-188*b^3-3776*b^2-41*b-15)/4, (-5*b^5-141*b^4-228*b^3-2448*b^2-115*b-3)/12, -0.0234304, 0.0189654);
Exact(~fails, ~tally, 37, -3020, x^3-x^2+9*x+1, -g, 592047*b^5+2543633*b^4+4421412*b^3+3179840*b^2+477599*b+318032, 1871*b^5-333*b^4-8412*b^3-16152*b^2-945*b-1768, -1.60005e-6, -9.92933e-6);
Exact(~fails, ~tally, 38, -3020, x^3-x^2-x+11, -g-2, 69*b^5+113*b^4-318*b^3-598*b^2-23*b-40, -3339*b^5-6453*b^4+11570*b^3+24934*b^2+761*b+1640, 6.83648e-6, -8.57399e-6);
Exact(~fails, ~tally, 39, -3299, x^3-x^2+9*x-8, -g+1, b^5+b^4-3*b^3+9*b^2+b, (b^5-b^4+3*b^2+b-4)/2, 0.285571, 0.104771);
Exact(~fails, ~tally, 40, -3299, x^3+2*x-11, -g+2, (b^5+7*b^4+12*b^3+23*b^2+5*b)/2, b^4+2*b^3+5*b^2+3*b, -0.272189, 0.0798091);
Exact(~fails, ~tally, 41, -3299, x^3-16*x-27, 3*g-14, (b^5+b^4-37*b^3-19*b^2+349*b+7)/18, (b^5+b^4-25*b^3-22*b^2+64*b+13)/9, 11.2719, 10.9291);
Exact(~fails, ~tally, 42, -3299, x^3-x^2+3*x+10, 2*g+3, (157*b^5+97*b^4+786*b^3-1326*b^2+33*b-23)/4, (11*b^5-61*b^4-64*b^3-568*b^2+33*b-7)/8, -0.0285274, 0.0278932);
Exact(~fails, ~tally, 43, -3332, x^3-x^2+12*x-20, (-g^2-g+4)/2, 122*b^5-654*b^4+854*b^3-5872*b^2+4*b-81, 90*b^5+678*b^4+950*b^3+5584*b^2+36*b+77, 2.68222, -2.15098);
Exact(~fails, ~tally, 44, -3564, x^3-12*x-28, (g^2+4*g+6)/2, 997*b^5+545*b^4+20422*b^3+11606*b^2-7799*b+4968, (-10337*b^5-463*b^4-214558*b^3-10994*b^2+22027*b-27880)/3, -14.58, 9.27875);
Exact(~fails, ~tally, 45, -3564, x^3+6*x-10, -g^2-g+3, (279*b^5-997*b^4+3168*b^3-9770*b^2-3*b-88)/3, (183*b^5-599*b^4+2064*b^3-5830*b^2-3*b-56)/3, -0.00013479, -0.000164733);
Exact(~fails, ~tally, 46, -3675, x^3-35, (-g^2+10*g-22)/3, (5*b^5+b^4-125*b^3+67*b^2+1305*b-84)/115, (22*b^5-3*b^4-481*b^3+144*b^2+5627*b+367)/230, -0.0702182, -0.33894);
Exact(~fails, ~tally, 47, -3724, x^3-x^2-9*x+29, g^2+2*g-6, (6*b^5+9*b^4-104*b^3+454*b^2-202*b-3)/20, (-6*b^5-9*b^4+64*b^3-294*b^2-198*b+3)/20, -0.10545, -0.0863725);
Exact(~fails, ~tally, 48, -3724, x^3-x^2-9*x-13, g-4, 1945*b^5-4737*b^4-9952*b^3+24678*b^2-325*b+792, 1993*b^5-4155*b^4-13488*b^3+29210*b^2-437*b+936, 0.0000108752, 4.40822e-6);
Exact(~fails, ~tally, 49, -3807, x^3+15*x-8, -4*g^2-38*g+21, (51*b^5+85*b^4+10596*b^3+17660*b^2+1472553*b+126655)/126960, (-1131*b^5+29*b^4-206976*b^3+424*b^2-31694493*b-74413)/126960, -0.0234281, -0.0731308);
Exact(~fails, ~tally, 50, -3896, x^3-x^2+8*x+20, (-g^2-9*g-12)/2, (6194*b^5+9835*b^4-145377*b^3-738805*b^2+583*b-1905)/125, (-b^5-19*b^4-142*b^3-498*b^2-707*b+67)/100, 0.210551, 0.035425);
Exact(~fails, ~tally, 51, -3896, x^3-x^2+16*x-8, 2*g-1, (11*b^4+42*b^3+74*b^2-26*b-1)/4, (-b^5+6*b^3+18*b^2-33*b-14)/8, -0.00743299, 0.0275978);
Exact(~fails, ~tally, 52, -3896, x^3-x^2+9*x+19, 2*g+3, (b^5-b^4+14*b^3+6*b^2+125*b+7)/16, (2*b^5-b^4+16*b^3-18*b^2+118*b-17)/8, 0.0332829, -0.0147042);
Exact(~fails, ~tally, 53, -3896, x^3+2*x-24, -8*g^2-g+59, (-401212*b^5-2094945*b^4-47399709*b^3-2111361*b^2-476399*b-729)/4053, (-6013*b^5-23837*b^4-712278*b^3+646506*b^2-4849943*b-94939)/48636, -0.00262036, 0.00578187);
Exact(~fails, ~tally, 54, -4027, x^3-8*x-15, 2*g-7, (213853*b^5+635185*b^4-2646454*b^3-8135262*b^2-23031*b-70679)/4, (135*b^5+491*b^4-1080*b^3-4144*b^2+29*b-39)/8, 0.00110391, -0.00165645);
Exact(~fails, ~tally, 55, -4027, x^3-x^2-7*x-12, g^2-4*g+1, (3*b^5+b^4+27*b^3+45*b^2+195*b+20)/27, (2*b^5+7*b^4+9*b^3+72*b^2+229*b+113)/54, 0.205885, 0.230289);
Exact(~fails, ~tally, 56, -4107, x^3-37, -3*g+10, (b^5+b^4+59*b^3+77*b^2+769*b+31)/54, (79*b^5-11*b^4+953*b^3-3178*b^2-440*b+1)/27, 0.0002274, -0.000121957);
Exact(~fails, ~tally, 57, -4300, x^3-x^2+7*x-13, g^2-g-1, 5698979*b^5+16510459*b^4-52397634*b^3-171972644*b^2-562967*b-1847448, (9461783*b^5+20394909*b^4-129278970*b^3-353327668*b^2-1388235*b-3794112)/13, -13.444, -11.);
Exact(~fails, ~tally, 58, -4300, x^3-x^2-13*x+27, g+4, 778613*b^5+782511*b^4+5271514*b^3+3589386*b^2+123037*b+83640, 540485*b^5+880661*b^4+3761578*b^3+4704630*b^2+87789*b+109704, 4.74315e-8, -4.02226e-8);
printf "%o of 58 fields pass every check; failures: %o\n", #tally, fails;
printf "(h_K, h_M): %o\n", {* t : t in tally *};
assert #tally eq 58 and #fails eq 0;
quit;
