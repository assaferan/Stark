// d_k = -448, K = k(zeta5): the Stark unit u of E/k2 (k2 = Q(sqrt 2)) inside K, and theta with eps = u^theta
load "k_zeta5.m";
B1:=func<c | &+[ a*c(a) : a in [1..Conductor(c)-1] ]/Conductor(c)>;
D40:=DirichletGroup(40, CyclotomicField(4));
chiQpsi:=D40!chiQ * D40!KroneckerCharacter(8);
v1:=-B1(chiQ); v2:=-B1(chiQpsi);
printf "L(0,chiQ) = %o, L(0,chiQ psi) = %o, product/2 = %o, times W_K/2: %o\n", v1, v2, v1*v2/2, 5*v1*v2/2;
CC:=ComplexField(30);
emb4:=func<y | CC!Evaluate(PolynomialRing(Rationals())!Eltseq(y), CC.1)>;  // zeta_4 -> i
Lp2:=LS/emb4(v1*v2);
printf "L'(0,chi') = L'_S(0,chi)/(L(0,chiQ)L(0,chiQ psi)) = %o\n", Lp2;
// Gal(K/k2) and chi'
r2:=[r[1] : r in Roots(x^2-2, Kopt)][1];
G8:=[s : s in Aut | s(r2) eq r2]; assert #G8 eq 8;
kk:=Kopt!kgen;
tau:=func<s | s(kk) eq kk select 0 else 1>;
apow:=func<s | [a : a in [1..4] | s(z) eq z^a][1]>;
chip:=func<s | chiQ(apow(s))*(-1)^tau(s)>;
kerc:=[s : s in G8 | chip(s) eq 1];
printf "#ker chi' = %o\n", #kerc;
s0:=[s : s in kerc | s(Kopt.1) ne Kopt.1][1];
E:=FixedField(Kopt, [s0]); E:=OptimizedRepresentation(E);
printf "E: degree %o, signature %o, disc %o\n", Degree(E), Signature(E), Factorization(Discriminant(MaximalOrder(E)));
OE:=MaximalOrder(E); UE,mUE:=UnitGroup(OE : GRH:=true); WE:=#TorsionSubgroup(UE);
printf "W_E = %o\n", WE;
fl,iE:=IsSubfield(E,Kopt); assert fl;
// work with u inside K: gens of O_E^x mapped to K
gE:=[iE(E!mUE(UE.j)) : j in [2..Ngens(UE)]];
gal:=[s : s in G8];   // restriction to E: classes mod <s0>
// a real place w of E over infty2, realized at a complex place of K? E's real places come from K's
// embeddings i where iota_i(E) is real. Choose i0' with iota real on E and on k2 equal to the image of infty2.
r2c:=conj(r2);
cE:=[conj(y) : y in gE];
realE:=[i : i in [1..16] | forall{c : c in cE | Abs(Im(c[i])) lt 10^-20}];
printf "embeddings of K real on E: %o, sqrt2 there: %o\n", realE, [RealField(8)!Re(r2c[i]) : i in realE];
// infty2 = the real place of k2 that becomes complex in k: k2's place under i0
s2:=Sign(Re(r2c[i0])); w0:=[i : i in realE | Sign(Re(r2c[i])) eq s2][1];
printf "w0 = %o\n", w0;
// predicted log|sigma u|_w0 = -Re(conj(chi'(sigma)) L'), for sigma in G8 (well defined on G8/<s0>)
cq:=func<s | CC!emb4(CyclotomicField(4)!chip(s))>;
pr:=[ -Re(ComplexConjugate(cq(s))*Lp2) : s in G8 ];
// solve for u: log|iota_w0 sigma(u)| = pr; the places of E over infty2 = {w0 o sigma}
// use the 4 cosets: pick the G8 elements giving distinct embeddings
cls:=[]; for n in [1..8] do s:=G8[n]; if not exists{m : m in cls | forall{y : y in gE | Abs(conj(G8[m](y))[w0]-conj(s(y))[w0]) lt 10^-20}} then Append(~cls,n); end if; end for;
printf "#cosets: %o\n", #cls;
A:=Matrix(RealField(30), [[Log(Abs(conj(G8[n](y))[w0])) : n in cls] : y in gE]);
Tv:=Matrix(RealField(30),1,#cls,[pr[n] : n in cls]);
// plus the condition |u| = 1 at the complex places of E: E has #gE = 5 independent units;
// use all 5 real places? E has 4 real places over infty2 and 2 complex; logs at complex places are 0.
cpx:=[i : i in [1..16] | not i in realE];
cplace:=[]; for i in cpx do if not exists{j : j in cplace | forall{c : c in cE | Abs(c[i]-c[j]) lt 10^-20 or Abs(c[i]-ComplexConjugate(c[j])) lt 10^-20}} then Append(~cplace,i); end if; end for;
printf "#complex places of E: %o\n", #cplace;
A2:=HorizontalJoin(A, Matrix(RealField(30), [[2*Log(Abs(c[i])) : i in cplace] : c in cE]));
T2:=HorizontalJoin(Tv, Matrix(RealField(30),1,#cplace,[0 : i in cplace]));
nn:=#gE;
xs:=Submatrix(T2,1,1,1,nn)*Submatrix(A2,1,1,nn,nn)^-1;
printf "u coordinates: %o, max dist to Z: %o\n", [RealField(10)!xs[1,j] : j in [1..nn]], RealField(5)!Max([Abs(xs[1,j]-Round(xs[1,j])) : j in [1..nn]]);
vu:=[Round(xs[1,j]) : j in [1..nn]];
u:=&*[gE[j]^vu[j] : j in [1..nn]];
printf "check: all logs %o vs %o\n", [RealField(8)!Log(Abs(conj(u)[i])) : i in [w0]], RealField(8)!pr[1];
printf "u a square in E: %o\n", IsSquare(E!(Inverse(iE)(u))) or IsSquare(-E!(Inverse(iE)(u)));
// eps in E?
printf "eps in E: %o\n", s0(eps) eq eps;
// g = generator of Gal(E/k2): chi'(g) = i
g:=[s : s in G8 | chip(s) eq CyclotomicField(4).1][1];
sols:=[];
for a,b,c,d in [-3..3] do
  th:=u^a*g(u)^b*g(g(u))^c*g(g(g(u)))^d;
  for j in [0..9] do if th eq z^j*eps then Append(~sols,<[a,b,c,d],j>); end if; end for;
end for;
printf "eps = zeta5^j * u^(a+bg+cg^2+dg^3): %o\n", sols;
printf "u minpoly (unit group): %o
", MinimalPolynomial(u);
