load "unit.m";
v:=[Round(xs[1,j]) : j in [1..Ncols(xs)]];
eps:=Kopt!&*[ gens[j]^v[j] : j in [1..#gens] ];
// E = Q(eps)
E:=sub<Kopt | eps>; print "deg E", Degree(E), "signature", Signature(E);
OE:=MaximalOrder(E); print "disc E", Factorization(Discriminant(OE));
k2:=QuadraticField(5); print "k2 in E:", IsSubfield(k2,E) cmpne false, " Q(sqrt13) in E:", IsSubfield(QuadraticField(13),E) cmpne false, " Q(sqrt65) in E:", IsSubfield(QuadraticField(65),E) cmpne false;
print "E normal over Q:", IsNormal(E);
// predicted unit u in E: log|iota0 sigma_a u| = -Re(conj(chiQ(a)) L'), L' = L'_k/(2(1+i))
CC:=ComplexField(30); Lp:=LS/(2*(1+CC.1)); print "L'(0,chi') predicted =", Lp;
// real places of E, as restrictions of K-embeddings
UE,mUE:=UnitGroup(OE); print "UE", UE;
gE:=[Kopt!E!mUE(UE.j) : j in [2..Ngens(UE)]];
// for each sigma_a: embedding of E given by iota0 o sigma_a ; need also the other places
// use K-embeddings: list of distinct |values| on generators via all 16 K-embeddings, grouped by restriction to E
ce:=conj(eps);
// group K-embeddings by their restriction to E: use primitive element eps of E
cls:=[]; for i in [1..16] do
  if exists(c){c : c in cls | Abs(ce[c[1]]-ce[i]) lt 10^-30*Max(1,Abs(ce[i]))} then continue; end if;
  Append(~cls,[i]); end for;
print "#E-embeddings found", #cls;
Ereal:=[c[1] : c in cls | Abs(Im(ce[c[1]])) lt 10^-20*Max(1,Abs(ce[c[1]]))];
Ecpx:=[]; for c in cls do i:=c[1]; if i in Ereal then continue; end if;
  if not exists{j : j in Ecpx | Abs(ce[j]-ComplexConjugate(ce[i])) lt 10^-30*Max(1,Abs(ce[i]))} then Append(~Ecpx,i); end if; end for;
print "#real E places", #Ereal, " #complex E places", #Ecpx;
plE:=Ereal cat Ecpx;
// target: at the real place iota0 o sigma_a  -> -Re(conj chi(a) Lp); complex places -> 0
T:=[]; for i in plE do
  if i in Ecpx then Append(~T, RealField(30)!0); continue; end if;
  n:=[n : n in [1..#sig] | Abs(conj(sig[n][1](eps))[i0]-ce[i]) lt 10^-30*Max(1,Abs(ce[i]))];
  assert #n eq 1; a:=sig[n[1]][2];
  Append(~T, -Re(ComplexConjugate(chiC(a))*Lp));
end for;
print "target logs for u:", T;
AE:=Matrix(RealField(30), [[ (i in Ecpx select 2 else 1)*Log(Abs(conj(g)[i])) : i in plE] : g in gE]);
nE:=#plE-1;
y:=Submatrix(Matrix(RealField(30),1,#plE,T),1,1,1,nE)*Submatrix(AE,1,1,Nrows(AE),nE)^-1;
print "u coordinates:", y;
yr:=[Round(y[1,j]) : j in [1..Ncols(y)]]; print "max dist", Max([Abs(y[1,j]-yr[j]) : j in [1..#yr]]);
u:=&*[ gE[j]^yr[j] : j in [1..#gE] ];
print "u min poly:", MinimalPolynomial(u);
// test eps = +- u^(1+sigma_b) for each b
for t in sig do for s in [1,-1] do
  if eps eq s*u*t[1](u) then print "eps =", s, "* u^(1+sigma_", t[2], ")"; end if;
  if eps eq s*u/t[1](u) then print "eps =", s, "* u^(1-sigma_", t[2], ")"; end if;
end for; end for;
print "u square in E?", IsSquare(E!u), IsSquare(E!(-u));
