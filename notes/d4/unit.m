SetClassGroupBounds("GRH");
R<x>:=PolynomialRing(Rationals());
k:=NumberField(x^4 - 2*x^3 + x - 1); Ok:=MaximalOrder(k);
print "13 in k:", [<Norm(P[1]),P[2]> : P in Decomposition(Ok,13)];
DQ:=DirichletGroup(13, CyclotomicField(4));
chiQ:=[c : c in Elements(DQ) | Order(c) eq 4][1];
H:=HeckeCharacterGroup(13*Ok,[1,2]);
good:=function(psi,chi)
  for p in [q : q in PrimesUpTo(200) | q ne 13] do for P in Decomposition(Ok,p) do
    if psi(P[1]) ne chi(Norm(P[1])) then return false; end if; end for; end for;
  return true; end function;
psi:=[p : p in Elements(H) | good(p,chiQ)][1];
print "conductor of psi:", Conductor(psi);
Lk:=LSeries(psi: Precision:=30);
dk:=Evaluate(Lk,0: Derivative:=1);
// S = infinite places + primes above 13; Euler factors at primes above 13 not dividing conductor
fin,_:=Conductor(psi);
eul:=1; for P in Decomposition(Ok,13) do if Valuation(fin,P[1]) eq 0 then eul*:=(1-psi(P[1])); end if; end for;
print "Euler correction:", eul;
LS:=ComplexField(30)!dk*ComplexField(30)!eul;
print "L'_S(0,chi) =", LS;
// K = k L, L = quartic subfield of Q(zeta13)
C13<z>:=CyclotomicField(13);
eta:=z+z^3+z^9; f:=MinimalPolynomial(eta);
print "L poly:", f;
fk:=Factorization(ChangeRing(f,k)); print "factors over k:", [Degree(g[1]) : g in fk];
Krel:=ext<k|fk[1][1]>; Kabs:=AbsoluteField(Krel);
Kopt,phi:=OptimizedRepresentation(Kabs);
print "K poly:", DefiningPolynomial(Kopt);
OK:=MaximalOrder(Kopt);
U,mU:=UnitGroup(OK); print "unit group:", U;
W:=#TorsionSubgroup(U); print "W_K =", W;
// automorphisms over k
Aut:=Automorphisms(Kopt);
kgen:=phi(Kabs!(Krel!k.1)); etaK:=phi(Kabs!(Krel.1));
Autk:=[s : s in Aut | s(kgen) eq kgen]; print "#Aut over k:", #Autk;
prec:=60;
conj:=func<y | Conjugates(y : Precision:=prec)>;
ck:=conj(kgen);
i0:=[i : i in [1..16] | Abs(Im(ck[i])) gt 10^-10][1];
print "embedding", i0, "k-image", ck[i0];
// identify sigma <-> a via action on eta: compare iota0(sigma(eta)) with Gaussian periods
CC:=ComplexField(prec);
zeta:=func<a | Exp(2*Pi(CC)*CC.1*a/13)>;
per:=func<a | zeta(a)+zeta(3*a)+zeta(9*a)>;
e0:=conj(etaK)[i0];
// find which period e0 corresponds to (iota0 restricted to L)
b:=[a : a in [1,2,4,7] | Abs(per(a)-e0) lt 10^-20]; print "iota0 on L corresponds to a =", b;
sig:=[];
for s in Autk do
  v:=conj(s(etaK))[i0];
  a:=[a : a in [1,2,4,7] | Abs(per(a)-v) lt 10^-20][1];
  Append(~sig,<s, (a*Modinv(b[1],13)) mod 13>);
end for;
print "sigma_a:", [t[2] : t in sig];
// predicted logs: log|iota0(sigma eps)|^2 = -(W/4) sum_chi chibar(sigma) L'_S(0,chi), odd chi = chiQ, conj
chiC:=func<a | ComplexField(30)!chiQ(a)>;
tgt:=[ -(W/4)*2*Re(ComplexConjugate(chiC(t[2]))*LS) : t in sig];
print "predicted log|sigma eps|_w:", tgt;
// places: one embedding per complex pair
cz:=conj(Kopt.1); reps:=[]; used:={};
for i in [1..16] do if i in used then continue; end if;
  j:=[j : j in [1..16] | j ne i and Abs(cz[j]-ComplexConjugate(cz[i])) lt 10^-20][1];
  Include(~used,i); Include(~used,j); Append(~reps,i); end for;
print "#places", #reps;
// target vector over places
T:=[]; 
for i in reps do
  if Abs(Im(ck[i])) lt 10^-10 then Append(~T, RealField(30)!0); continue; end if;
  // which sigma: iota0 o sigma = embedding i (or its conjugate)
  found:=false;
  for n in [1..#sig] do
    v:=conj(sig[n][1](Kopt.1))[i0];
    if Abs(v-cz[i]) lt 10^-20 or Abs(v-ComplexConjugate(cz[i])) lt 10^-20 then Append(~T, tgt[n]); found:=true; break; end if;
  end for;
  if not found then print "no match for place", i; end if;
end for;
print "target:", T;
gens:=[mU(U.j) : j in [2..Ngens(U)]];
A:=Matrix(RealField(30), [[2*Log(Abs(conj(OK!g)[i])) : i in reps] : g in gens]);
Tv:=Matrix(RealField(30),1,#reps,T);
// least squares: drop last column (sum zero)
n:=#reps-1;
A1:=Submatrix(A,1,1,Nrows(A),n); T1:=Submatrix(Tv,1,1,1,n);
xs:=T1*A1^-1;
print "coordinates:", xs;
print "max dist to integers:", Max([Abs(xs[1,j]-Round(xs[1,j])) : j in [1..Ncols(xs)]]);
