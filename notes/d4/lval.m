SetClassGroupBounds("GRH");
R<x>:=PolynomialRing(Rationals());
k:=NumberField(x^4 - 2*x^3 + x - 1); Ok:=MaximalOrder(k);
DQ:=DirichletGroup(13, CyclotomicField(4));
chiQ:=[c : c in Elements(DQ) | Order(c) eq 4][1];
print "chiQ(-1) =", chiQ(-1);
// k side: Hecke characters mod 13 whose value at p is chiQ(Norm p)
H:=HeckeCharacterGroup(13*Ok,[1,2]);
cands:=[];
for psi in Elements(H) do
  ok:=true;
  for p in [q : q in PrimesUpTo(200) | q notin {5,11,13}] do
    for P in Decomposition(Ok,p) do
      if psi(P[1]) ne chiQ(Norm(P[1])) then ok:=false; break; end if;
    end for;
    if not ok then break; end if;
  end for;
  if ok then Append(~cands,psi); end if;
end for;
print "matching Hecke chars:", #cands;
psi:=cands[1];
Lk:=LSeries(psi: Precision:=25);
print "CFE k:", CFENew(Lk);
dk:=Evaluate(Lk,0: Derivative:=1); print "L'_k(0,chi) =", dk, " L_k(0)=", Evaluate(Lk,0);
// Q pieces
psi5:=KroneckerCharacter(5);
L1:=LSeries(chiQ: Precision:=25); L2:=LSeries(chiQ*DirichletGroup(65,CyclotomicField(4))!psi5 : Precision:=25);
v1:=Evaluate(L1,0); v2:=Evaluate(L2,0); print "L(0,chiQ) =", v1, " L(0,chiQ psi) =", v2;
// F2 piece: Q(sqrt -11), lambda2 quadratic mod p5, times chiQ o N
F:=QuadraticField(-11); OF:=MaximalOrder(F);
p5:=Decomposition(OF,5)[1][1];
HF:=HeckeCharacterGroup(13*p5);
// identify lambda2: quadratic char of HeckeCharacterGroup(p5)
H5:=HeckeCharacterGroup(p5); print "ray class chars mod p5:", #H5;
lam:=[l : l in Elements(H5) | Order(l) eq 2];
print "#quadratic:", #lam;
for l in lam do
  for c in Elements(HF) do
    ok:=true;
    for p in [q : q in PrimesUpTo(300) | q notin {5,11,13}] do
      for P in Decomposition(OF,p) do
        if c(P[1]) ne chiQ(Norm(P[1]))*l(P[1]) then ok:=false; break; end if;
      end for; if not ok then break; end if;
    end for;
    if ok then
      LF:=LSeries(c: Precision:=25); v3:=Evaluate(LF,0: Derivative:=1);
      print "L'_F(0) =", v3, " product =", v1*v2*v3, " ratio to k-side:", dk/(v1*v2*v3);
    end if;
  end for;
end for;
