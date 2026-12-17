
load "../../stark_unit.m";
R<x>:=PolynomialRing(Rationals());
F<s>:=QuadraticField(-11); OF:=MaximalOrder(F);
DQ:=DirichletGroup(13, CyclotomicField(4));
chiQ:=[c : c in Elements(DQ) | Order(c) eq 4 and c(2) eq CyclotomicField(4).1][1];
p5:=Decomposition(OF,5)[1][1];
mod_:=13*p5;
Rg,mR:=RayClassGroup(mod_); print "ray class group", Rg;
// lambda2: nontrivial char of ray class group mod p5
R5,mR5:=RayClassGroup(p5); print "mod p5:", R5;
lam:=func<I | (I@@mR5) eq R5!0 select 1 else -1>;
chi2:=func<I | chiQ(Norm(I))*lam(I)>;
// values on generators; ideals coprime to 13p5
vals:=[chi2(mR(Rg.i)) : i in [1..Ngens(Rg)]]; print vals;
C4:=AbelianGroup([4]); z4:=CyclotomicField(4).1;
lg:=func<v | [j : j in [0..3] | z4^j eq v][1]>;
h:=hom<Rg->C4 | [lg(v)*C4.1 : v in vals]>;
U:=Kernel(h);
Q,mq:=quo<Rg|U>;
A:=AbelianExtension(Inverse(mq)*mR);
print "conductor", Conductor(A), Norm(Conductor(A));
E2a:=NumberField(A); E2:=ext<F | DefiningPolynomial(E2a)>;
SetColumns(0);
frakf, cosets, J := StarkCosetData(E2);
f:=Minimum(frakf);
// E(c) = Phi(u mod 1, v mod 1, theta)^(12 f): the phases from the reduction are
// exp(pi i * integer * 12) = 1 after the power 12 f, since f u, f v are integers.
data:=function(c)
  return [<u - Floor(u), v - Floor(v), th> where u,v,th := StarkERCFData(c*j, frakf, StarkEmbedding(E2, ComplexField(30))) : j in J];
end function;
D:=[data(c) : c in cosets];
EC:=function(prec)
  CC:=ComplexField(prec); emb:=StarkEmbedding(E2, CC);
  return [ &*[ SiegelPhi(CC!t[1], CC!t[2], emb(E2!t[3]))^(12*f) : t in d] : d in D], emb;
end function;
st,emb:=EC(60);
print "log|E(c)|:", [RealField(20)!Log(Abs(z)) : z in st], " sum:", &+[Log(Abs(z)) : z in st];
size:=&+[Max(0,Log(10,Abs(z))) : z in st]; print "size digits", size;
prec:=Ceiling(size)+100;
st,emb:=EC(prec); CC:=Parent(st[1]);
CX<X>:=PolynomialRing(CC); Pc:=&*[X - z : z in st];
g:=emb(E2!F.1);
coeffs:=[]; worst:=0;
for c in Coefficients(Pc) do x,err:=RecogniseInImagQuad(c, F, g); worst:=Max(worst,err); Append(~coeffs,x); end for;
print "worst recognition error:", RealField(5)!worst;
P:=PolynomialRing(F)!coeffs; print "P =", P;
rts:=[r[1] : r in Roots(P, E2)]; print "#roots in E2:", #rts;
// eta: zeta*E = eta^m, m = 12 f / W
mu,mmu:=TorsionUnitGroup(AbsoluteField(E2)); W:=#mu; m:=12*f div W; print "W =", W, " m =", m;
E:=rts[1]; zeta:=E2!mmu(mu.1);
found:=false;
for k in [0..W-1] do ok,eta:=IsPowerByPrimes(zeta^k*E, m, zeta, W); if ok then found:=true; break; end if; end for;
print "found eta:", found;
print "eta minpoly over Q:", MinimalPolynomial(eta, Rationals());
Write("eta_coeffs.txt", Sprint([Eltseq(c) : c in Eltseq(eta)]) : Overwrite:=true);
Write("P.txt", Sprint([Eltseq(c) : c in Coefficients(P)]) : Overwrite:=true);
// certificate JSON for certify_stark.py, same format as WriteStarkCertificateData
q:=func<x | Sprintf("\"%o\"", Rationals()!x)>;
pair:=func<x | Sprintf("[%o, %o]", q(Eltseq(x)[1]), q(Eltseq(x)[2]))>;
im_sign:=Sign(Im(StarkEmbedding(E2,ComplexField(30))(E2!F.1)));
cos:=[ "[" cat Join([Sprintf("[%o, %o, %o, %o]", q(t[1]), q(t[2]), q(Eltseq(t[3])[1]), q(Eltseq(t[3])[2])) : t in d], ", ") cat "]" : d in D];
json:=Sprintf("{\"F\": [%o],\n \"F1_im_sign\": %o,\n \"degree\": %o,\n \"exponent\": %o,\n \"cosets\": [\n  %o\n ],\n \"P\": [%o]\n}\n",
  Join([q(c) : c in Eltseq(DefiningPolynomial(F))], ", "), im_sign, Degree(E2), 12*f, Join(cos, ",\n  "), Join([pair(c) : c in Coefficients(P)], ", "));
Write("e2cert.json", json : Overwrite:=true);
