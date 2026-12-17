// shared setup: F2 = Q(sqrt -11), chi2 = (chiQ o N) lambda2, chiQ odd of order 4 mod ell (chiQ(2) = i)
load "../../../stark_unit.m";
SetColumns(0);
ell:=StringToInteger(ellstr);
R<x>:=PolynomialRing(Rationals());
F<s>:=QuadraticField(-11); OF:=MaximalOrder(F);
z4:=CyclotomicField(4).1;
DQ:=DirichletGroup(ell, CyclotomicField(4));
chiQ:=[c : c in Elements(DQ) | Order(c) eq 4 and c(2) eq z4][1];
assert chiQ(-1) eq -1;
p5:=Decomposition(OF,5)[1][1];
modulus:=ell*p5;
Rg,mR:=RayClassGroup(modulus);
R5,mR5:=RayClassGroup(p5);
lam:=func<I | (I@@mR5) eq R5!0 select 1 else -1>;
chi2:=func<I | chiQ(Norm(I))*lam(I)>;
vals:=[chi2(mR(Rg.i)) : i in [1..Ngens(Rg)]];
C4:=AbelianGroup([4]);
lg:=func<v | [j : j in [0..3] | z4^j eq v][1]>;
hh:=hom<Rg->C4 | [lg(v)*C4.1 : v in vals]>;
Q,mq:=quo<Rg|Kernel(hh)>;
A:=AbelianExtension(Inverse(mq)*mR);
E2:=ext<F | DefiningPolynomial(NumberField(A))>;
frakf, cosets, J := StarkCosetData(E2);
f:=Minimum(frakf);
// StarkERCFData with frakb = (1) when fraka is principal (F has class number 1 here),
// so that frakb is prime to frakf even when fraka is not prime to the conjugate of frakf.
MyData:=function(fraka, frakf, emb_CC)
  O := Order(fraka); FF := NumberField(O);
  is_principal, alpha := IsPrincipal(fraka); alpha := FF!alpha;
  assert is_principal;
  frakb := 1*O;
  mu, nu := Explode([FF!xx : xx in Basis(frakb*frakf)]);
  if Norm(mu) lt Norm(nu) then mu, nu := nu, mu; end if;
  repeat
    qq := Round(Trace(mu/nu)/2); mu := mu - qq*nu;
    done := Norm(mu) ge Norm(nu);
    if not done then mu, nu := nu, mu; end if;
  until done;
  theta := mu/nu;
  if Im(emb_CC(theta)) lt 0 then nu := -nu; theta := -theta; end if;
  sol := Solution(Matrix(Rationals(), [Eltseq(bb) : bb in [mu,nu]]), Vector(Rationals(),Eltseq(alpha)));
  u,v := Explode(Eltseq(sol));
  assert alpha eq u*mu + v*nu;
  ff := Minimum(frakf); assert IsIntegral(ff*u) and IsIntegral(ff*v);
  return u, v, theta, ff;
end function;
