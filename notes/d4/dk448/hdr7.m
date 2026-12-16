// F2 = Q(sqrt -7) for d_k = -448; chi2 = (chiQ o N) lambda2, chiQ odd of order 4 mod 5
load "../../../stark_unit.m";
SetColumns(0);
ell:=5;
R<x>:=PolynomialRing(Rationals());
k:=NumberField(x^4 - 2*x^3 - x^2 + 2*x - 1); Ok:=MaximalOrder(k);
F<s>:=QuadraticField(-7); OF:=MaximalOrder(F);
z4:=CyclotomicField(4).1;
DQ:=DirichletGroup(ell, CyclotomicField(4));
chiQ:=[c : c in Elements(DQ) | Order(c) eq 4 and c(2) eq z4][1];
// lambda2: quadratic character of F2 with Ind lambda2 = rho, L(rho) = zeta_k/zeta_k2
a1:=func<O,p | #[P : P in Decomposition(O,p) | Norm(P[1]) eq p]>;
Ok2:=MaximalOrder(QuadraticField(2));
B8:=8*OF; R8,mR8:=RayClassGroup(B8);
lamcands:=[];
for H in Subgroups(R8 : Quot:=[2]) do
  Q,mq:=quo<R8|H`subgroup>;
  lamf:=func<I | (I@@mR8)@mq eq Q!0 select 1 else -1>;
  if forall{p : p in PrimesUpTo(300) | p in {2,7} or (#Decomposition(OF,p) eq 1) or
     &+[lamf(P[1]) : P in Decomposition(OF,p)] eq a1(Ok,p)-a1(Ok2,p)} then Append(~lamcands, H`subgroup); end if;
end for;
assert #lamcands eq 2;  // lambda2 and its F2-conjugate
Q8,mq8:=quo<R8|lamcands[1]>;
lam:=func<I | (I@@mR8)@mq8 eq Q8!0 select 1 else -1>;
f2:=Conductor(AbelianExtension(Inverse(mq8)*mR8));
chi2:=func<I | chiQ(Norm(I))*lam(I)>;
modulus:=ell*8*OF;
Rg,mR:=RayClassGroup(modulus);
// chi2 on Rg via prime representatives (Magma's representatives need not be prime to 8)
prs:=[P[1] : P in &cat[Decomposition(OF,p) : p in PrimesUpTo(400) | p notin {2,5,7}]];
img:=[P@@mR : P in prs];
Hs:=sub<Rg|img>; assert Hs eq Rg;
// solve: write each generator as a word in the images (via a map from Z^n)
Zn:=FreeAbelianGroup(#prs); hz:=hom<Zn->Rg | img>;
vals:=[];
for i in [1..Ngens(Rg)] do w:=Eltseq((Rg.i)@@hz);
  Append(~vals, &*[chi2(prs[j])^w[j] : j in [1..#prs] | w[j] ne 0]); end for;
C4:=AbelianGroup([4]);
lg:=func<v | [j : j in [0..3] | z4^j eq v][1]>;
hh:=hom<Rg->C4 | [lg(v)*C4.1 : v in vals]>;
Q,mq:=quo<Rg|Kernel(hh)>;
A:=AbelianExtension(Inverse(mq)*mR);
E2:=ext<F | DefiningPolynomial(NumberField(A))>;
frakf, cosets, J := StarkCosetData(E2);
f:=Minimum(frakf);
p5:=5*OF;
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
