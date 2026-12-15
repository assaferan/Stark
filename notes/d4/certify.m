// Certify the Stark unit u of E/k2 from Stark's elliptic unit over F2 = Q(sqrt -11).
load "../../stark_unit.m";
SetColumns(0);
R<x>:=PolynomialRing(Rationals());
F<s>:=QuadraticField(-11); OF:=MaximalOrder(F);
z4:=CyclotomicField(4).1;
DQ:=DirichletGroup(13, CyclotomicField(4));
chiQ:=[c : c in Elements(DQ) | Order(c) eq 4 and c(2) eq z4][1];
p5:=Decomposition(OF,5)[1][1];
Rg,mR:=RayClassGroup(13*p5);
R5,mR5:=RayClassGroup(p5);
lam:=func<I | (I@@mR5) eq R5!0 select 1 else -1>;
chi2:=func<I | chiQ(Norm(I))*lam(I)>;
vals:=[chi2(mR(Rg.i)) : i in [1..Ngens(Rg)]];
C4:=AbelianGroup([4]);
lg:=func<v | [j : j in [0..3] | z4^j eq v][1]>;
h:=hom<Rg->C4 | [lg(v)*C4.1 : v in vals]>;
Q,mq:=quo<Rg|Kernel(h)>;
A:=AbelianExtension(Inverse(mq)*mR);
E2:=ext<F | DefiningPolynomial(NumberField(A))>;
// --- the elliptic unit eta, from e2.m
ec:=eval Read("eta_coeffs.txt");
eta:=E2![F!c : c in ec];
etapol:=MinimalPolynomial(eta, Rationals()); print "deg eta over Q:", Degree(etapol);
frakf, cosets, J := StarkCosetData(E2);
f:=Minimum(frakf); WE2:=2; m2:=12*f div WE2;   // eta^(12 f) = zeta E^W, W = 2
print "f =", f, " m2 =", m2, " cosets:", #cosets;
// E(c) = Phi(u mod 1, v mod 1, theta)^(12 f), with u, v reduced exactly
D:=[[<u - Floor(u), v - Floor(v), th> where u,v,th := StarkERCFData(c*j, frakf, StarkEmbedding(E2, ComplexField(30))) : j in J] : c in cosets];
CC80:=ComplexField(80); emb80:=StarkEmbedding(E2, CC80);
starks:=[ &*[ SiegelPhi(CC80!t[1], CC80!t[2], emb80(E2!t[3]))^(12*f) : t in d] : d in D];
P:=PolynomialRing(F)![F!c : c in eval Read("P.txt")];
print "eta^m2 or -eta^m2 root of P:", Evaluate(P, eta^m2) eq 0, Evaluate(P, -eta^m2) eq 0;
print "constant term of P:", ConstantCoefficient(P);
labs:=[Log(Abs(z)) : z in starks];
print "log|E(c)| :", labs, " sum:", &+labs;
psis:=[func<I | chi2(I)^e> : e in [0..3]];   // psi_e = chi2^e
cv:=[[psis[e+1](c) : c in cosets] : e in [0..3]];
print "chi2 on cosets:", cv[2];
// --- u and E
upol:= x^8 - 693327058*x^7 + 8818472385569*x^6 + 15127980211470*x^5 + 21317037672260*x^4 + 15127980211470*x^3 + 8818472385569*x^2 - 693327058*x + 1;
E<u>:=NumberField(upol);
print "Signature E:", Signature(E);
// --- common field N containing all conjugates of u and of eta
N:=SplittingField(upol*x^0);  // Galois closure of E
print "deg N:", Degree(N);
if not HasRoot(etapol, N) then
  N:=SplittingField(upol*etapol); print "enlarged N:", Degree(N);
end if;
N:=OptimizedRepresentation(N);
ur:=[r[1] : r in Roots(upol, N)]; er:=[r[1] : r in Roots(etapol, N)];
print "#roots in N:", #ur, #er;
prec:=300; RR:=RealField(prec);
cj:=func<y | Conjugates(y : Precision:=prec)>;
nE:=Degree(N);
lv:=func<y | [Log(Abs(c)) : c in cj(y)]>;
// integer relation m*l(u1) = sum n_j l(er_j)
u1:=ur[1];
rows:=[lv(u1)] cat [lv(r) : r in er];
k:=#rows; C:=10^40;
B:=Matrix(Integers(), k, k+nE, [ [i eq j select 1 else 0 : j in [1..k]] cat [Round(C*rows[i][t]) : t in [1..nE]] : i in [1..k]]);
Lb:=LLL(B);
rel:=[];
for i in [1..k] do
  v:=[Lb[i][j] : j in [1..k]];
  if v[1] ne 0 and Max([Abs(Lb[i][k+t]) : t in [1..nE]]) lt 10^10 then rel:=v; break; end if;
end for;
print "relation (m, n_j):", rel;
mm:=rel[1]; nn:=[-rel[j+1] : j in [1..#er]];
rhs:=&*[er[j]^nn[j] : j in [1..#er]];
print "u^m = rhs:", u1^mm eq rhs, "  u^m = -rhs:", u1^mm eq -rhs;
// --- exact consequence for every embedding tau of N:
// log|tau u1| = (1/m) sum_j n_j log|tau er_j|,  log|tau er_j| = (1/m2) log|E(c)| for the coset c
// with |E(c)|^(1/m2) = |tau er_j|.  Then Stark Lemma 7 + |N E| = 1 give
// log|E(c)| = -(6f/4) sum_{e=1..3} psi_e(c)^-1 L'_S(0,psi_e).
CC:=ComplexField(prec);
coset_of:=function(z)
  d:=[Abs(Log(Abs(z)) - labs[i]/m2) : i in [1..#labs]];
  i:=[i : i in [1..#d] | d[i] lt 10^-30];
  assert #i eq 1; return i[1];
end function;
// Frobenius labelling of Gal(E/k2) with chi'
OE:=MaximalOrder(E);
k2gen:=[r[1] : r in Roots(x^2-5, E)];
autE:=[a : a in Automorphisms(E) | a(k2gen[1]) eq k2gen[1]];
print "#Gal(E/k2):", #autE;
// chi'(Frob_p) = chiQ(N p) * lambda1(p); lambda1(p) = +1 iff p splits in k (k = Q[x]/(x^4-2x^3+x-1))
k:=NumberField(x^4-2*x^3+x-1); Ok:=MaximalOrder(k);
k2:=QuadraticField(5); Ok2:=MaximalOrder(k2);
phi:=hom<k2 -> E | k2gen[1]>;
// Frobenius in Gal(E/k2) at a prime pp of k2 (exact; unique automorphism)
FrobE:=function(pp)
  p:=Minimum(pp); q:=Norm(pp);
  for PE in Decomposition(OE, p) do
    PP:=PE[1];
    if forall{g : g in Generators(pp) | OE!phi(k2!g) in PP} then
      fr:=[b : b in autE | forall{y : y in Basis(OE) | (OE!b(E!y) - (OE!y)^q) in PP}];
      assert #fr eq 1; return fr[1];
    end if;
  end for;
  error "no prime above";
end function;
// a generator g0 of the cyclic group Gal(E/k2), and the two faithful characters
idE:=[b : b in autE | b(u) eq u][1];
g0:=[b : b in autE | b(b(u)) ne u][1];
pw:=[idE, g0, g0*g0, g0*g0*g0];
expo:=func<b | [j : j in [0..3] | pw[j+1](u) eq b(u)][1]>;
// chi' is the faithful character psi with Ind psi = Ind chi2 = chiQ (x) rho.
// The two candidates psi_+(g0) = i, psi_- = conj psi_+ have inductions chiQ (x) rho and
// conj(chiQ) (x) rho; a prime with non-real trace tells them apart.
sgn:=0;
for p in [q : q in PrimesUpTo(500) | q notin {2,5,11,13}] do
  if #Decomposition(Ok2,p) ne 2 or #Decomposition(OF,p) ne 2 then continue; end if;
  trF:=&+[chi2(Q[1]) : Q in Decomposition(OF,p)];
  if trF eq ComplexConjugate(trF) then continue; end if;
  trE:=&+[z4^expo(FrobE(P[1])) : P in Decomposition(Ok2,p)];
  if trE eq trF then sgn:=1; elif trE eq ComplexConjugate(trF) then sgn:=-1; else error "trace mismatch", p, trE, trF; end if;
  printf "p = %o: tr Ind chi2 = %o, tr Ind psi_+ = %o -> sign %o\n", p, trF, trE, sgn;
  break;
end for;
assert sgn ne 0;
// consistency at more primes
for p in [q : q in PrimesUpTo(300) | q notin {2,5,11,13}] do
  trF:= #Decomposition(OF,p) eq 2 select &+[chi2(Q[1]) : Q in Decomposition(OF,p)] else 0;
  trE:= #Decomposition(Ok2,p) eq 2 select &+[(z4^sgn)^expo(FrobE(P[1])) : P in Decomposition(Ok2,p)] else 0;
  assert trE eq trF;
end for;
print "traces of Ind chi' and Ind chi2 agree at all p < 300";
chip:=[* <b, (z4^sgn)^expo(b)> : b in autE *];
print "chi' on Gal(E/k2):", [c[2] : c in chip];
EN:=hom<E -> N | u1>;
// fix iota: an embedding tau0 of N real on E
cu:=cj(u1);
reals:=[t : t in [1..nE] | Abs(Im(cu[t])) lt 10^-40];
tau0s:=reals;
// for every tau, compute coefficient vector c_{tau,e}, e = 0..3
L2:=CC!0; // placeholder for the value L'(0,chi2), not needed for the exact check
coef:=function(t)
  c:=[CyclotomicField(4)!0 : e in [0..3]];
  ct:=[cj(r)[t] : r in er];
  for j in [1..#er] do
    if nn[j] eq 0 then continue; end if;
    i:=coset_of(ct[j]);
    for e in [1..3] do
      c[e+1] +:= -(6*f/4)/(mm*m2) * nn[j] * cv[e+1][i]^-1;
    end for;
  end for;
  return c;
end function;
// image of u1 under E -> N: u1 corresponds to E.1; tau|E = (embedding of E sending u to cu[t])
cE:=Conjugates(u : Precision:=prec);
good:=[];
for tau0 in tau0s do
allok:=true;
for t in [1..nE] do
  c:=coef(t);
  isreal:=Abs(Im(cu[t])) lt 10^-40;
  if not isreal then
    ok:= c[2] eq 0 and c[3] eq 0 and c[4] eq 0;
  else
    g:=[ch : ch in chip | Abs(cj(EN(ch[1](u)))[tau0] - cu[t]) lt 10^-30*Abs(cu[t])];
    if #g ne 1 then ok:=false; else
      cg:=g[1][2];
      ok:= c[3] eq 0 and c[2] eq -1/2*ComplexConjugate(cg) and c[4] eq -1/2*cg;
    end if;
  end if;
  if not ok then allok:=false; end if;
end for;
if allok then Append(~good, tau0); end if;
end for;
allok:= #good gt 0;
print "real embeddings iota for which every embedding has the predicted coefficients:", good;
print "every embedding has the predicted coefficients:", allok;
print "u square in E:", IsSquare(u);
print "u unit:", IsUnit(OE!u);
