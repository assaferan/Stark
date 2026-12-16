// stage 2: eta without factoring P: find the unit of E2 with |iota h eta| = |E(c)|^(W/12f)
// in a unit basis, then check exactly that zeta*eta^m is a root of P.
load "hdr.m";
haveP:=assigned usep; P:=PolynomialRing(F)!0;
if haveP then P:=PolynomialRing(F)![F!c : c in eval Read(Sprintf("P_%o.txt", ell))]; end if;
labs:=[RealField(60)!a : a in eval Read(Sprintf("labs_%o.txt", ell))];
t:=Cputime();
E2abs:=AbsoluteField(E2); O2:=MaximalOrder(E2abs);
U,mU:=UnitGroup(O2 : GRH:=true);   // GRH only affects whether the basis is the full group
printf "unit group %o [%o s]\n", U, Cputime(t);
mu,mmu:=TorsionUnitGroup(E2abs); W2:=#mu; m:=12*f div W2; printf "W(E2) = %o, m = %o\n", W2, m;
// places of E2 (all complex): match the log|.| of conjugates with labs/m via the coset values
prec:=60;
gens:=[E2abs!mU(U.i) : i in [2..Ngens(U)]];
ce:=func<y | Conjugates(y : Precision:=prec)>;
// a set of representatives of the 4 places: pick embeddings with distinct |conjugates| of a generic element
th:=E2abs.1; cth:=ce(th);
reps:=[]; for i in [1..#cth] do if not exists{j : j in reps | Abs(cth[j]-ComplexConjugate(cth[i])) lt 10^-30} then Append(~reps,i); end if; end for;
printf "#places %o\n", #reps;
Amat:=Matrix(RealField(prec), [[Log(Abs(ce(g)[i])) : i in reps] : g in gens]);
// the target: some assignment of the 4 values labs/m to the 4 places (the order is unknown); try all
targets:=[RealField(prec)!(l/m) : l in labs];
found:=false;
for perm in Sym(#reps) do
  T:=Matrix(RealField(prec),1,#reps,[targets[i^perm] : i in [1..#reps]]);
  n:=#reps-1;
  y:=Submatrix(T,1,1,1,n)*Submatrix(Amat,1,1,Nrows(Amat),n)^-1;
  yr:=[Round(y[1,j]) : j in [1..Ncols(y)]];
  if Max([Abs(y[1,j]-yr[j]) : j in [1..Ncols(y)]]) lt 10^-20 then
    eta:=&*[gens[j]^yr[j] : j in [1..#gens]];
    if haveP then em:=E2!(eta^m); z:=E2!mmu(mu.1); ok:=[k : k in [0..W2-1] | Evaluate(P, z^k*em) eq 0]; else ok:=["P not available: identified by absolute values only"]; end if;
    printf "assignment %o: coords %o; zeta^k eta^m root of P for k in %o [%o s]\n", perm, yr, ok, Cputime(t);
    if #ok gt 0 then found:=true; break; end if;
  end if;
end for;
assert found;
Write(Sprintf("eta_%o.txt", ell), Sprint([Eltseq(c) : c in Eltseq(E2!eta)]) : Overwrite:=true);
printf "eta minpoly over Q: %o\n", MinimalPolynomial(eta);
print "stage 2 done";
