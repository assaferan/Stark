// stage 3: test u = eta/s(eta) for the candidate involutions s
load "hdr7.m";
ec:=eval Read("eta_448.txt"); eta:=E2![F!c : c in ec];
etapol:=MinimalPolynomial(eta, Rationals());
t:=Cputime();
HF:=HeckeCharacterGroup(modulus);
cands:=[c : c in Elements(HF) | forall{P : P in &cat[[d[1] : d in Decomposition(OF,p)] : p in PrimesUpTo(200) | p notin {2,5,7}] | c(P) eq chi2(P)}];
Lp:=Evaluate(LSeries(AssociatedPrimitiveCharacter(cands[1]) : Precision:=25), 0 : Derivative:=1);
printf "#matching Hecke chars %o; L'(0,chi2) = %o [%o s]\n", #cands, Lp, Cputime(t);
t:=Cputime();
N:=SplittingField(etapol*(x^2-2)*(x^2-5));
printf "deg N = %o [%o s]\n", Degree(N), Cputime(t);
t:=Cputime(); N:=OptimizedRepresentation(N); printf "optimized [%o s]\n", Cputime(t);
er:=[r[1] : r in Roots(etapol, N)];
r5:=Roots(x^2-2,N)[1][1]; rl:=Roots(x^2-5,N)[1][1]; r11:=Roots(x^2+7,N)[1][1];
t:=Cputime(); AutN:=Automorphisms(N); printf "#Aut N = %o [%o s]\n", #AutN, Cputime(t);
cs:=[a : a in AutN | a(r5) eq r5 and a(rl) eq rl and a(r11) eq -r11 and a(a(N.1)) eq N.1];
printf "#candidate involutions: %o\n", #cs;
prec:=100;
pred:=Sort([RealField(12)!(-Re(ComplexConjugate(w)*Lp)) : w in [ComplexField(25)!1, ComplexField(25).1, ComplexField(25)!-1, -ComplexField(25).1]]);
printf "predicted logs at the 4 real places: %o\n", pred;
seen:={};
for si in [1..#cs] do sA:=cs[si];
  for i in [1..#er] do
    u:=er[i]/sA(er[i]);
    mpu:=MinimalPolynomial(u, Rationals());
    if mpu in seen then continue; end if; Include(~seen, mpu);
    Eu:=NumberField(mpu);
    ce:=Conjugates(Eu.1 : Precision:=prec);
    rl_logs:=Sort([RealField(12)!Log(Abs(z)) : z in ce | Abs(Im(z)) lt 10^-50]);
    cxok:=forall{z : z in ce | Abs(Im(z)) lt 10^-50 or Abs(Log(Abs(z))) lt 10^-40};
    has5:=HasRoot(x^2-2, Eu);
    ab:="-"; sq:=IsSquare(Eu.1);
    if Degree(mpu) eq 8 and has5 then
      s5:=Roots(x^2-2,Eu)[1][1];
      AE:=[a : a in Automorphisms(Eu) | a(s5) eq s5];
      gen:=[a : a in AE | a(a(Eu.1)) ne Eu.1];
      if #AE eq 4 and #gen gt 0 then ab:=IsSquare(gen[1](Eu.1)/Eu.1); end if;
    end if;
    printf "u minpoly: %o\n", mpu; printf "s%o eta%o: deg %o sig %o sqrt2 in E %o; real logs %o; |u|=1 at complex: %o; u^(g-1) square: %o; u square: %o\n",
      si, i, Degree(mpu), Signature(Eu), has5, rl_logs, cxok, ab, sq;
  end for;
end for;
print "stage 3 done";
