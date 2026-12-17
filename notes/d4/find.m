R<x>:=PolynomialRing(Integers());
found:={};
for a in [-2..2] do for b in [-3..3] do for c in [-3..3] do for d in [-3..3] do
  if d eq 0 then continue; end if;
  f:=x^4+a*x^3+b*x^2+c*x+d;
  if not IsIrreducible(f) then continue; end if;
  K:=NumberField(f);
  if Signature(K) ne 2 then continue; end if;
  O:=MaximalOrder(K); D:=Discriminant(O);
  if Abs(D) gt 2000 or D in found then continue; end if;
  G:=GaloisGroup(f);
  if #G eq 8 then Include(~found,D); printf "%o  %o\n", D, f; end if;
end for; end for; end for; end for;
