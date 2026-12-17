R<x>:=PolynomialRing(Rationals());
k:=NumberField(x^4 - 2*x^3 + x - 1); Ok:=MaximalOrder(k);
print "disc k", Discriminant(Ok), "class number", ClassNumber(Ok);
print "subfields", [DefiningPolynomial(s[1]) : s in Subfields(k) | Degree(s[1]) eq 2];
G,r,S:=GaloisGroup(k); print "Gal order", #G;
M:=SplittingField(DefiningPolynomial(k));
print "quadratic subfields of closure:", [Discriminant(MaximalOrder(s[1])) : s in Subfields(M) | Degree(s[1]) eq 2];
// twin quartics: quartic subfields of M not isomorphic to k
for s in Subfields(M) do if Degree(s[1]) eq 4 then
  O:=MaximalOrder(s[1]); print "quartic", DefiningPolynomial(OptimizedRepresentation(s[1])), Discriminant(O), Signature(s[1]), IsIsomorphic(s[1],k);
end if; end for;
