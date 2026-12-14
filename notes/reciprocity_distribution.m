// The distribution relation predicted by Conjecture R (notes/reciprocity_law.tex):
//   prod_{[b'] -> [b]} Gamma_a(f' b'^-1) = Gamma_a(f b^-1) / Gamma_a(f q b^-1)   (q not | f)
//   prod_{[b'] -> [b]} Gamma_a(f' b'^-1) = Gamma_a(f b^-1)                        (q | f)
// with f' = f q, the product over the classes of Cl_k^+(f') above the class of b
// in Cl_k^+(f). For each class b this prints |lhs/rhs - 1| for the relation
// ("with b q^-1"), for the relation with q in place of q^-1 ("with b q"), and
// controls: the product against Gamma_a at a wrong class and, when q does not
// divide f, against Gamma_a(f b^-1) alone (when q | f that is the relation
// itself). At 40 digits the relation holds to at least 25 digits; the lost
// digits are cancellation, and fall in step at higher precision. The controls
// fail by order 1 or more, and so does the variant when q has order greater
// than 2 in Cl_k^+(f) (for order 2, b q = b q^-1 and the variant is the relation).
// Run: magma -b notes/reciprocity_distribution.m < /dev/null   (about 7 min)
// Output: notes/reciprocity_distribution.txt.
import "elliptic_gamma.m" : EllipticGammaValue;   // run from the repository root
SetColumns(0);
SetSeed(1);   // the choices of lambda and of class representatives are random; fix them
_<x> := PolynomialRing(Rationals());
procedure Dist(k, f, q, Na)
  T0 := Cputime();
  Ok := Integers(k); t := DefiningPolynomial(k);
  f2 := f*q;
  Na := [p : p in PrimesUpTo(500) | p ge Na and GCD(p, 6*Norm(f*q)) eq 1 and exists{Q : Q in Factorization(p*Ok) | Norm(Q[1]) eq p}][1];
  aa := [Q[1] : Q in Factorization(Na*Ok) | Norm(Q[1]) eq Na][1];
  R, mR := RayClassGroup(f, [1]); R2, mR2 := RayClassGroup(f2, [1]);
  if #RayClassGroup(f) eq #R then printf "k(f) is not totally imaginary: skip\n"; return; end if;
  CC := ComplexField(40);
  xk := [r[1] : r in Roots(t, CC) | Im(r[1]) gt 10^-30][1];
  xR := [r[1] : r in Roots(t, CC) | Abs(Im(r[1])) lt 10^-30][1];
  // integral prime representatives of every class of Cl^+(f'), coprime to f' a
  reps := AssociativeArray();
  for p in PrimesUpTo(3000) do
    if #Keys(reps) eq #R2 then break; end if;
    for P in Factorization(p*Ok) do
      if GCD(Norm(P[1]), Norm(f2)*Na) eq 1 then
        c := P[1] @@ mR2; if not IsDefined(reps, c) then reps[c] := P[1]; end if;
      end if;
    end for;
  end for;
  assert #Keys(reps) eq #R2;
  repf := function(c)   // integral rep of a class of Cl^+(f): lift via Cl^+(f') reps
    return [reps[d] : d in Keys(reps) | reps[d] @@ mR eq c][1];
  end function;
  printf "d_k = %o, N(f) = %o, N(q) = %o (q | f: %o), |Cl+(f)| = %o, |Cl+(f')| = %o, N(a) = %o\n",
    Discriminant(Ok), Norm(f), Norm(q), f subset q, #R, #R2, Na;
  G2 := AssociativeArray();
  for d in Keys(reps) do G2[d] := EllipticGammaValue(f2, reps[d], aa, xk, xR); end for;
  if not f subset q then qc := q @@ mR; end if;
  for c in R do
    lhs := &*[G2[d] : d in Keys(reps) | reps[d] @@ mR eq c];
    g := EllipticGammaValue(f, repf(c), aa, xk, xR);
    cw := [e : e in R | e ne c][1];   // a wrong class
    gw := EllipticGammaValue(f, repf(cw), aa, xk, xR);
    if f subset q then
      printf "  control, class %o: |lhs/Gamma(wrong class) - 1| = %o\n", Eltseq(c), ChangePrecision(Abs(lhs/gw - 1), 3);
    else
      printf "  control, class %o: |lhs/Gamma(wrong class) - 1| = %o; |lhs/Gamma(b) - 1| = %o\n", Eltseq(c), ChangePrecision(Abs(lhs/gw - 1), 3), ChangePrecision(Abs(lhs/g - 1), 3);
    end if;
    if f subset q then
      printf "  class %o: |lhs/Gamma(b) - 1| = %o\n", Eltseq(c), ChangePrecision(Abs(lhs/g - 1), 3);
    else
      gm := EllipticGammaValue(f, repf(c - qc), aa, xk, xR);   // b q^-1
      gp := EllipticGammaValue(f, repf(c + qc), aa, xk, xR);   // b q
      printf "  class %o: with b q^-1: %o;  with b q: %o\n", Eltseq(c),
        ChangePrecision(Abs(lhs*gm/g - 1), 3), ChangePrecision(Abs(lhs*gp/g - 1), 3);
    end if;
  end for;
  printf "  %o s\n", Cputime(T0);
end procedure;

// f = prod Ps[i]^e and q = Ps[j], where Ps lists the primes of k of norm at most 19
// in Magma's order; a is a degree-1 prime of the least norm >= 5 prime to 6 N(f q).
procedure Case(t, fl, j)
  k := NumberField(t); Ok := Integers(k);
  Ps := [P[1] : P in &cat[Factorization(p*Ok) : p in PrimesUpTo(19)] | Norm(P[1]) le 19];
  f := &*[Ps[c[1]]^c[2] : c in fl]; q := Ps[j];
  _, mR := RayClassGroup(f, [1]);
  printf "fibre %o, order of q in Cl+(f) %o\n", #RayClassGroup(f*q, [1]) div #RayClassGroup(f, [1]),
    f subset q select "- (q | f)" else IntegerToString(Order(q @@ mR));
  Dist(k, f, q, 5);
end procedure;
Case(x^3 + 3*x^2 + 3*x + 3, [<2, 2>], 2);   // d_k = -108, q | f
Case(x^3 - x^2 + 3*x - 2,   [<4, 1>], 2);   // d_k = -107
Case(x^3 - x^2 + 4*x + 1,   [<2, 1>], 3);   // d_k = -335
Case(x^3 + x^2 + 2*x + 3,   [<4, 1>], 5);   // d_k = -175
Case(x^3 + x^2 + 2*x + 3,   [<4, 1>], 7);   // d_k = -175
Case(x^3 - x^2 + 4*x + 1,   [<2, 1>], 6);   // d_k = -335
quit;
