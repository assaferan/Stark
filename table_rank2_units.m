// The Theorem B units uR and uC (Zhang, arXiv:2611.33349, Proposition 4.14)
// for the 28 fields of table_hilbert_cyclotomic.m, written out in full:
// that table records only the minimal polynomial of uR and the degree of uC.
//
// For each field, with K = kLF and S as there, this prints the DTvW number,
// d_k, the polynomial of k, the primes under S, the minimal polynomial of uR
// over Q, the minimal polynomial over k of uC in K^+ = H_k (cubic, or linear
// when uC lies in k), the minimal polynomial of uC over Q, and the time.
// Output: table_rank2_units.txt.
//
// Every L''_S(0, chi) vanishes in table_hilbert_cyclotomic.txt for 12 fields
// (a finite place of S splits completely, as in Remark 3.12); this only forces
// uC into k. uC = 1 for 11 of them; entry 12 (d_k = -1323) is the exception,
// with uC = eta^-6 for DTvW's eta = 2 - 7^(1/3). For entry 28
// (d_k = -2548), uR = 1 as well: 13 = -1 mod 7 splits completely in L.
import "thm_a.m" : ThmBUnits;
SetColumns(0);
_<x> := PolynomialRing(Rationals());
fields := [
  <1, -588, x^3 - x^2 + 5*x + 1>, <2, -648, x^3 - 3*x - 10>,
  <3, -676, x^3 - x^2 - 4*x + 12>, <4, -891, x^3 + 6*x - 1>,
  <5, -931, x^3 - x^2 + 5*x - 6>, <6, -980, x^3 - x^2 + 5*x - 13>,
  <7, -1083, x^3 - x^2 - 6*x - 12>, <8, -1176, x^3 - x^2 - 2*x - 6>,
  <12, -1323, x^3 - 7>, <16, -1620, x^3 - 3*x - 8>,
  <19, -1960, x^3 - x^2 + 5*x + 15>, <20, -2028, x^3 - 26>,
  <27, -2303, x^3 - x^2 - 2*x - 27>, <28, -2548, x^3 - x^2 + 12*x + 8>,
  <29, -2695, x^3 + 7*x - 7>, <31, -2835, x^3 - 12*x - 19>,
  <32, -2888, x^3 - x^2 + 13*x + 7>, <33, -2891, x^3 - x^2 + 5*x + 8>,
  <34, -2891, x^3 - x^2 - 2*x - 20>, <35, -2891, x^3 - x^2 - 9*x + 36>,
  <43, -3332, x^3 - x^2 + 12*x - 20>, <44, -3564, x^3 + 6*x - 10>,
  <45, -3564, x^3 - 12*x - 28>, <46, -3675, x^3 - 35>,
  <47, -3724, x^3 - x^2 - 9*x - 13>, <48, -3724, x^3 - x^2 - 9*x + 29>,
  <49, -3807, x^3 + 15*x - 8>, <56, -4107, x^3 - 37>
];
for entry in fields do
  num, dk, t := Explode(entry);
  T0 := Cputime();
  k := NumberField(t);
  assert Discriminant(Integers(k)) eq dk;
  H := AbsoluteField(NumberField(HilbertClassField(k)));
  Ls := [S[1] : S in Subfields(H, 3) | IsNormal(S[1])];
  assert #Ls eq 1;
  L := Ls[1];
  F := QuadraticField(dk);
  K := OptimizedRepresentation(AbsoluteField(NumberField([t, DefiningPolynomial(L), DefiningPolynomial(F)])));
  assert Degree(K) eq 18;
  SigmaQ := PrimeDivisors(Integers()!Discriminant(Integers(K)));
  ok, embk := IsSubfield(k, K); assert ok;
  uR, uC, gamma, eps, data := ThmBUnits(K, embk(k.1), SigmaQ);
  // the distinct conjugates of uC over k, so Pk is its minimal polynomial
  conj := SetToSequence({data`act(g, uC) : g in data`Gk});
  _<X> := PolynomialRing(K);
  P := &*[X - c : c in conj];
  _<y> := PolynomialRing(k);
  Pk := Polynomial([c @@ embk : c in Coefficients(P)]);
  printf "%o | %o | %o | S above %o | uR: %o | uC over k: %o | uC over Q: %o | %o s\n",
    num, dk, t, SigmaQ, MinimalPolynomial(uR), Pk, MinimalPolynomial(uC), Cputime(T0);
end for;
quit;
