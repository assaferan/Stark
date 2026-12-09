// Writes certificates/table_<n>.json for the 28 fields of
// table_hilbert_cyclotomic.m (n = DTvW's number): the exact data with which
// certify_stark.py proves, in ball arithmetic, that the characteristic
// polynomial of Stark's elliptic units E(c) for K/F, recognised by
// StarkCharPoly, is exact. K = kLF is built as in table_hilbert_cyclotomic.m,
// and RelativeField(F, K) is the field ThmAUnit passes to StarkUnitInK, so
// the certified polynomial is the one from which eps_F, the Theorem A unit
// eps and the Theorem B unit uC of the table are computed.
//
//   magma -b certify_table.m                 (all 28; which := "[1, 2]" for some)
//   for f in certificates/table_*.json; do python3 certify_stark.py $f; done

import "stark_unit.m" : WriteStarkCertificateData;
SetColumns(0);
_<x> := PolynomialRing(Rationals());

// DTvW number, d_k, polynomial of k (as in PARI's polredabs, which agrees
// with the tables) for the 28 fields with H_k cyclotomic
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

if not assigned which then which := [1..#fields]; else which := eval which; end if;
for i in which do
  num, dk, t := Explode(fields[i]);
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
  fn := Sprintf("certificates/table_%o.json", num);
  ok := IsSubfield(F, K); assert ok;   // RelativeField needs the embedding, as in ThmAUnit
  WriteStarkCertificateData(RelativeField(F, K), fn);
  printf "%o (d_k = %o): wrote %o, %o s\n", num, dk, fn, Cputime(T0);
end for;
quit;
