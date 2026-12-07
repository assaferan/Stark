// Theorem A and Theorem B Stark units (Zhang, arXiv:2611.33349) for the
// cyclotomic counterparts of the extensions in Dummit-Tangedal-van Wamelen,
// "Stark's conjecture over complex cubic number fields", Math. Comp. 73
// (2004).
//
// DTvW take each complex cubic field k of class number 3 with
// |d_k| <= 4300 (58 fields) and K = H_k(sqrt -eta), eta a fundamental unit.
// That K is never cyclotomic over k: k(sqrt -eta) is not k(sqrt m) for a
// rational m. For 28 of the 58 fields, though, the Hilbert class field is
// H_k = kL with L cyclic cubic over Q, and then K = H_k F = kLF, with F the
// quadratic resolvent of k, is cyclotomic over k with Gal(K/k) cyclic of
// order 6 and K^+ = H_k. For entry 1 (d_k = -588) this is Dasgupta's
// example.
//
// For each such field, with S the places of k above infinity and the primes
// ramified in K/Q, this computes the Stark unit eps of Theorem A for
// (K/k, S, w) and the units uR, uC of Theorem B for (K^+/k, S), checks them
// against Magma's Hecke L-series (HeckeCheck, HeckeCheckRankTwo), and
// prints: the DTvW number, d_k, the polynomial of k, the conductor of L,
// the primes under S, the characteristic polynomial of eps for K/k (the
// minimal polynomial over k when K = k(eps), (y - 1)^6 when eps = 1), iota(eps) for
// the embedding iota defining w, the largest |L'_S(0, chi)| and the error,
// the minimal polynomial of uR, the degree of uC, the largest
// |L''_S(0, chi)| and the error, and the time. Lines starting with # report
// progress.

import "thm_a.m" : ThmBUnits;
import "check_hecke.m" : HeckeCheck, HeckeCheckRankTwo;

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

procedure RunField(entry)
  num, dk, t := Explode(entry);
  T0 := Cputime();
  k := NumberField(t);
  assert Discriminant(Integers(k)) eq dk;
  H := AbsoluteField(NumberField(HilbertClassField(k)));
  Ls := [S[1] : S in Subfields(H, 3) | IsNormal(S[1])];
  assert #Ls eq 1;
  L := Ls[1];
  condL := Minimum(Conductor(AbelianExtension(L)));
  F := QuadraticField(dk);
  dF := Discriminant(Integers(F));
  K := OptimizedRepresentation(AbsoluteField(NumberField([t, DefiningPolynomial(L), DefiningPolynomial(F)])));
  assert Degree(K) eq 18;
  SigmaQ := PrimeDivisors(Integers()!Discriminant(Integers(K)));
  ok, embk := IsSubfield(k, K);
  assert ok;
  printf "# %o: K built, %o s\n", num, Cputime(T0);
  uR, uC, gamma, eps, data := ThmBUnits(K, embk(k.1), SigmaQ);
  printf "# %o: units, %o s\n", num, Cputime(T0);
  iota := data`iota;
  act := data`act;
  Gk := data`Gk;
  N := LCM(condL, Abs(dF));
  worst, biggest := HeckeCheck(K, embk, eps, iota, act, Gk, SigmaQ, N);
  printf "# %o: rank 1 checked, %o s\n", num, Cputime(T0);
  worst2, biggest2 := HeckeCheckRankTwo(K, embk, uR, uC, iota, act, Gk, data`c, SigmaQ, N);
  // the characteristic polynomial of eps for K/k: its minimal polynomial
  // over k when K = k(eps), which holds unless a finite place of S splits
  // completely in K/k (Corollary 3.11, Remark 3.12)
  _<X> := PolynomialRing(K);
  P := &*[X - act(s, eps) : s in Gk];
  _<y> := PolynomialRing(k);
  f := Polynomial([c @@ embk : c in Coefficients(P)]);
  z := iota(eps);
  printf "%o | %o | %o | cond L = %o | S above %o | %o | eps = %o + %o i | max |L'_S| = %o | error %o | uR: %o | deg uC = %o | max |L''_S| = %o | error %o | %o s\n",
    num, dk, t, condL, SigmaQ, f, ChangePrecision(Real(z), 8), ChangePrecision(Imaginary(z), 8),
    ChangePrecision(biggest, 8), ChangePrecision(worst, 3),
    MinimalPolynomial(uR), Degree(MinimalPolynomial(uC)),
    ChangePrecision(biggest2, 8), ChangePrecision(worst2, 3), Cputime(T0);
  assert worst lt 10^-20 and worst2 lt 10^-20;
end procedure;

if not assigned which then which := [1..#fields]; else which := eval which; end if;
for i in which do RunField(fields[i]); end for;
