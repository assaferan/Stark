// Theorem A for cyclotomic K/k ramified over Q at a single prime p
// (Zhang, Lemma 3.8, with the descent of Lemma 3.5 when F is not in K).
//
// The unit is checked against Magma's Hecke L-series, independently of the
// elliptic units: Definition 2.1(i),
//     L'_S(0, chi) = -(1/W_K) sum_sigma chi(sigma) log|sigma(eps)|_w,
// for every character chi of Gal(K/k), with |x|_w = |iota(x)|^2 at the
// complex place w. Each chi is matched with a Hecke character of k through
// chi(Frob_P) = chi_H(P) at primes P of k outside S, and
// L'_S(0, chi) = L'(0, chi_H) prod_{P in S, P prime to cond chi_H} (1 - chi_H(P)),
// since L(0, chi_H) = 0 (the complex place of k splits completely in K).
// For chi trivial, L_S(s, chi) vanishes to order |S| - 1 >= 2 at s = 0.

import "thm_a.m" : ThmAUnitDescent, FrobeniusAt;

SetColumns(0);
_<X> := PolynomialRing(Rationals());

// K = kL with L the subfield of degree d of Q(zeta_N), N a power of p
procedure CheckOnePrime(fk, p, N, d)
  C := CyclotomicField(N);
  G, _, mG := AutomorphismGroup(C);
  H := [h : h in Subgroups(G) | h`order eq EulerPhi(N) div d][1]`subgroup;
  L := OptimizedRepresentation(AbsoluteField(FixedField(C, [mG(h) : h in H])));
  K := OptimizedRepresentation(AbsoluteField(NumberField([fk, DefiningPolynomial(L)])));
  k := NumberField(fk);
  ok, embk := IsSubfield(k, K);
  assert ok;
  beta := embk(k.1);
  t := Cputime();
  eps, iota, act, Gk := ThmAUnitDescent(K, beta, [p]);
  time_eps := Cputime(t);
  W := #TorsionUnitGroup(K);
  OK := Integers(K);
  CC := ComplexField(30);
  logs := AssociativeArray();
  for s in Gk do logs[s] := 2*Log(Abs(iota(act(s, eps)))); end for;

  // the Frobenius in Gal(K/k) at primes of k outside S
  Ok := Integers(k);
  frob := [];
  for ell in [ell : ell in PrimesUpTo(300) | ell ne p] do
    for P in Factorization(ell*Ok) do
      PK := Factorization(ideal<OK | [OK!embk(x) : x in Generators(P[1])]>)[1][1];
      Append(~frob, <P[1], FrobeniusAt(Gk, act, OK, PK, Norm(P[1]))>);
    end for;
  end for;
  assert #{f[2] : f in frob} eq #Gk;

  // Hecke characters of k of conductor dividing N infinity that factor
  // through Gal(K/k)
  HC := HeckeCharacterGroup(N*Ok, [1]);
  chis := [chi : chi in Elements(HC) |
    &and[CC!chi(f[1]) eq CC!chi(g[1]) : f, g in frob | f[2] eq g[2]] and
    &and[CC!chi(f[1]) eq 1 : f in frob | IsIdentity(f[2])]];
  assert #chis eq #Gk;
  SP := [P[1] : P in Factorization(p*Ok)];
  worst := 0;
  biggest := 0;
  for chi in chis do
    val := func<s | CC!chi([f[1] : f in frob | f[2] eq s][1])>;
    reg := -(1/W)*&+[val(s)*logs[s] : s in Gk];
    if IsTrivial(chi) then
      LS := CC!0;
    else
      chip := AssociatedPrimitiveCharacter(chi);
      Lser := LSeries(chip);
      LSetPrecision(Lser, 30);
      cond := Conductor(chip);
      LS := Evaluate(Lser, 0 : Derivative := 1) *
        &*([CC!1] cat [1 - CC!chip(P) : P in SP | Valuation(cond, P) eq 0]);
    end if;
    worst := Max(worst, Abs(LS - reg));
    biggest := Max(biggest, Abs(LS));
  end for;
  printf "k: %o, K = kL with [L:Q] = %o, S above %o: [K:Q] = %o, eps of degree %o in %o s, max |L'_S(0, chi)| = %o, max error %o over %o characters\n",
    fk, d, p, Degree(K), Degree(MinimalPolynomial(eps)), time_eps, ChangePrecision(biggest, 6), ChangePrecision(worst, 3), #chis;
  assert worst lt 10^-20;
end procedure;

// k = Q(x^3 + x + 1) of discriminant -31, L the subfield of Q(zeta_31) of
// degree 6, which contains F = Q(sqrt -31)
CheckOnePrime(X^3 + X + 1, 31, 31, 6);
// k = Q(3^(1/3)) of discriminant -243, L = Q(zeta_9), F = Q(sqrt -3)
CheckOnePrime(X^3 - 3, 3, 9, 6);
// the same k with L = F = Q(zeta_3): K/F is still ramified above 3
CheckOnePrime(X^3 - 3, 3, 3, 2);
// K = kF the Hilbert class field of F = Q(sqrt -31), unramified over F:
// eps = 1 and every L'_S(0, chi) vanishes
CheckOnePrime(X^3 + X + 1, 31, 31, 2);
// The descent case is vacuous here: if F is not in K, then L has odd degree
// (the even degree subfields of Q(zeta_N) contain F), so L is totally real,
// every chi is trivial at the real place of k, L_S(s, chi) vanishes to
// order >= 2 and eps is a root of unity. This checks the code path only.
CheckOnePrime(X^3 + X + 1, 31, 31, 3);
print "Lemma 3.8 units match L'_S(0, chi)";
