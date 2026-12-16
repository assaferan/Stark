# Stark

Magma code for Stark's elliptic units over imaginary quadratic fields
(H. M. Stark, *L-functions at s = 1. IV*, Adv. Math. 35 (1980)), and for the
computations in R. Zhang, *Stark units and cyclotomic Iwasawa theory over
complex cubic fields*, arXiv:2611.33349. All theorem numbers below refer to
that version.

## Files

- `stark_unit.m`: Stark's elements E(c) = Phi(u, v, theta)^(12 f) for an
  abelian extension K/F of an imaginary quadratic field F, their
  characteristic polynomial over F (`StarkCharPoly`), the Stark unit in K
  (`StarkUnitInK`), and the export for the certificate
  (`WriteStarkCertificateData`).
- `thm_a.m`: the Stark unit of Zhang's Theorem A for a cyclotomic
  extension K/k of a complex cubic field, built from the elliptic unit over
  the quadratic resolvent F: Proposition 3.4 and Lemma 3.10 when F is in K
  (`ThmAUnit`), and the descent of Lemma 3.5 when it is not
  (`ThmAUnitDescent`). Also the rank-2 units u_R, u_C of Theorem B
  (Proposition 4.14) when F is in K (`ThmBUnits`).
- `check_hecke.m`: checks a Theorem A unit against Magma's Hecke L-series,
  L'_S(0, chi) for every character of Gal(K/k) (`HeckeCheck`), and the
  Theorem B units against L''_S(0, chi) for every character of
  Gal(K^+/k) (`HeckeCheckRankTwo`).
- `certify_stark.py`: proves with ball arithmetic (Arb, through
  python-flint) that the recognised characteristic polynomial is exact.
- `certify_dasgupta.m`: writes `certificates/dasgupta.json` for Dasgupta's
  example.
- `certify_table.m`: writes `certificates/table_<n>.json` for the 28 fields
  of `table_hilbert_cyclotomic.m` (n is DTvW's number). All 28 certify: the
  characteristic polynomial of Stark's elliptic units, from which every
  Theorem A and B unit in the table is computed exactly, is exact by Stark's
  Lemmas 7 and 8. As for Dasgupta's example, this is relative to the ray
  classes and (u, v, theta) triples that Magma exports, which the
  certificate does not re-derive.
- `certify_choices.py`, `certify_choices.m`: the second half of the
  certificate. `ThmAUnit` and `ThmBUnits` choose some embeddings and
  automorphisms by comparing floating-point numbers: the place iota above
  the complex place of k, iotaR above the real place, the complex
  conjugation c, tau, the cyclotomic unit u_R, and the root E of the
  characteristic polynomial. `certify_choices.m` writes
  `certificates/choices_<n>.json` for the 28 table fields, and
  `certify_choices.py` proves each choice with ball arithmetic, from the
  isolated roots of the defining polynomial of K and, for E, the Stark
  certificate of the same field.
- `test_stark.m`: Stark units for small abelian extensions, checked against
  L'(0, chi) and Frobenius reciprocity. Needs
  [CHIMP](https://github.com/edgarcosta/CHIMP) next to this repository
  (`../CHIMP`).
- `test_dasgupta.m`: Theorem 1.2 of Appendix 1 (Dasgupta's example),
  checked exactly in K.
- `test_bcg.m`: Proposition 5.7 in Dasgupta's example, against the
  elliptic gamma values of Bergeron-Charollois-Garcia (arXiv:2311.04110,
  Section 2.4).
- `test_thm_a.m`: the Theorem A unit in Dasgupta's example agrees with
  Dasgupta's unit up to Euler factors.
- `test_thm_a_descent.m`, `test_lemma_3_10.m`: Theorem A units after the
  descent, and for K/Q ramified at one prime (Lemma 3.10), checked against
  Magma's Hecke L-series for every character of Gal(K/k).
- `test_thm_b.m`: the Theorem B units, checked against L''_S(0, chi), in
  Dasgupta's example and for K = kF (where L^+ = Q and uR = 1).
- `elliptic_gamma.m`: the elliptic gamma values Gamma_{a,h}(f b^-1) of
  Bergeron-Charollois-Garcia (Definition 5.1); `notes/elliptic_gamma_evaluation.tex`
  explains the method and its limits (fields with a large unit eta).
- `test_bcg_dtvw.m`: BCG's conjecture beyond cyclotomic extensions: for two
  of Dummit-Tangedal-van Wamelen's fields, where K = H_k(sqrt -eta) is a ray
  class field, the Gamma values are recognised (`GammaCharPoly`) as the
  conjugates of a unit of K of absolute value 1 at the real place.
- `test_dtvw_stark.m`: the Stark units of Dummit-Tangedal-van Wamelen for
  d_k = -931 and -1083 recovered from the Gamma values: eps^(N(a)-1) = r^W
  exactly in K, Stark's formula for every character against the Hecke
  L-series (`HeckeCheck` with `SPrimes`), and agreement with DTvW's table.
- `test_elliptic_gamma.m`: BCG's values for Dasgupta's example, the
  Felder-Varchenko identity and its SL_3(Z) cocycle form, the reduction
  against direct evaluation, and Proposition 5.7 (a single xi) for one field.
- `table_hilbert_cyclotomic.m`: the Theorem A and Theorem B units for the
  28 complex cubic fields k of class number 3 with |d_k| <= 4300 whose
  Hilbert class field is cyclotomic over k, with K = H_k F of degree 18,
  each checked against the Hecke L-series. The output is in
  `table_hilbert_cyclotomic.txt`. For 12 of the fields a finite place of S
  splits completely in K/k, so every L'_S(0, chi) vanishes and eps = 1
  (Remark 3.12).
- `table_rank2_units.m`: the Theorem B units uR and uC for the same 28
  fields, written out in full (minimal polynomials over Q, and the
  minimal polynomial of uC over k). The output is in
  `table_rank2_units.txt`.
- `notes/stark_absolute_value.tex`: Stark's formula for DTvW's unit eps_0
  up to a complex number of absolute value 1, for all 58 fields of their
  table, under GRH for the class groups and units. `notes/stark_abs_1083.m`
  does d_k = -1083, `notes/stark_abs_dtvw58.m` all 58 fields, and
  `notes/stark_abs_k_cert.m` certifies h_k = 3 and the fundamental unit of
  each base field without GRH. `notes/reciprocity_distribution.m` tests
  the distribution relation predicted by Conjecture R in six cases (output
  in `notes/reciprocity_distribution.txt`). `notes/reciprocity_law.tex` is a draft
  conjecture fixing the root of unity in BCG's conjecture.
- `old_code.m`: earlier code, kept for reference.

## Running

```
magma -b test_stark.m < /dev/null      # about 45 s
magma -b test_dasgupta.m < /dev/null   # about 6 s
magma -b test_bcg.m < /dev/null        # about 1 s
magma -b test_thm_a.m < /dev/null         # about 30 s
magma -b test_thm_a_descent.m < /dev/null  # about 25 s
magma -b test_lemma_3_10.m < /dev/null     # about 6 min
magma -b test_thm_b.m < /dev/null          # about 11 s
magma -b test_elliptic_gamma.m < /dev/null # about 8 s
magma -b test_bcg_dtvw.m < /dev/null       # about 4 s
magma -b test_dtvw_stark.m < /dev/null     # about 11 s
magma -b slow:=1 test_dtvw_stark.m < /dev/null  # adds d_k = -891 and -648, about 10 h
magma -b table_hilbert_cyclotomic.m < /dev/null  # about 65 min
magma -b table_rank2_units.m < /dev/null        # about 31 min
magma -b notes/stark_abs_1083.m < /dev/null    # about 3 s
magma -b notes/stark_abs_dtvw58.m < /dev/null  # a few minutes
magma -b notes/stark_abs_k_cert.m < /dev/null  # about 1 s
magma -b notes/reciprocity_distribution.m < /dev/null  # about 7 min

pip install python-flint
magma -b certify_dasgupta.m < /dev/null
python3 certify_stark.py certificates/dasgupta.json
magma -b certify_table.m < /dev/null      # about 2 min
for f in certificates/table_*.json; do python3 certify_stark.py $f; done
magma -b certify_choices.m < /dev/null    # about 60 min
for n in 1 2 3 4 5 6 7 8 12 16 19 20 27 28 29 31 32 33 34 35 43 44 45 46 47 48 49 56; do
  python3 certify_choices.py certificates/choices_$n.json certificates/table_$n.json
done
```
