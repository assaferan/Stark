# Stark

Magma code for Stark's elliptic units over imaginary quadratic fields
(H. M. Stark, *L-functions at s = 1. IV*, Adv. Math. 35 (1980)), and for the
computations in R. Zhang, *The Stark conjectures for cyclotomic extensions of
complex cubic fields*, Section 5.3 (Dasgupta's example).

## Files

- `stark_unit.m`: Stark's elements E(c) = Phi(u, v, theta)^(12 f) for an
  abelian extension K/F of an imaginary quadratic field F, their
  characteristic polynomial over F (`StarkCharPoly`), the Stark unit in K
  (`StarkUnitInK`), and the export for the certificate
  (`WriteStarkCertificateData`).
- `certify_stark.py`: proves with ball arithmetic (Arb, through
  python-flint) that the recognised characteristic polynomial is exact.
- `certify_dasgupta.m`: writes `certificates/dasgupta.json` for Dasgupta's
  example.
- `test_stark.m`: Stark units for small abelian extensions, checked against
  L'(0, chi) and Frobenius reciprocity. Needs
  [CHIMP](https://github.com/edgarcosta/CHIMP) next to this repository
  (`../CHIMP`).
- `test_dasgupta.m`: Zhang's Theorem 5.12, checked exactly in K.
- `test_bcg.m`: Zhang's Proposition 5.10 in Dasgupta's example, against the
  elliptic gamma values of Bergeron-Charollois-Garcia (arXiv:2311.04110,
  Section 2.4).
- `old_code.m`: earlier code, kept for reference.

## Running

```
magma -b test_stark.m < /dev/null      # about 45 s
magma -b test_dasgupta.m < /dev/null   # about 6 s
magma -b test_bcg.m < /dev/null        # about 1 s

pip install python-flint
magma -b certify_dasgupta.m < /dev/null
python3 certify_stark.py certificates/dasgupta.json
```
