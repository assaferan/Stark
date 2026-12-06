// Writes certificates/dasgupta.json, the exact data for Dasgupta's example
// (see test_dasgupta.m) that certify_stark.py checks with ball arithmetic:
//
//   magma -b certify_dasgupta.m
//   python3 certify_stark.py certificates/dasgupta.json

import "stark_unit.m" : WriteStarkCertificateData;

F<w> := CyclotomicField(3);
Fy<y> := PolynomialRing(F);
Kabs := OptimizedRepresentation(AbsoluteField(ext<F | [y^3 - y^2 + 5*y + 1, y^3 + y^2 - 2*y - 1]>));
K := RelativeField(F, Kabs);
WriteStarkCertificateData(K, "certificates/dasgupta.json");
quit;
