// exact L(0) values on the Q side, and the unit itself
load "unit.m";
// B_{1,chi}
B1:=func<c | &+[ a*c(a) : a in [1..Conductor(c)-1] ]/Conductor(c)>;
psi5:=KroneckerCharacter(5);
c2:=DirichletGroup(65,CyclotomicField(4))!chiQ * DirichletGroup(65,CyclotomicField(4))!psi5;
print "-B1(chiQ) =", -B1(chiQ), "  -B1(chiQ psi) =", -B1(c2);
v:=[Round(xs[1,j]) : j in [1..Ncols(xs)]];
eps:=&*[ gens[j]^v[j] : j in [1..#gens] ];
epsK:=Kopt!eps;
print "eps min poly over Q:", MinimalPolynomial(epsK);
d:=&*[ gens[j]^(v[j] div 2) : j in [1..#gens] ];
print "delta min poly over Q:", MinimalPolynomial(Kopt!d);
print "eps/delta^2 =", Kopt!eps/(Kopt!d)^2;
mk:=MinimalPolynomial(Krel!(Inverse(phi)(epsK)));
print "eps min poly over k:", mk;
print "|eps| at the 8 places:", [Abs(conj(epsK)[i]) : i in reps];
