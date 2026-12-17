// stage 1: Stark's elements (u, v reduced exactly), recognition of P; writes P_<ell>.txt
load "hdr7.m";
t:=Cputime();
printf "ell = %o: conductor norm %o, f = %o, #J = %o\n", ell, Norm(frakf), f, #J;
UF,mUF:=UnitGroup(OF); printf "w(f) = %o\n", #[t : t in UF | mUF(t)-1 in frakf];
D:=[[<u - Floor(u), v - Floor(v), th> where u,v,th := MyData(c*j, frakf, StarkEmbedding(E2, ComplexField(30))) : j in J] : c in cosets];
EC:=function(prec)
  CC:=ComplexField(prec); emb:=StarkEmbedding(E2, CC);
  return [ &*[ SiegelPhi(CC!t[1], CC!t[2], emb(E2!t[3]))^(12*f) : t in d] : d in D], emb;
end function;
st,emb:=EC(60);
labs:=[Log(Abs(z)) : z in st];
printf "log|E(c)| = %o, sum %o  [%o s]\n", [RealField(12)!l : l in labs], RealField(5)!&+labs, Cputime(t);
size:=&+[Max(0,Log(10,Abs(z))) : z in st];
t:=Cputime(); st,emb:=EC(Ceiling(size)+100); CC:=Parent(st[1]);
printf "values at %o digits [%o s]\n", Ceiling(size)+100, Cputime(t);
t:=Cputime();
CX<X>:=PolynomialRing(CC); Pc:=&*[X - z : z in st];
g:=emb(E2!F.1); coeffs:=[]; worst:=0;
for c in Coefficients(Pc) do xx,err:=RecogniseInImagQuad(c, F, g); worst:=Max(worst,err); Append(~coeffs,xx); end for;
printf "recognised P, worst error %o [%o s]\n", RealField(5)!worst, Cputime(t);
Write("P_448.txt", Sprint([Eltseq(c) : c in coeffs]) : Overwrite:=true);
Write("labs_448.txt", Sprint([Sprint(RealField(60)!l) : l in labs]) : Overwrite:=true);
// certificate data for certify_stark.py
q:=func<x | Sprintf("\"%o\"", Rationals()!x)>;
pair:=func<x | Sprintf("[%o, %o]", q(Eltseq(x)[1]), q(Eltseq(x)[2]))>;
im_sign:=Sign(Im(StarkEmbedding(E2,ComplexField(30))(E2!F.1)));
cos:=[ "[" cat Join([Sprintf("[%o, %o, %o, %o]", q(t[1]), q(t[2]), q(Eltseq(t[3])[1]), q(Eltseq(t[3])[2])) : t in d], ", ") cat "]" : d in D];
json:=Sprintf("{\"F\": [%o],\n \"F1_im_sign\": %o,\n \"degree\": %o,\n \"exponent\": %o,\n \"cosets\": [\n  %o\n ],\n \"P\": [%o]\n}\n",
  Join([q(c) : c in Eltseq(DefiningPolynomial(F))], ", "), im_sign, Degree(E2), 12*f, Join(cos, ",\n  "), Join([pair(c) : c in coeffs], ", "));
Write("cert_448.json", json : Overwrite:=true);
print "stage 1 done";
