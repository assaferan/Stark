// stage 1: Stark's elements (u, v reduced exactly), recognition of P; writes P_<ell>.txt
load "hdr.m";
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
printf "chi2 on cosets: %o\n", [chi2(c) : c in cosets];
Write(Sprintf("labs_%o.txt", ell), Sprint([Sprint(RealField(60)!l) : l in labs]) : Overwrite:=true);
print "stage 1a done";
