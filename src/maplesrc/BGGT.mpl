# # Computation for the equivariant cohomology of G/B
# # by Shizuo Kaji

# it requires coxeter and weyl package by J.Stembridge
# http://www.math.lsa.umich.edu/~jrs/maple.html

# symbols
# e(i), a[i]: elements in H^*(BT) in abstract coordinate and root coordinate
# x[i], z[i]: elements in H^*(G/T) in abstract coordinate and root coordinate

# look at the demo worksheet "BGGT_example.mw" for the details.

with(coxeter); with(weyl);with(WeylOps);

# decompose a word into products of smaller words
# used in "double"
decomp := proc(weyl::list) local L, i, temp;
 if nops(weyl)=1 then return {[weyl]}; end if;
 temp:={};
 for i in descent(weyl) do
   for L in procname(weyl.[i]) do
     if nops(L)=1 then
	   temp:={op(temp), [op(L),[i]], [L[1].[i]]};
     else
       temp:={op(temp), [op(L),[i]], [op(1..-2,L),L[-1].[i]]};
     end if;
   end do;
 end do;
 return temp;
end proc:

# Enumerate subwords of "longweyl" which is equal to "weyl"
subwords := proc(weyl::list, longweyl::list) local i,L,W; global R;
  W := {};
  for L in combinat[choose]([seq(i,i=1..nops(longweyl))],nops(weyl)) do
    if reduce([seq(longweyl[i],i=L)], R)=weyl then
	   W:=W union {L};
    end if;
  end do;
  return W;
end proc;

## Utility Functions
# convert between e-poly and z-poly
e2x := proc(f::polynom);
	return eval(f,[seq(e(j)=x[j], j = 1 .. dimr(R))]);
end proc:
x2e := proc(f::polynom);
	return eval(f,[seq(x[j]=e(j) , j = 1 .. dimr(R))]);
end proc:
e2u := proc(f::polynom);
	return eval(f,[seq(e(j)=u[j], j = 1 .. dimr(R))]);
end proc:

# convert between a-poly and z-poly
a2z := proc(f::polynom);
	return eval(f,[seq(a[j]=z[j], j = 1 .. rank(R))]);
end proc:

z2a := proc(f::polynom);
    return eval(f,[seq(z[j]=a[j],j=1..rank(R))]);
end proc:

# BGG operator on GKM poly
BGG_GKM := proc(rt::integer, f::list(polynom), LR::symbol := 'R') local j,k,ff,v,u; global reduw, R, B, optype, Levi; option remember;
  if nops(f)<>nops(reduw) then error "expected one value per fixed point" end if;
  ff := [seq(0,j=1..nops(reduw))];
  if LR='R' then
    if Levi<>{} then error "right GKM operators require G/B" end if;
	for j from 1 to nops(reduw) do
		u := reflect(seq(B[reduw[j][k]],k=1..nops(reduw[j])),B[rt]);
		member(reduw[j].[rt],reduw,'v');
        if optype = 'e' then
            ff[j] := -simplify((f[j] - f[v])/u);
        else
            ff[j] := -simplify((f[j] - f[v])/e2a(u));
        end if;
	end do;
  elif LR='L' then
	for j from 1 to nops(reduw) do
		member(minrep([rt].reduw[j], Levi), reduw,'v');
        if optype = 'e' then
            ff[j]:=simplify((f[j]-subs({seq(e(i)=reflect(B[rt],e(i))
                                            ,i=1..dimr(R))},f[v]))/B[rt]);
        else
            ff[j]:=simplify((f[j]-subs({seq(a[i]=e2a(reflect(B[rt],B[i]))
                                            ,i=1..nops(B))},f[v]))/a[rt]);
        end if;
	end do;
  else error "expected side L or R" end if;
  return ff;
end proc:

# BGG on double polynomials
BGGT_e := proc(rt::integer, f::polynom, LR::symbol := 'R')
  if LR='R' then
    return -simplify((f - act([rt], f))/e2x(B[rt]));
  elif LR='L' then
    return simplify((f - act([rt], f, 'L'))/B[rt]);
  end if;
  error "expected side L or R";
end proc;
#
BGGT_a := proc(rt::integer, f::polynom, LR::symbol := 'R')
  if LR='R' then
      return -simplify((f - act([rt], f))/z[rt]);
  else
      return simplify((f - act([rt], f, 'L'))/a[rt]);
  end if;
  error "expected side L or R";
end proc;

# BGG operator for poly in "X[weyl]"
BGGT_X := proc(rt::integer,f::polynom,LR::symbol:='R')
    return GKM2X(BGG_GKM(rt,X2GKM(f),LR));
end proc:

# BGG operator for weyl words
BGGweylT := proc(weyl::list, f::{list(polynom),polynom}, LR::symbol := 'R')
                 global optype; local i,temp,func;
	temp := f;
	if type(f, list(polynom)) then
	   func := 'BGG_GKM';
    elif has(f,`X`) then
        func := 'BGGT_X';
    elif type(f, polynom) then
	   func := cat('BGGT_',optype);
    else
        error "unsupported input to the divided difference";
    end if;
	for i from nops(weyl) to 1 by -1 do
		temp := func(weyl[i], temp, LR);
	end do;
	return temp;
end proc:


# Weyl group action on polynomials
act := proc(weyl::list, f::ratpoly, LR::symbol := 'R') local ff,t,rt; global R,optype;
    if nops(weyl)=0 then
        return f;
    elif nops(weyl)>1 then
        return procname(weyl[1..-2],procname([weyl[-1]],f,LR),LR);
    elif nops(weyl)=1 then
        rt := weyl[-1];
        if LR='R' then
            ff:=eval(f, [seq(x[i] = subs([seq(e(j) = x[j], j = 1 .. dimr(R))],
                               reflect(B[rt], e(i))), i = 1 .. dimr(R))]);
            ff:=eval(ff, [seq(z[i] = add(root_coords(reflect(B[rt],B[i]),R)[j]*z[j],
                                               j = 1 .. rank(R)), i = 1 .. rank(R))]);
            return eval(ff,[seq(t=ref_weyl(rt,op(1,t),'R'), t=indetsX(ff))]);
       elif LR='L' then
            ff:= eval(f, [seq(e(i)=reflect(B[rt], e(i)),
                              i = 1 .. dimr(R))]);
            ff := eval(ff, [seq(a[i] = add(root_coords(reflect(B[rt], B[i]),R)[j]*a[j],
                                            j = 1 .. rank(R)), i = 1 .. rank(R))]);
            return eval(ff,[seq(t=ref_weyl(rt,op(1,t),'L'), t=indetsX(ff))]);
        end if;
    end if;
    error "unsupported Weyl action";
end proc;

# enumerate X in a polynomial
indetsX := proc(f) local t,V;
    V:=[];
    for t in indets(f) do
        if type(t,'indexed') and op(0,t)=`X` then
            V:=[op(V),t];
        end if;
    end do;
    return V;
end proc:

# Weyl group action on X
ref_weyl := proc(rt::integer,weyl::list, LR::symbol := 'R') local b,j,v,u,w,temp; global B;
    if LR = 'R' then
        if Levi<>{} then error "right action on Schubert classes requires G/B" end if;
        w := weyl.[rt];
        if nops(w) > nops(weyl) then
            return X[weyl];
        end if;
        temp := X[weyl]+act(w,B[rt],'L')*X[w];
        for b in pos_roots(B) do
            v := reflect(b,interior_pt(B));
            v := reflect(seq(B[j],j=w),v);
            vec2fc(v,R,'u');    # u = w.s_b
            if nops(u)=nops(weyl) then
                temp := temp - iprod(2/iprod(b,b)*b,B[rt])*X[u];
            end if;
        end do;
        return temp;
    elif LR = 'L' then
        w := [rt].weyl;
        if nops(w) > nops(weyl) then
            return X[weyl]
        else
            return -`if`(optype='a',a[rt],B[rt])*X[w]+X[weyl];
        end if;
    end if;
    error "expected side L or R";
end proc:

# evaluate poly at "w" by putting x[i]=w^{-1}e[i]
ev := proc(weyl::list, f::ratpoly) local ff; global R,optype;
      ff := eval(act(weyl,f), [seq(x[i] = e(i), i = 1 .. dimr(R))]);
      return eval(ff, [seq(z[i] = a[i], i = 1 .. rank(R))]);
end proc:

# orbit sum
orbit_sum := proc(f::polynom) global reduw,R;
  check_descent(f);
  return expand(add(ev(weyl,f), weyl=reduw)/nops(reduw));
end proc:

# push-forward in cohomology
push := proc(f::polynom) local d,weyl,b; global reduw,R,Levi,optype;
    check_descent(f);
    if optype='a' then
        d := mul(-a2z(e2a(b)), b=relative_roots(R,Levi));
    else
        d := mul(-e2x(b), b=relative_roots(R,Levi));
    end if;
    return normal(add(ev(weyl,f/d), weyl=reduw));
end proc:

# A Borel polynomial on G/P must be invariant under the Levi reflections.
check_descent := proc(f) local j; global Levi;
    for j in Levi do
        if normal(act([j],f)-f)<>0 then error "expected a Levi-invariant representative" end if;
    end do;
end proc:

# convert double polynomials to Schubert basis
P2X := proc(f::polynom) local weyl, temp, i; global R, redu;
    check_descent(f);
    temp := ev([],f);
    for i to min(degree(f),nops(redu)) do
      temp := temp+add(
    	  ev([],BGGweylT(weyl, f))*X[weyl], weyl=redu[i]);
    end do;
	return col(temp);
end proc:

# Convert GKM polynomials to Schubert basis using upper triangularity
GKM2X := proc (f::list(polynom)) local i, j, it, lc, ff; global reduw;
   if nops(f)<>nops(reduw) then error "expected one value per fixed point" end if;
   for it to nops(f) do
     if f[it] <> 0 then break; end if;
   end do;
   if nops(f) < it then return 0; end if;
   lc := normal(f[it]/GKM(reduw[it])[it]);
   if not type(lc,polynom) then error "values do not satisfy GKM divisibility" end if;
   ff := normal(zip(`-`, f, zip(`*`, lc, GKM(reduw[it]))));
   return col(lc*X[reduw[it]]+procname(ff));
end proc;

# Convert GKM polynomials to Schubert basis using right BGG operators
GKM2X2 := proc (f::list(polynom)) local i, deg, temp, weyl; global reduw;
    if Levi<>{} then return GKM2X(f) end if;
    if nops(f)<>nops(reduw) then error "expected one value per fixed point" end if;
    temp := f[1];
    deg := max(map(degree,f));
    for i to min(deg,nops(redu)) do
        temp := temp+add(BGGweylT(weyl, f)[1]*X[weyl], weyl=redu[i]);
    end do;
    return col(temp);
end proc;

# convert poly in "X" to Schubert basis
X2X := proc(f::polynom);
	return GKM2X(X2GKM(f));
end proc:

# Convert poly in "X" into GKM-poly
X2GKM := proc (f::polynom) local i, weyl; global reduw;
    return [seq(ev(reduw[i],eval(f,[seq(X[weyl]=GKM(weyl)[i],weyl=reduw)])),i=1..nops(reduw))];
end proc;

# convert double poly into GKM-poly
P2GKM := proc(f::polynom);
    check_descent(f);
    return ([seq(simplify(ev(w, f)), w = reduw)])
end proc:

# GKM polys (Billey's formula)
GKM :=proc(weyl::list, upto:=-1) option remember; global reduw;
 return [seq(GKM_internal(weyl,v),v=reduw[1..upto])];
end proc:

GKM_internal := proc(weyl::list, longweyl::list) local i,j,k,u,L,K,M; global R,B,optype;
  K := 0;
  for L in subwords(weyl, longweyl) do
    M := 1;
    for i from 1 to nops(weyl) do
      u := reflect(seq(B[longweyl[j]],j=1..L[i]-1), B[longweyl[L[i]]]);
	  if optype = 'e' then
	  	  M := M * u;
	  else
		  M := M * e2a(u);
	  end if;
	end do;
    K := K + M;
  end do;
  return simplify(K);
end proc:

# initialize for Lie type
setupT := proc (lie_type, roots::set :={}, $) local i;
     global R, B, P, S, ST, redu, udim, reduw, optype, optypeK, w0, Levi, SK, SKD;
  forget(GKM);
  forget(BGG_GKM);
  forget(refK); forget(strong_bruhat);
  unassign('S','ST','SK','SKD');

  R := lie_type;
  B := base(R);
  P := pos_roots(R);
    optype := 'e';
    if R = cat('A',rank(R)) and rank(R)>1 then
        optypeK := 'x'
    else
        optypeK := 'u'
    end if;
  if R=E8 and roots={} then error "setupT enumerates all fixed points; E8/B has 696729600" end if;
  Levi := roots;
  udim := nops(relative_roots(R,roots));
  redu := PReducedWd(R, roots, udim);
  reduw := [[],seq(op(i),i=redu)];
  w0 := longest_elt(R);
  return R;
end proc;

# TopSchubert poly
full_top := proc () local i; global R,P,optype;
    if optype='e' then
        if R=cat('A',rank(R)) and rank(R)>1 then
            return mul(x[i]^(rank(R)-i+1),i=1..rank(R));
        elif R=cat('C',rank(R)) then
            return (-1)^rank(R)*mul(x[i]^(2*i-1),i=1..rank(R));
        end if;
        return mul(-e2x(i),i=P)/size(R);
    end if;
    return mul(-a2z(e2a(i)),i=P)/size(R);
end proc:

top := proc() global R,Levi,optype,reduw; local i;
    if Levi={} then return full_top() end if;
    if optype='a' then return mul(-a2z(e2a(i)),i=relative_roots(R,Levi))/nops(reduw) end if;
    return mul(-e2x(i),i=relative_roots(R,Levi))/nops(reduw);
end proc:

# Full-flag point representative in equivariant cohomology.
full_topT := proc() global R,optype,w0; local i,j,T;
    if R=A1 then
        if optype='a' then return (a[1]-z[1])/2 end if;
        return (e1-x[1])/2;
    elif optype='e' then
        if R=cat('A',rank(R)) then
            return mul(mul(x[i]-e(j),j=1..rank(R)-i+1),i=1..rank(R));
        elif R=cat('B',rank(R)) or R=cat('C',rank(R)) then
            T := (-1)^rank(R)*mul(mul(x[i]-e(j),j=1..i),i=1..rank(R))
                 *mul(mul(x[i]+e(j),j=1..i-1),i=1..rank(R));
            if R=cat('B',rank(R)) then return T/2^rank(R) end if;
            return T;
        end if;
    end if;
    return double(w0);
end proc:

topT := proc() global R,w0,Levi; local top_word;
    top_word := minrep(w0,Levi);
    if top_word=[] then return 1 end if;
    return BGGweylT(inv(top_word).w0,full_topT());
end proc:

# enumerate Schubert polynomials
schubertpolys := proc () global S,reduw,w0; local w,f;
  f:=full_top();
  for w in reduw do
	 S[w] := simplify(BGGweylT(inv(w).w0,f));
  end do;
  print("The top schubert poly is",f);
end proc:

# enumerate Double Schubert polynomials
schubertpolysT := proc () global optype,ST,reduw,w0; local w,f;
  f:=full_topT();
  for w in reduw do
	 ST[w] := simplify(BGGweylT(inv(w).w0,f));
  end do;
  print("The top double schubert poly is",f);
end proc:

# single to double formula
# compute double Schubert poly "ST[weyl]" from single Schubert polys "S[]"
double := proc(weyl::list) global R,w0,optype; local parts,L,u,i,single_x,single_y,cvt,T;
    if weyl=[] then return 1 end if;
    parts := decomp(weyl);
    T := full_top();
    single_x := table(); single_y := table();
    cvt := `if`(optype='e',x2e,z2a);
    for L in parts do
        for u in L do
            if not assigned(single_x[u]) then
                single_x[u] := BGGweylT(inv(u).w0,T);
                single_y[u] := cvt(single_x[u]);
            end if;
        end do;
    end do;
    return add((-1)^nops(L)*mul(single_y[L[i]],i=1..nops(L)-1)
               *(single_y[L[-1]]-single_x[L[-1]]), L=parts);
end proc:

# double to single
single:=proc(f::polynom) local ff; global R;
    ff := eval(f,[seq(e(j) = 0, j = 1 .. dimr(R))]);
    return eval(ff, [seq(a[j] = 0, j = 1 .. rank(R))]);
end proc:

# Cauchy formula for type A
Cauchy:=proc() global R,Levi,reduw,w0; local weyl;
 if Levi<>{} or R<>cat('A',rank(R)) or optype<>'e' then error "Cauchy requires type A full flags in ambient coordinates" end if;
 return add((-1)^(nops(weyl))*x2e(S[weyl])*S[weyl.w0],weyl=reduw);
end proc:

# Chevalley formula computes "X[weyl]X[rt]"
Chev := proc(weyl::list,rt::integer) local j,v,u,temp,lambda; global R, B, P, Levi;
     if rt in Levi then error "expected a divisor node outside the Levi" end if;
     lambda := weights(R)[rt];
	 temp := 0;
     for v in P do
       	 vec2fc(reflect(seq(B[j], j = weyl),v,interior_pt(R)),R,'u');
         if nops(u)=nops(weyl)+1 and minrep(u,Levi)=u then
		   temp := temp + iprod(2/iprod(v,v)*v,lambda)*X[u];
         end if;
     end do;
     return (lambda-reflect(seq(B[j], j = weyl),lambda))*X[weyl]+temp;
end proc:

# collect terms in Schubert presentation
col := proc(f::algebraic) local g; global reduw;
    g := collect(simplify(f),[seq(X[weyl],weyl=reduw)]);
    return collect(g,[seq(XK[weyl],weyl=reduw)]);
end proc:

