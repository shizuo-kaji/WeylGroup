# # Computation for the equivariant K-theory of G/B
# # by Shizuo Kaji

# it requires coxeter and weyl package by J.Stembridge
# http://www.math.lsa.umich.edu/~jrs/maple.html

# symbols
# e(i): elements in K(BT) in abstract coordinate
# u[i]: elements in K(G/B) in abstract coordinate
# y[i]: elements in K(BT); y[i]=1-e^e(i)
# x[i]: elements in K(G/B); x[i]=1-e^(-u[i])
#
# SK[w]: Grothendieck polynomial in K_T(G/B)
# SKD[w]: dual Grothendieck polynomial (representing the class of the boundary)
#
# look at the demo worksheet "BGGKT_example.mw" for the details.

with(coxeter); with(weyl);with(WeylOps);

# push-forward in K-theory
pushK := proc(f) local d; global R;
    return simplify(add(d, d=K2GKM(f/tangentK())));
end proc:

# evaluation at the fixed points for K-theory
evK := proc(weyl::list, f) local ff; global optypeK;
    if optypeK='x' then
        return eval(actK(weyl,f), [seq(x[i] = y[i]/(y[i]-1), i = 1 .. dimr(R))]);
    elif optypeK='u' then
        return eval(actK(weyl,f),[seq(u[i]=e(i), i=1..dimr(R))]);
    end if;
    return -infinity;
end proc:


# TODO: Cauchy formula for type A
CauchyK:=proc() global reduw,R ;local weyl;
 return add((-1)^(nops(weyl))*x2e(S[weyl])*S[weyl.longest_elt(R)],weyl=reduw);
end proc:

# isobaric BGG operator for simple reflection
isoBGG := proc(rt::integer, f, LR::symbol := 'R') local ff; global optypeK;
    if LR='R' then
        if optypeK='u' then
            return simplify( (f-exp(e2u(B[rt]))*actK([rt], f))/(1-exp(e2u(B[rt]))) );
        elif optypeK='x' then
            return simplify(((1-x[rt+1])*f - (1-x[rt])*actK([rt], f))/(x[rt]-x[rt+1]));
        end if;
    else
        return -infinity;
    end if;
end proc;

# isobaric-Id BGG operator for simple reflection
isoBGG_dem := proc(rt::integer, f, LR::symbol := 'R') local ff; global optypeK;
    return isoBGG(rt, f, LR)-f;
end proc;

# isobaric BGG operator for weyl words
isoBGGweyl := proc(weyl::list, f, func:='isoBGG', LR::symbol := 'R')
                 global optypeK; local i,temp,funct;
	temp := f;
	if type(f, list) then
        funct := 'isoBGG_GKM';
    else
        funct := func;
    end if;
	for i from nops(weyl) to 1 by -1 do
		temp := funct(weyl[i], temp, LR);
	end do;
	return temp;
end proc:


# top double Grothendieck polynomial
topK := proc () local k, j, i, temp; global R,P,optypeK;
    if optypeK='u' then
        if R = cat('A',rank(R)) then
            return mul(mul(1-exp(-u[i]+e(j)), j = 1 .. dimr(R)-i), i = 1 .. dimr(R)-1);
        elif R = cat('B',rank(R)) then
            return mul(mul( (1-exp(u[i]-e(j)))*(1-exp(u[i]+e(j))),
                                                  j = 1 .. i-1), i = 1 .. rank(R))
                  *mul(1-exp( (u[i]-e(i))/2 ), i = 1 .. rank(R));
        elif R = cat('C',rank(R)) then
            return mul(mul(1-exp(u[i]-e(j)), j = 1 .. i), i = 1 .. rank(R))
            *mul(mul(1-exp(u[i]+e(j)), j = 1 .. i-1), i = 1 .. rank(R));
        elif R = G2 then
            return (1-exp((-u[1]+u[2]-e2+e1)/2))*(1-exp(-u[2]+u[1]+e2-e3))
            *(1-exp(-u[2]+u[1]+e1-e3))*(1-exp(-u[1]+u[2]+e2-e3))
            *(1-exp(-u[1]+u[2]+e1-e3))*(1-exp(u[1]-2*u[2]+u[3]-e2+2*e1-e3));
        end if;
    elif optypeK='x' then
        if R = cat('A',rank(R)) then
            return mul(mul(x[i]+y[j]-x[i]*y[j], j = 1 .. dimr(R)-i), i = 1 .. dimr(R)-1);
        elif R = cat('B',rank(R)) then
#            return mul(mul( ((x[i]*y[j]-x[i]-y[j])/((x[i]-1)*(y[j]-1))) * ((x[i]-y[j])/(x[i]-1)) ),
#                                                  j = 1 .. i-1), i = 1 .. rank(R))
#                  *mul(1-exp( ((x[i]*y[j]-x[i]-y[j])/((x[i]-1)*(y[j]-1)))/2 ), i = 1 .. rank(R));
        elif R = cat('C',rank(R)) then
            return mul(mul( (x[i]*y[j]-x[i]-y[j])/((x[i]-1)*(y[j]-1)), j = 1 .. i), i = 1 .. rank(R))
            *mul(mul((x[i]-y[j])/(x[i]-1), j = 1 .. i-1), i = 1 .. rank(R));
        end if;
    end if;
    return -infinity;
end proc:

# double polynomial to GKM presentation in K-theory
K2GKM := proc(f) local weyl; global reduw;
    return ([seq(simplify(evK(weyl,f)), weyl = reduw)]);
end proc:

# enumerate Double Grothendieck polynomials
schubertpolysK := proc () global SK; local w,f;
  f:=topK();
  for w in reduw do
	 SK[w] := simplify(isoBGGweyl(inv(w).longest_elt(R),f));
  end do;
  print("The top double grothendieck poly is",f);
end proc:

# enumerate dual Double Grothendieck polynomials
# (classes of the ideal sheaf of the boundary)
schubertpolysKD := proc () global optype,SKD,SK,w0,R,P; local v,w,u,f,greater_weyl;
    greater_weyl := strong_bruhat();
    for w in reduw do
        SKD[w] := isoBGGweyl(inv(w),SK[w0],'isoBGG_dem');
#        u := w0.w;
#        SKD[w] := 0;
#        for v in greater_weyl[u] do
#            SKD[w] := SKD[w]+(-1)^(nops(v)+nops(u))*SK[v];
#        end do;
        SKD[w] := actK(w0,SKD[w],'L');
    end do;
    print("The top dual double grothendieck poly is",SKD[w0]);
end proc:

# enumerate dual Double Grothendieck polynomials using BGG operators
schubertpolysKD2 := proc () global SKD; local w,f;
  f:=topK();
  for w in reduw do
	 SKD[w] := simplify(isoBGGweyl(inv(w).longest_elt(R),f,'isoBGG_dem'));
  end do;
  print("The top dual double grothendieck poly is",f);
end proc:

# strong_bruhat order
strong_bruhat := proc() local beta,w,v,U; global reduw,P; option remember;
    for w in inv(reduw) do;
        U[w]:={w};
        for beta in P do;
            v:=e2ref(beta).w;
            if nops(v)>nops(w) then
                U[w] := {op(U[w]),op(U[v])};
            end if;
        end do;
    end do;
    return U;
end proc:

# K-theoretic first Chern class for the line bundle L_a[i]
c_K := proc(i::integer) global R,optypeK;
   if optypeK='x' then
       if R = cat('A',rank(R)) then
           return (x[i+1]-x[i]+x[i+1]*x[i]);
       end if;
   elif optypeK='u' then
        return 1-exp(-e2u(B[i]));
   end if;
end proc:

# K-theoretic top Chern class of the tangent bundle
tangentK := proc() global optypeK,R,P;
    if optypeK='x' then
        if R = cat('A',rank(R)) then
           return mul(mul((x[i]-x[j])/(x[i]-1),j=1..i-1),i=1..dimr(R));
        end if;
    elif optypeK='u' then
        return mul(1-exp(e2u(b)),b=P);
    end if;
    return -infinity;
end proc:

# Atiyah-Hirzebruch characteristic hom for double polynomials
P2XK := proc(f) local weyl, i; global SKD, reduw;
    return col(add(pushK(f*SKD[weyl])*XK[weyl],weyl=reduw));
end proc:

# Atiyah-Hirzebruch characteristic hom for double polynomials
P2XK2 := proc(f) local weyl, i; global reduw;
    return col(add(evK([],isoBGGweyl(weyl,f,'isoBGG_dem'))*XK[weyl],weyl=reduw));
end proc:

# covert a polynomial in x and y to 1-exp(-u[i]) and 1-exp(e(i))
x2exp := proc(f) local g; global R;
    g:=eval(f,[seq(x[i]=1-exp(-u[i]),i=1..dimr(R))]);
    return eval(g,[seq(y[i]=1-exp(e(i)),i=1..dimr(R))]);
end proc:

# The class of the dual bundle
dual := proc(f) local g; global R;
    g := eval(f, [seq(u[i] = -u[i], i = 1 .. dimr(R))]);
    g := eval(g, [seq(e(i) = -e(i), i = 1 .. dimr(R))]);
    return simplify(eval(g,[seq(x[i] = x[i]/(x[i]-1), i = 1 .. dimr(R)),
                   seq(y[i] = y[i]/(y[i]-1), i = 1 .. dimr(R))]));
end proc:

# reflection action on a symbol
# (symbols x,y can only be used in classical types)
refK := proc(rt::integer, f::indexed) local v,i,j,k; global R,B; option remember;
    i := op(1,f);
    if op(0,f) in {'x','y'} then
        v:=reflect(B[rt],e(i));
        if coeffs(v)=1 then
            return eval(v,[seq(e(i)=op(0,f)[i],i=1..dimr(R))]);
        elif coeffs(v)=-1 then
            return eval(v,[seq(e(i)=-dual(op(0,f)[i]),i=1..dimr(R))]);
        else
            print("this function works only for classical types")
        end if;
    elif op(0,f)='u' then
        return e2u(reflect(B[rt],e(i)));
    elif op(0,f)='a' then
        return add(root_coords(reflect(B[rt], B[i]),R)[j]*a[j],
                                                   j = 1 .. rank(R));
    else
        print("refK: not implemented");
    end if;
end proc:

# Weyl group action on polynomials
actK := proc(weyl::list, f, LR::symbol := 'R') local ff,t,rt; global R,optypeK;
    if nops(weyl)=0 then
        return f;
    elif nops(weyl)>1 then
        return procname(weyl[1..-2],procname([weyl[-1]],f,LR),LR);
    elif nops(weyl)=1 then
        rt := weyl[-1];
        if LR='R' then
            if optypeK = 'x' then
                return eval(f, [seq(x[i] = refK(rt,x[i]), i = 1 .. dimr(R))]);
            elif optypeK ='u' then
                return eval(f, [seq(u[i] = refK(rt,u[i]), i = 1 .. dimr(R))]);
            end if;
        elif LR='L' then
            if optypeK = 'x' then
                return eval(f, [seq(y[i] = refK(rt,y[i]), i = 1 .. dimr(R))]);
            elif optypeK ='u' then
                ff:= eval(f, [seq(e(i)=reflect(B[rt], e(i)),i = 1 .. dimr(R))]);
                return eval(ff, [seq(a[i] = refK(rt,a[i]), i = 1 .. rank(R))]);
            end if;
        end if;
    end if;
    print("error in actK:",weyl,f);
    return -infinity;
end proc;
