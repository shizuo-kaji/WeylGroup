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
    error "unsupported coordinate system or action";
end proc:


# exp(beta) in the line-bundle variables.
bundle_character := proc(beta) global R,optypeK; local i;
    if optypeK='x' then
        return mul((1-x[i])^(-coeff(beta,e(i))),i=1..dimr(R));
    elif optypeK='u' then
        return exp(e2u(beta));
    end if;
    error "expected K coordinates x or u";
end proc:

isoBGG := proc(rt::integer,f,$) global B; local q;
    q := bundle_character(B[rt]);
    return simplify((f-q*actK([rt],f))/(1-q));
end proc:

isoBGG_dem := proc(rt::integer,f,$);
    return isoBGG(rt,f)-f;
end proc:

isoBGGweyl := proc(weyl::list,f,func:='isoBGG',$) local i,g;
    if type(f,list) then error "expected a Borel representative" end if;
    g := f;
    for i from nops(weyl) to 1 by -1 do g := func(weyl[i],g) end do;
    return g;
end proc:

# top double Grothendieck polynomial
full_topK := proc() global R,B,optypeK; local i,j;
    if R=A1 and optypeK='u' then
        return 1-exp(e2u(B[1])/2-B[1]/2);
    elif R=cat('A',rank(R)) and rank(R)>1 then
        if optypeK='u' then
            return mul(mul(1-exp(-u[i]+e(j)),j=1..dimr(R)-i),i=1..dimr(R)-1);
        elif optypeK='x' then
            return mul(mul(x[i]+y[j]-x[i]*y[j],j=1..dimr(R)-i),i=1..dimr(R)-1);
        end if;
    elif R=cat('C',rank(R)) then
        if optypeK='u' then
            return mul(mul(1-exp(u[i]-e(j)),j=1..i),i=1..rank(R))
                 *mul(mul(1-exp(u[i]+e(j)),j=1..i-1),i=1..rank(R));
        elif optypeK='x' then
            return mul(mul((x[i]*y[j]-x[i]-y[j])/((x[i]-1)*(y[j]-1)),j=1..i),i=1..rank(R))
                 *mul(mul((x[i]-y[j])/(x[i]-1),j=1..i-1),i=1..rank(R));
        end if;
    end if;
    error "no integral top-class formula in these coordinates; use Sage K.grothendieck_polynomial";
end proc:

topK := proc() global w0,Levi; local top_word;
    top_word := minrep(w0,Levi);
    if top_word=[] then return 1 end if;
    return isoBGGweyl(inv(top_word).w0,full_topK());
end proc:

check_descentK := proc(f) global Levi; local j;
    for j in Levi do
        if simplify(actK([j],f)-f)<>0 then error "expected a Levi-invariant representative" end if;
    end do;
end proc:

# double polynomial to GKM presentation in K-theory
K2GKM := proc(f) local weyl; global reduw;
    check_descentK(f);
    return ([seq(simplify(evK(weyl,f)), weyl = reduw)]);
end proc:

# enumerate Double Grothendieck polynomials
schubertpolysK := proc () global SK; local w,f;
  f:=full_topK();
  for w in reduw do
	 SK[w] := simplify(isoBGGweyl(inv(w).longest_elt(R),f));
  end do;
  print("The top double grothendieck poly is",f);
end proc:

# Upper intervals in the parabolic Bruhat order, via root reflections.
strong_bruhat := proc() local beta,w,v,U; global reduw,P,Levi; option remember;
    for w in inv(reduw) do
        U[w] := {w};
        for beta in P do
            v := minrep(e2ref(beta).w,Levi);
            if nops(v)>nops(w) then U[w] := U[w] union U[v] end if;
        end do;
    end do;
    return eval(U);
end proc:

# The Euler-dual basis consists of boundary ideals of the standard
# Schubert varieties. Invert incidence on W^P, then translate by w0.
schubertpolysKD := proc() global SKD,SK,w0,Levi,reduw;
    local intervals,ideal,w,v,opposite;
    intervals := strong_bruhat();
    ideal := table();
    for w in inv(reduw) do
        ideal[w] := SK[w]-add(ideal[v],v=intervals[w] minus {w});
    end do;
    for w in reduw do
        opposite := minrep(w0.w,Levi);
        SKD[w] := actK(w0,ideal[opposite],'L');
    end do;
end proc:

c_K := proc(i::posint) global R,B,Levi; local j;
    if i>rank(R) then error "invalid root index" end if;
    for j in Levi do
        if iprod(B[j],B[i])<>0 then error "the line bundle does not descend to G/P" end if;
    end do;
    return 1-bundle_character(-B[i]);
end proc:

tangentK := proc() global R,Levi; local b;
    return mul(1-bundle_character(b),b=relative_roots(R,Levi));
end proc:

# Atiyah-Hirzebruch characteristic hom for double polynomials
P2XK := proc(f) local weyl, i; global SKD, reduw;
    return col(add(pushK(f*SKD[weyl])*XK[weyl],weyl=reduw));
end proc:

# Atiyah-Hirzebruch characteristic hom for double polynomials
P2XK2 := proc(f) local weyl, i; global reduw;
    check_descentK(f);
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
            error "x and y require a signed-permutation action"
        end if;
    elif op(0,f)='u' then
        return e2u(reflect(B[rt],e(i)));
    elif op(0,f)='a' then
        return add(root_coords(reflect(B[rt], B[i]),R)[j]*a[j],
                                                   j = 1 .. rank(R));
    else
        error "unknown K-theory coordinate";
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
    error "unsupported coordinate system or action";
end proc;
