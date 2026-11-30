# # Comuting BGG operator and characteristic homomorphism
# # by Shizuo Kaji
# Uses the coxeter and weyl packages by J. R. Stembridge.
# E8gen.mpl: load definition for ring generators of E8/T

# global variables:
# R: Lie type
# B: simple roots
# redu[deg]: reduced words
# reduw: flattened list of reduced words
# w[i]: i-th fundamental weight
# a[i]: i-th simple root
# s[[]]: weyl group element
# X[weyl]: Schubert class corresponding to weyl
# S[weyl]: Schubert polynomial corresponding to weyl
# gam[deg],x[deg]: special generator
# rho[deg]: generators of the ideal in the Borel presentation

with(coxeter); with(weyl); with(WeylOps):

# convert poly in w[i] to that in ei
w2e := proc (wpol::polynom) global R,B; local j;
    return eval(wpol, [seq(w[j]=weights(R)[j], j=1..nops(B))]);
end proc;

# convert poly in gam[i] to that in w[i]
gen2w := proc (f::polynom) global R,B; local i;
    return eval(f, [seq(G[i] = gam[i], i = 1..15),
		seq(c[i] = c(i), i = 1 .. nops(B)),
		seq(T[i] = t[i], i = 0 .. 8)]);
end proc;

# listup all the monomials of degree "deg" consisting of "gens", whose degrees are specified by "degs"
list_monom := proc(gens::list,degs::list,d::nonnegint) local e,m,L;
    if d=0 then return {1} end if;
    if gens=[] then return {} end if;
    L := NULL;
    for e from 0 to iquo(d,degs[1]) do
        L := L,seq(gens[1]^e*m,m=procname(gens[2..-1],degs[2..-1],d-e*degs[1]));
    end do;
    return {L};
end proc:

# BGG operator for e-poly wrt any root
BGG_root := proc (vec::linear, f::polynom) global R; local i;
    return -simplify(
	     (f - subs([seq(e(i)=reflect(vec, e(i)),i=1..dimr(R))], f)) / vec);
end proc;

# BGG for w-poly by recursive computation using Leibniz-rule
BGG_w := proc (rt::integer, f::polynom) local i, j, term;
	if degree(f) < 1 then return 0
    elif type(f, monomial) then
		return -sum(ref_weight(rt)^i*w[rt]^(-i-1)*f, i=0..degree(f, w[rt])-1);
    elif op(0, f) = `+` then
		return expand(map2(procname, rt, f));
    elif op(0, f) = `*` then
		if type(op(1,f), 'rational') then
			return op(1,f)*procname(rt, f/op(1,f));
		end if;
		j := 1;
		for i to nops(f) do
		    if degree(op(i, f)) <= degree(op(j, f)) and length(op(i, f)) < length(op(j, f)) then
			j := i
		    end if
		end do;
		term[1] := op(j, f);
		term[2] := mul(op(i, f), i = 1 .. j-1)*mul(op(i, f), i = j+1 .. nops(f));
		return procname(rt, term[1])*term[2]+ref_rt(rt, term[1])*procname(rt, term[2]);
    elif op(0, f) = `^` then
	    term[1] := op(1, f);
	    return procname(rt, term[1])*add(term[1]^(i-1)*ref_rt(rt, term[1])^(op(2,f)-i),i=1..op(2,f));
    else
        error "unsupported input to the divided difference: %1", f;
    end if
end proc;

# BGG operator for e-poly
BGG_e := proc (rt::integer, f::polynom) global R,B; local i;
    return -simplify((f - subs([seq(e(i)=reflect(B[rt], e(i)),i=1..dimr(R))], f))
	      / B[rt]);
end proc;

# action of a simple reflection on a fundamental weight
ref_weight := proc (rt::integer) option remember; global R,B;
	return w[rt]-e2w(B[rt]);
end proc;

# simple reflection on a Schubert cycle
ref_weyl := proc(rt::integer,weyl::list) local a,j,v,u,w,temp;
                       global R,B; option remember;
	temp := X[weyl];
	w := weyl.[rt];
    if nops(w) > nops(weyl) then
		return X[weyl];
	end if;
	for a in pos_roots(B) do
       	 v := reflect(a,interior_pt(B));
     	 v := reflect(seq(B[j],j=w),v);
	  	  vec2fc(v,R,'u');    # u = w.s_a
		  if nops(u)=nops(weyl) then
			   temp := temp - iprod(2/iprod(a,a)*a,B[rt])*X[u];
          end if;
     end do;
     return temp;
end proc:

# simple reflection on a polynomial
ref_rt := proc (rt::integer, f::polynom) local ff; global R;
    if type(f, 'rational') then
        return f;
    else
        ff:=subs(w[rt]=ref_weight(rt), f);
        ff:=subs([seq(e(i)=reflect(B[rt], e(i)),i=1..dimr(R))],ff);
        if has(f,'X') then
            if type(ff, 'indexed') and op(0,ff)='X' then return ref_weyl(rt,op(1,ff));
            elif op(0,ff) =`+` or op(0,ff)=`*` then return map2(procname, rt, ff);
            elif op(0,ff) =`^` then return procname(rt,op(1,ff))^op(2,ff);
            end if;
        end if;
        return ff;
    end if;
end proc;

# weyl group action on polynomial
ref := proc(weyl, f::polynom);
    return WeylFunc(weyl,f,ref_rt);
end proc:

# Homogeneous components are selected by scaling the input variables.
# A Schubert variable has degree equal to the length of its word.
Char_components := proc(f::polynom, func::procedure, levels::list, dim::nonnegint,
                        schubert::truefalse := false)
    local q, var, scaled, part, d, result, word;
    if f=0 then return 0 end if;
    if schubert then
        scaled := expand(subs([seq(var=q^nops(op(1,var))*var, var=indets(f,indexed))], eval(f,X[[]]=1)));
    else
        scaled := expand(subs([seq(var=q*var, var=indets(f))], f));
    end if;
    result := coeff(scaled,q,0);
    for d from 1 to min(dim,degree(scaled,q)) do
        part := coeff(scaled,q,d);
        if part=0 then next end if;
        if d>nops(levels) then
            error "degree %1 requires more reduced words; initialize through length %1", d
        end if;
        result := result + add(WeylFunc(word,part,func)*X[word],word=levels[d]);
    end do;
    return result;
end proc:

Char := proc(f::polynom, func::procedure, roots::set, R) local levels, dim, i, df;
    if degree(f)<1 then return f end if;
    for i in roots do
        df := func(i,f);
        if df<>0 and procname(df,func,{},R)<>0 then
            error "the class does not descend through Levi node %1", i
        end if;
    end do;
    dim := nops(relative_roots(R,roots));
    levels := PReducedWd(R,roots,min(dim,degree(f)));
    return Char_components(f,func,levels,dim);
end proc:

Char_w := proc(f::polynom) global redu, flagdim, Levi, R; local g,i,df;
    g := gen2w(f);
    for i in Levi do
        df := BGG_w(i,g);
        if df<>0 and Char(df,BGG_w,{},R)<>0 then error "class does not descend through Levi node %1", i end if;
    end do;
    return Char_components(g,BGG_w,redu,flagdim);
end proc:

Char_X := proc(f::polynom) global redu, flagdim, Levi, R; local var,word;
    for var in indets(f) do
        if not type(var,indexed) or op(0,var)<>X then error "expected Schubert variables" end if;
        word := op(1,var);
        if word<>minrep(reduce(word,R),Levi) then error "expected a minimal Schubert index" end if;
    end do;
    return Char_components(f,BGG_X,redu,flagdim,true);
end proc:

Char_e := proc(f::polynom) global redu, flagdim, Levi, R; local i,df;
    for i in Levi do
        df := BGG_e(i,f);
        if df<>0 and Char(df,BGG_e,{},R)<>0 then error "class does not descend through Levi node %1", i end if;
    end do;
    return Char_components(f,BGG_e,redu,flagdim);
end proc:

# BGG operator for poly in "X[weyl]"
BGG_X := proc(rt::integer, f::polynom) local w,term,i;
    if degree(f) < 1 then return 0 end if;
    if type(f, 'indexed') and op(0,f)=`X` then
		w:=op(1,f).[rt];
		if nops(w)=0 then return 1;
			elif nops(w) < nops(op(1,f)) then return(X[w]);
			else return 0;
		end if;
    elif op(0, f) = `+` then
		return expand(map2(procname, rt, f));
    elif op(0, f) = `*` then
		if type(op(1,f), 'rational') then
			return op(1,f)*procname(rt, f/op(1,f));
		end if;
		term[1] := op(1, f);
		term[2] := mul(op(i, f), i = 2 .. nops(f));
		return expand(procname(rt, term[1])*term[2]
			+ref_rt(rt, term[1])*procname(rt, term[2]));
    elif op(0, f) = `^` then
	    term[1] := op(1, f);
	    return expand(procname(rt, term[1])*add(term[1]^(i-1)*ref_rt(rt, term[1])^(op(2,f)-i),i=1..op(2,f)));
    else
	    error "unsupported Schubert expression: %1", f
    end if;
end proc;


# top (point) cohomology class
top := proc (roots::set := Levi) local i, RP, lie_type, order; global R, B, P;
    lie_type := name_of(R);
    if roots <> {} then
        RP := relative_roots(R,roots);
        order := size(R)/size([seq(B[i],i=roots)]);
        if lie_type in {G2,F4,E6,E7,E8} then return mul(-e2w(i),i=RP)/order end if;
        return mul(-i,i=RP)/order;
    elif lie_type in {G2,F4,E6,E7,E8} then
        return mul(-e2w(i), i=P)/size(R);
    elif lie_type = cat('A',rank(R)) and rank(R)>1 then
        return mul(e(i)^(rank(R)-i+1), i=1..rank(R));
    elif lie_type = cat('B',rank(R)) then
        return (-1)^rank(R)*mul(e(i)^(2*i-1),i=1..rank(R))/2^rank(R);
    elif lie_type = cat('C',rank(R)) then
        return (-1)^rank(R)*mul(e(i)^(2*i-1),i=1..rank(R));
    end if;
    return mul(-i,i=P)/size(R);
end proc:

# enumerate Schubert polynomials by applying BGG to the top degree (or a given) class
schubertpolys := proc(f::polynom := 0, weyl::list := [], $)
    global S,R,reduw; local top_word,seed,word,suffix,func,d,full_top;
    full_top := longest_elt(R);
    top_word := `if`(weyl=[],full_top,reduce(weyl,R));
    func := `if`(name_of(R) in {G2,F4,E6,E7,E8},BGG_w,BGG_e);
    if f=0 then
        if top_word<>full_top then error "a Schubert seed polynomial is required" end if;
        seed := top({});
    else
        seed := expand(gen2w(f));
        d := nops(top_word);
        if degree(seed)<>d or ldegree(seed)<>d or WeylFunc(top_word,seed,func)<>1 then
            error "the seed must be homogeneous of the indexed degree and have coefficient one"
        end if;
        if top_word<>full_top and Char(seed,func,{},R)<>X[top_word] then
            error "the seed must represent the specified Schubert class"
        end if;
    end if;
    S := table();
    for word in reduw do
        suffix := inv(word).top_word;
        if nops(word)+nops(suffix)=nops(top_word) then
            S[word] := WeylFunc(suffix,seed,func);
        end if;
    end do;
end proc:

# polynomial representatives in given generators for Schubert classes in a given degree
Schubert_Polynomials := proc(gens::list,deg::nonnegint) global redu,flagdim;
    local i,j,k,f,degs,monoms,words,n,m,A,d,E,U,relations,seed;
    if deg=0 then return [1=1] end if;
    degs := [];
    for seed in gens do
        f := expand(gen2w(seed));
        if f=0 or degree(f)<1 or degree(f)<>ldegree(f) then
            error "expected homogeneous generators of positive degree"
        end if;
        degs := [op(degs),degree(f)];
    end do;
    monoms := convert(list_monom(gens,degs,deg),list);
    if deg>flagdim then return [seq(0=f,f=monoms)] end if;
    if deg>nops(redu) then error "initialize through degree %1",deg end if;
    words := redu[deg]; n := nops(words); m := nops(monoms);
    if m=0 then return [] end if;
    A := Matrix(m,n); d := 1;
    for i to m do
        f := Char_w(monoms[i]);
        for j to n do
            A[i,j] := coeff(f,X[words[j]]);
            d := ilcm(d,denom(A[i,j]));
        end do;
    end do;
    # Integral pairs (v,c) satisfy -v + c A = 0. The final m rows of
    # the unimodular row transformation span the integer left kernel.
    E := Matrix(n+m,n);
    for j to n do E[j,j] := -d end do;
    for i to m do for j to n do E[n+i,j] := d*A[i,j] end do end do;
    U := LinearAlgebra:-HermiteForm(E,method='integer',output='U');
    relations := LinearAlgebra:-HermiteForm(U[n+1..n+m,1..n+m],method='integer');
    return [seq(add(relations[k,j]*X[words[j]],j=1..n)
                =add(relations[k,n+i]*monoms[i],i=1..m),k=1..m)];
end proc:

## initialization for Lie types (using Toda-Watanabe basis for exceptional types)
setup := proc (lie_type, roots::set := {}, upto::nonnegint := 0) local i;
		global R, P, B, x, u, z, t, S, udim, flagdim, Levi, gam, rho, redu, reduw;
  forget(ref_weight);
  forget(ref_weyl);
  unassign('gam','t','x','u','z','S','rho');
  if lie_type=E8 and roots={} and upto=0 then
      error "E8/B has 696729600 elements; specify a positive length bound or Levi nodes"
  end if;

# type G2
  if lie_type = G2 then
    R := lie_type;
    t[1] := -w[1];
    t[2] := -w[1]+w[2];
    t[3] := 2*w[1]-w[2];
    rho[2] := w[2]^2+3*w[1]^2-3*w[1]*w[2];
    gam[3] := (1/2)*t[1]*t[2]*t[3];
# type F4
  elif lie_type = F4 then
    R := linalg[transpose](cartan_matrix(lie_type));
    t[1] := -w[4];
    t[2] := w[1]-w[4];
    t[3] := -w[1]+w[2]-w[4];
    t[4] := -w[2]+2*w[3]-w[4];
    t[0] := w[3]-2*w[4];
    gam[3] := (1/2)*c(3);
    gam[4] := (1/3)*c(4)-(2/3)*t[0]*c(3)+(8/3)*t[0]^4;
	rho[2] := c(2)-2*t[0]^2;
	rho[6] := gam[3]^2-3*t[0]^2*gam[4]-4*t[0]^3*gam[3]+8*t[0]^6;
	rho[8] := 3*gam[4]^2+6*t[0]*gam[3]*gam[4]-3*t[0]^4*gam[4]-13*t[0]^8;
# type E6 / P2
  elif lie_type = E6 then
    R := linalg[transpose](cartan_matrix(lie_type));
    t[1] := -w[1]+w[2];
    t[2] := w[1]+w[2]-w[3];
    t[3] := w[2]+w[3]-w[4];
    t[4] := w[4]-w[5];
    t[5] := w[5]-w[6];
    t[6] := w[6]; t[0] := w[2];
    gam[3] := c(3);
    gam[4] := c(4)+2*t[0]^4;
# type E7 / P2
  elif lie_type = E7 then
    R := linalg[transpose](cartan_matrix(lie_type));
    t[1] := -w[1]+w[2];
    t[2] := w[1]+w[2]-w[3];
    t[3] := w[2]+w[3]-w[4];
    t[4] := w[4]-w[5];
    t[5] := w[5]-w[6];
    t[6] := w[6]-w[7];
    t[7] := w[7];
    t[0] := w[2];
    gam[3] := 1/2*c(3);
    gam[4] := 1/3*(c(4)+2*t[0]^4);
    gam[5] := 1/2*(c(5)-t[0]*c(4)+t[0]^2*c(3)-2*t[0]^5);
    gam[9] := 1/2*(c(6)*c(3)+t[0]^2*c(7)-3*t[0]^3*c(6));
# type E8 / P2
  elif lie_type = E8 then
    R := linalg[transpose](cartan_matrix(lie_type));
    if FileTools:-Exists("src/maplesrc/E8gen.mpl") then
        read "src/maplesrc/E8gen.mpl";
    else
        read "E8gen.mpl";
    end if;
  else
    R := lie_type;
  end if;

  B := base(R);
  P := pos_roots(R);
  Levi := roots;
  flagdim := nops(relative_roots(R,roots));
  udim := `if`(upto>0,min(upto,flagdim),flagdim);
  redu := PReducedWd(R,roots,udim);
  reduw := [[],seq(op(i),i=redu)];
  print(lie_type, "mod the parabolic w.r.t", roots);
  return diagram(R);
end proc;

# apply function to w-poly by derivation rule
deriv := proc (f::polynom, func) local i, j, term;
    if degree(f) < 1 then return 0;
    elif type(f,name) or type(f,indexed) then return func(f);
    elif op(0, f) = `+` then
		return expand(map(procname, f, func));
    elif op(0, f) = `*` then
		if type(op(1,f), 'rational') then
			return op(1,f)*procname(f/op(1,f),func);
		end if;
		j := 1;
		for i to nops(f) do
		    if degree(op(i, f)) <= degree(op(j, f)) and length(op(i, f)) < length(op(j, f)) then
			j := i
		    end if
		end do;
		term[1] := op(j, f);
		term[2] := mul(op(i, f), i = 1 .. j-1)*mul(op(i, f), i = j+1 .. nops(f));
		return procname(term[1],func)*term[2]+term[1]*procname(term[2],func);
    elif op(0, f) = `^` then
	    return procname(op(1,f),func)*op(2,f)*op(1,f)^(op(2,f)-1);
    else
        error "unsupported input to the derivation: %1", f;
    end if
end proc;

# compute gradient of f defined by G; e_i in G are replaced by \partial/\partial e_i
grad:=proc(f::polynom, G::polynom) local idx;
  if degree(G) < 1 then return f*G;
  elif op(0,G)=symbol then;
  #       idx:=convert(G,string)[2..-1];
        return(diff(f, G));
      elif op(0, G) = `+` then
        return expand(map2(procname,f,G));
      elif op(0, G) = `*` then
        return(  procname(procname(f,op(nops(G),G)),mul(op(i,G) , i=1..nops(G)-1)) );
      elif op(0, G) = `^` then
        return(  procname(procname(f,op(1,G)), op(1,G)^(op(2,G)-1) )  );
      else
        error "unsupported differential operator: %1", G;
      end if
end proc:

# compute hessian of f w.r.t. ther basis U
hess:=proc(f,U) local A,i,j;
  A:=Matrix(nops(U),nops(U));
  for i from 1 to nops(U) do;
    for j from 1 to nops(U) do;
      A[i,j] := grad(f,U[i]*U[j]);
    end do;
  end do;
  return A;
end proc:

