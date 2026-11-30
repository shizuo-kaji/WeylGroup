# # Draw weak and strong Bruhat diagram
# # by Shizuo Kaji

# it requires "coxeter and weyl" and "poset" packages by J.Stembridge

# http://www.math.lsa.umich.edu/~jrs/maple.html

with(posets);
with(coxeter); with(weyl);
with(WeylOps):

# Draw weak (left or right) bruhat diagram
#
# Example:
# H,L := wbruhat(F4, {}, 'L')
# plot_poset(H, labels = L, stretch = 1)

wbruhat := proc(R,roots::set:={},lr::symbol:='L',upto::nonnegint:=0)
    local labels,levels,words,idx,H,k,j,u,v,d;
    if not lr in {'L','R'} then error "expected side L or R" end if;
    if lr='R' and roots<>{} then error "right multiplication on cosets is undefined" end if;
    d := `if`(upto>0,upto,nops(pos_roots(R)));
    levels := PReducedWd(R,roots,d);
    words := [[],seq(op(u),u=levels)];
    idx := table([seq(words[k]=k,k=1..nops(words))]);
    H := NULL;
    for u in words do
        for j to rank(R) do
            if lr='L' then v := reduce([j,op(u)],R) else v := reduce([op(u),j],R) end if;
            if nops(v)=nops(u)+1 and assigned(idx[v]) then
                H := H,[idx[u],idx[v]];
            end if;
        end do;
    end do;
    labels := table([seq(k=convert(words[k],string),k=1..nops(words))]);
    return {H},eval(labels);
end proc:

# GKM graph: all reflection edges, oriented by increasing Bruhat length.
sbruhat := proc(R,roots::set:={},upto::nonnegint:=0)
    local B,P,d,levels,words,idx,vectors,rho,H,edge,k,j,b,v,target,u;
    B := base(R); P := pos_roots(R);
    d := `if`(upto>0,upto,nops(P));
    levels := PReducedWd(R,roots,d);
    words := [[],seq(op(u),u=levels)];
    rho := add(weights(R)[j],j={$1..rank(R)} minus roots);
    vectors := [seq(reflect(seq(B[j],j=u),rho),u=words)];
    idx := table([seq(vectors[k]=k,k=1..nops(words))]);
    edge := table(); H := NULL;
    for k to nops(words) do
        for b in P do
            if iprod(b,vectors[k])<=0 then next end if;
            v := reflect(b,vectors[k]);
            if assigned(idx[v]) then
                target := idx[v];
                edge[k,target] := root_coords(b,R);
                H := H,[k,target];
            end if;
        end do;
    end do;
    return {H},table([seq(k=[k,words[k]],k=1..nops(words))]),eval(edge);
end proc:

# check if v is minimal w.r.t. a reflection subgroup;
has_descent:=proc(w::list,refsub_gen::set,R) local ref;
  for ref in refsub_gen do
    if nops(reduce([op(w),op(ref)],R))<nops(w) then return true; end if;
 end do;
 return false;
end proc:

# reduced word w.r.t. a reflection subgroup
ref_reduce:=proc(w::list,refsub_gen::set,R) local u,v,neww,is_min;
    neww:=reduce(w,R);
    is_min:=false;
    while is_min=false do;
        is_min:=true;
        for u in refsub_gen do
            v:=reduce([op(neww),op(u)],R);
            if nops(v)<nops(neww) then
                neww:=v;
                is_min:=false;
            end if;
        end do;
    end do;
    return neww;
end proc:

# strong bruhat graph w.r.t. a reflection subgroup geenrated by
# (non-simple) roots
refbruhat:=proc(R,refsub::set:={},upto::nonnegint:=0) local H,i,j,r,u,v,w,len,closure,old,
    reps,newreps,oldreps,vects,newvects,oldvects,refsub_gen,udim,pos,ref,P,B,edge;
    B:=base(R); r:=rank(R);
    P:=pos_roots(R);
    udim := `if`(upto>0,upto,nops(P));

    if not refsub subset ({op(P)} union {seq(-u,u=P)}) then error "expected roots" end if;
    closure := refsub union {seq(-u,u=refsub)};
    do
        old := closure;
        closure := old union {seq(seq(reflect(ref,u),u=old),ref=refsub)};
        if closure=old then break end if;
    end do;
    refsub_gen:={};
    for ref in closure intersect {op(P)} do
        vec2fc(reflect(ref,interior_pt(R)),B,'w');
        refsub_gen:={op(refsub_gen),w};
    end do;

    # enumerate reduced words
	newvects := {interior_pt(R)};
    reps := [[]]; newreps := reps; vects := newvects;

    for len from 1 to udim do;
		oldvects := newvects; oldreps := newreps;
		newvects := []; newreps := [];
		for j to nops(oldvects) do
			for i to r do
				if 0 < iprod(B[i], oldvects[j]) then
                    v := reflect(B[i], oldvects[j]);
                    w := reduce([i, op(oldreps[j])], R);
					if not member(v, newvects) then
                        if not has_descent(w,refsub_gen,R) then
                            newreps := [op(newreps), w];
                            newvects := [op(newvects), v];
                        end if;
					end if
				end if
			end do
		end do;
		if newreps=[] then break; end if;
        reps := [op(reps), op(newreps)];
        vects := [op(vects), op(newvects)];
    end do;

    # edges
    edge := table(); H:=NULL;
    for j from 1 to nops(vects) do;
        for ref in P do
            if iprod(ref,vects[j])<0 then next; end if;
            vec2fc(reflect(ref,vects[j]),R,'w');
            w:=ref_reduce(w,refsub_gen,R):
            if member(w,reps,'pos') and nops(w)>nops(reps[j]) then
                if assigned(edge[j,pos]) then
                    edge[j,pos]:=[op(edge[j,pos]),root_coords(ref,R)];
                else
                    edge[j,pos]:=[root_coords(ref,R)];
                    H:=H, [j,pos];
                end if
            end if;
        end do;
    end do;
    return {H},table([seq(i = [i,reps[i]], i = 1 .. nops(reps))]),edge:
end proc:



