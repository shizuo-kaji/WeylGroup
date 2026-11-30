# Run from the repository root with the local Stembridge packages installed.
restart:
read "data/coxeter.txt":
read "src/maplesrc/WeylOps.mpl":
read "src/maplesrc/BGG.mpl":

check_equal := proc(actual,expected)
    if normal(simplify(actual-expected))<>0 then
        error "obtained %1, expected %2",actual,expected
    end if;
end proc:

try
    setup(A3,{},1):
    check_equal(Char_e(1+e1),1+X[[1]]):
    try
        Char_e(e1^2):
        check_equal(0,1) # the out-of-range call must raise
    catch "degree %1 requires more reduced words; initialize through length %1":
    end try:
    setup(A3,{}):
    check_equal(Char_e(e1^2),X[[2,1]]):
    setup(A2):
    rel := Schubert_Polynomials([2*w[1]/3],1)[1]:
    check_equal(abs(coeff(lhs(rel),X[[1]])),2):
    check_equal(Char_w(rhs(rel)),lhs(rel)):
    setup(F4):
    check_equal(WeylFunc(longest_elt(R),top(),BGG_w),1):
    read "src/maplesrc/BGGT.mpl":
    read "src/maplesrc/BGGKT.mpl":
    setupT(C3):
    check_equal(BGGweylT(w0,top()),1):
    check_equal(ev(w0,topT()),GKM_internal(w0,w0)):
    setupT(A2,{1}):
    check_equal(nops(relative_roots(R,{1})),2):
    check_equal(orbit_sum(1),1):
    check_equal(push(top()),1):
    check_equal(push(topT()),1):
    check_equal(pushK(topK()),1):
    check_equal(push(mul(-e2x(b),b=relative_roots(R,{1}))),3):
    check_equal(pushK(tangentK()),3):
    check_equal(pushK(1),1):
    schubertpolysK():
    schubertpolysKD():
    for word in reduw do
        for v in reduw do
            check_equal(pushK(SK[word]*SKD[v]),`if`(word=v,1,0)):
        end do:
    end do:
    read "data/posets.txt":
    read "src/maplesrc/BGG_graph.mpl":
    edges,labels := wbruhat(A2,{1},'L'):
    check_equal(nops(edges),2):
    edges,labels,roots := sbruhat(A2,{1}):
    check_equal(nops(edges),3):
catch:
    lprint(lastexception):
    `quit`(1):
end try:
printf("Maple regression checks passed\n"):
quit:
