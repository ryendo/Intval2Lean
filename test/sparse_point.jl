using Test, Intval2Lean, SparseArrays

@testset "error-free sparse binary64 proposal" begin
    function check_candidate(a,b)
        x = Rational{BigInt}.(Matrix(a)) * Rational{BigInt}.(Matrix(b))
        c = sparse_product_candidate(a,b)
        @test c == sparse_product_candidate(a,b; skip_low=true)
        @test size(c) == size(x)
        @test nnz(c) == count(!iszero,x)
        for ij in CartesianIndices(x)
            z, q = x[ij], c[ij]
            @test q.lo <= z <= q.hi
            l,h = Float64(q.lo),Float64(q.hi)
            @test q == Bounds(l,h)
            @test isfinite(l) && isfinite(h) && (z == q.lo == q.hi ||
                (q.lo < z < q.hi && nextfloat(l) == h))
        end
    end
    tiny = nextfloat(0.0)
    # Signed zero, explicit zero, cancellation and rectangular shapes.
    check_candidate(sparse([1,1,1,2,2],[1,2,3,1,3],[0.1,-0.1,-0.0,0.25,1.0],3,3),
                    sparse([1.0 0.3; 1.0 -0.6; 0.0 -0.7]))
    check_candidate(spzeros(2,4),spzeros(4,3))
    check_candidate(sparse(reshape([tiny,-tiny,1.0,-1.0,floatmin(Float64)],5,1)),
                    sparse(reshape([0.5,1.0,tiny],1,3)))
    # Huge opposite terms cancel exactly, even if each would overflow a float.
    check_candidate(sparse([0x1p600 -0x1p600 0.1]),sparse(reshape([0x1p500,0x1p500,0.3],3,1)))
    check_candidate(sparse([1.0 0.0; 0.0 -1.0]),sparse([floatmax(Float64) 0.0; tiny 1.0]))
    check_candidate(sparse([nextfloat(1.0) 0.125; -0.3 prevfloat(1.0)]),
                    sparse([prevfloat(1.0) 0.25; 0.0 -0.9]))
    # One exact small product forces a retry of the low-low channel.
    check_candidate(sparse(fill(3.0,1,1)),sparse(fill(5.0,1,1)))
    @test first(Intval2Lean.sp_width(6,58,58)) == 20
    @test first(Intval2Lean.sp_width(12,93,93)) == 24
    single(x) = sparse(fill(x,1,1))
    @test_throws ProofWitnessUnavailable sparse_product_candidate(single(floatmax(Float64)), single(2.0))
    @test_throws ArgumentError sparse_product_candidate(single(Inf), single(0.0))
    @test_throws DimensionMismatch sparse_product_candidate(single(1.0),spzeros(2,3))
end

@testset "sparse point certificates" begin
    a = sparse([1//3 1//3 0; 0 0 -2//7; 0 0 0])
    b = sparse([3 0; -3 5; 1 0])
    c = sparse_bounds(3,2,[(1,2,(5//3,7//4)),(2,1,(-4//13,-1//4))])
    good = Formalization[]
    bad = Formalization[]
    for backend in (:sparse_point,:sparse_pairs)
        q = product_proof(a,b,c;backend)
        @test proof_info(q).checker == "SparsePoint"
        @test q.result == c
        @test issparse(q.result)
        @test q.source == product_proof(Matrix(a),Matrix(b),Matrix(c);backend).source
        push!(good, Intval2Lean.check_endpoints(q,(a,b,c)))
        z = spzeros(Int,1,1)
        r = spzeros(Int,1,2)
        push!(good, Intval2Lean.check_endpoints(product_proof(z,r,r;backend),(z,r,r)))
        # A higher column must never hide a negative residual in column zero.
        push!(bad,product_proof(z,r,[1 -1];backend))
        push!(bad,product_proof(z,r,[0 -1];backend))
        @test_throws ProofWitnessUnavailable product_proof(fill((0,1),1,1),z,z;backend)
        @test_throws ProofWitnessUnavailable product_proof(z,fill((0,1),1,1),z;backend)
        @test_throws ArgumentError formalize(:add,z,z;result=z,backend)
        @test_throws DimensionMismatch product_proof(a,a,c;backend)
        @test_throws ArgumentError product_proof(a,b,c;backend,certificate=1)
    end
    # A duplicate index in a noncanonical CSC.
    dup = SparseMatrixCSC(2,1,[1,3],[1,1],[1.,2.])
    @test_throws ArgumentError product_proof(dup,ones(1,1),ones(2,1);backend=:sparse_point)
    @test_throws ArgumentError sparse_product_candidate(dup,sparse(ones(1,1)))
    # A literal binary64 square and a non-dyadic output denominator.
    x = sparse([0.1 -0.5; 0.0 0.25])
    p = product_proof(x,x;backend=:sparse_point)
    @test occursin("theorem square ",p.source)
    @test p.result == sparse_product_candidate(x,x)
    checks = Intval2Lean.check_endpoints(p,(x,x,p.result))
    @test occursin("theorem endpoints ",checks.source)
    push!(good,checks)
    # Change only an entry of the independent reference, leaving the proven
    # matrix product intact. Even a wider correct enclosure is a mismatch.
    missing_zero = copy(x)
    missing_zero[2,1] = 1.0
    wider = p.result
    wider[2,1] = Bounds(0,1)
    for wrong in ((missing_zero,missing_zero,p.result), (x,x,wider))
        q = Intval2Lean.check_endpoints(p,wrong)
        @test occursin("theorem endpoints ",q.source)
        push!(bad,q)
    end
    # A separate right reference still has to be checked independently.
    q = Intval2Lean.check_endpoints(p,(x,missing_zero,p.result))
    @test !occursin("theorem endpoints ",q.source)
    push!(bad,q)
    # Test both alternative proofs on a genuine binary64 enclosure.
    for backend in (:sparse_pairs,:sparse_split)
        other = product_proof(x,x,p.result;backend)
        @test occursin("theorem square ",other.source)
        push!(good, Intval2Lean.check_endpoints(other,(x,x,p.result)))
    end
    # An unbalanced search tree must have exactly one leaf per right row.
    irregular = spdiagm(0 => [1,3,2,4,6,5,7])
    both = product_proof(irregular,irregular,irregular*irregular;backend=:sparse_pairs)
    @test count("(.word ",both.source) == 7
    push!(good,both)
    # A sufficient split test can reject a correct but too narrow claim.
    single = sparse(fill(1,1,1))
    push!(bad,product_proof(single,single,single;backend=:sparse_split))
    push!(good,product_proof(single,single,single;backend=:sparse_point))
    y = sparse([1 0; 1 1])
    u = [Bounds(1,4//3) Bounds(0,0); Bounds(2,2) Bounds(1,1)]
    v = product_proof(y,y,u;backend=:sparse_point)
    @test !occursin("theorem input_eq ",v.source)
    push!(good, Intval2Lean.check_endpoints(v,(y,y,u)))
    # Enough rows for a nontrivial append and an unequal last group.
    bigA = spdiagm(0 => fill(0.1,131))
    bigC = sparse_product_candidate(bigA,bigA)
    square = product_proof(bigA,bigA,bigC)
    @test square.source == product_proof(bigA,bigA,bigC;backend=:sparse_point).source
    @test occursin("sameRows_append",square.source)
    bound = Intval2Lean.check_endpoints(square,(bigA,bigA,bigC))
    @test occursin("SparseAudit.agree_append",bound.source)
    push!(good,bound)
    @test proof_info(product_proof(bigA,bigA,spzeros(131,131))).checker == "Quad"
    interval = sparse_bounds(16,16,[(1,1,(0,1))])
    @test proof_info(product_proof(interval,interval,interval)).checker == "Quad"
    # Support sequential generation and Lean checking on low-memory hosts.
    if abspath(PROGRAM_FILE) == (@__FILE__) && !isempty(ARGS)
        dir = only(ARGS)
        mkdir(dir)
        write_lean(joinpath(dir,"Valid.lean"),good;audit=true)
        for (i,claim) in enumerate(bad)
            write_lean(joinpath(dir,"Rejected$i.lean"),claim;audit=true)
        end
    else
        @test verify(good)
        for claim in bad
            @test_throws ProcessFailedException verify(claim)
        end
    end
end
