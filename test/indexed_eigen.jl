using LinearAlgebra: Diagonal, SymTridiagonal
using SparseArrays: sparse

@testset "indexed eigenvalues of symmetric pencils" begin
    @test :eigenindex in operations()
    dense = [2 1;1 2]
    repeated = [2 0 0;0 2 0;0 0 4]
    clustered = eigen_proof(repeated,2;index=2)
    @test_throws ProofWitnessUnavailable indexed_eigen_proof(repeated,3,2)
    @test_throws ArgumentError indexed_eigen_proof(dense,0,1)
    @test_throws ArgumentError indexed_eigen_proof(dense,3,1)
    @test_throws ArgumentError indexed_eigen_proof([1 5;0 2],1,1)
    @test_throws ProofWitnessUnavailable indexed_eigen_proof(dense,1,(0,4);mass=[1 2;2 1])
    @test_throws DimensionMismatch indexed_eigen_proof(dense,1,1;mass=ones(Int,1,1))
    uncertain = [Bounds(2,21//10) Bounds(9//10,1);Bounds(9//10,1) Bounds(2,21//10)]
    mass = [Bounds(1,11//10) Bounds(0,1//20);Bounds(0,1//20) Bounds(1,11//10)]
    p = formalize(:eigenindex,uncertain,mass;index=2,result=(2,4))
    pencil = read_claim(joinpath(@__DIR__,"..","examples","indexed-eigen.toml"))
    large = Diagonal(vcat(fill((6,7),8192),fill((2,3),8192)))
    largep = indexed_eigen_proof(large,8192,(1,3);mass=Diagonal(fill((1,2),16384)))
    @test proof_info(largep).source_bytes < 2000
    coupled = SymTridiagonal(vcat(fill(8,8192),fill(2,8192)),fill(1,16383))
    trip = indexed_eigen_proof(coupled,8192,(0,2);mass=Diagonal(fill(2,16384)))
    @test proof_info(trip).source_bytes < 2000
    varying = SymTridiagonal([8,8,2,2],[-1,0,1])
    tv = eigen_proof(varying,(0,4);index=2)
    coordinatechecks = """
    example : (inputA 0 1).lo = -1 ∧ (inputA 1 0).hi = -1 ∧
        (inputA 1 2).lo = 0 ∧ (inputA 3 2).hi = 1 ∧ (inputA 3 0).hi = 0 := by decide +kernel
    """
    tv = with_checks(tv,coordinatechecks)
    fallback = indexed_eigen_proof(SymTridiagonal([2,2],[1]),1,1)
    from_sparse=indexed_eigen_proof(sparse(varying),2,(0,4);mass=sparse(Diagonal(ones(Int,4))),method=:counts)
    @test proof_info(from_sparse).checker=="IndexedTridiagonal"
    @test_throws ProofWitnessUnavailable indexed_eigen_proof(SymTridiagonal([2,2],[1]),1,1;method=:counts)
    @test proof_info(fallback).checker=="IndexedCertificate"
    @test verify([from_sparse,trip,tv,fallback,p,pencil,clustered,largep,indexed_eigen_proof(dense,2,3),
                  indexed_eigen_proof([0 1;1 0],1,(-2,0)),
                  indexed_eigen_proof(Diagonal([-1,4,2]),1,-1)])
    # Substitute the inverse for the original nonsymmetric mass factor.
    forgedmass=replace(pencil.source,"positive_mass B Mass.factor Mass.rightInverse"=>"positive_mass B Mass.rightInverse Mass.rightInverse")
    @test forgedmass!=pencil.source
    @test_throws ProcessFailedException verify(Formalization(:eigenindex,pencil.result,forgedmass))
    # Re-label the exact double root as the third eigenvalue. The type checker
    # must independently reject the substituted index.
    badsrc=replace(clustered.source,"⟨1,by decide⟩"=>"⟨2,by decide⟩")
    @test badsrc!=clustered.source
    @test_throws ProcessFailedException verify(Formalization(:eigenindex,clustered.result,badsrc))
end
