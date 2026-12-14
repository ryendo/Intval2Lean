using Intval2Lean
using LinearAlgebra: Diagonal

# The caller owns the arithmetic and the enclosure. Float endpoints are imported exactly.
a = (-2.0, 3.0)
squared = (0.0, maximum(abs, a)^2)
A = Diagonal([3, 4])
domain = (x=(1,2), y=(3,4))

certificates = [
    scalar_proof(:square, a; result=squared, name="ExternalSquare"),
    norm_proof(A, 5; p=2, name="FrobeniusNorm"),
    opnorm_proof(A, 4; p=2, name="OperatorNorm"),
    opnorm_proof([3 1; 0 2], (81//25,327//100); name="TightOperatorNorm"),
    solve_proof(A, [6,12], [2,3]; name="UniqueSolution"),
    determinant_proof(A, 12; name="Determinant"),
    psd_proof([2 -1; -1 1]; name="PositiveSemidefinite"),
    eigen_proof([0 -1; 1 0], ComplexBox((-1,1),(-1,1)); name="ComplexSpectrum"),
    polynomial_proof([1,0,2], (1,2), (3,9); name="PolynomialRange"),
    gradient_proof(:(x*y+x^2), domain, [(5,8),(1,2)]; name="Gradient"),
    root_proof(:(x^2-2), (1,2); name="UniqueRoot"),
    integral_proof(:(x^2), (0,1), (1//4,2//5); name="Integral")
]
verify(certificates)
isempty(ARGS) || write_lean(only(ARGS), certificates)
