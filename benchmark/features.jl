# Emit independent Lean files for replay with either checkout of Intval2Lean.
# Usage: julia --project=. benchmark/features.jl OUTPUT_DIRECTORY [--time-operations]
using Intval2Lean
using LinearAlgebra: Diagonal
using Printf

input_shape(a::AbstractArray) = join(size(a),"×")
input_shape(a::NamedTuple) = "$(length(a)) variables"
input_shape(a::ComplexBox) = "complex box"
input_shape(a::Expr) = "expression"
input_shape(a) = "scalar"

function feature_inputs(dir; audit=false)
    groups = Dict{String,Vector{Formalization}}()
    covered = Set{Symbol}()
    individual = joinpath(dir,"operations")
    mkpath(individual)
    rows = String[]
    function claim(group, op, args...; result, kw...)
        p = formalize(op, args...; result, kw...)
        push!(get!(Vector{Formalization}, groups, group), p)
        push!(covered, op)
        file = "$(group)_$(op)_$(length(groups[group])).lean"
        write_lean(joinpath(individual,file),p)
        push!(rows,join((group,op,file,join(input_shape.(args),", ")), '\t'))
    end

    for (ops, value) in (((:inf,),-2), ((:sup,),4), ((:mid,:midpoint),1),
                         ((:rad,:radius),3), ((:diam,:width,:diameter),6),
                         ((:mag,:magnitude),4), ((:mig,:mignitude),0))
        for op in ops
            claim("geometry", op, (-2,4); result=value)
        end
    end
    for (op, value) in ((:intersection,1),(:intersect,1),(:hull,(0,2)),(:distance,1),
                        (:subset,true),(:interior,true),(:overlap,true),(:disjoint,false))
        claim("geometry", op, 1, (0,2); result=value)
    end
    claim("geometry", :contains, (0,2), 1; result=true)
    claim("geometry", :bisect, (-3,1); result=[(-3,-1),(-1,1)])
    claim("geometry", :infsup, -1, 3; result=(-1,3))
    claim("geometry", :midrad, 1, 2; result=(-1,3))

    for (op, input, value) in ((:neg,(-2,3),(-3,2)),(:square,(-2,3),(0,9)),
            (:abs,(-2,3),(0,3)),(:sqrt,(4,9),(2,3)),(:reciprocal,(2,4),(1//4,1//2)),
            (:exp,0,1),(:log,1,0),(:sin,0,0),(:cos,0,1),(:tan,0,0),(:atan,(-1,1),(-2,2)),
            (:asin,(-1,1),(-2,2)),(:acos,(0,1//2),(1,2)),(:sinh,0,0),(:cosh,0,1),(:tanh,0,0),
            (:asinh,(-1,1),(-2,2)),(:acosh,(2,3),(1,2)),(:atanh,0,(-1,1)),(:erf,(-1,1),(-1,1)),(:sinc,0,1))
        claim("scalar", op, input; result=value)
    end
    claim("scalar", :power, (-2,3); power=3, result=(-8,27))
    for (op, value) in ((:add,(3,5)),(:sub,(-2,0)),(:hadamard,(2,6)),
                        (:divide,(1//3,1)),(:min,(1,2)),(:max,(2,3)))
        claim("scalar", op, (1,2), (2,3); result=value)
    end
    a,b = ComplexBox(3,4), ComplexBox(1,-2)
    for (op, value) in ((:add,4+2im),(:sub,2+6im),(:mul,11-2im),(:div,-1+2im))
        claim("complex", op, a, b; result=value)
    end
    for (op, value) in ((:conj,3-4im),(:neg,-3-4im),(:abs,5),(:abs2,25))
        claim("complex", op, a; result=value)
    end

    A = [1 2; 0 -3]
    D = Diagonal([1,2])
    for (op, value) in ((:add,A+A),(:sub,A-A),(:mul,A*A))
        claim("matrix", op, A, A; result=value)
    end
    claim("matrix", :transpose, A; result=permutedims(A))
    claim("matrix", :scale, A, 2; result=2A)
    claim("matrix", :dot, [1,2], [-1,3]; result=5)
    claim("matrix", :outer, [1,2], [-1,3]; result=[-1 3; -2 6])
    claim("matrix", :matvec, A, [1,2]; result=[5,-6])
    claim("matrix", :square, [(1,2) (-2,1)]; result=[(1,4) (0,4)])
    for (op, value) in ((:trace,-2),(:sum,0),(:mean,0),(:minimum,-3),(:maximum,2),
                        (:norm1,6),(:norm2,(3,4)),(:norminf,3),(:opnorm1,5),(:opnorminf,3),
                        (:opnorm2,(3,4)),(:norm,(3,4)),(:opnorm,(3,4)),(:det,-3))
        claim("reductions", op, A; result=value)
    end
    claim("solves", :solve, A, [3,-3]; result=[1,1])
    claim("solves", :inverse, D; result=Diagonal([1,1//2]))
    claim("solves", :rdiv, A, D; result=A*Diagonal([1,1//2]))
    claim("solves", :cond, D, Diagonal([1,1//2]); normA=2,normInv=1,result=2)
    claim("spectra", :psd, [2 -1;-1 1]; result=true)
    claim("spectra", :pd, [2 -1;-1 1]; margin=1//4,result=true)
    claim("spectra", :eigen, A; result=fill((-5,5),2))
    claim("spectra", :eigen, [0 -1;1 0]; result=ComplexBox((-1,1),(-1,1)))
    claim("spectra", :eigpair, [2 1;1 3]; result=[(1,3//2),(7//2,4)])
    claim("indexed", :eigenindex, [2 1;1 2]; index=2,result=3)
    claim("indexed", :eigenindex, D, D; index=1,result=1)
    claim("minimize", :minimal_eigen, [2 -1 0; -1 2 -1; 0 -1 2];
          prior=fill((1,2),3), side=:lower, result=0)
    xy = (x=(1,2),y=(3,4))
    claim("calculus", :expression, :(x*y+log(x)), xy; result=(3,9))
    claim("calculus", :polynomial, [1,(-1,0),2], (1,2); result=(2,9))
    claim("calculus", :derivative, :(x*y), xy; wrt=:x,result=(3,4))
    claim("calculus", :gradient, :(x*y+x^2), xy; result=[(5,8),(1,2)])
    claim("calculus", :jacobian, [:(x*y),:(x+y)], xy; result=[(3,4) (1,2);(1,1) (1,1)])
    claim("calculus", :integral, :(x^2), (0,1); result=(1//4,2//5))
    claim("calculus", :root, :(x^2-2); result=(1,2))
    missing = setdiff(operations(), covered)
    isempty(missing) || error("Missing operation IDs: $missing")
    write(joinpath(individual,"inputs.tsv"), "group\toperation\tfile\tinput\n"*join(rows,"\n")*"\n")

    mkpath(dir)
    for (group, proofs) in sort!(collect(groups); by=first)
        write_lean(joinpath(dir,group*".lean"), proofs;audit)
        println(group, '\t', length(proofs))
    end
    println("Covered ",length(covered)," registered operation IDs.")
    groups
end

function time_operations(dir)
    opdir = joinpath(dir,"operations")
    open(joinpath(dir,"operation-times.tsv"),"w") do out
        println(out,"group\toperation\tfile\tinput\tsource_bytes\tseconds")
        for line in Iterators.drop(eachline(joinpath(opdir,"inputs.tsv")),1)
            group,op,file,input = split(line,'\t')
            path = abspath(joinpath(opdir,file))
            elapsed = @elapsed run(Cmd(`lake env lean -DwarningAsError=true $path`;dir=dirname(@__DIR__)))
            @printf(out,"%s\t%s\t%s\t%s\t%d\t%.3f\n",group,op,file,input,filesize(path),elapsed)
            flush(out)
        end
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    (length(ARGS)==1 || (length(ARGS)==2 && ARGS[2]=="--time-operations")) ||
        error("Usage: julia --project=. benchmark/features.jl OUTPUT_DIRECTORY [--time-operations]")
    feature_inputs(ARGS[1])
    length(ARGS)==2 && time_operations(ARGS[1])
end
