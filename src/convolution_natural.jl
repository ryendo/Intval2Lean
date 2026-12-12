# Natural representatives share the sidecar field with the signed right-hand
# words. Every output row uses the same four modular corrections.
function natural_right_word(io, lit, prefix, score, modulus)
    quotient, residue = fldmod(score, modulus)
    println(io, "private def n$prefix : ℕ := ", lit(residue))
    signed = if iszero(quotient)
        "(n$prefix : ℤ)"
    elseif quotient == -1
        "(n$prefix : ℤ) - natModulus"
    else
        "(n$prefix : ℤ) + ($quotient : ℤ)*natModulus"
    end
    println(io, "private def q$prefix : ℤ := ", signed)
end

function natural_group(io, lit, label, indices, sums)
    println(io, "def $(label)Nat : ConvolutionNatural.Group natModulus $label where")
    println(io, "  words")
    for (ch,tag) in enumerate(SEPARABLE_TAGS)
        println(io, "    | .$tag => ⟨[",join(("n$(ch)_$g" for g in indices),","),"],rfl⟩")
    end
    println(io, "  sums")
    for (s,tag) in zip(sums,SEPARABLE_TAGS)
        println(io, "    | .$tag => ", lit(s))
    end
    println(io, "  checked := by intro t; cases t <;> decide +kernel")
    println(io, "  summed := by intro t; cases t <;> decide +kernel")
end

function natural_bank(io, lit, groups, sums, modulus, t)
    tree = join_convolution_banks(groups; constructor="ConvolutionNatural.Group.append",suffix="Nat")
    println(io,"private def bankRepresentatives : ConvolutionNatural.Group natModulus bank := ",tree)
    println(io,"private def correction : PackedSeparable.Channel → ℕ")
    for (s,tag) in zip(sums,SEPARABLE_TAGS)
        value = mod(t.H*t.longOnes - 2*t.a*t.smallOnes*s, modulus)
        println(io, "  | .$tag => ", lit(value))
    end
    println(io,"set_option exponentiation.threshold $(max(256,t.p*t.K)) in")
    println(io,"def natBank : ConvolutionNatural.Bank radix bank :=")
    println(io,"  ConvolutionNatural.Group.toBank radix bankRepresentatives correction (by intro t; cases t <;> decide +kernel)")
end
