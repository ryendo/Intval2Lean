module Intval2LeanIntervalArithmeticExt

import Intval2Lean as I2L
using IntervalArithmetic: BareInterval, Interval, inf, sup, isempty_interval

const IntervalBox = Union{Interval,BareInterval}

I2L.is_box_scalar(::IntervalBox) = true

function I2L.asbounds(x::IntervalBox)
    isempty_interval(x) && throw(ArgumentError("empty interval"))
    I2L.Bounds(inf(x),sup(x))
end

# Keep the bulk binary endpoint encoder available without rational conversion.
I2L.float_cell(::Type{<:Union{Interval{T},BareInterval{T}}}) where {T<:I2L.SmallFloat} = true
I2L.float_ends(x::IntervalBox) = (inf(x),sup(x))

end
