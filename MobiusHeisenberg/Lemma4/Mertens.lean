import Mathlib

namespace MobiusHeisenberg

namespace ShortInterval.Mertens

open Finset

open scoped Nat

/-- The sum `∑_{p≤n} (log p)/p`. -/
noncomputable def a (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / p

/-- The reciprocal-prime sum over `m < p ≤ n`. -/
noncomputable def s (m n : ℕ) : ℝ := ∑ p ∈ Ioc m n with p.Prime, (1 : ℝ) / p

end ShortInterval.Mertens

end MobiusHeisenberg
