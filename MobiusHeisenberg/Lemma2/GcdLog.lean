import Mathlib

open Finset Real

namespace MobiusHeisenberg.PeriodicModel.Gcd

/-- The sum `∑_{p∣q} ∑_{j=1}^{v_p(q)} (log p)/p^j` from (6). -/
noncomputable def prime_power_log_sum (q : ℕ) : ℝ :=
  ∑ p ∈ q.primeFactors, ∑ j ∈ Icc 1 (q.factorization p), Real.log p / (p : ℝ) ^ j

end MobiusHeisenberg.PeriodicModel.Gcd
