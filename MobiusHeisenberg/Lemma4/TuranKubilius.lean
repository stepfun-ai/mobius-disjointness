import MobiusHeisenberg.External.MRSTT

import Mathlib

namespace MobiusHeisenberg

namespace ShortInterval.Weight

open Finset

open scoped ArithmeticFunction.Moebius

/-- Number of primes in `P` dividing `n`. -/
def omega_p (P : Finset ℕ) (n : ℕ) : ℕ := #{p ∈ P | p ∣ n}

/-- The prime-square variance sum `∑_{p∈P} p^{-2}`. -/
noncomputable def s2 (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2

section Moments

variable {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a H : ℕ)

/-- Error in approximating the number of multiples of `d` in `(a,a+H]` by `H/d`. -/
noncomputable def cerr (a H d : ℕ) : ℝ := (#{n ∈ Ioc a (a + H) | d ∣ n} : ℝ) - (H : ℝ) / d

end Moments

end ShortInterval.Weight

end MobiusHeisenberg
