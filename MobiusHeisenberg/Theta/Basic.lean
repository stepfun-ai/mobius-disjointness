import Mathlib

import MobiusHeisenberg.Defs

open ArithmeticFunction Finset

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.PeriodicModel

/-- The weight in (4) associated with characters and coefficients indexed by divisors. -/
noncomputable def theta (q : ℕ) (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  if Squarefree (Nat.gcd n q) then
    ((μ (Nat.gcd n q) : ℤ) : ℝ) * κ (Nat.gcd n q) *
      χ (Nat.gcd n q) ((n / Nat.gcd n q : ℕ) : ZMod (q / Nat.gcd n q))
  else 0

end MobiusHeisenberg.PeriodicModel
