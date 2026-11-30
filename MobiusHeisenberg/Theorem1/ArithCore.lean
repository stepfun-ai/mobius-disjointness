import MobiusHeisenberg.Theorem1.Interfaces

import Mathlib

open scoped NNReal ArithmeticFunction.Moebius Topology

open Finset Filter

namespace MobiusHeisenberg

namespace Heisenberg.Skew

/-- Integer starts in `[N,2N)` whose window correlation with some orbit in `𝒪` exceeds `τH`. -/
noncomputable def bad_starts {Z : Type*} (𝒪 : Set (ℕ → Z)) (Ψ : Z → ℂ) (N H : ℕ) (τ : ℝ) :
    Finset ℕ := by
  classical
  exact (Ico N (2 * N)).filter fun M => ∃ o ∈ 𝒪,
    τ * H < ‖∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ (o n)‖

end Heisenberg.Skew

end MobiusHeisenberg
