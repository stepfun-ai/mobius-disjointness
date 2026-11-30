import Mathlib


open Finset Filter

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel

/-- The arithmetic interface for (8): shifted real-character moments have size `C_k(L^{k(2k-1)}r^{-1/4}Y + Q)` on an interval of `Y` integers. -/
def moment_bound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ Q : ℕ, 1 ≤ Q → ∀ (χ : DirichletCharacter ℝ Q) (L : ℕ)
    (h : Fin (2 * k) → ℕ), (∀ j, h j ∈ Icc 1 L) → (∃ v, Odd (#{j | h j = v})) → ∀ a Y : ℕ,
    |∑ M ∈ Ioc a (a + Y), ∏ j, χ ((M + h j : ℕ) : ZMod Q)| ≤
      C * ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * Y + Q)

def has_poly_cover (X : Type*) [PseudoEMetricSpace X] (CX m : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ T : Finset X, (#T : ℝ) ≤ CX * δ ^ (-m) ∧
    ∀ x, ∃ y ∈ T, edist x y ≤ ENNReal.ofReal δ

def poly_lip {X : Type*} [PseudoEMetricSpace X] {ι : Type*} (S : ι → X → X) (K : ℝ≥0) (s : ℝ) :
    Prop :=
  ∀ (α : ι) (j : ℕ), LipschitzWith (K * (1 + (j : ℝ≥0)) ^ s) (S α)^[j]

end MobiusHeisenberg.PeriodicModel
