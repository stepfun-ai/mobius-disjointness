import Mathlib


open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.Literature.SiegelWalfisz

/-- A primitive real character of conductor at most `(log x)^E` satisfies, uniformly for `q ≤ x²`, a coprimality-restricted Möbius sum of size `O_A(x (log x)^{-A})`; this is (7) after passage to primitive characters, from Davenport [1, (1.1)]. -/
def coprime_moebius_character_bound : Prop :=
  ∀ A E : ℝ, 0 < A → 0 < E → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x ^ 2 →
    ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 →
      (r : ℝ) ≤ Real.log x ^ E →
        ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), ((μ n : ℤ) : ℂ) * χ n‖ ≤
          C * x * Real.log x ^ (-A)

/-- Exposes the assumed Siegel–Walfisz input `hCop` as a theorem. -/
theorem coprime_sw [h : Fact coprime_moebius_character_bound] : coprime_moebius_character_bound := h.out

end MobiusHeisenberg.Literature.SiegelWalfisz
