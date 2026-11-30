import Mathlib
import MobiusHeisenberg.Theorem1.Proof.Dyadic
import MobiusHeisenberg.Theorem1.Proof.BadStarts

open scoped ArithmeticFunction.Moebius NNReal
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma dyadic_bound_window_case
    (b : ℕ → ℂ) (Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ)
    (N H : ℕ) (hN : 0 < N) (hN1 : 1 < N) (hH : 0 < H) (τ e C4 : ℝ)
    (hτ : 0 < τ) (he : 0 ≤ e)
    (hb : ∀ m, ‖b m‖ ≤ 1)
    (hmodel : ∀ M ∈ Ico N (2 * N), ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
      ∀ n ∈ Ioc M (M + H), ‖b n - ((μ n : ℤ) : ℂ) * Ψ (o n)‖ ≤ e)
    (hvol : MeasureTheory.volume {u : ℝ | (N : ℝ) ≤ u ∧ u ≤ 2 * N ∧
      ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
        τ * H < ‖∑ n ∈ Ioc ⌊u⌋₊ (⌊u⌋₊ + H),
          ((μ n : ℤ) : ℂ) * Ψ (o n)‖} ≤
      ENNReal.ofReal (C4 * (N : ℝ) / Real.log (N : ℝ) ^ 2)) :
    ‖(1 / (N : ℂ)) * ∑ m ∈ Ioc N (2 * N), b m‖ ≤
      2 * (H : ℝ) / N + τ + e + (max C4 0) / Real.log (N : ℝ) ^ 2 := by
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hcard := bad_starts_card_le_volume Ψ N H τ (C4 * (N : ℝ) / Real.log (N : ℝ) ^ 2) hvol
  have hfac : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 := by positivity
  have hmax : max (C4 * (N : ℝ) / Real.log (N : ℝ) ^ 2) 0 ≤
      (max C4 0) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by
    apply max_le
    · have hh := mul_le_mul_of_nonneg_right (le_max_left C4 0) hfac
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh
    · exact mul_nonneg (le_max_right _ _) hfac
  have hbad : ((MobiusHeisenberg.Heisenberg.Skew.bad_starts MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq Ψ N H τ).card : ℝ) ≤
      (max C4 0) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := hcard.trans hmax
  have hb1 := dyadic_bound_of_window_models b Ψ N H hN hH τ e
    ((max C4 0) * ((N : ℝ) / Real.log (N : ℝ) ^ 2)) hτ.le he hb hmodel hbad
  have heq : (max C4 0) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) / N =
      (max C4 0) / Real.log (N : ℝ) ^ 2 := by field_simp
  convert hb1 using 1
  rw [heq]

end MobiusHeisenberg.Heisenberg.Skew.Assembly
