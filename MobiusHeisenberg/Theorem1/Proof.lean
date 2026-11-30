import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Theorem1.Interfaces
import MobiusHeisenberg.Theorem1.ArithCore
import MobiusHeisenberg.Theorem1.LipschitzApprox
import MobiusHeisenberg.Theorem1.Heisenberg
import MobiusHeisenberg.Theorem1.Proof.Corollary

/-! Assembly of Theorem 1 and Corollary 7, including the averaging estimates for exceptional starts. -/


section

open Finset

namespace MobiusHeisenberg.Averaging

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Replace a dyadic block sum by its window average, losing at most `2HC` for a `C`-bounded sequence. -/
theorem norm_sum_ioc_sub_window_average_le [NormedSpace ℝ E] (b : ℕ → E) {C : ℝ}
    (hb : ∀ m, ‖b m‖ ≤ C) (N : ℕ) {H : ℕ} (hH : 0 < H) :
    ‖∑ m ∈ Ioc N (2 * N), b m -
        ∑ M ∈ Ico N (2 * N), (1 / (H : ℝ)) • ∑ h ∈ Icc 1 H, b (M + h)‖ ≤ 2 * H * C := by
  exact MobiusHeisenberg.Heisenberg.Skew.Assembly.norm_sum_ioc_sub_window_average_le_aux b hb N hH

open MeasureTheory in
/-- Integrate a natural-indexed sequence over `[a,b]` by summing its values at `a,…,b-1`. -/
theorem integral_comp_nat_floor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (g : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), g ⌊x⌋₊ = ∑ M ∈ Ico a b, g M := by
  exact MobiusHeisenberg.Heisenberg.Skew.Assembly.integral_comp_nat_floor_aux g hab

theorem sum_ioc_add_eq_sum_icc {M : Type*} [AddCommMonoid M] (b : ℕ → M) (N H : ℕ) :
    ∑ n ∈ Ioc N (N + H), b n = ∑ h ∈ Icc 1 H, b (N + h) := by
  exact MobiusHeisenberg.Heisenberg.Skew.Assembly.sum_ioc_add_eq_sum_icc_aux b N H

end MobiusHeisenberg.Averaging

end

section

open scoped NNReal ArithmeticFunction.Moebius Topology

open scoped MobiusHeisenberg.Heisenberg.Metric

open Finset Filter

namespace MobiusHeisenberg

namespace Heisenberg.Skew

/-- Corollary 7 from Lemmas 2–4, allowing a nonpositive Fourier prefactor. -/
theorem uniform_moebius_orthogonality_of_fourier_decay_of_reductions
    (hL2 : lemma2_heis) (h3₂ : lemma3_ytt) (h4 : lemma4_ytt)
    (a b c : UnitAddCircle → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (β c₀ C₀ : ℝ) (hβ : 0 < β) (hc₀ : 0 < c₀)
    (hdecay : ∀ k : ℤ,
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  exact Assembly.corollary_7_bound hL2 h3₂ h4 a b c ha hb hc β c₀ C₀ hβ hc₀ hdecay F hF

/-- Theorem 1 from Lemmas 2–4 and analyticity, using exponential Fourier decay. -/
theorem uniform_moebius_orthogonality_of_analytic_of_reductions
    (hL2 : lemma2_heis) (h3₂ : lemma3_ytt) (h4 : lemma4_ytt)
    (a b c : UnitAddCircle → ℝ)
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t)
    (hb : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t)
    (hc : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t)
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  exact Assembly.theorem_1_bound hL2 h3₂ h4 a b c ha hb hc F hF

end Heisenberg.Skew

end MobiusHeisenberg

end
