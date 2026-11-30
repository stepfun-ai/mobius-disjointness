import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Theorem1.Bridge.Transfer
import MobiusHeisenberg.Theorem1.Bridge.ModelSpaces
import MobiusHeisenberg.Theorem1.Proof
import MobiusHeisenberg.Theorem1.Bridge.OnModelSpaces.Auxiliary

/-! Theorem 1 and Corollary 7 from Lemmas 2–4 specialized to the matrix model. -/


section

open scoped NNReal ENNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel

theorem model_z_d_le_two : model_z.d ≤ 2 := by
  simp

open scoped ArithmeticFunction.Moebius in
/-- Theorem 1 from the instances of Lemmas 2–4 on the Heisenberg and matrix-model spaces. -/
theorem theorem_1_of_statements (hL2 : MobiusHeisenberg.Heisenberg.Skew.lemma2_heis) (h3 : lemma3_statement model_z)
    (h4 : ∀ B ϵ τ : ℝ, 0 < B → 0 < ϵ → ϵ < 1 / 2 → 0 < τ → lemma4_statement model_z B ϵ τ)
    (a b c : UnitAddCircle → ℝ)
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t)
    (hb : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t)
    (hc : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t)
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  exact MobiusHeisenberg.Heisenberg.Skew.uniform_moebius_orthogonality_of_analytic_of_reductions hL2
    (Transfer.lemma3_ytt_of_statement h3) (Transfer.lemma4_ytt_of_statement h4)
    a b c ha hb hc F hF

open scoped ArithmeticFunction.Moebius in
/-- The Fourier-decay form of Corollary 7 from the same two instances of Lemmas 2–4. -/
theorem corollary_7_of_statements (hL2 : MobiusHeisenberg.Heisenberg.Skew.lemma2_heis) (h3 : lemma3_statement model_z)
    (h4 : ∀ B ϵ τ : ℝ, 0 < B → 0 < ϵ → ϵ < 1 / 2 → 0 < τ → lemma4_statement model_z B ϵ τ)
    (a b c : UnitAddCircle → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (β c₀ C₀ : ℝ) (hβ : 0 < β) (hc₀ : 0 < c₀)
    (hdecay : ∀ k : ℤ,
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  exact MobiusHeisenberg.Heisenberg.Skew.uniform_moebius_orthogonality_of_fourier_decay_of_reductions hL2
    (Transfer.lemma3_ytt_of_statement h3) (Transfer.lemma4_ytt_of_statement h4)
    a b c ha hb hc β c₀ C₀ hβ hc₀ hdecay F hF

end Nilmanifold.HeisenbergModel

end MobiusHeisenberg

end
