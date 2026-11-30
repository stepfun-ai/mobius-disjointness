import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Theorem1.GevreyProof.Auxiliary

/-! The Gevrey form of Corollary 7 follows from its Fourier-decay form. -/


section

namespace MobiusHeisenberg.Heisenberg.Skew

open Real MeasureTheory

open scoped ContDiff ArithmeticFunction.Moebius

open MobiusHeisenberg.Heisenberg.Skew.Gevrey

/-- Gevrey derivative bounds imply Fourier decay, so the Gevrey conclusion follows from Corollary 7. -/
theorem uniform_moebius_orthogonality_of_gevrey_of_fourier_decay
    (h7 : ∀ (a b c : UnitAddCircle → ℝ),
      Continuous a → Continuous b → Continuous c →
      ∀ (β c₀ C₀ : ℝ), 0 < β → 0 < c₀ → 0 < C₀ →
      (∀ k : ℤ,
        ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β)) →
      ∀ (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ), Continuous F →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
        ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
          ((μ m : ℤ) : ℂ) * F ((skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε)
    (a b c : UnitAddCircle → ℝ) (σ C₀ R : ℝ) (hσ : 0 < σ)
    (ha : ContDiff ℝ ∞ (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ ∞ (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ ∞ (fun s : ℝ => c (s : UnitAddCircle)))
    (ha' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => a (s : UnitAddCircle)) t| ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (hb' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => b (s : UnitAddCircle)) t| ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (hc' : ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (fun s : ℝ => c (s : UnitAddCircle)) t| ≤ C₀ * R ^ n * (n.factorial : ℝ) ^ σ)
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  have hC₀ : 0 ≤ C₀ := by
    have h := (abs_nonneg
      (iteratedDeriv 0 (fun s : ℝ => a (s : UnitAddCircle)) 0)).trans (ha' 0 0)
    simpa using h
  by_cases hz : C₀ = 0
  · have ha0 : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ = 0 := by
      intro k
      apply le_antisymm _ (norm_nonneg _)
      apply Gevrey.fourier_coefficient_norm_le_value a 0
      intro t
      have h := ha' 0 t
      simpa [hz] using h
    have hb0 : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ = 0 := by
      intro k
      apply le_antisymm _ (norm_nonneg _)
      apply Gevrey.fourier_coefficient_norm_le_value b 0
      intro t
      have h := hb' 0 t
      simpa [hz] using h
    have hc0 : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ = 0 := by
      intro k
      apply le_antisymm _ (norm_nonneg _)
      apply Gevrey.fourier_coefficient_norm_le_value c 0
      intro t
      have h := hc' 0 t
      simpa [hz] using h
    have hdecay : ∀ k : ℤ,
        ‖fourierCoeff (fun t => (a t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
          ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
        (1 : ℝ) * Real.exp (-1 * |(k : ℝ)| ^ (1 : ℝ)) := by
      intro k
      simp only [ha0, hb0, hc0, zero_add]
      positivity
    exact h7 a b c (Gevrey.continuous_lift a ha) (Gevrey.continuous_lift b hb) (Gevrey.continuous_lift c hc)
      1 1 1 (by norm_num) (by norm_num) (by norm_num) hdecay F hF
  · have hCpos : 0 < C₀ := lt_of_le_of_ne hC₀ (Ne.symm hz)
    have hprod : 0 ≤ C₀ * R := by
      have h := (abs_nonneg
        (iteratedDeriv 1 (fun s : ℝ => a (s : UnitAddCircle)) 0)).trans (ha' 1 0)
      simpa using h
    have hR : 0 ≤ R := nonneg_of_mul_nonneg_right hprod hCpos
    obtain ⟨β, cdec, Cdec, hβ, hcdec, hCdec, hdecay⟩ :=
      Gevrey.gevrey_fourier_decay a b c ha hb hc hσ hC₀ hR ha' hb' hc'
    exact h7 a b c (Gevrey.continuous_lift a ha) (Gevrey.continuous_lift b hb) (Gevrey.continuous_lift c hc)
      β cdec Cdec hβ hcdec hCdec hdecay F hF

end MobiusHeisenberg.Heisenberg.Skew

end
