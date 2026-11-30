import Mathlib
import MobiusHeisenberg.Defs
import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Eq12.Window
import MobiusHeisenberg.External.KMT

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma kmt_parameters {ρ ρ' : ℝ} {N q d : ℕ} {H : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hρ' : ρ' = ρ / 2)
    (hN : 0 < N) (hN1 : 1 ≤ (N : ℝ)) (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ∣ q)
    (hqpow : (q : ℝ) ≤ (N : ℝ) ^ ρ')
    (hHlo : (N : ℝ) ^ (1 - ρ') ≤ H) (hHhi : H ≤ (N : ℝ)) :
    (((q / d) * d : ℕ) : ℝ) ≤ ((N : ℝ) / d) ^ ρ ∧
      ((N : ℝ) / d) ^ (1 - ρ) ≤ H / (d : ℝ) ∧ H / (d : ℝ) ≤ (N : ℝ) / d := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hQR : (0 : ℝ) < q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < d := by exact_mod_cast hd
  have hDq : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hdq
  have hρ'le : ρ' ≤ 1 := by rw [hρ']; linarith
  have hpowN : (N : ℝ) ^ ρ' ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hN1 hρ'le)
  have hDpow : (d : ℝ) ≤ (N : ℝ) ^ ρ' := hDq.trans hqpow
  have hDN : (d : ℝ) ≤ (N : ℝ) := hDpow.trans hpowN
  have hNpow : (0 : ℝ) < (N : ℝ) ^ ρ' := Real.rpow_pos_of_pos hNR _
  have hXbase : (N : ℝ) ^ (1 - ρ') ≤ (N : ℝ) / d := by
    rw [Real.rpow_sub hNR, Real.rpow_one]
    exact div_le_div_of_nonneg_left hNR.le hDR hDpow
  have hexp : ρ' ≤ ρ * (1 - ρ') := by
    rw [hρ']
    have hh := mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)
    nlinarith
  have hqX : (q : ℝ) ≤ ((N : ℝ) / d) ^ ρ := by
    apply hqpow.trans
    apply (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans
    rw [mul_comm ρ (1 - ρ'), Real.rpow_mul hNR.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hNR.le _) hXbase hρ.le
  have hρ'exp : ρ' ≤ ρ - ρ' := by rw [hρ']; linarith
  have hdPow : (d : ℝ) ≤ (N : ℝ) ^ (ρ - ρ') :=
    hDpow.trans (Real.rpow_le_rpow_of_exponent_le hN1 hρ'exp)
  have hXtop : (N : ℝ) / d ≤ (N : ℝ) := div_le_self hNR.le (by exact_mod_cast hd)
  have hHX : ((N : ℝ) / d) ^ (1 - ρ) ≤ H / (d : ℝ) := by
    have h₁ : ((N : ℝ) / d) ^ (1 - ρ) ≤ (N : ℝ) ^ (1 - ρ) :=
      Real.rpow_le_rpow (div_nonneg hNR.le hDR.le) hXtop (sub_nonneg.mpr hρ1.le)
    have h₂ : (N : ℝ) ^ (1 - ρ') / (N : ℝ) ^ (ρ - ρ') ≤
        (N : ℝ) ^ (1 - ρ') / d :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hNR.le _) hDR hdPow
    have hid : (N : ℝ) ^ (1 - ρ') / (N : ℝ) ^ (ρ - ρ') = (N : ℝ) ^ (1 - ρ) := by
      rw [← Real.rpow_sub hNR]
      congr 1
      ring
    have h₃ : (N : ℝ) ^ (1 - ρ) ≤ (N : ℝ) ^ (1 - ρ') / d := by
      rw [← hid]
      exact h₂
    exact h₁.trans (h₃.trans (div_le_div_of_nonneg_right hHlo hDR.le))
  have hnat : (q / d) * d = q := Nat.div_mul_cancel hdq
  refine ⟨?_, hHX, div_le_div_of_nonneg_right hHhi hDR.le⟩
  have hnatR : (((q / d) * d : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hnat
  rw [hnatR]
  exact hqX

end MobiusHeisenberg.ModelComparison
