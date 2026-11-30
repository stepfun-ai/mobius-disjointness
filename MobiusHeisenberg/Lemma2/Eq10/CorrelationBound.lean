import MobiusHeisenberg.Lemma2.Eq10.SpatialNet

open Finset Filter

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

section Correlation

variable {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
variable {k Q L o Y d : ℕ}

/-- The deterministic net/moment/sliding estimate used in the large-conductor argument. -/
lemma correlation_bound_of_net
    (hM : MobiusHeisenberg.PeriodicModel.moment_bound) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : 1 ≤ L) (ho : 1 ≤ o)
    (χ : DirichletCharacter ℝ Q) {α : ι}
    {S : ι → X → X} {F : X → ℂ} (hF1 : ∀ x, ‖F x‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (T : Finset X) {w : X} {η : ℝ}
    (hcover : ∀ (α : ι) (x : X), ∃ y ∈ T, ∀ (j : ℕ), j ≤ d * L →
      ‖F ((S α)^[j] x) - F ((S α)^[j] y)‖ ≤ η / 4)
    (hmoment : (∑ M ∈ range Y, ∑ y ∈ T,
        ‖block_corr o χ (fun h : Fin L => F ((S α)^[d * ((h : ℕ) + 1)] y)) M / (L : ℂ)‖ ^ (2 * k)) ≤
      (Y : ℝ) * ((T.card : ℝ) * R)) :
    ‖∑ r ∈ range Y, ((χ ((o + r : ℕ) : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * r] w)‖ ≤
      (Y : ℝ) * η / 4 +
        (Y : ℝ) * ((T.card : ℝ) * R) ^ (1 / ((2 * k : ℕ) : ℝ)) + 2 * (L : ℝ) + 4 := by
  classical
  let a : ℕ → ℂ := fun r => ((χ ((o + r : ℕ) : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * r] w)
  let B : X → Fin L → ℂ := fun y h => F ((S α)^[d * ((h : ℕ) + 1)] y)
  let x : ℕ → X := fun M => (S α)^[d * M] w
  let A : ℕ → ℂ := fun M => block_corr o χ (fun h : Fin L => F ((S α)^[d * ((h : ℕ) + 1)] (x M))) M
  have ha1 : ∀ r, ‖a r‖ ≤ 1 := by
    intro r
    dsimp [a]
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (abs_real_char_le_one χ _) (hF1 _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hA_window : ∀ M, A M = ∑ h ∈ range L, a (M + h + 1) := by
    intro M
    dsimp [A, block_corr]
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro h hh
    simp only [dite_eq_left (mem_range.mp hh)]
    dsimp [a, x]
    rw [show o + M + h + 1 = o + (M + h + 1) by omega,
      ← Function.iterate_add_apply]
    congr 1
    congr 1
    ring_nf
  have hA_base : (∑ r ∈ range Y, a r) =
      (∑ n ∈ Ico 1 (Y + 1), a n) + a 0 - a Y := by
    have h2 := Finset.sum_Ico_eq_sum_range a 1 (Y + 1)
    have h3 : Y + 1 - 1 = Y := by omega
    rw [h3] at h2
    simp only [Nat.add_comm 1] at h2
    by_cases hY : Y = 0
    · simp [hY]
    · have hY' : Y = (Y - 1) + 1 := by omega
      have h1 := Finset.sum_range_succ' a (Y - 1)
      rw [← hY'] at h1
      have hs : (∑ r ∈ range Y, a (r + 1)) =
          (∑ r ∈ range (Y - 1), a (r + 1)) + a Y := by
        conv_lhs => rw [hY']
        rw [Finset.sum_range_succ, show Y - 1 + 1 = Y by omega]
      rw [h2, hs, h1]
      abel
  have hslide : ‖∑ M ∈ range Y, A M - (L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), a n‖ ≤
      2 * (L : ℝ) ^ 2 := by
    apply sliding_block_sum_le a ha1 A
    intro M
    exact hA_window M
  choose y hyT happrox using hcover α
  let C : ℕ → ℂ := fun M => block_corr o χ (B (y (x M))) M
  have hCA : ∀ M, ‖A M - C M‖ ≤ (L : ℝ) * (η / 4) := by
    intro M
    dsimp [A, C, B]
    unfold block_corr
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ h : Fin L, ‖((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) *
          (F ((S α)^[d * ((h : ℕ) + 1)] (x M)) - F ((S α)^[d * ((h : ℕ) + 1)] (y (x M))))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ h : Fin L, η / 4 := by
        apply Finset.sum_le_sum
        intro h hh
        rw [norm_mul]
        calc
          _ ≤ 1 * ‖F ((S α)^[d * ((h : ℕ) + 1)] (x M)) -
              F ((S α)^[d * ((h : ℕ) + 1)] (y (x M)))‖ :=
            mul_le_mul_of_nonneg_right (abs_real_char_le_one χ _) (norm_nonneg _)
          _ ≤ 1 * (η / 4) := mul_le_mul_of_nonneg_left
            (happrox (x M) (d * ((h : ℕ) + 1)) (by nlinarith [Nat.mul_le_mul_left d (Nat.succ_le_of_lt h.isLt)])) (by norm_num)
          _ = η / 4 := one_mul _
      _ = (L : ℝ) * (η / 4) := by simp
  have hC_le : ∀ M, ‖C M‖ ≤ (L : ℝ) := by
    intro M
    exact block_corr_norm_le χ _ (fun h => hF1 _) M
  let ζ : ℕ → ℝ := fun M => ‖block_corr o χ (B (y (x M))) M / (L : ℂ)‖
  let ρ : ℝ := ((T.card : ℝ) * R) ^ (1 / ((2 * k : ℕ) : ℝ))
  have hx : ∀ M, 0 ≤ ζ M := fun M => norm_nonneg _
  have hxpow : (∑ M ∈ range Y, ζ M ^ (2 * k)) ≤ (Y : ℝ) * ((T.card : ℝ) * R) := by
    calc
      _ ≤ ∑ M ∈ range Y, ∑ y ∈ T,
          ‖block_corr o χ (B y) M / (L : ℂ)‖ ^ (2 * k) := by
        apply Finset.sum_le_sum
        intro M hM
        exact Finset.single_le_sum
          (f := fun y : X => ‖block_corr o χ (B y) M / (L : ℂ)‖ ^ (2 * k))
          (fun y hy => by positivity) (hyT (x M))
      _ ≤ (Y : ℝ) * ((T.card : ℝ) * R) := hmoment
  have hsumx : (∑ M ∈ range Y, ζ M) ≤ (Y : ℝ) * ρ := by
    have hp1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    have hpowr : (∑ M ∈ range Y, ζ M ^ ((2 * k : ℕ) : ℝ)) ≤ (Y : ℝ) * ((T.card : ℝ) * R) := by
      simpa only [Real.rpow_natCast] using hxpow
    have hmean0 := sum_le_pow_mean (Y := Y) ζ hx hp1
    have hmean : (∑ M ∈ range Y, ζ M) ≤
        (Y : ℝ) ^ (1 - 1 / ((2 * k : ℕ) : ℝ)) *
          ((Y : ℝ) * ((T.card : ℝ) * R)) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
      calc
        _ ≤ (Y : ℝ) ^ (1 - 1 / ((2 * k : ℕ) : ℝ)) *
            (∑ M ∈ range Y, ζ M ^ ((2 * k : ℕ) : ℝ)) ^ (1 / ((2 * k : ℕ) : ℝ)) := hmean0
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Finset.sum_nonneg (fun M hM => Real.rpow_nonneg (hx M) _))
            hpowr (by positivity)) (by positivity)
    by_cases hY : Y = 0
    · simp [hY]
    · have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hinv : 1 / ((2 * k : ℕ) : ℝ) ≤ 1 := by
        apply (div_le_one (by positivity : (0 : ℝ) < ((2 * k : ℕ) : ℝ))).mpr
        exact_mod_cast (by omega : 1 ≤ 2 * k)
      have hinv0 : 0 ≤ 1 / ((2 * k : ℕ) : ℝ) := by positivity
      have hle : (Y : ℝ) ^ (1 - 1 / ((2 * k : ℕ) : ℝ)) ≤ (Y : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le (x := (Y : ℝ)) hY1
          (show 1 - 1 / ((2 * k : ℕ) : ℝ) ≤ 1 by linarith)
        simpa only [Real.rpow_one] using h
      calc
        _ ≤ (Y : ℝ) ^ (1 - 1 / ((2 * k : ℕ) : ℝ)) *
            ((Y : ℝ) * ((T.card : ℝ) * R)) ^ (1 / ((2 * k : ℕ) : ℝ)) := hmean
        _ = (Y : ℝ) * ((T.card : ℝ) * R) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (Nat.cast_nonneg Y)
            (mul_nonneg (Nat.cast_nonneg _) hR), ← mul_assoc, ← Real.rpow_add hYpos]
          have hexp : (1 - 1 / ((2 * k : ℕ) : ℝ)) + 1 / ((2 * k : ℕ) : ℝ) = 1 := by ring
          rw [hexp, Real.rpow_one]
        _ = (Y : ℝ) * ρ := rfl
  have hsumC : (∑ M ∈ range Y, ‖C M‖) ≤ (L : ℝ) * ((Y : ℝ) * ρ) := by
    calc
      _ = (L : ℝ) * ∑ M ∈ range Y, ζ M := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro M hM
        dsimp [C, ζ]
        rw [norm_div, Complex.norm_natCast]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumx (by positivity)
  have hsumA : (∑ M ∈ range Y, ‖A M‖) ≤
      (L : ℝ) * ((Y : ℝ) * ρ) + (Y : ℝ) * (L : ℝ) * (η / 4) := by
    calc
      _ ≤ ∑ M ∈ range Y, (‖C M‖ + (L : ℝ) * (η / 4)) := by
        apply Finset.sum_le_sum
        intro M hM
        have htri : ‖A M‖ ≤ ‖A M - C M‖ + ‖C M‖ := by
          simpa only [sub_add_cancel] using norm_add_le (A M - C M) (C M)
        linarith [hCA M]
      _ = (∑ M ∈ range Y, ‖C M‖) + (Y : ℝ) * (L : ℝ) * (η / 4) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := add_le_add hsumC le_rfl
  have htriangle : (L : ℝ) * ‖∑ r ∈ range Y, a r‖ ≤
      (∑ M ∈ range Y, ‖A M‖) + 2 * (L : ℝ) ^ 2 + 2 * (L : ℝ) + 2 := by
    have hnorm := norm_sub_le (∑ M ∈ range Y, A M)
      ((L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), a n)
    have hA' : ‖(∑ n ∈ Ico 1 (Y + 1), a n) + a 0 - a Y‖ ≤
        ‖∑ n ∈ Ico 1 (Y + 1), a n‖ + 2 := by
      calc
        _ ≤ ‖(∑ n ∈ Ico 1 (Y + 1), a n) + a 0‖ + ‖a Y‖ := norm_sub_le _ _
        _ ≤ (‖∑ n ∈ Ico 1 (Y + 1), a n‖ + ‖a 0‖) + ‖a Y‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ _ := by have h0 := ha1 0; have hY := ha1 Y; linarith
    rw [hA_base]
    calc
      (L : ℝ) * ‖(∑ n ∈ Ico 1 (Y + 1), a n) + a 0 - a Y‖ ≤
          (L : ℝ) * (‖∑ n ∈ Ico 1 (Y + 1), a n‖ + 2) :=
        mul_le_mul_of_nonneg_left hA' (by positivity)
      _ = (L : ℝ) * ‖∑ n ∈ Ico 1 (Y + 1), a n‖ + 2 * (L : ℝ) := by ring
      _ ≤ (∑ M ∈ range Y, ‖A M‖) + 2 * (L : ℝ) ^ 2 + 2 * (L : ℝ) + 2 := by
        have hLnorm : ‖(L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), a n‖ =
            (L : ℝ) * ‖∑ n ∈ Ico 1 (Y + 1), a n‖ := by
          rw [norm_mul, Complex.norm_natCast]
        rw [hLnorm] at hnorm
        have hmain : (L : ℝ) * ‖∑ n ∈ Ico 1 (Y + 1), a n‖ ≤
            ‖∑ M ∈ range Y, A M‖ + 2 * (L : ℝ) ^ 2 := by
          have htri : ‖(L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), a n‖ ≤
              ‖∑ M ∈ range Y, A M‖ +
                ‖(∑ M ∈ range Y, A M) - (L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), a n‖ := by
            have hh := norm_sub_le (∑ M ∈ range Y, A M)
              ((∑ M ∈ range Y, A M) - (L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), a n)
            simpa only [sub_sub_cancel] using hh
          rw [hLnorm] at htri
          linarith [htri, hslide]
        have hs : ‖∑ M ∈ range Y, A M‖ ≤ ∑ M ∈ range Y, ‖A M‖ := norm_sum_le _ _
        nlinarith only [hmain, hs]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  change ‖∑ r ∈ range Y, a r‖ ≤
    (Y : ℝ) * η / 4 + (Y : ℝ) * ((T.card : ℝ) * R) ^ (1 / ((2 * k : ℕ) : ℝ)) +
      2 * (L : ℝ) + 4
  calc
    ‖∑ r ∈ range Y, a r‖ =
        ((L : ℝ) * ‖∑ r ∈ range Y, a r‖) / (L : ℝ) := by field_simp
    _ ≤ ((∑ M ∈ range Y, ‖A M‖) + 2 * (L : ℝ) ^ 2 + 2 * (L : ℝ) + 2) / (L : ℝ) :=
      div_le_div_of_nonneg_right htriangle hLpos.le
    _ ≤ ((L : ℝ) * ((Y : ℝ) * ρ) + (Y : ℝ) * (L : ℝ) * (η / 4) +
        2 * (L : ℝ) ^ 2 + 2 * (L : ℝ) + 2) / (L : ℝ) := by
      apply div_le_div_of_nonneg_right _ hLpos.le
      linarith only [hsumA]
    _ = (Y : ℝ) * η / 4 + (Y : ℝ) * ρ + 2 * (L : ℝ) + 2 + 2 / (L : ℝ) := by
      field_simp
      ring
    _ ≤ (Y : ℝ) * η / 4 + (Y : ℝ) * ρ + 2 * (L : ℝ) + 4 := by
      have : 2 / (L : ℝ) ≤ 2 := by
        apply (div_le_iff₀ hLpos).mpr
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        nlinarith
      linarith

end Correlation

end MobiusHeisenberg.PeriodicModel.LargeConductor
