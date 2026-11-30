import MobiusHeisenberg.Eq12.Proof.PerD

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma kmt_residual_abs_le {N r d : ℕ} {χ : DirichletCharacter ℝ r} {δ X h : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hδ : δ = 0 ∨ δ = 1)
    (hXp : (N : ℝ) / d = X) (hX1 : 1 ≤ X) (hh0 : 0 ≤ h) (hhX : h ≤ X)
    {y : ℝ} (hy : y ∈ Set.Icc X (2 * X)) (b : ℕ) :
    |kmt_residual N r d χ δ X h y b| ≤
      2 * ∑ n ∈ range (3 * N + 1), |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n| := by
  let B : ℝ := ∑ n ∈ range (3 * N + 1), |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hX0 : 0 < X := by linarith
  have hφ : (1 : ℝ) ≤ Nat.totient r := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.totient_pos.mpr hr))
  have hφ0 : (0 : ℝ) < Nat.totient r := lt_of_lt_of_le zero_lt_one hφ
  have hδabs : |δ| ≤ 1 := by rcases hδ with h | h <;> simp [h]
  have hχ : ∀ z : ZMod r, |χ z| ≤ 1 := by
    intro z
    simpa only [Real.norm_eq_abs] using χ.norm_le_one z
  have hS : |∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r)| ≤ B := by
    calc
      _ ≤ ∑ n ∈ Icc 1 ⌊3 * X⌋₊, |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 ⌊3 * X⌋₊, |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n| := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hχ _)
      _ ≤ B := by
        have hsub : Icc 1 ⌊3 * X⌋₊ ⊆ range (3 * N + 1) := by
          intro n hn
          have hXn : X ≤ (N : ℝ) := by
            rw [← hXp]
            exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hd)
          have hfloor : ⌊3 * X⌋₊ ≤ 3 * N := by
            exact_mod_cast (show (⌊3 * X⌋₊ : ℝ) ≤ 3 * (N : ℝ) from
              (Nat.floor_le (by positivity : 0 ≤ 3 * X)).trans (by nlinarith))
          exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hmain : |χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
      (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r)| ≤ B := by
    have hfrac : (h / (Nat.totient r : ℝ)) * (1 / (3 * X)) * B ≤ B := by
      have hdiv : h / (Nat.totient r : ℝ) ≤ h := div_le_self hh0 hφ
      calc
        (h / (Nat.totient r : ℝ)) * (1 / (3 * X)) * B ≤ h * (1 / (3 * X)) * B := by
          gcongr
        _ = (h * B) / (3 * X) := by ring
        _ ≤ (3 * X * B) / (3 * X) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [mul_nonneg (sub_nonneg.mpr hhX) hB]
        _ = B := by field_simp
    calc
      _ ≤ |χ ((b : ℕ) : ZMod r)| * |h / (Nat.totient r : ℝ)| * |1 / (3 * X)| *
          |∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r)| := by
        simp only [abs_mul, abs_div, abs_of_nonneg hh0, abs_of_pos hφ0,
          abs_of_pos (by positivity : 0 < 3 * X), abs_one]
        ring_nf
        rfl
      _ ≤ 1 * (h / (Nat.totient r : ℝ)) * (1 / (3 * X)) * B := by
        simp only [abs_of_nonneg (div_nonneg hh0 hφ0.le),
          abs_of_nonneg (by positivity : 0 ≤ 1 / (3 * X))]
        gcongr
        exact hχ _
      _ ≤ B := by simpa using hfrac
  have hw : |MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b y h| ≤ B := by
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hyh : y + h < ((3 * N + 1 : ℕ) : ℝ) := by
      have hXleN : X ≤ (N : ℝ) := by
        rw [← hXp]
        exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hd)
      push_cast
      nlinarith [hy.2]
    simpa only [B] using win_sum_bound (f := MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) (k := r) (a := b)
      (M := 3 * N + 1) hy0 hh0 hyh
  have hδmul : |δ * (χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
      (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))| ≤ B := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hmain (abs_nonneg δ)]
  unfold kmt_residual
  calc
    _ ≤ |MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b y h| +
        |δ * (χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
          (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))| :=
      abs_sub _ _
    _ ≤ B + B := by linarith
    _ = 2 * B := by ring

lemma interval_integrable_kmt_residual_sq {N r d : ℕ} {χ : DirichletCharacter ℝ r}
    {δ X h : ℝ} (hd : 0 < d) (hr : 0 < r) (hδ : δ = 0 ∨ δ = 1)
    (hXp : (N : ℝ) / d = X) (hX1 : 1 ≤ X) (hh0 : 0 ≤ h) (hhX : h ≤ X) (b : ℕ) :
    IntervalIntegrable (fun y => (kmt_residual N r d χ δ X h y b) ^ 2) volume X (2 * X) := by
  let B : ℝ := 2 * ∑ n ∈ range (3 * N + 1), |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmeas : AEStronglyMeasurable (fun y => (kmt_residual N r d χ δ X h y b) ^ 2)
      (volume.restrict (Set.Ioc X (2 * X))) :=
    ((measurable_kmt_residual N r d χ δ X h b).pow_const 2).aestronglyMeasurable
  have hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc X (2 * X))),
      ‖(kmt_residual N r d χ δ X h y b) ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
    rw [norm_pow, Real.norm_eq_abs, sq_abs]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (kmt_residual_abs_le (χ := χ) hd hr hδ hXp hX1 hh0 hhX ⟨hy.1.le, hy.2⟩ b) 2
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : X ≤ 2 * X)).mpr
  exact Integrable.of_bound hmeas (B ^ 2) hb

lemma interval_integrable_kmt_residual_abs {N r d : ℕ} {χ : DirichletCharacter ℝ r}
    {δ X h : ℝ} (hd : 0 < d) (hr : 0 < r) (hδ : δ = 0 ∨ δ = 1)
    (hXp : (N : ℝ) / d = X) (hX1 : 1 ≤ X) (hh0 : 0 ≤ h) (hhX : h ≤ X) (b : ℕ) :
    IntervalIntegrable (fun y => |kmt_residual N r d χ δ X h y b|) volume X (2 * X) := by
  -- boundedness also gives absolute integrability directly
  let B : ℝ := 2 * ∑ n ∈ range (3 * N + 1), |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmeas : AEStronglyMeasurable (fun y => |kmt_residual N r d χ δ X h y b|)
      (volume.restrict (Set.Ioc X (2 * X))) :=
    (measurable_kmt_residual N r d χ δ X h b).abs.aestronglyMeasurable
  have hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc X (2 * X))),
      ‖|kmt_residual N r d χ δ X h y b|‖ ≤ B := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_abs]
    exact kmt_residual_abs_le hd hr hδ hXp hX1 hh0 hhX ⟨hy.1.le, hy.2⟩ b
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : X ≤ 2 * X)).mpr
    (Integrable.of_bound hmeas B hb)

end MobiusHeisenberg.ModelComparison
