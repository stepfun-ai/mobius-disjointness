import MobiusHeisenberg.Eq12.Proof.Cauchy

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma measurable_kmt_residual (N r d : ℕ) (χ : DirichletCharacter ℝ r) (δ X h : ℝ)
    (b : ℕ) : Measurable (fun y => kmt_residual N r d χ δ X h y b) := by
  unfold kmt_residual
  exact (measurable_win_sum _ _ _ _).sub measurable_const

lemma abs_fd_le_one (d n : ℕ) : |MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n| ≤ 1 := by
  unfold MobiusHeisenberg.Literature.KMT.moebius_coprime_weight
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · norm_num

lemma kmt_sum_abs_integral_bound {N r d : ℕ} {χ : DirichletCharacter ℝ r}
    {δ ε X h : ℝ} (hd : 0 < d) (hr : 0 < r) (hN : 0 < N)
    (hδ : δ = 0 ∨ δ = 1) (hXp : (N : ℝ) / d = X) (hX1 : 1 ≤ X)
    (hh0 : 0 ≤ h) (hhX : h ≤ X) (hε : 0 < ε)
    (hL2 : (∫ y in X..2 * X, ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r,
      (kmt_residual N r d χ δ X h y b) ^ 2) ≤ ε * (Nat.totient r : ℝ) * X * (h / r) ^ 2) :
    (d : ℝ) * (∫ y in X..2 * X, ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r,
      |kmt_residual N r d χ δ X h y b|) ≤
      (d : ℝ) * (Real.sqrt ((Nat.totient r : ℝ) * X) *
        Real.sqrt (ε * (Nat.totient r : ℝ) * X * (h / r) ^ 2)) := by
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
          have hXn : X ≤ (N : ℝ) := by rw [← hXp]; exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hd)
          have hfloor : ⌊3 * X⌋₊ ≤ 3 * N := by
            exact_mod_cast (show (⌊3 * X⌋₊ : ℝ) ≤ 3 * (N : ℝ) from
              (Nat.floor_le (by positivity : 0 ≤ 3 * X)).trans (by nlinarith))
          exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hmain : ∀ b : ℕ, |χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
      (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r)| ≤ B := by
    intro b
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
        · exact hχ _
      _ ≤ B := by simpa using hfrac
  have hres : ∀ y ∈ Set.Icc X (2 * X), ∀ b : ℕ,
      |kmt_residual N r d χ δ X h y b| ≤ 2 * B := by
    intro y hy b
    unfold kmt_residual
    calc
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b y h - δ * (χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
        (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))| ≤
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b y h| + |δ * (χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
          (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))| := abs_sub _ _
      _ ≤ B + B := by
        have hδmul : |δ * (χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
          (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))| ≤ B := by
          rw [abs_mul]
          nlinarith [mul_le_mul_of_nonneg_left (hmain b) (abs_nonneg δ)]
        have hyN : y ∈ Set.Icc X (2 * X) := hy
        have hy0 : 0 ≤ y := by linarith [hyN.1]
        have hyh : y + h < ((3 * N + 1 : ℕ) : ℝ) := by
          have hXleN : X ≤ (N : ℝ) := by rw [← hXp]; exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hd)
          push_cast
          nlinarith [hyN.2]
        have hw := win_sum_bound (f := MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) (k := r) (a := b) (M := 3 * N + 1) hy0 hh0 hyh
        dsimp [B]
        linarith
      _ = 2 * B := by ring
  have hA : Measurable (fun y => ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r, |kmt_residual N r d χ δ X h y b|) := by
    exact Finset.measurable_sum _ (fun b hb => (measurable_kmt_residual N r d χ δ X h b).abs)
  have hQ : Measurable (fun y => ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r, (kmt_residual N r d χ δ X h y b) ^ 2) := by
    exact Finset.measurable_sum _ (fun b hb => (measurable_kmt_residual N r d χ δ X h b).pow_const 2)
  have hQbound : ∀ y ∈ Set.Icc X (2 * X),
      (∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r, (kmt_residual N r d χ δ X h y b) ^ 2) ≤
        ((MobiusHeisenberg.Literature.KMT.reduced_residues r).card : ℝ) * (2 * B) ^ 2 := by
    intro y hy
    calc
      _ ≤ ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues r, (2 * B) ^ 2 := by
        apply Finset.sum_le_sum
        intro b hb
        have hp := pow_le_pow_left₀ (abs_nonneg (kmt_residual N r d χ δ X h y b))
          (hres y hy b) 2
        simpa only [sq_abs] using hp
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hc := interval_sum_abs_le_sqrt (MobiusHeisenberg.Literature.KMT.reduced_residues r)
    (fun b y => kmt_residual N r d χ δ X h y b) (by linarith : X ≤ 2 * X)
    (by positivity : 0 ≤ ((MobiusHeisenberg.Literature.KMT.reduced_residues r).card : ℝ) * (2 * B) ^ 2) hA hQ hQbound
  have hs := Real.sqrt_le_sqrt hL2
  rw [unit_res_card] at hc
  have hlen : 2 * X - X = X := by ring
  rw [hlen] at hc
  exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)))
    (Nat.cast_nonneg d)

end MobiusHeisenberg.ModelComparison
