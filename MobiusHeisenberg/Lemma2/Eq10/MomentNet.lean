import MobiusHeisenberg.Lemma2.Eq10.EvenTupleCount

open Finset Filter
open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

section MomentNet

variable {k Q L o Y : ℕ}
variable {X : Type*} [DecidableEq X]

lemma pattern_moment_sum_le (hM : MobiusHeisenberg.PeriodicModel.moment_bound) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : 1 ≤ L)
    (ho : 1 ≤ o) (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (hf : ∀ h, ‖f h‖ ≤ 1) :
    (∑ M ∈ range Y, ‖block_corr o χ f M‖ ^ (2 * k)) ≤
      (((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) * (L : ℝ) ^ k +
        ((L : ℝ) ^ (2 * k) * |Classical.choose (hM k hk)|) *
          ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
  classical
  have h := block_moment_sum_bound (Y := Y) hM hk hQ hL ho χ f hf
  have hg := even_tuple_card_le_pow (L := L) k
  have hY : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hgood : ((univ.filter (even_tuple (n := k + k) (L := L))).card : ℝ) * (Y : ℝ) ≤
      (((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) * (L : ℝ) ^ k := by
    nlinarith
  exact h.trans (add_le_add hgood le_rfl)

lemma norm_block_corr_div_pow (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (M : ℕ) :
    ‖block_corr o χ f M / (L : ℂ)‖ ^ (2 * k) =
      ‖block_corr o χ f M‖ ^ (2 * k) / (L : ℝ) ^ (2 * k) := by
  rw [norm_div, Complex.norm_natCast, div_pow]

lemma max_moment_sum_net_le (T : Finset X)
    (hM : MobiusHeisenberg.PeriodicModel.moment_bound) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : 1 ≤ L) (ho : 1 ≤ o)
    (χ : DirichletCharacter ℝ Q) (B : X → Fin L → ℂ) (hB : ∀ y h, ‖B y h‖ ≤ 1) :
    (∑ M ∈ range Y, ∑ y ∈ T,
      ‖block_corr o χ (B y) M / (L : ℂ)‖ ^ (2 * k)) ≤
        (T.card : ℝ) *
          ((((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) / (L : ℝ) ^ k + |Classical.choose (hM k hk)| *
            ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ))) := by
  classical
  have hLp : 0 < (L : ℝ) ^ (2 * k) := pow_pos (by exact_mod_cast hL) _
  have hLk : 0 < (L : ℝ) ^ k := pow_pos (by exact_mod_cast hL) _
  have hone : ∀ y, (∑ M ∈ range Y, ‖block_corr o χ (B y) M / (L : ℂ)‖ ^ (2 * k)) ≤
      (((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) / (L : ℝ) ^ k + |Classical.choose (hM k hk)| *
        ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
    intro y
    calc
      _ = (∑ M ∈ range Y, ‖block_corr o χ (B y) M‖ ^ (2 * k)) / (L : ℝ) ^ (2 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro M hM'
        exact norm_block_corr_div_pow χ (B y) M
      _ ≤ ((((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) * (L : ℝ) ^ k +
          ((L : ℝ) ^ (2 * k) * |Classical.choose (hM k hk)|) *
            ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ))) /
            (L : ℝ) ^ (2 * k) :=
        div_le_div_of_nonneg_right (pattern_moment_sum_le (Y := Y) hM hk hQ hL ho χ (B y) (hB y)) hLp.le
      _ = _ := by
        have hexp : k + k - 1 + 1 = 2 * k := by omega
        have hdiag : ((((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) * (L : ℝ) ^ k) / (L : ℝ) ^ (2 * k) =
            (((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) / (L : ℝ) ^ k := by
          have hpow : (L : ℝ) ^ (2 * k) = (L : ℝ) ^ k * (L : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
          rw [hpow]
          field_simp
        have hbad : (((L : ℝ) ^ (2 * k) * |Classical.choose (hM k hk)|) *
            ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ))) /
            (L : ℝ) ^ (2 * k) =
            |Classical.choose (hM k hk)| *
              ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
          field_simp
        rw [add_div, hdiag, hbad]
  calc
    _ = ∑ y ∈ T, ∑ M ∈ range Y,
        ‖block_corr o χ (B y) M / (L : ℂ)‖ ^ (2 * k) := Finset.sum_comm
    _ ≤ ∑ y ∈ T, ((((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) / (L : ℝ) ^ k + |Classical.choose (hM k hk)| *
        ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ))) :=
      Finset.sum_le_sum (fun y hy => hone y)
    _ = _ := by simp [mul_add]

lemma block_corr_norm_le (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (hf : ∀ h, ‖f h‖ ≤ 1)
    (M : ℕ) : ‖block_corr o χ f M‖ ≤ (L : ℝ) := by
  classical
  calc
    _ ≤ ∑ h : Fin L, ‖((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f h‖ :=
      norm_sum_le (univ : Finset (Fin L)) _
    _ ≤ ∑ h : Fin L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      rw [norm_mul]
      calc
        _ ≤ 1 * 1 := mul_le_mul (abs_real_char_le_one χ _) (hf h) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    _ = (L : ℝ) := by simp

end MomentNet

section Sliding

lemma shifted_sum_diff_le (f : ℕ → ℂ) {Y h : ℕ}
    (hf1 : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ m ∈ range Y, f (m + h + 1)) - ∑ n ∈ Ico 1 (Y + 1), f n‖ ≤ 2 * (h : ℝ) := by
  let F : ℕ → ℂ := fun n => ∑ i ∈ range n, f i
  have hshift : (∑ m ∈ range Y, f (m + h + 1)) = F (Y + h + 1) - F (h + 1) := by
    have hle : h + 1 ≤ Y + h + 1 := by omega
    have hs := Finset.sum_Ico_eq_sub f hle
    rw [← hs]
    apply Finset.sum_bij (fun m _ => h + 1 + m)
    · intro m hm
      simp only [mem_Ico]
      have hm' := mem_range.mp hm
      omega
    · intro m₁ hm₁ m₂ hm₂ he
      omega
    · intro n hn
      simp only [mem_Ico] at hn
      refine ⟨n - (h + 1), mem_range.mpr ?_, ?_⟩ <;> omega
    · intro m hm
      congr 1
      omega
  have hbase : (∑ n ∈ Ico 1 (Y + 1), f n) = F (Y + 1) - F 1 := by
    exact Finset.sum_Ico_eq_sub f (by omega)
  have htail : ‖F (Y + h + 1) - F (Y + 1)‖ ≤ (h : ℝ) := by
    rw [← Finset.sum_Ico_eq_sub f (show Y + 1 ≤ Y + h + 1 by omega)]
    calc
      _ ≤ ∑ n ∈ Ico (Y + 1) (Y + h + 1), ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ico (Y + 1) (Y + h + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun n hn => hf1 n)
      _ = (h : ℝ) := by simp
  have hfront : ‖F (h + 1) - F 1‖ ≤ (h : ℝ) := by
    rw [← Finset.sum_Ico_eq_sub f (show 1 ≤ h + 1 by omega)]
    calc
      _ ≤ ∑ n ∈ Ico 1 (h + 1), ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ico 1 (h + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun n hn => hf1 n)
      _ = (h : ℝ) := by simp
  rw [hshift, hbase]
  have heq : (F (Y + h + 1) - F (h + 1)) - (F (Y + 1) - F 1) =
      - (F (h + 1) - F 1) + (F (Y + h + 1) - F (Y + 1)) := by abel
  rw [heq]
  calc
    _ ≤ ‖-(F (h + 1) - F 1)‖ + ‖F (Y + h + 1) - F (Y + 1)‖ := norm_add_le _ _
    _ = ‖F (h + 1) - F 1‖ + ‖F (Y + h + 1) - F (Y + 1)‖ := by rw [norm_neg]
    _ ≤ (h : ℝ) + (h : ℝ) := add_le_add hfront htail
    _ = 2 * (h : ℝ) := by ring

lemma sliding_block_sum_le (f : ℕ → ℂ) {Y L : ℕ}
    (hf1 : ∀ n, ‖f n‖ ≤ 1) (B : ℕ → ℂ)
    (hB : ∀ m, B m = ∑ h ∈ range L, f (m + h + 1)) :
    ‖∑ m ∈ range Y, B m - (L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), f n‖ ≤ 2 * (L : ℝ) ^ 2 := by
  classical
  have hsum : (∑ m ∈ range Y, B m) =
      ∑ h ∈ range L, ∑ m ∈ range Y, f (m + h + 1) := by
    simp_rw [hB]
    rw [Finset.sum_comm]
  have hLmul : (L : ℂ) * ∑ n ∈ Ico 1 (Y + 1), f n =
      ∑ h ∈ range L, ∑ n ∈ Ico 1 (Y + 1), f n := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range ]
  rw [hsum, hLmul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ h ∈ range L, ‖(∑ m ∈ range Y, f (m + h + 1)) - ∑ n ∈ Ico 1 (Y + 1), f n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ h ∈ range L, 2 * (h : ℝ) :=
      Finset.sum_le_sum (fun h hh => shifted_sum_diff_le (Y := Y) (h := h) f hf1)
    _ ≤ ∑ h ∈ range L, 2 * (L : ℝ) := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hh).le) (by norm_num)
    _ = 2 * (L : ℝ) ^ 2 := by simp [pow_two]; ring

end Sliding

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

lemma sum_le_pow_mean {Y : ℕ} (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ range Y, x i) ≤ (Y : ℝ) ^ (1 - 1 / p) * (∑ i ∈ range Y, x i ^ p) ^ (1 / p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := range Y) (f := x) hp
    (fun i hi => hx i)
  have hsum0 : 0 ≤ ∑ i ∈ range Y, x i := Finset.sum_nonneg (fun i hi => hx i)
  have hp0 : 0 ≤ 1 / p := by positivity
  have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (∑ i ∈ range Y, x i) ^ p) h hp0
  rw [← Real.rpow_mul hsum0, mul_one_div_cancel (lt_of_lt_of_le zero_lt_one hp).ne',
    Real.rpow_one] at hr
  simp only [Finset.card_range] at hr
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg Y) (p - 1))
      (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hx i) p)),
    ← Real.rpow_mul (Nat.cast_nonneg Y)] at hr
  have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by field_simp
  rwa [hexp] at hr

end MobiusHeisenberg.PeriodicModel.LargeConductor
