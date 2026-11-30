import MobiusHeisenberg.Defs
import MobiusHeisenberg.Lemma2.LargeConductor

open Finset Filter

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

/-- A tuple is even if every value occurring in it occurs an even number of times. -/
def even_tuple {n L : ℕ} (t : Fin n → Fin L) : Prop :=
  ∀ v : Fin L, Even (univ.filter (fun j => t j = v)).card

instance decidable_even_tuple {n L : ℕ} (t : Fin n → Fin L) : Decidable (even_tuple t) := by
  unfold even_tuple
  infer_instance

/-- A tuple is odd if some value occurring in it occurs an odd number of times. -/
def odd_tuple {n L : ℕ} (t : Fin n → Fin L) : Prop :=
  ∃ v : Fin L, Odd (univ.filter (fun j => t j = v)).card

lemma even_tuple_iff_not_odd_tuple {n L : ℕ} (t : Fin n → Fin L) :
    even_tuple t ↔ ¬ odd_tuple t := by
  classical
  simp only [even_tuple, odd_tuple, not_exists, Nat.not_odd_iff_even]

/-- Combine two `k`-tuples into one `2k`-tuple. -/
def pair_tuple_equiv (k L : ℕ) :
    ((Fin k → Fin L) × (Fin k → Fin L)) ≃ (Fin (k + k) → Fin L) where
  toFun p j := Sum.elim p.1 p.2 (finSumFinEquiv.symm j)
  invFun t :=
    (fun i => t (Fin.castAdd k i), fun i => t (Fin.natAdd k i))
  left_inv p := by
    rcases p with ⟨u, v⟩
    apply Prod.ext
    · funext i
      change Sum.elim u v (finSumFinEquiv.symm (Fin.castAdd k i)) = u i
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    · funext i
      change Sum.elim u v (finSumFinEquiv.symm (Fin.natAdd k i)) = v i
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
  right_inv t := by
    funext j
    change Sum.elim (fun i => t (Fin.castAdd k i)) (fun i => t (Fin.natAdd k i))
      (finSumFinEquiv.symm j) = t j
    rw [← finSumFinEquiv.apply_symm_apply j]
    rcases finSumFinEquiv.symm j with i | i
    · simp [finSumFinEquiv_apply_left]
    · have h : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i := by
        simpa only [finSumFinEquiv_apply_right] using
          (Equiv.symm_apply_apply finSumFinEquiv (Sum.inr i))
      rw [finSumFinEquiv_apply_right, h]
      rfl

lemma sum_ioc_add_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (o Y : ℕ) :
    (∑ n ∈ Ioc o (o + Y), f n) = ∑ r ∈ range Y, f (o + r + 1) := by
  classical
  symm
  apply Finset.sum_bij (s := range Y) (t := Ioc o (o + Y))
    (f := fun r => f (o + r + 1)) (g := f) (fun r _ => o + r + 1)
  · intro r hr
    simp only [mem_Ioc]
    have hr' := mem_range.mp hr
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    have hr₁' := mem_range.mp hr₁
    have hr₂' := mem_range.mp hr₂
    omega
  · intro n hn
    simp only [mem_Ioc] at hn
    refine ⟨n - (o + 1), mem_range.mpr ?_, ?_⟩ <;> omega
  · intro r hr
    rfl

section Moment

variable {k Q L o Y : ℕ}

/-- The unnormalised correlation of the length-`L` block starting at `o + M + 1`. -/
noncomputable def block_corr (o : ℕ) (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (M : ℕ) : ℂ :=
  ∑ h : Fin L, ((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f h

lemma norm_block_corr_pow_expansion (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (M : ℕ) :
    ‖block_corr o χ f M‖ ^ (2 * k) =
      ‖∑ p : ((Fin k → Fin L) × (Fin k → Fin L)),
          (∏ i, ((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f (p.1 i)) *
            (∏ i, (starRingEnd ℂ) (((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f (p.2 i)))‖ := by
  classical
  let C : ℂ := ∑ h : Fin L,
    ((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f h
  have hstar : (starRingEnd ℂ C) =
      ∑ h : Fin L, (starRingEnd ℂ) (((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f h) := by
    simp [C]
  have hnorm : ‖C‖ ^ (2 * k) = ‖C ^ k * (starRingEnd ℂ C) ^ k‖ := by
    rw [← mul_pow]
    have hc : C * (starRingEnd ℂ C) = ((‖C‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj]
      norm_cast
      exact (Complex.sq_norm _).symm
    rw [hc, norm_pow]
    have hh : ‖((‖C‖ : ℝ) : ℂ) ^ 2‖ = (‖C‖ : ℝ) ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg C)]
    rw [hh, pow_mul]
  change ‖C‖ ^ (2 * k) = _
  rw [hnorm, hstar, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
  congr 1
  symm
  exact Fintype.sum_prod_type _

end Moment

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

section Moment

variable {k Q L o M : ℕ}

lemma abs_real_char (χ : DirichletCharacter ℝ Q) (a : ℕ) :
    ‖((χ (a : ZMod Q) : ℝ) : ℂ)‖ = |(χ (a : ZMod Q) : ℝ)| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

lemma abs_real_char_le_one (χ : DirichletCharacter ℝ Q) (a : ℕ) :
    ‖((χ (a : ZMod Q) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [abs_real_char]
  exact_mod_cast χ.norm_le_one (a : ZMod Q)

lemma pair_tuple_prod (χ : DirichletCharacter ℝ Q)
    (p : (Fin k → Fin L) × (Fin k → Fin L)) :
    (∏ i, ‖((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖) *
        (∏ i, ‖((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖) =
      ∏ j, ‖((χ ((o + M + ((pair_tuple_equiv k L p j : Fin L) : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖ := by
  classical
  let A : Fin k ⊕ Fin k → ℝ := Sum.elim
    (fun i => ‖((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖)
    (fun i => ‖((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖)
  calc
    _ = ∏ j : Fin k ⊕ Fin k, A j := (Fintype.prod_sum_type A).symm
    _ = ∏ j : Fin (k + k), A (finSumFinEquiv.symm j) :=
      (finSumFinEquiv.symm.prod_comp A).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      dsimp [A, pair_tuple_equiv]
      cases h : finSumFinEquiv.symm j <;> simp

lemma block_corr_pow_le_tuple_sum (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ)
    (hf : ∀ h, ‖f h‖ ≤ 1) (M : ℕ) :
    ‖block_corr o χ f M‖ ^ (2 * k) ≤
      ∑ t : Fin (k + k) → Fin L,
        ∏ j, ‖((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖ := by
  classical
  rw [norm_block_corr_pow_expansion]
  calc
    _ ≤ ∑ p : (Fin k → Fin L) × (Fin k → Fin L),
        ‖(∏ i, ((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f (p.1 i)) *
          (∏ i, (starRingEnd ℂ) (((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f (p.2 i)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p : (Fin k → Fin L) × (Fin k → Fin L),
        (∏ i, ‖((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖) *
          (∏ i, ‖((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖) := by
      apply Finset.sum_le_sum
      intro p hp
      have hfprod : (∏ i, ‖f (p.2 i)‖) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro i hi
          exact norm_nonneg _
        · intro i hi
          exact hf _
      rw [norm_mul, norm_prod, norm_prod]
      simp only [norm_mul, Complex.norm_conj]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      apply mul_le_mul
      · apply mul_le_of_le_one_right
        · exact Finset.prod_nonneg (fun i hi => norm_nonneg _)
        · apply Finset.prod_le_one₀
          · intro i hi
            exact norm_nonneg _
          · intro i hi
            exact hf _
      · exact mul_le_of_le_one_right (Finset.prod_nonneg (fun i hi => norm_nonneg _)) hfprod
      all_goals positivity
    _ = ∑ p : (Fin k → Fin L) × (Fin k → Fin L),
        ∏ j, ‖((χ ((o + M + ((pair_tuple_equiv k L p j : Fin L) : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact pair_tuple_prod χ p
    _ = _ := (pair_tuple_equiv k L).sum_comp
      (fun t : Fin (k + k) → Fin L =>
        ∏ j, ‖((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)‖)

end Moment

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

section Moment

variable {k Q L o : ℕ}

noncomputable def char_prod (o : ℕ) (χ : DirichletCharacter ℝ Q) (M : ℕ)
    (t : Fin (k + k) → Fin L) : ℂ :=
  ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)

noncomputable def f_coefficient (f : Fin L → ℂ) (t : Fin (k + k) → Fin L) : ℂ :=
  (∏ i, f (t (Fin.castAdd k i))) * (∏ i, (starRingEnd ℂ) (f (t (Fin.natAdd k i))))

lemma f_coefficient_pair (f : Fin L → ℂ)
    (p : (Fin k → Fin L) × (Fin k → Fin L)) :
    f_coefficient f (pair_tuple_equiv k L p) =
      (∏ i, f (p.1 i)) * (∏ i, (starRingEnd ℂ) (f (p.2 i))) := by
  unfold f_coefficient
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [pair_tuple_equiv, finSumFinEquiv_symm_apply_castAdd]
  · apply Finset.prod_congr rfl
    intro i hi
    have h : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i :=
      finSumFinEquiv_symm_apply_natAdd i
    change (starRingEnd ℂ) (f (Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.natAdd k i)))) =
      (starRingEnd ℂ) (f (p.2 i))
    rw [h]
    rfl

lemma char_prod_pair (χ : DirichletCharacter ℝ Q) (M : ℕ)
    (p : (Fin k → Fin L) × (Fin k → Fin L)) :
    char_prod o χ M (pair_tuple_equiv k L p) =
      (∏ i, ((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)) *
        (∏ i, ((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ)) := by
  let A : Fin k ⊕ Fin k → ℂ := Sum.elim
    (fun i => ((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ))
    (fun i => ((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ))
  calc
    _ = ∏ j : Fin (k + k), A (finSumFinEquiv.symm j) := by
      dsimp [char_prod]
      apply Finset.prod_congr rfl
      intro j hj
      dsimp [A, pair_tuple_equiv]
      cases h : finSumFinEquiv.symm j <;> simp
    _ = ∏ j : Fin k ⊕ Fin k, A j := finSumFinEquiv.symm.prod_comp A
    _ = _ := Fintype.prod_sum_type A

lemma block_corr_expansion_tuple (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (M : ℕ) :
    (block_corr o χ f M) ^ k * (starRingEnd ℂ (block_corr o χ f M)) ^ k =
      ∑ t : Fin (k + k) → Fin L, f_coefficient f t * char_prod o χ M t := by
  classical
  let C : ℂ := ∑ h : Fin L,
    ((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f h
  have hstar : (starRingEnd ℂ C) =
      ∑ h : Fin L, ((χ ((o + M + (h : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) *
        (starRingEnd ℂ) (f h) := by
    simp [C, map_sum, map_mul, Complex.conj_ofReal]
  change C ^ k * (starRingEnd ℂ C) ^ k = _
  rw [hstar, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
  calc
    _ = ∑ p : (Fin k → Fin L) × (Fin k → Fin L),
        (∏ i, ((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f (p.1 i)) *
          (∏ i, ((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) *
            (starRingEnd ℂ) (f (p.2 i))) :=
      (Fintype.sum_prod_type (fun p : (Fin k → Fin L) × (Fin k → Fin L) =>
        (∏ i, ((χ ((o + M + (p.1 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) * f (p.1 i)) *
          (∏ i, ((χ ((o + M + (p.2 i : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℂ) *
            (starRingEnd ℂ) (f (p.2 i))))).symm
    _ = ∑ p : (Fin k → Fin L) × (Fin k → Fin L),
        f_coefficient f (pair_tuple_equiv k L p) * char_prod o χ M (pair_tuple_equiv k L p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [f_coefficient_pair, char_prod_pair]
      simp only [   starRingEnd_apply]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    _ = _ := (pair_tuple_equiv k L).sum_comp
      (fun t : Fin (k + k) → Fin L => f_coefficient f t * char_prod o χ M t)

lemma block_corr_pow_eq_real (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (M : ℕ) :
    ((block_corr o χ f M) ^ k * (starRingEnd ℂ (block_corr o χ f M)) ^ k) =
      ((‖block_corr o χ f M‖ ^ (2 * k) : ℝ) : ℂ) := by
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast
  rw [pow_mul]

lemma sum_block_corr_pow_le (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ)
    (hf : ∀ h, ‖f h‖ ≤ 1) (Y : ℕ) :
    (∑ M ∈ range Y, ‖block_corr o χ f M‖ ^ (2 * k)) ≤
      ∑ t : Fin (k + k) → Fin L,
        |∑ M ∈ range Y, (∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ))| := by
  classical
  let S : ℂ := ∑ M ∈ range Y,
    (block_corr o χ f M) ^ k * (starRingEnd ℂ (block_corr o χ f M)) ^ k
  have hS : S = ((∑ M ∈ range Y, ‖block_corr o χ f M‖ ^ (2 * k) : ℝ) : ℂ) := by
    dsimp [S]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M hM
    exact block_corr_pow_eq_real χ f M
  have hnonneg : 0 ≤ ∑ M ∈ range Y, ‖block_corr o χ f M‖ ^ (2 * k) := by
    positivity
  calc
    _ = ‖S‖ := by
      rw [hS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ = ‖∑ M ∈ range Y,
        ∑ t : Fin (k + k) → Fin L, f_coefficient f t * char_prod o χ M t‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro M hM
      exact block_corr_expansion_tuple χ f M
    _ = ‖∑ t : Fin (k + k) → Fin L,
        f_coefficient f t * ∑ M ∈ range Y, char_prod o χ M t‖ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
    _ ≤ ∑ t : Fin (k + k) → Fin L,
        ‖f_coefficient f t * ∑ M ∈ range Y, char_prod o χ M t‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      have hfc : ‖f_coefficient f t‖ ≤ 1 := by
        dsimp [f_coefficient]
        rw [norm_mul, norm_prod, norm_prod]
        simp only [Complex.norm_conj]
        have ha : (∏ i, ‖f (t (Fin.castAdd k i))‖) ≤ 1 := by
          apply Finset.prod_le_one₀
          · intro i hi
            exact norm_nonneg _
          · intro i hi
            exact hf _
        have hb : (∏ i, ‖f (t (Fin.natAdd k i))‖) ≤ 1 := by
          apply Finset.prod_le_one₀
          · intro i hi
            exact norm_nonneg _
          · intro i hi
            exact hf _
        calc
          _ ≤ 1 * 1 := mul_le_mul ha hb (Finset.prod_nonneg (fun i hi => norm_nonneg _)) zero_le_one
          _ = 1 := one_mul 1
      calc
        _ ≤ ‖f_coefficient f t‖ * ‖∑ M ∈ range Y, char_prod o χ M t‖ := norm_mul_le _ _
        _ ≤ 1 * ‖∑ M ∈ range Y, char_prod o χ M t‖ :=
          mul_le_mul_of_nonneg_right hfc (norm_nonneg _)
        _ = _ := by
          simp only [one_mul, char_prod]
          simp_rw [← Complex.ofReal_prod]
          rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]

end Moment

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

section Moment

variable {k Q L o Y : ℕ}

lemma abs_sum_char_prod_le (χ : DirichletCharacter ℝ Q) (t : Fin (k + k) → Fin L) :
    |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| ≤ (Y : ℝ) := by
  classical
  calc
    _ ≤ ∑ M ∈ range Y, |∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ M ∈ range Y, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro M hM
      rw [abs_prod]
      apply Finset.prod_le_one₀
      · intro j hj
        exact abs_nonneg _
      · intro j hj
        exact_mod_cast χ.norm_le_one ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q)
    _ = (Y : ℝ) := by simp

lemma bad_tuple_char_sum_bound (hM : MobiusHeisenberg.PeriodicModel.moment_bound) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (χ : DirichletCharacter ℝ Q) (t : Fin (k + k) → Fin L) (hL : 1 ≤ L) (ho : 1 ≤ o)
    (ht : ¬ even_tuple t) :
    |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| ≤
      |Classical.choose (hM k hk)| *
        ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
  classical
  unfold MobiusHeisenberg.PeriodicModel.moment_bound at hM
  let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (by omega)
  let hs : Fin (2 * k) → ℕ := fun j => (t (e.symm j)).val + 1
  have hs_mem : ∀ j, hs j ∈ Icc 1 L := by
    intro j
    have hv := (t (e.symm j)).isLt
    simp only [hs, mem_Icc]
    omega
  have hodd : ∃ v, Odd (#{j | hs j = v}) := by
    have ht' : odd_tuple t := by
      by_contra hn
      exact ht ((even_tuple_iff_not_odd_tuple t).mpr hn)
    rcases ht' with ⟨v, hv⟩
    refine ⟨(v : ℕ) + 1, ?_⟩
    have hcard : (univ.filter (fun j : Fin (2 * k) => hs j = (v : ℕ) + 1)).card =
        (univ.filter (fun j : Fin (k + k) => t j = v)).card := by
      apply Finset.card_bij (fun j _ => e.symm j)
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        apply Fin.ext
        simpa [hs] using hj
      · intro j₁ hj₁ j₂ hj₂ h
        exact e.symm.injective h
      · intro j hj
        refine ⟨e j, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hj ⊢
          simp [hs, hj]
        · simp
    rwa [hcard]
  let C : ℝ := Classical.choose (hM k hk)
  have hC := Classical.choose_spec (hM k hk)
  have hb := hC Q hQ χ L hs hs_mem hodd (o - 1) Y
  have hprod : (∑ M ∈ range Y, ∏ j : Fin (2 * k),
        ((χ ((o + M + hs j) : ZMod Q) : ℝ) : ℝ)) =
      ∑ M ∈ range Y, ∏ j : Fin (k + k),
        ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro M hM
    have h := e.prod_comp (fun j : Fin (2 * k) =>
      ((χ ((o + M + hs j) : ZMod Q) : ℝ) : ℝ))
    -- `prod_comp` is oriented from the source domain to the target domain.
    rw [← h]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [hs]
    congr 1
    push_cast
    ac_rfl
  have hinterval : (∑ M ∈ Ioc (o - 1) (o - 1 + Y), ∏ j : Fin (2 * k),
      ((χ ((M + hs j : ℕ) : ZMod Q) : ℝ) : ℝ)) =
      ∑ M ∈ range Y, ∏ j : Fin (2 * k),
        ((χ ((o + M + hs j : ℕ) : ZMod Q) : ℝ) : ℝ) := by
    rw [sum_ioc_add_range]
    apply Finset.sum_congr rfl
    intro M hM
    congr 1
    funext j
    congr 2
    omega
  rw [hinterval] at hb
  have hb' : |∑ M ∈ range Y, ∏ j : Fin (k + k),
      ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| ≤
      C * ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
    rw [← hprod]
    simpa only [Nat.cast_add, C] using hb
  have hE : 0 ≤ (L : ℝ) ^ (k * (2 * k - 1)) *
      (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ) := by positivity
  calc
    _ ≤ C * ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := hb'
    _ ≤ |C| * ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hE
    _ = _ := by rfl

lemma block_moment_sum_bound (hM : MobiusHeisenberg.PeriodicModel.moment_bound) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : 1 ≤ L)
    (ho : 1 ≤ o) (χ : DirichletCharacter ℝ Q) (f : Fin L → ℂ) (hf : ∀ h, ‖f h‖ ≤ 1) :
    (∑ M ∈ range Y, ‖block_corr o χ f M‖ ^ (2 * k)) ≤
      ((univ.filter (even_tuple (n := k + k) (L := L))).card : ℝ) * (Y : ℝ) +
        ((L : ℝ) ^ (2 * k) * |Classical.choose (hM k hk)|) *
          ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
  classical
  unfold MobiusHeisenberg.PeriodicModel.moment_bound at hM
  let G := univ.filter (even_tuple (n := k + k) (L := L))
  let B := univ.filter (fun t : Fin (k + k) → Fin L => ¬ even_tuple t)
  have hsplit : (∑ t : Fin (k + k) → Fin L,
      |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)|) =
      (∑ t ∈ G, |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)|) +
      ∑ t ∈ B, |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := (univ : Finset (Fin (k + k) → Fin L)))
      (p := even_tuple (n := k + k) (L := L))]
  have hgood : (∑ t ∈ G, |∑ M ∈ range Y, ∏ j,
        ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)|) ≤ (G.card : ℝ) * (Y : ℝ) := by
    calc
      _ ≤ ∑ t ∈ G, (Y : ℝ) := Finset.sum_le_sum (fun t ht => abs_sum_char_prod_le χ t)
      _ = _ := by simp
  have hbadEach : ∀ t ∈ B, |∑ M ∈ range Y, ∏ j,
      ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| ≤
        |Classical.choose (hM k hk)| *
          ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
    intro t ht
    exact bad_tuple_char_sum_bound hM hk hQ χ t hL ho (mem_filter.mp ht).2
  have hBcard : (B.card : ℝ) ≤ (L : ℝ) ^ (2 * k) := by
    have h := Finset.card_filter_le (s := (univ : Finset (Fin (k + k) → Fin L)))
      (p := fun t : Fin (k + k) → Fin L => ¬ even_tuple t)
    have htot : (univ : Finset (Fin (k + k) → Fin L)).card = L ^ (k + k) := by
      simp
    rw [htot] at h
    have hk2 : k + k = 2 * k := by omega
    have h' : B.card ≤ L ^ (2 * k) := by
      dsimp [B]
      rwa [← hk2]
    exact_mod_cast h'
  have hbad : (∑ t ∈ B, |∑ M ∈ range Y, ∏ j,
        ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)|) ≤
      ((L : ℝ) ^ (2 * k) * |Classical.choose (hM k hk)|) *
        ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
    calc
      _ ≤ ∑ t ∈ B, |Classical.choose (hM k hk)| *
          ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) :=
        Finset.sum_le_sum hbadEach
      _ = (B.card : ℝ) * (|Classical.choose (hM k hk)| *
          ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have hnonneg : 0 ≤ |Classical.choose (hM k hk)| *
          ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by positivity
        nlinarith
  have h : (∑ M ∈ range Y, ‖block_corr o χ f M‖ ^ (2 * k)) ≤
      (∑ t ∈ G, |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)|) +
      ∑ t ∈ B, |∑ M ∈ range Y, ∏ j, ((χ ((o + M + (t j : ℕ) + 1 : ℕ) : ZMod Q) : ℝ) : ℝ)| := by
    rw [← hsplit]
    exact sum_block_corr_pow_le χ f hf Y
  have h := h.trans (add_le_add hgood hbad)
  simpa only [G, B] using h

end Moment

end MobiusHeisenberg.PeriodicModel.LargeConductor
