import MobiusHeisenberg.Lemma5.Proof.Auxiliary

open scoped Real
open Complex Filter Topology

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction.Tail

open MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier

lemma rpow_split_bound (K x β : ℝ) (hK : 0 ≤ K) (hx : 0 ≤ x) (hβ : 0 < β) :
    x ^ β ≤ 2 ^ β * (K ^ β + x ^ β) := by
  have h2 : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow (by norm_num) hβ.le
  calc
    x ^ β = 1 * x ^ β := by ring
    _ ≤ 2 ^ β * x ^ β := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx β)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hK β)) (by positivity)

lemma rpow_add_bound (x y β : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 < β) :
    (x + y) ^ β ≤ 2 ^ β * (x ^ β + y ^ β) := by
  by_cases hxy : x ≤ y
  · have h2 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hβ.le
    calc
      _ ≤ (2 * y) ^ β := Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
      _ = 2 ^ β * y ^ β := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hx β))
        (by positivity)
  · have h2 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hβ.le
    calc
      _ ≤ (2 * x) ^ β := Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
      _ = 2 ^ β * x ^ β := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hy β))
        (by positivity)

lemma exp_split (c K n β : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hn : 0 ≤ n) (hβ : 0 < β) :
    Real.exp (-c * ((K : ℝ) + n) ^ β) ≤
      Real.exp (-(c / 2) * (K : ℝ) ^ β) * Real.exp (-(c / 2) * n ^ β) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hK' : K ^ β ≤ (K + n) ^ β :=
    Real.rpow_le_rpow hK (by linarith) hβ.le
  have hn' : n ^ β ≤ (K + n) ^ β :=
    Real.rpow_le_rpow hn (by linarith) hβ.le
  have hh := mul_le_mul_of_nonneg_left (add_le_add hK' hn') (show 0 ≤ c / 2 by positivity)
  nlinarith

lemma exp_int_tail (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)| ^ β)) := by
  have hh := MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.summable_decay_weight (C := (1 : ℝ)) (c := c) (β := β) 0 hc hβ
  convert hh using 1
  ext k
  simp [MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight]

lemma exp_nat_tail (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ β)) := by
  have hc' := (exp_int_tail c β hc hβ).comp_injective
    (fun (a b : ℕ) (h : (a : ℤ) = (b : ℤ)) => Nat.cast_injective h)
  convert hc' using 1
  ext n
  simp only [Function.comp_apply, Int.cast_natCast]
  rw [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

lemma finite_exp_tail_sym (K : ℕ) (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) (S : Finset ℤ)
    (hS : ∀ k ∈ S, -k ∈ S) :
    (∑ k ∈ S.filter (fun k : ℤ => (K : ℝ) < |(k : ℝ)|), Real.exp (-c * |(k : ℝ)| ^ β)) ≤
      2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
  classical
  let T := S.filter (fun k : ℤ => (K : ℝ) < |(k : ℝ)|)
  let E := Real.exp (-(c / 2) * (K : ℝ) ^ β)
  let f : ℤ → ℝ := fun k => Real.exp (-c * |(k : ℝ)| ^ β)
  let g : ℕ → ℝ := fun n => Real.exp (-(c / 2) * (n : ℝ) ^ β)
  let natOf (k : ℤ) := ((k : ℤ) - ((K : ℤ) + 1)).toNat
  let negNatOf (k : ℤ) := ((-(k : ℤ)) - ((K : ℤ) + 1)).toNat
  let TP := T.filter (fun k : ℤ => 0 ≤ k)
  let TN := T.filter (fun k : ℤ => ¬ 0 ≤ k)
  have hsplit : (∑ k ∈ TP, f k) + (∑ k ∈ TN, f k) = ∑ k ∈ T, f k := by
    dsimp [TP, TN]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hP : (∑ k ∈ TP, f k) ≤ E * (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
    have hle : (∑ k ∈ TP, f k) ≤ ∑ n ∈ TP.image natOf, E * g n := by
      refine Finset.sum_le_sum_of_injOn (s := TP) (t := TP.image natOf) natOf ?_ ?_ ?_ ?_
      · intro a ha b hb hab
        have haT : a ∈ T := (Finset.mem_filter.mp ha).1
        have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
        have hbT : b ∈ T := (Finset.mem_filter.mp hb).1
        have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
        have haK : (K : ℝ) < (a : ℝ) := by
          have hh := (Finset.mem_filter.mp haT).2
          rw [abs_of_nonneg (by exact_mod_cast ha0 : (0 : ℝ) ≤ a)] at hh
          exact hh
        have hbK : (K : ℝ) < (b : ℝ) := by
          have hh := (Finset.mem_filter.mp hbT).2
          rw [abs_of_nonneg (by exact_mod_cast hb0 : (0 : ℝ) ≤ b)] at hh
          exact hh
        have hKi : (K : ℤ) < a := by exact_mod_cast haK
        have hKj : (K : ℤ) < b := by exact_mod_cast hbK
        have hna : (natOf a : ℤ) = (a : ℤ) - ((K : ℤ) + 1) := by
          dsimp [natOf]
          rw [Int.toNat_of_nonneg (by omega)]
        have hnb : (natOf b : ℤ) = (b : ℤ) - ((K : ℤ) + 1) := by
          dsimp [natOf]
          rw [Int.toNat_of_nonneg (by omega)]
        have hh : (a : ℤ) - ((K : ℤ) + 1) = (b : ℤ) - ((K : ℤ) + 1) := by
          rw [← hna, ← hnb, hab]
        omega
      · exact Finset.Subset.refl _
      · intro k hk
        have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
        have hkK : (K : ℝ) < (k : ℝ) := by
          have hT := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          rw [abs_of_nonneg (by exact_mod_cast hk0 : (0 : ℝ) ≤ k)] at hT
          exact hT
        have he : (k : ℝ) = (K : ℝ) + 1 + ((natOf k : ℕ) : ℝ) := by
          have hKk : (K : ℤ) < k := by exact_mod_cast hkK
          have hz : (natOf k : ℤ) = (k : ℤ) - ((K : ℤ) + 1) := by
            dsimp [natOf]
            rw [Int.toNat_of_nonneg (by omega)]
          have hzr : ((natOf k : ℕ) : ℝ) = (k : ℝ) - ((K : ℝ) + 1) := by
            exact_mod_cast hz
          rw [hzr]
          ring
        dsimp [f, g, E]
        rw [abs_of_nonneg (by exact_mod_cast hk0), he]
        have hh := exp_split c ((K : ℝ) + 1) ((natOf k : ℕ) : ℝ) β hc
          (by positivity) (by positivity) hβ
        have hKm : (K : ℝ) ^ β ≤ ((K : ℝ) + 1) ^ β :=
          Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
        have heK : Real.exp (-(c / 2) * ((K : ℝ) + 1) ^ β) ≤
            Real.exp (-(c / 2) * (K : ℝ) ^ β) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        exact hh.trans (mul_le_mul_of_nonneg_right heK (Real.exp_pos _).le)
      · intro n hn hnot
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hs := exp_int_tail (c / 2) β (by positivity) hβ
    calc
      _ ≤ ∑ n ∈ TP.image natOf, E * g n := hle
      _ = ∑ k ∈ (TP.image natOf).image (fun n : ℕ => (n : ℤ)),
          E * Real.exp (-(c / 2) * |(k : ℝ)| ^ β) := by
        conv_rhs => rw [Finset.sum_image
          (by intro a ha b hb h; exact Nat.cast_injective h)]
        apply Finset.sum_congr rfl
        intro n hn
        simp [E, g, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      _ ≤ ∑' k : ℤ, E * Real.exp (-(c / 2) * |(k : ℝ)| ^ β) := by
        apply Summable.sum_le_tsum
          (Finset.image (fun n : ℕ => (n : ℤ)) (TP.image natOf))
        · intro k hk
          positivity
        · simpa only [tsum_mul_left] using
            hs.mul_left E
      _ = _ := by rw [tsum_mul_left]
  have hN : (∑ k ∈ TN, f k) ≤ E * (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
    let neg : ℤ → ℤ := fun k => -k
    have hsub : TN.image neg ⊆ TP := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      have haT := (Finset.mem_filter.mp ha).1
      have han : ¬ 0 ≤ a := (Finset.mem_filter.mp ha).2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        constructor
        · exact hS a (Finset.mem_filter.mp haT).1
        · have hh := (Finset.mem_filter.mp haT).2
          change (K : ℝ) < |((-a : ℤ) : ℝ)|
          simpa only [Int.cast_neg, abs_neg] using hh
      · dsimp only [neg]
        omega
    have heq : (∑ k ∈ TN, f k) = ∑ k ∈ TN.image neg, f k := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        simp [f, neg]
      · intro a ha b hb h
        exact neg_injective h
    calc
      _ = ∑ k ∈ TN.image neg, f k := heq
      _ ≤ ∑ k ∈ TP, f k := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intros; exact (Real.exp_pos _).le)
      _ ≤ _ := hP
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hG : 0 ≤ (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := tsum_nonneg (by intro k; positivity)
  dsimp [T, f] at hsplit hP hN
  nlinarith

lemma finite_exp_tail (K : ℕ) (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) (S : Finset ℤ) :
    (∑ k ∈ S.filter (fun k : ℤ => (K : ℝ) < |(k : ℝ)|), Real.exp (-c * |(k : ℝ)| ^ β)) ≤
      2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
  classical
  let U := S ∪ S.image (fun k : ℤ => -k)
  have hU : ∀ k ∈ U, -k ∈ U := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_union_left _ (by simpa using ha)
  have hsub : (S.filter (fun k : ℤ => (K : ℝ) < |(k : ℝ)|)) ⊆
      U.filter (fun k : ℤ => (K : ℝ) < |(k : ℝ)|) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hk).1,
      (Finset.mem_filter.mp hk).2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℤ => Real.exp (-c * |(k : ℝ)| ^ β)) hsub
    (by intro k hk hnot; exact (Real.exp_pos _).le)
  exact hle.trans (finite_exp_tail_sym K c β hc hβ U hU)

lemma exp_subtype_sum_le (K : ℕ) (c β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (F : Finset { k : ℤ // k ∉ Finset.Icc (-(K : ℤ)) K }) :
    (∑ i ∈ F, Real.exp (-c * |(i : ℝ)| ^ β)) ≤
      2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
  classical
  have h := finite_exp_tail K c β hc hβ
    (F.image (fun i : { k : ℤ // k ∉ Finset.Icc (-(K : ℤ)) K } => (i : ℤ)))
  have hfilter : (F.image (fun i : { k : ℤ // k ∉ Finset.Icc (-(K : ℤ)) K } => (i : ℤ))).filter
      (fun k : ℤ => (K : ℝ) < |(k : ℝ)|) =
      F.image (fun i : { k : ℤ // k ∉ Finset.Icc (-(K : ℤ)) K } => (i : ℤ)) := by
    apply Finset.filter_eq_self.mpr
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hnot := i.property
    apply lt_of_not_ge
    intro hle
    exact hnot (Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp hle))
  rw [hfilter] at h
  rw [Finset.sum_image] at h
  · exact h
  · intro a ha b hb hab
    exact Subtype.ext hab

lemma exp_subtype_tail (K : ℕ) (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    (∑' i : { k : ℤ // k ∉ Finset.Icc (-(K : ℤ)) K },
      Real.exp (-c * |(i : ℝ)| ^ β)) ≤
      2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
  apply Real.tsum_le_of_sum_le (fun i => by positivity)
  intro F
  exact exp_subtype_sum_le K c β hc hβ F

lemma tail_coefficient_norm_bound (K : ℕ) (a : UnitAddCircle → ℝ) {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    (∑' i : { k : ℤ // k ∉ Finset.Icc (-(K : ℤ)) K },
      ‖fourierCoeff (fun t => (a t : ℂ)) i‖) ≤
      2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c / 2) β k) := by
  classical
  have hC : 0 ≤ C := by
    have hz : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
    have h := hdec 0
    simp only [Int.cast_zero, abs_zero, hz, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  apply Real.tsum_le_of_sum_le (fun i => norm_nonneg _)
  intro F
  have hpoint : ∀ i ∈ F, ‖fourierCoeff (fun t => (a t : ℂ)) i‖ ≤
      |C| * Real.exp (-c * |(i : ℝ)| ^ β) := by
    intro i hi
    rw [abs_of_nonneg hC]
    exact hdec i
  have h1 := Finset.sum_le_sum hpoint
  have h2 := exp_subtype_sum_le K c β hc hβ F
  have hw : (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c / 2) β k) =
      C * (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β)) := by
    have hh : (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c / 2) β k) =
        ∑' k : ℤ, C * Real.exp (-(c / 2) * |(k : ℝ)| ^ β) := by
      apply tsum_congr
      intro k
      simp only [MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight, pow_zero, mul_one, abs_of_nonneg hC]
    rw [hh]
    exact tsum_mul_left
  calc
    _ ≤ ∑ i ∈ F, |C| * Real.exp (-c * |(i : ℝ)| ^ β) := h1
    _ = |C| * (∑ i ∈ F, Real.exp (-c * |(i : ℝ)| ^ β)) := by rw [Finset.mul_sum]
    _ ≤ |C| * (2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ β))) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = _ := by rw [hw, abs_of_nonneg hC]; ring

lemma fourier_truncation_error (K : ℕ) (a : UnitAddCircle → ℝ) (ha : Continuous a)
    {C c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) (t : UnitAddCircle) :
    |MobiusHeisenberg.Heisenberg.Fourier.truncation K a t - a t| ≤
      2 * Real.exp (-(c / 2) * (K : ℝ) ^ β) *
        (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 0 C (c / 2) β k) := by
  classical
  let F : C(UnitAddCircle, ℂ) := ⟨fun u => (a u : ℂ), Complex.continuous_ofReal.comp ha⟩
  let S := Finset.Icc (-(K : ℤ)) K
  let f : ℤ → ℂ := fun k => fourierCoeff (fun u => (a u : ℂ)) k * fourier k t
  have hs : Summable (fourierCoeff (fun u => (a u : ℂ))) :=
    MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.summable_coefficient_of_decay hc hβ hdec
  have hsum := hasSum_fourier_series_of_summable (f := F) hs
  have hpt := (ContinuousMap.evalCLM ℂ t).hasSum hsum
  have hsF : Summable f := by
    simpa [f, F, smul_eq_mul] using hpt.summable
  have hval : (∑' k : ℤ, f k) = (a t : ℂ) := by
    simpa [f, F, smul_eq_mul] using hpt.tsum_eq
  have hp := hsF.sum_add_tsum_subtype_compl S
  rw [hval] at hp
  have hre := congrArg Complex.re hp
  have hZ : (MobiusHeisenberg.Heisenberg.Fourier.truncation K a t : ℂ).re = (∑ k ∈ S, f k).re := by
    simp [MobiusHeisenberg.Heisenberg.Fourier.truncation, f, S]
  have hr : MobiusHeisenberg.Heisenberg.Fourier.truncation K a t - a t = -(∑' i : { k : ℤ // k ∉ S }, f i).re := by
    have hZ' : MobiusHeisenberg.Heisenberg.Fourier.truncation K a t = (∑ k ∈ S, f k).re := by simpa using hZ
    rw [hZ']
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  have hn : ‖(∑' i : { k : ℤ // k ∉ S }, f i)‖ ≤
      ∑' i : { k : ℤ // k ∉ S }, ‖f i‖ := by
    apply norm_tsum_le_tsum_norm (f := fun i : { k : ℤ // k ∉ S } => f i)
    exact hsF.norm.comp_injective (fun a b h => Subtype.ext h)
  rw [hr]
  calc
    _ ≤ ‖-(∑' i : { k : ℤ // k ∉ S }, f i)‖ := Complex.abs_re_le_norm _
    _ = ‖(∑' i : { k : ℤ // k ∉ S }, f i)‖ := norm_neg _
    _ ≤ ∑' i : { k : ℤ // k ∉ S }, ‖f i‖ := hn
    _ ≤ _ := by
      simp only [S, f, norm_mul]
      have hf (i : ℤ) : ‖fourier i t‖ = 1 := by simp [fourier_apply]
      simp_rw [hf, mul_one]
      exact tail_coefficient_norm_bound K a hc hβ hdec

end MobiusHeisenberg.Heisenberg.Fourier.Construction.Tail
