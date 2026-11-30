import MobiusHeisenberg.Lemma5.Proof.Auxiliary

open scoped NNReal Real
open Complex
open Finset

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial

open MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial

local notation "conj" => starRingEnd ℂ

lemma e_eq_fourier (k : ℤ) (α : ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) = fourier k (α : UnitAddCircle) := by
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e_def, fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma fourier_add_real (k : ℤ) (t α : ℝ) :
    fourier k ((t + α : ℝ) : UnitAddCircle) = fourier k (t : UnitAddCircle) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) := by
  rw [fourier_coe_apply, fourier_coe_apply, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e_def]
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_add]
  rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * ((t : ℂ) + (α : ℂ)) =
      (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) +
        (2 * Real.pi * Complex.I * ((k : ℝ) * α : ℝ)) by push_cast; ring,
    Complex.exp_add]

@[simp] lemma e_ne_zero (x : ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e x ≠ 0 := Complex.exp_ne_zero _

lemma support_shift (α : ℝ) (c : ℤ →₀ ℂ) : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c).support = c.support := by
  ext k
  simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift ]

lemma eval_t_shift (α : ℝ) (c : ℤ →₀ ℂ) (t : ℝ) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) (t - α) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t := by
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, support_shift]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift ]
  change MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * c k * fourier k (((t - α : ℝ)) : UnitAddCircle) =
    c k * fourier k (t : UnitAddCircle)
  have hh := fourier_add_real k (t - α) α
  rw [sub_add_cancel] at hh
  rw [hh]
  ring

lemma eval_t_shift_eval (α : ℝ) (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) t = ∑ k ∈ c.support, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * c k * fourier k (t : UnitAddCircle) := by
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, support_shift]
  apply Finset.sum_congr rfl
  intro k hk
  change MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * c k * fourier k (t : UnitAddCircle) =
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * c k * fourier k (t : UnitAddCircle)
  ring

lemma eval_t_add (c d : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (c + d) t = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t + MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t d t := by
  simpa only [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t] using
    (Finsupp.sum_add_index' (f := c) (g := d)
      (h := fun k a => a * fourier k (t : UnitAddCircle))
      (by intros; simp) (by intros; simp [add_mul]))

lemma eval_t_sub (c d : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (c - d) t = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t - MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t d t := by
  simpa only [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t] using
    (Finsupp.sum_sub_index (f := c) (g := d)
      (h := fun k a => a * fourier k (t : UnitAddCircle))
      (by intros; simp [sub_mul]))

@[simp] lemma eval_t_single (k : ℤ) (z : ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (Finsupp.single k z) t = z * fourier k (t : UnitAddCircle) := by
  by_cases hz : z = 0
  · simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t, hz]
  · simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t ]

lemma support_solve_subset (α : ℝ) (c : ℤ →₀ ℂ) : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c).support ⊆ c.support := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk ⊢
  intro hc
  have hz : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k = 0 := by
    change (if k = 0 then 0 else (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1)⁻¹) * c k = 0
    rw [hc, mul_zero]
  exact hk hz

lemma eval_t_solve_difference (α : ℝ) (c : ℤ →₀ ℂ)
    (hden : ∀ k ∈ c.support, k ≠ 0 → MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1 ≠ 0) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c)) t - MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) t =
      MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (c - Finsupp.single (0 : ℤ) (c 0)) t := by
  classical
  rw [eval_t_shift_eval, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ c.support,
        (((c - Finsupp.single (0 : ℤ) (c 0) : ℤ →₀ ℂ) k) * fourier k (t : UnitAddCircle)) := by
      rw [Finset.sum_subset (support_solve_subset α c)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hterms : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k - MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k =
            ((c - Finsupp.single (0 : ℤ) (c 0) : ℤ →₀ ℂ) k) := by
          by_cases hk0 : k = 0
          · subst k
            simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve  ]
          · have he := hden k hk hk0
            have hs : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k = (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1)⁻¹ * c k := by
              simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve, hk0]
            rw [hs]
            simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hk0, sub_zero]
            field_simp
        rw [show MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k * fourier k (t : UnitAddCircle) -
            MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k * fourier k (t : UnitAddCircle) =
            (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k - MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k) * fourier k (t : UnitAddCircle) by ring,
          hterms]
      · intro k hks hk
        have hz : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k = 0 := by
          by_contra hz
          exact hk (Finsupp.mem_support_iff.mpr hz)
        simp [hz]
    _ = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (c - Finsupp.single (0 : ℤ) (c 0)) t := by
      rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum]
      symm
      apply Finset.sum_subset (s₁ := (c - Finsupp.single (0 : ℤ) (c 0) : ℤ →₀ ℂ).support)
        (s₂ := c.support)
      · intro k hk
        rw [Finsupp.mem_support_iff] at hk ⊢
        intro hc
        apply hk
        simp only [Finsupp.sub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst k
          exact (hk (by simp [ hc])).elim
        · simp [hc]
      · intro k hc hd
        have hz : (c - Finsupp.single (0 : ℤ) (c 0) : ℤ →₀ ℂ) k = 0 := by
          by_contra hnz
          exact hd (Finsupp.mem_support_iff.mpr hnz)
        rw [hz, zero_mul]

lemma support_conv_exists (c d : ℤ →₀ ℂ) {k : ℤ} (hk : k ∈ (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d).support) :
    ∃ p ∈ c.support, ∃ q ∈ d.support, p + q = k := by
  classical
  unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv at hk
  rw [Finset.sum_eq_multiset_sum] at hk
  obtain ⟨f, hf, hkf⟩ := Finsupp.mem_support_multiset_sum k hk
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
  rw [Finset.sum_eq_multiset_sum] at hkf
  obtain ⟨g, hg, hkg⟩ := Finsupp.mem_support_multiset_sum k hkf
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hg
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hkg ⊢
  split_ifs at hkg with h
  · exact ⟨p, Finsupp.mem_support_iff.mp (Finset.mem_def.mpr hp),
    q, Finsupp.mem_support_iff.mp (Finset.mem_def.mpr hq), by omega⟩
  · exact (hkg rfl).elim

lemma support_conv_subset (c d : ℤ →₀ ℂ) :
    (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d).support ⊆ (c.support ×ˢ d.support).image (fun p => p.1 + p.2) := by
  intro k hk
  obtain ⟨p, hp, q, hq, rfl⟩ := support_conv_exists c d hk
  exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

lemma eval_t_finset_sum {α : Type*} {S : Finset α} (f : α → ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (∑ c ∈ S, f c) t = ∑ c ∈ S, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (f c) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, eval_t_add, ih, Finset.sum_insert ha]

lemma eval_t_smul (z : ℂ) (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (z • c) t = z * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t := by
  by_cases hz : z = 0
  · simp [hz, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t]
  · have hs : (z • c).support = c.support := by
      ext k
      simp [ hz]
    rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change z * c k * fourier k (t : UnitAddCircle) =
      z * (c k * fourier k (t : UnitAddCircle))
    ring

lemma eval_t_conv (c d : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d) t = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t d t := by
  classical
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv]
  rw [eval_t_finset_sum]
  simp_rw [eval_t_finset_sum, eval_t_single, fourier_add]
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

lemma coe_finset_sum {α : Type*} (S : Finset α) (f : α → ℤ →₀ ℂ) (k : ℤ) :
    (∑ i ∈ S, f i) k = ∑ i ∈ S, f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

lemma norm_sum_apply_le {α : Type*} (S : Finset α) (f : α → ℤ →₀ ℂ) (k : ℤ) :
    ‖(∑ i ∈ S, f i) k‖ ≤ ∑ i ∈ S, ‖f i k‖ := by
  rw [coe_finset_sum]
  exact norm_sum_le _ _

lemma norm_conv_apply_le (c d : ℤ →₀ ℂ) (k : ℤ) :
    ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d k‖ ≤ (∑ p ∈ c.support, ∑ q ∈ d.support,
      if p + q = k then ‖c p * d q‖ else 0 : ℝ) := by
  classical
  calc
    _ = ‖(∑ p ∈ c.support, ∑ q ∈ d.support,
        Finsupp.single (p + q) (c p * d q)) k‖ := by rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv]
    _ ≤ ∑ p ∈ c.support, ‖∑ q ∈ d.support,
        Finsupp.single (p + q) (c p * d q) k‖ :=
      by simpa only [coe_finset_sum] using
        norm_sum_apply_le c.support (fun p => ∑ q ∈ d.support,
          Finsupp.single (p + q) (c p * d q)) k
    _ ≤ ∑ p ∈ c.support, ∑ q ∈ d.support,
        ‖Finsupp.single (p + q) (c p * d q) k‖ := by
      apply Finset.sum_le_sum
      intro p hp
      exact norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      simp only [Finsupp.single_apply]
      split_ifs <;> simp

lemma wnorm_nonneg (c : ℤ →₀ ℂ) : 0 ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
  apply Finset.sum_nonneg
  intro k hk
  positivity

lemma wnorm_conv_le (c d : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d) ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm d := by
  classical
  let pairs := c.support ×ˢ d.support
  let g : ℤ × ℤ → ℤ := fun p => p.1 + p.2
  let freqs := pairs.image g
  have hsub : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d).support ⊆ freqs := by
    intro k hk
    obtain ⟨p, hp, q, hq, he⟩ := support_conv_exists c d hk
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩,
      by simpa only [g] using he⟩
  calc
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d) = ∑ k ∈ freqs, (1 + |(k : ℝ)|) * ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d k‖ := by
      unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
      apply Finset.sum_subset hsub
      intro k hk hks
      have hz : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d k = 0 := by
        by_contra hn
        exact hks (Finsupp.mem_support_iff.mpr hn)
      simp [hz]
    _ ≤ ∑ k ∈ freqs, (1 + |(k : ℝ)|) *
        (∑ p ∈ c.support, ∑ q ∈ d.support,
          if p + q = k then ‖c p * d q‖ else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (norm_conv_apply_le c d k) (by positivity)
    _ = ∑ k ∈ freqs, ∑ p ∈ pairs with g p = k,
        (1 + |(k : ℝ)|) * ‖c p.1 * d p.2‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_filter]
      simp only [pairs, Finset.sum_product, g]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      split_ifs <;> simp_all
    _ = ∑ k ∈ freqs, ∑ p ∈ pairs with g p = k,
        (1 + |(g p : ℝ)|) * ‖c p.1 * d p.2‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ pairs, (1 + |(g p : ℝ)|) * ‖c p.1 * d p.2‖ := by
      apply Finset.sum_fiberwise_of_maps_to
      intro p hp
      exact Finset.mem_image_of_mem g hp
    _ ≤ ∑ p ∈ pairs, (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) * ‖c p.1 * d p.2‖ := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hh := abs_add_le (p.1 : ℝ) (p.2 : ℝ)
      simp only [g, Int.cast_add]
      have hp1 := abs_nonneg (p.1 : ℝ)
      have hp2 := abs_nonneg (p.2 : ℝ)
      nlinarith
    _ = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm d := by
      simp only [pairs, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm, Finsupp.sum, Finset.sum_product, norm_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring

lemma wnorm_le_sum (c : ℤ →₀ ℂ) (S : Finset ℤ) (h : c.support ⊆ S) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c ≤ ∑ k ∈ S, (1 + |(k : ℝ)|) * ‖c k‖ := by
  unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
  exact Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

lemma sum_norm_le_wnorm (c : ℤ →₀ ℂ) :
    ∑ k ∈ c.support, ‖c k‖ ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  calc
    _ ≤ ∑ k ∈ c.support, (1 + |(k : ℝ)|) * ‖c k‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : (1 : ℝ) ≤ 1 + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
      simpa using mul_le_mul_of_nonneg_right hk1 (norm_nonneg (c k))
    _ = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := rfl

@[simp] lemma e_norm (x : ℝ) : ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e x‖ = 1 := by
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e_def, Complex.norm_exp]
  simp

lemma wnorm_shift (α : ℝ) (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
  rw [Finsupp.sum, Finsupp.sum, support_shift]
  apply Finset.sum_congr rfl
  intro k hk
  change (1 + |(k : ℝ)|) * ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * c k‖ = _
  rw [norm_mul, e_norm, one_mul]

lemma wnorm_smul (z : ℂ) (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (z • c) = ‖z‖ * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  by_cases hz : z = 0
  · simp [hz, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm]
  · have hs : (z • c).support = c.support := by
      ext k
      simp [ hz]
    unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
    rw [Finsupp.sum, Finsupp.sum, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change (1 + |(k : ℝ)|) * ‖z * c k‖ = _
    rw [norm_mul]
    ring

lemma sum_union_two_le {α : Type*} [DecidableEq α] (S T : Finset α) (f g : α → ℝ)
    (hf0 : ∀ i ∉ S, f i = 0) (hg0 : ∀ i ∉ T, g i = 0)
    (hf : ∀ i ∈ S ∪ T, 0 ≤ f i) (hg : ∀ i ∈ S ∪ T, 0 ≤ g i) :
    (∑ i ∈ S ∪ T, f i) + (∑ i ∈ S ∪ T, g i) ≤
      (∑ i ∈ S, f i) + (∑ i ∈ T, g i) := by
  classical
  let A := ∑ i ∈ S ∪ T, f i
  let B := ∑ i ∈ S ∪ T, g i
  let C := ∑ i ∈ S, f i
  let D := ∑ i ∈ T, f i
  let E := ∑ i ∈ S, g i
  let F := ∑ i ∈ T, g i
  let I := ∑ i ∈ S ∩ T, f i
  let J := ∑ i ∈ S ∩ T, g i
  have hu : A + I = C + D := by
    dsimp only [A, I, C, D]
    exact Finset.sum_union_inter
  have hu' : B + J = E + F := by
    dsimp only [B, J, E, F]
    exact Finset.sum_union_inter
  have h1 : I ≤ D := by
    dsimp only [I, D]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (by intro i hi _; apply hf; simp_all)
  have h2 : J ≤ E := by
    dsimp only [J, E]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (by intro i hi _; apply hg; simp_all)
  have hD : D = I := by
    dsimp only [D, I]
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro i hiT hiNot
    apply hf0
    intro hiS
    exact hiNot (Finset.mem_inter.mpr ⟨hiS, hiT⟩)
  have hE : E = J := by
    dsimp only [E, J]
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hiS hiNot
    apply hg0
    intro hiT
    exact hiNot (Finset.mem_inter.mpr ⟨hiS, hiT⟩)
  change A + B ≤ C + F
  linarith only [hu, hu', hD, hE]

lemma wnorm_add_le (c d : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c + d) ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c + MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm d := by
  classical
  let w : ℤ → ℝ := fun k => (1 + |(k : ℝ)|)
  have h1 : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c + d) ≤ ∑ k ∈ c.support ∪ d.support, w k * ‖(c + d) k‖ :=
    wnorm_le_sum (c + d) _ Finsupp.support_add
  have h2 : (∑ k ∈ c.support ∪ d.support, w k * ‖(c + d) k‖) ≤
      ∑ k ∈ c.support ∪ d.support, w k * (‖c k‖ + ‖d k‖) := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Finsupp.add_apply] using norm_add_le (c k) (d k)
  have h3 : (∑ k ∈ c.support ∪ d.support, w k * (‖c k‖ + ‖d k‖)) =
      (∑ k ∈ c.support ∪ d.support, w k * ‖c k‖) +
        ∑ k ∈ c.support ∪ d.support, w k * ‖d k‖ := by
    simp only [mul_add, Finset.sum_add_distrib]
  have h4 : (∑ k ∈ c.support ∪ d.support, w k * ‖c k‖) +
      (∑ k ∈ c.support ∪ d.support, w k * ‖d k‖) ≤
      (∑ k ∈ c.support, w k * ‖c k‖) + ∑ k ∈ d.support, w k * ‖d k‖ := by
    apply sum_union_two_le c.support d.support (fun k => w k * ‖c k‖)
      (fun k => w k * ‖d k‖)
    · intro i hi
      have hc : c i = 0 := by
        by_contra hc
        exact hi (Finsupp.mem_support_iff.mpr hc)
      simp [hc]
    · intro i hi
      have hd : d i = 0 := by
        by_contra hd
        exact hi (Finsupp.mem_support_iff.mpr hd)
      simp [hd]
    · intros; positivity
    · intros; positivity
  exact h1.trans (h2.trans (h3.trans_le h4))

lemma wnorm_sub_le (c d : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c - d) ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c + MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm d := by
  classical
  let w : ℤ → ℝ := fun k => (1 + |(k : ℝ)|)
  have h1 : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (c - d) ≤ ∑ k ∈ c.support ∪ d.support, w k * ‖(c - d) k‖ :=
    wnorm_le_sum (c - d) _ Finsupp.support_sub
  have h2 : (∑ k ∈ c.support ∪ d.support, w k * ‖(c - d) k‖) ≤
      ∑ k ∈ c.support ∪ d.support, w k * (‖c k‖ + ‖d k‖) := by
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Finsupp.sub_apply] using norm_sub_le (c k) (d k)
  have h3 : (∑ k ∈ c.support ∪ d.support, w k * (‖c k‖ + ‖d k‖)) =
      (∑ k ∈ c.support ∪ d.support, w k * ‖c k‖) +
        ∑ k ∈ c.support ∪ d.support, w k * ‖d k‖ := by
    simp only [mul_add, Finset.sum_add_distrib]
  have h4 : (∑ k ∈ c.support ∪ d.support, w k * ‖c k‖) +
      (∑ k ∈ c.support ∪ d.support, w k * ‖d k‖) ≤
      (∑ k ∈ c.support, w k * ‖c k‖) + ∑ k ∈ d.support, w k * ‖d k‖ := by
    apply sum_union_two_le c.support d.support (fun k => w k * ‖c k‖)
      (fun k => w k * ‖d k‖)
    · intro i hi
      have hc : c i = 0 := by
        by_contra hc
        exact hi (Finsupp.mem_support_iff.mpr hc)
      simp [hc]
    · intro i hi
      have hd : d i = 0 := by
        by_contra hd
        exact hi (Finsupp.mem_support_iff.mpr hd)
      simp [hd]
    · intros; positivity
    · intros; positivity
  exact h1.trans (h2.trans (h3.trans_le h4))

lemma norm_eval_t_le (c : ℤ →₀ ℂ) (t : UnitAddCircle) : ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t‖ ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  calc
    _ ≤ ∑ k ∈ c.support, ‖c k * fourier k (t : UnitAddCircle)‖ := norm_sum_le _ _
    _ = ∑ k ∈ c.support, ‖c k‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul]
      have hk1 : ‖fourier k t‖ = 1 := by simp [fourier_apply]
      rw [hk1, mul_one]
    _ ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := sum_norm_le_wnorm c

lemma support_abs_le {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) {k : ℤ}
    (hk : k ∈ c.support) : |k| ≤ (K : ℤ) := by
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hk) (hc k (lt_of_not_ge hn))

lemma support_subset_icc {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) :
    c.support ⊆ Finset.Icc (-(K : ℤ)) K := by
  intro k hk
  exact Finset.mem_Icc.mpr (abs_le.mp (support_abs_le hc hk))

lemma deg_le_shift {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) (α : ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) K := by
  intro k hk
  have hck : c k = 0 := hc k hk
  simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift,  hck]

lemma deg_le_solve {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) (α : ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) K := by
  intro k hk
  have hck : c k = 0 := hc k hk
  change (if k = 0 then 0 else (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1)⁻¹) * c k = 0
  rw [hck, mul_zero]

lemma norm_inv_sub_one_le_dens {α : ℝ} {n K : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    {k : ℤ} (hk0 : k ≠ 0) (hk : |k| ≤ 2 * (K : ℤ)) :
    ‖(MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1)⁻¹‖ ≤ (GenContFract.of α).dens (n + 1) := by
  have hd1 : MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n ≤ 2 * K := by
    have hh := h1
    rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq] at hh
    exact_mod_cast hh
  have hd2 : 2 * K < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) := by
    have hh := h2
    rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq] at hh
    exact_mod_cast hh
  have hs := MobiusHeisenberg.Heisenberg.ContinuedFraction.small_divisors hd1 hd2 k hk0 hk
  change ‖(MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1)⁻¹‖ ≤ _
  have hpos : 0 < ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1‖ := by
    apply norm_pos_iff.mpr
    intro he
    change 1 ≤ (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) * ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1‖ at hs
    rw [he, norm_zero, mul_zero] at hs
    linarith
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ hpos).2
  rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq]
  simpa only [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e_def] using hs

lemma wnorm_solve_le {α : ℝ} {n K L : ℕ}
    (h1 : (GenContFract.of α).dens n ≤ 2 * (K : ℝ))
    (h2 : 2 * (K : ℝ) < (GenContFract.of α).dens (n + 1))
    (c : ℤ →₀ ℂ) (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c L) (hL : L ≤ 2 * K) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) ≤ (GenContFract.of α).dens (n + 1) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  classical
  let Q := (GenContFract.of α).dens (n + 1)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    have hh : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
    exact hh.trans h2.le
  calc
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) = ∑ k ∈ (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c).support,
        (1 + |(k : ℝ)|) * ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k‖ := rfl
    _ ≤ ∑ k ∈ c.support, (1 + |(k : ℝ)|) * ‖MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (support_solve_subset α c)
      intros; positivity
    _ ≤ ∑ k ∈ c.support, (1 + |(k : ℝ)|) * (Q * ‖c k‖) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hk0 : k = 0
      · subst k
        change ‖((if (0 : ℤ) = 0 then 0 else
          (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e ((0 : ℤ) * α) - 1)⁻¹) * c 0)‖ ≤ Q * ‖c 0‖
        simp only [ite_true, zero_mul, norm_zero]
        exact mul_nonneg hQ (norm_nonneg (c 0))
      · have hkabs : |k| ≤ 2 * (K : ℤ) := by
          have hh := support_abs_le hc hk
          have hLL : (L : ℤ) ≤ 2 * (K : ℤ) := by exact_mod_cast hL
          omega
        have hs : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k = (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1)⁻¹ * c k := by simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve, hk0]
        rw [hs, norm_mul]
        have hh := norm_inv_sub_one_le_dens h1 h2 hk0 hkabs
        exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = Q * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
      unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
      rw [Finsupp.sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma deg_le_conv {c d : ℤ →₀ ℂ} {K L : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) (hd : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le d L) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.conv c d) (K + L) := by
  intro k hk
  by_contra hn
  obtain ⟨p, hp, q, hq, he⟩ := support_conv_exists c d (Finsupp.mem_support_iff.mpr hn)
  have hp' := support_abs_le hc hp
  have hq' := support_abs_le hd hq
  subst k
  simp only [Nat.cast_add] at hk
  have hh : |p + q| ≤ |p| + |q| := abs_add_le p q
  omega

lemma wnorm_truncation_coefficient_le (K : ℕ) (a : UnitAddCircle → ℝ) {C c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a) ≤
      ∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k := by
  classical
  have hC : 0 ≤ C := by
    have hz : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
    have h := hdec 0
    simp only [Int.cast_zero, abs_zero, hz, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hs := (MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.summable_decay_weight (C := C) 1 hc hβ).sum_le_tsum
    (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a).support
    (by intro k hk; exact mul_nonneg (by positivity) (by positivity))
  refine le_trans ?_ hs
  unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : |k| ≤ (K : ℤ) := by
    by_contra hn
    have hz : MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a k = 0 := by
      simp [MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient_apply, hn]
    exact (Finsupp.mem_support_iff.mp hk) hz
  have hcoef : MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a k = fourierCoeff (fun t => (a t : ℂ)) k := by
    simp [MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient_apply, hk']
  rw [hcoef]
  unfold MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight
  push_cast
  calc
    _ ≤ (1 + |(k : ℝ)|) * (C * Real.exp (-c * |(k : ℝ)| ^ β)) :=
      mul_le_mul_of_nonneg_left (hdec k) (by positivity)
    _ ≤ (2 * Real.pi) * ((1 + |(k : ℝ)|) * (C * Real.exp (-c * |(k : ℝ)| ^ β))) := by
      have hX : 0 ≤ (1 + |(k : ℝ)|) * (C * Real.exp (-c * |(k : ℝ)| ^ β)) := by positivity
      nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ 2 * Real.pi - 1) hX]
    _ = _ := by rw [abs_of_nonneg hC]; ring

@[simp] lemma cstar_apply (c : ℤ →₀ ℂ) (k : ℤ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c k = conj (c (-k)) := by
  simp [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar, Finsupp.mapRange_apply, Finsupp.equivMapDomain_apply]

lemma support_cstar (c : ℤ →₀ ℂ) : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c).support = c.support.image (fun k => -k) := by
  ext k
  constructor
  · intro hk
    apply Finset.mem_image.mpr
    refine ⟨-k, ?_, by simp⟩
    apply Finsupp.mem_support_iff.mpr
    intro hc
    apply Finsupp.mem_support_iff.mp hk
    rw [cstar_apply, hc, map_zero]
  · intro hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    apply Finsupp.mem_support_iff.mpr
    rw [cstar_apply]
    simp only [neg_neg, map_ne_zero]
    exact Finsupp.mem_support_iff.mp hp

lemma eval_t_cstar (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c) t = conj (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t) := by
  classical
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, support_cstar]
  have hm : (∑ p ∈ c.support, (starRingEnd ℂ) (c p * fourier p (t : UnitAddCircle))) =
      conj (∑ p ∈ c.support, c p * fourier p (t : UnitAddCircle)) := by
    exact (map_sum (starRingEnd ℂ) _ _).symm
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum, ← hm]
  apply Finset.sum_bij (fun k _ => -k)
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨p, hp, he⟩ := hk
    have hpk : p = -k := neg_injective (by simpa using he)
    simpa [hpk] using hp
  · intro a ha b hb he
    exact neg_injective he
  · intro p hp
    refine ⟨-p, Finset.mem_image.mpr ⟨p, hp, by simp⟩, by simp⟩
  · intro k hk
    rw [cstar_apply]
    have hf : fourier k (t : UnitAddCircle) = conj (fourier (-k) (t : UnitAddCircle)) := by
      simp
    rw [hf, map_mul]

lemma eval_t_herm (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t = (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t + conj (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t)) / 2 := by
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm, eval_t_smul, eval_t_add, eval_t_cstar]
  ring

lemma conj_eval_t_herm (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    conj (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t := by
  rw [eval_t_herm, map_div₀ (starRingEnd ℂ), map_add (starRingEnd ℂ),
    Complex.conj_conj, Complex.conj_ofNat]
  ring

lemma re_eval_t_herm (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t).re = (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c t).re := by
  rw [eval_t_herm, Complex.div_re]
  norm_num [Complex.normSq_apply]
  ring

lemma coe_re_eval_t_herm (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    ((MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t).re : ℂ) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t := by
  have h := conj_eval_t_herm c (t : UnitAddCircle)
  have him : (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) (t : UnitAddCircle)).im = 0 := by
    have hh := congrArg Complex.im h
    simp only [Complex.conj_im] at hh
    linarith
  apply Complex.ext
  · simp
  · simp [him]

lemma wnorm_cstar (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  classical
  unfold MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm
  rw [Finsupp.sum, Finsupp.sum, support_cstar]
  apply Finset.sum_bij (fun k _ => -k)
  · intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    simpa using hp
  · intro a ha b hb he
    exact neg_injective he
  · intro p hp
    exact ⟨-p, Finset.mem_image.mpr ⟨p, hp, by simp⟩, by simp⟩
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    simp [cstar_apply, Int.cast_neg, abs_neg]

lemma wnorm_herm_le (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
  have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [Complex.norm_div]
  calc
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) ≤ MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm ((1 / 2 : ℂ) • c) + MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm ((1 / 2 : ℂ) • MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c) := by
      simp only [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm, smul_add]
      exact wnorm_add_le _ _
    _ = (‖(1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
      rw [wnorm_smul, wnorm_smul, wnorm_cstar, hn]
      ring
    _ = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm c := by
      rw [hn]
      ring

lemma deg_le_cstar {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c) K := by
  intro k hk
  rw [cstar_apply, hc (-k) (by simpa using hk), map_zero]

lemma deg_le_herm {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) K := by
  intro k hk
  simp only [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm, Finsupp.smul_apply, Finsupp.add_apply,
    hc k hk, cstar_apply, hc (-k) (by simpa using hk), map_zero, add_zero, smul_zero]

lemma deg_le_truncation_coefficient (K : ℕ) (a : UnitAddCircle → ℝ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a) K := by
  intro k hk
  rw [MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient_apply]
  split_ifs with h
  · omega
  · rfl

lemma support_truncation_coefficient_subset (K : ℕ) (a : UnitAddCircle → ℝ) :
    (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a).support ⊆ Finset.Icc (-(K : ℤ)) K := by
  apply support_subset_icc
  exact deg_le_truncation_coefficient K a

lemma eval_t_truncation_coefficient (K : ℕ) (a : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a) t =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        fourierCoeff (fun s => (a s : ℂ)) k * fourier k t := by
  calc
    _ = ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a k * fourier k t := by
      rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum]
      apply Finset.sum_subset (support_truncation_coefficient_subset K a)
      intro k hk hks
      have hz : MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a k = 0 := by
        by_contra hn
        exact hks (Finsupp.mem_support_iff.mpr hn)
      rw [hz, zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkk : |k| ≤ (K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      rw [MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient_apply, ite_eq_left hkk]

lemma coe_fourier_truncation (K : ℕ) (a : UnitAddCircle → ℝ) (t : UnitAddCircle) :
    (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a t : ℂ) =
      MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a)) t := by
  rw [← coe_re_eval_t_herm, re_eval_t_herm, eval_t_truncation_coefficient]
  unfold MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation
  rfl

lemma is_trig_poly_le_fourier_truncation (K : ℕ) (a : UnitAddCircle → ℝ) {C c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.is_trig_poly_le (MobiusHeisenberg.Heisenberg.Fourier.Decay.fourier_truncation K a) K
      (∑' k : ℤ, MobiusHeisenberg.Heisenberg.Fourier.Construction.Fourier.decay_weight 1 C c β k) := by
  refine ⟨MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.Decay.truncation_coefficient K a), deg_le_herm (deg_le_truncation_coefficient K a), ?_,
    coe_fourier_truncation K a⟩
  exact (wnorm_herm_le _).trans (wnorm_truncation_coefficient_le K a hc hβ hdec)

lemma is_trig_poly_of_le {f : UnitAddCircle → ℝ} {K : ℕ} {M : ℝ}
    (h : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.is_trig_poly_le f K M) : MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial f := by
  obtain ⟨c, hc, hM, hf⟩ := h
  exact ⟨c.support, c, by intro t; rw [hf, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum]⟩

lemma e_conj_neg (x : ℝ) : conj (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (-x)) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e x := by
  rw [MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e_def, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e_def, ← Complex.exp_conj]
  congr 1
  simp only [Complex.ofReal_neg, map_neg, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma cstar_shift (α : ℝ) (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.cstar c) := by
  ext k
  change conj (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e ((-k : ℤ) * α) * c (-k)) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * conj (c (-k))
  have hk : ((-k : ℤ) : ℝ) * α = -((k : ℝ) * α) := by push_cast; ring
  rw [hk, map_mul, e_conj_neg]

lemma shift_herm (α : ℝ) (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) := by
  ext k
  change MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * ((1 / 2 : ℂ) * (c k + conj (c (-k)))) =
    (1 / 2 : ℂ) * (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) * c k + conj (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e ((-k : ℤ) * α) * c (-k)))
  have hk : ((-k : ℤ) : ℝ) * α = -((k : ℝ) * α) := by push_cast; ring
  rw [hk, map_mul, e_conj_neg]
  ring

lemma eval_t_shift_at (α : ℝ) (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c) t = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t c (t + (α : UnitAddCircle)) := by
  rw [eval_t_shift_eval, MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hf : fourier k (t + (α : UnitAddCircle)) =
      fourier k t * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) := by
    simp_rw [fourier_apply, zsmul_add, AddCircle.toCircle_add]
    rw [Circle.coe_mul]
    change (fourier k t : ℂ) * (fourier k (α : UnitAddCircle) : ℂ) =
      (fourier k t : ℂ) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α)
    rw [e_eq_fourier]
  rw [hf]
  ring

lemma eval_t_shift_herm (α : ℝ) (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c)) t = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.shift α c)) t := by rw [shift_herm]

lemma eval_t_solve_herm_difference (α : ℝ) (c : ℤ →₀ ℂ)
    (hden : ∀ k ∈ c.support, k ≠ 0 → MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1 ≠ 0) (t : UnitAddCircle) :
    (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c)) (t + (α : UnitAddCircle))).re -
        (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c)) t).re =
      (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t).re - (c 0).re := by
  have hh := eval_t_solve_difference α c hden t
  have hre := congrArg Complex.re hh
  rw [Complex.sub_re, eval_t_sub, eval_t_single, fourier_zero, mul_one,
    Complex.sub_re] at hre
  rw [← eval_t_shift_at, shift_herm, re_eval_t_herm, re_eval_t_herm,
    re_eval_t_herm]
  exact hre

def neg_solve (α : ℝ) (c : ℤ →₀ ℂ) : ℤ →₀ ℂ := (-1 : ℂ) • MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c

lemma deg_le_neg_solve (α : ℝ) {c : ℤ →₀ ℂ} {K : ℕ} (hc : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le c K) :
    MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.deg_le (neg_solve α c) K := by
  intro k hk
  change (-1 : ℂ) * MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c k = 0
  rw [deg_le_solve hc α k hk, mul_zero]

lemma wnorm_neg_solve (α : ℝ) (c : ℤ →₀ ℂ) : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (neg_solve α c) = MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.wnorm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) := by
  rw [neg_solve, wnorm_smul]
  norm_num

lemma re_eval_t_neg_solve_herm (α : ℝ) (c : ℤ →₀ ℂ) (t : UnitAddCircle) :
    (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (neg_solve α c)) t).re = -(MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c)) t).re := by
  rw [re_eval_t_herm, re_eval_t_herm]
  have hn : MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (neg_solve α c) t = -MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) t := by
    unfold neg_solve
    rw [eval_t_smul]
    norm_num
  rw [hn, Complex.neg_re]

lemma eval_t_neg_solve_herm_difference (α : ℝ) (c : ℤ →₀ ℂ)
    (hden : ∀ k ∈ c.support, k ≠ 0 → MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.e (k * α) - 1 ≠ 0) (t : UnitAddCircle) :
    (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (neg_solve α c)) (t + (α : UnitAddCircle))).re -
        (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (neg_solve α c)) t).re =
      (c 0).re - (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm c) t).re := by
  rw [re_eval_t_neg_solve_herm α c (t + (α : UnitAddCircle)),
    re_eval_t_neg_solve_herm α c t]
  have hh := eval_t_solve_herm_difference α c hden t
  rw [re_eval_t_herm, ← re_eval_t_herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c) (t + (α : UnitAddCircle))] at hh
  calc
    _ = -((MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c)) (t + (α : UnitAddCircle))).re -
        (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.eval_t (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.herm (MobiusHeisenberg.Heisenberg.Fourier.TrigonometricPolynomial.solve α c)) t).re) := by ring
    _ = _ := by rw [hh]; ring

end MobiusHeisenberg.Heisenberg.Fourier.Construction.TrigonometricPolynomial
