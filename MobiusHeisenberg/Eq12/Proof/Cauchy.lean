import MobiusHeisenberg.Eq12.Proof.Integrability

open Finset MeasureTheory

namespace MobiusHeisenberg.ModelComparison

lemma interval_sum_abs_le_sqrt {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hA : Measurable (fun x => ∑ i ∈ s, |g i x|))
    (hQ : Measurable (fun x => ∑ i ∈ s, (g i x) ^ 2))
    (hbound : ∀ x ∈ Set.Icc a b, (∑ i ∈ s, (g i x) ^ 2) ≤ C) :
    (∫ x in a..b, ∑ i ∈ s, |g i x|) ≤
      Real.sqrt ((s.card : ℝ) * (b - a)) * Real.sqrt (∫ x in a..b, ∑ i ∈ s, (g i x) ^ 2) := by
  classical
  let Q : ℝ → ℝ := fun x => ∑ i ∈ s, (g i x) ^ 2
  let A : ℝ → ℝ := fun x => ∑ i ∈ s, |g i x|
  let vol : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hQnonneg : ∀ x, 0 ≤ Q x := by intro x; dsimp [Q]; positivity
  have hAnonneg : ∀ x, 0 ≤ A x := by intro x; dsimp [A]; positivity
  have hpoint : ∀ x, A x ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (Q x) := by
    intro x
    have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |g i x|)
    have hs' : A x ^ 2 ≤ (s.card : ℝ) * Q x := by
      simpa only [A, Q, sq_abs, Nat.cast_id] using hs
    have hh := Real.sqrt_le_sqrt hs'
    simpa only [Real.sqrt_sq (hAnonneg x), Real.sqrt_mul (Nat.cast_nonneg s.card)] using hh
  have hsqrt_bound : ∀ᵐ x ∂vol, ‖Real.sqrt (Q x)‖ ≤ Real.sqrt C := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hbound x ⟨hx.1.le, hx.2⟩)
  have hsqrt_mem : MemLp (fun x => Real.sqrt (Q x)) (ENNReal.ofReal 2) vol :=
    MemLp.of_bound hQ.sqrt.aestronglyMeasurable (Real.sqrt C) hsqrt_bound
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two hsqrt_mem
      (MeasureTheory.memLp_const (1 : ℝ))
  have hnonneg : ∀ᵐ x ∂vol, (0 : ℝ) ≤ Real.sqrt (Q x) :=
    Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg _)
  have hone : ∀ᵐ _x ∂vol, (0 : ℝ) ≤ (1 : ℝ) := Filter.Eventually.of_forall (fun _ => zero_le_one)
  have hholder' := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two hnonneg hone hsqrt_mem
      (MeasureTheory.memLp_const (1 : ℝ))
  have hpow : ∀ x : ℝ, (Real.sqrt (Q x) ^ (2 : ℝ)) = Q x := by
    intro x
    convert Real.sq_sqrt (hQnonneg x) using 1
    norm_num
  have hpow1 : ((1 : ℝ) ^ (2 : ℝ)) = 1 := by norm_num
  simp only [hpow, hpow1 ] at hholder'
  have hconst : (∫ _x : ℝ, (1 : ℝ) ∂vol) = b - a := by
    simp [vol, MeasureTheory.integral_const, MeasureTheory.measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hconst] at hholder'
  have hsqrt_int : (∫ x in a..b, Real.sqrt (Q x)) = ∫ x in Set.Ioc a b, Real.sqrt (Q x) :=
    intervalIntegral.integral_of_le hab
  simp only [mul_one] at hholder'
  have hholder'' : (∫ x in Set.Ioc a b, Real.sqrt (Q x)) ≤
      Real.sqrt (∫ x in Set.Ioc a b, Q x) * Real.sqrt (b - a) := by
    change (∫ x : ℝ, Real.sqrt (Q x) ∂vol) ≤
      Real.sqrt (∫ x : ℝ, Q x ∂vol) * Real.sqrt (b - a)
    simpa only [Real.sqrt_eq_rpow] using hholder'
  calc
    (∫ x in a..b, A x) ≤ ∫ x in a..b, Real.sqrt (s.card : ℝ) * Real.sqrt (Q x) := by
      apply intervalIntegral.integral_mono_on hab
      · have hboundA : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), A x ≤
            Real.sqrt (s.card : ℝ) * Real.sqrt C := by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
          have hx' : x ∈ Set.Icc a b := by
            simp only [Set.mem_Ioc] at hx
            exact ⟨hx.1.le, hx.2⟩
          exact (hpoint x).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hbound x hx')) (Real.sqrt_nonneg _))
        have hboundAnorm : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), ‖A x‖ ≤
            Real.sqrt (s.card : ℝ) * Real.sqrt C := by
          filter_upwards [hboundA] with x hx
          rwa [Real.norm_eq_abs, abs_of_nonneg (hAnonneg x)]
        apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        exact MeasureTheory.Integrable.of_bound (μ := volume.restrict (Set.Ioc a b))
          hA.aestronglyMeasurable (Real.sqrt (s.card : ℝ) * Real.sqrt C) hboundAnorm
      · have hbdsqrt : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)),
            Real.sqrt (s.card : ℝ) * Real.sqrt (Q x) ≤
              Real.sqrt (s.card : ℝ) * Real.sqrt C := by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
          gcongr
          exact hbound x (by simp only [Set.mem_Ioc] at hx; exact ⟨hx.1.le, hx.2⟩)
        have hbdsqrt' : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)),
            ‖Real.sqrt (s.card : ℝ) * Real.sqrt (Q x)‖ ≤
              Real.sqrt (s.card : ℝ) * Real.sqrt C := by
          filter_upwards [hbdsqrt] with x hx
          rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        exact MeasureTheory.Integrable.of_bound (μ := volume.restrict (Set.Ioc a b))
          (measurable_const.mul hQ.sqrt).aestronglyMeasurable
          (Real.sqrt (s.card : ℝ) * Real.sqrt C) hbdsqrt' 
      · intro x hx
        exact hpoint x
    _ = Real.sqrt (s.card : ℝ) * ∫ x in a..b, Real.sqrt (Q x) :=
      intervalIntegral.integral_const_mul _ _
    _ = Real.sqrt (s.card : ℝ) * ∫ x in Set.Ioc a b, Real.sqrt (Q x) := by rw [hsqrt_int]
    _ ≤ _ := by
      dsimp [Q] at hholder''
      have hQi : (∫ x in a..b, Q x) = ∫ x in Set.Ioc a b, Q x :=
        intervalIntegral.integral_of_le hab
      rw [Real.sqrt_mul (Nat.cast_nonneg s.card), hQi]
      simpa only [Q, mul_assoc, mul_comm (Real.sqrt (b - a))] using
        mul_le_mul_of_nonneg_left hholder'' (Real.sqrt_nonneg (s.card : ℝ))

end MobiusHeisenberg.ModelComparison
