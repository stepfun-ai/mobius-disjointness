import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.Riemannian
import MobiusHeisenberg.Heisenberg.RiemannianComparison.RiemannianBounds

open scoped NNReal Topology Matrix ContDiff MobiusHeisenberg.Heisenberg.Metric
open Set Filter Matrix

namespace MobiusHeisenberg.Heisenberg.Riemannian

open MobiusHeisenberg.Heisenberg.Group MobiusHeisenberg.Heisenberg.Nilmanifold MobiusHeisenberg.Heisenberg.Metric

variable {B : Matrix (Fin 3) (Fin 3) ℝ} {κ M : ℝ}

lemma bnorm_nonneg (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    0 ≤ MobiusHeisenberg.Heisenberg.Group.bnorm B v := Real.sqrt_nonneg _

lemma bnorm_smul (B : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    MobiusHeisenberg.Heisenberg.Group.bnorm B (c • v) = |c| * MobiusHeisenberg.Heisenberg.Group.bnorm B v := by
  unfold MobiusHeisenberg.Heisenberg.Group.bnorm
  rw [quad_smul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma continuous_velocity {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z)) :
    Continuous (MobiusHeisenberg.Heisenberg.Group.velocity γ) := by
  have hγ : Continuous γ := MobiusHeisenberg.Heisenberg.Group.continuous_iff.mpr
    ⟨hx.continuous, hy.continuous, hz.continuous⟩
  have hdx := hx.continuous_deriv (by norm_num)
  have hdy := hy.continuous_deriv (by norm_num)
  have hdz := hz.continuous_deriv (by norm_num)
  unfold MobiusHeisenberg.Heisenberg.Group.velocity
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma continuous_speed {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z)) :
    Continuous (MobiusHeisenberg.Heisenberg.Group.speed B γ) := by
  unfold MobiusHeisenberg.Heisenberg.Group.speed MobiusHeisenberg.Heisenberg.Group.bnorm
  apply Real.continuous_sqrt.comp
  have hv := continuous_velocity hx hy hz
  fun_prop

lemma velocity_comp {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} {η : ℝ → ℝ} (c : ℝ)
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z))
    {t : ℝ} (hη : HasDerivAt η c t) :
    MobiusHeisenberg.Heisenberg.Group.velocity (fun s => γ (η s)) t = c • MobiusHeisenberg.Heisenberg.Group.velocity γ (η t) := by
  have hdx : HasDerivAt (fun s => (γ (η s)).x) (deriv (fun s => (γ s).x) (η t) * c) t :=
    ((hx.differentiable (by norm_num) (η t)).hasDerivAt.comp t hη)
  have hdy : HasDerivAt (fun s => (γ (η s)).y) (deriv (fun s => (γ s).y) (η t) * c) t :=
    ((hy.differentiable (by norm_num) (η t)).hasDerivAt.comp t hη)
  have hdz : HasDerivAt (fun s => (γ (η s)).z) (deriv (fun s => (γ s).z) (η t) * c) t :=
    ((hz.differentiable (by norm_num) (η t)).hasDerivAt.comp t hη)
  funext i
  fin_cases i <;>
    simp [MobiusHeisenberg.Heisenberg.Group.velocity, hdx.deriv, hdy.deriv, hdz.deriv, mul_comm, mul_left_comm]; ring

lemma speed_comp {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} {η : ℝ → ℝ} (c : ℝ)
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z))
    {t : ℝ} (hη : HasDerivAt η c t) :
    MobiusHeisenberg.Heisenberg.Group.speed B (fun s => γ (η s)) t = |c| * MobiusHeisenberg.Heisenberg.Group.speed B γ (η t) := by
  unfold MobiusHeisenberg.Heisenberg.Group.speed
  rw [velocity_comp c hx hy hz hη]
  exact bnorm_smul B c _

/-- A smooth increasing parameterization of `[0,1]`, flat at both endpoints. -/
noncomputable def ramp (t : ℝ) : ℝ := Real.smoothTransition t

lemma ramp_cont_diff : ContDiff ℝ ∞ ramp := Real.smoothTransition.contDiff

lemma ramp_zero : ramp 0 = 0 := Real.smoothTransition.zero

lemma ramp_one : ramp 1 = 1 := Real.smoothTransition.one

lemma ramp_mono : Monotone ramp := Real.smoothTransition.monotone

lemma ramp_mem (t : ℝ) : ramp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

lemma ramp_has_deriv_at (t : ℝ) : HasDerivAt ramp (deriv ramp t) t :=
  (ramp_cont_diff.differentiable (by simp) t).hasDerivAt

lemma deriv_ramp_nonneg (t : ℝ) : 0 ≤ deriv ramp t := ramp_mono.deriv_nonneg

lemma deriv_ramp_one : deriv ramp 1 = 0 := by
  have hfull := hasDerivAt_iff_tendsto_slope.mp (ramp_has_deriv_at 1)
  have hfull' := hfull.mono_left (nhdsWithin_mono 1 (s := Set.Ioi 1) (t := ({1} : Set ℝ)ᶜ) (fun t ht => ne_of_gt ht))
  have hright : Filter.Tendsto (slope ramp 1) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (1 : ℝ) ≤ t := le_of_lt ht
    simp [slope_def_field, ramp, Real.smoothTransition.one_of_one_le ht']
  exact tendsto_nhds_unique hfull' hright

lemma deriv_ramp_zero : deriv ramp 0 = 0 := by
  have hfull := hasDerivAt_iff_tendsto_slope.mp (ramp_has_deriv_at 0)
  have hfull' := hfull.mono_left (nhdsWithin_mono 0 (s := Set.Iio 0) (t := ({0} : Set ℝ)ᶜ) (fun t ht => ne_of_lt ht))
  have hleft : Filter.Tendsto (slope ramp 0) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≤ (0 : ℝ) := le_of_lt ht
    simp [slope_def_field, ramp, Real.smoothTransition.zero_of_nonpos ht']
  exact tendsto_nhds_unique hfull' hleft

lemma cont_diff_coord_left_mul (g : MobiusHeisenberg.Heisenberg.Group) {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z)) :
    ContDiff ℝ 1 (fun s => ((g * γ s).x)) ∧
    ContDiff ℝ 1 (fun s => ((g * γ s).y)) ∧
    ContDiff ℝ 1 (fun s => ((g * γ s).z)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.mul_z]
  · exact contDiff_const.add hx
  · exact contDiff_const.add hy
  · exact ((contDiff_const.add hz).add (contDiff_const.mul hy))

lemma velocity_left_mul_of_cont_diff (g : MobiusHeisenberg.Heisenberg.Group) {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z)) (t : ℝ) :
    MobiusHeisenberg.Heisenberg.Group.velocity (fun s => g * γ s) t = MobiusHeisenberg.Heisenberg.Group.velocity γ t := by
  have hdx := ((hx.differentiable (by norm_num) t).hasDerivAt.const_add g.x)
  have hdy := ((hy.differentiable (by norm_num) t).hasDerivAt.const_add g.y)
  have hdz := (((hz.differentiable (by norm_num) t).hasDerivAt.const_add g.z).add
      ((hy.differentiable (by norm_num) t).hasDerivAt.const_mul g.x))
  change HasDerivAt (fun s => g.z + (γ s).z + g.x * (γ s).y) _ t at hdz
  funext i
  fin_cases i <;> simp [MobiusHeisenberg.Heisenberg.Group.velocity, hdx.deriv, hdy.deriv, hdz.deriv]; ring

lemma path_length_left_mul (g : MobiusHeisenberg.Heisenberg.Group) {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z)) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (fun s => g * γ s) = MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
  change (∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B (fun s => g * γ s) t) =
    ∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B γ t
  apply intervalIntegral.integral_congr
  intro t ht
  unfold MobiusHeisenberg.Heisenberg.Group.speed
  rw [velocity_left_mul_of_cont_diff g hx hy hz]

lemma cont_diff_glue {f g : ℝ → ℝ} (a : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfl : f =ᶠ[𝓝 a] (fun _ => f a)) (hgl : g =ᶠ[𝓝 a] (fun _ => f a)) :
    ContDiff ℝ 1 (fun t => if t ≤ a then f t else g t) := by
  let F : ℝ → ℝ := fun t => if t ≤ a then f t else g t
  have hFa : F a = f a := by simp [F]
  have hconst : F =ᶠ[𝓝 a] (fun _ => f a) := by
    filter_upwards [hfl, hgl] with t ht ht'
    by_cases hta : t ≤ a
    · simpa [F, hta] using ht
    · simpa [F, hta] using ht'
  have hdiff : Differentiable ℝ F := by
    intro t
    by_cases hta : t < a
    · have hev : F =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hta] with u hu
        simp [F, (show u < a from hu).le]
      exact (hf.differentiable (by norm_num) t).congr_of_eventuallyEq hev
    · by_cases hta' : a < t
      · have hev : F =ᶠ[𝓝 t] g := by
          filter_upwards [Ioi_mem_nhds hta'] with u hu
          simp [F, not_le.mpr (show a < u from hu)]
        exact (hg.differentiable (by norm_num) t).congr_of_eventuallyEq hev
      · have hteq : t = a := le_antisymm (le_of_not_gt hta') (le_of_not_gt hta)
        subst t
        exact hconst.hasDerivAt_iff.mpr (hasDerivAt_const a (f a)) |>.differentiableAt
  have hcont : Continuous (deriv F) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hta : t < a
    · have hev : F =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hta] with u hu
        simp [F, (show u < a from hu).le]
      have hd := hev.deriv
      exact (hf.continuous_deriv (by norm_num)).continuousAt.congr hd.symm
    · by_cases hta' : a < t
      · have hev : F =ᶠ[𝓝 t] g := by
          filter_upwards [Ioi_mem_nhds hta'] with u hu
          simp [F, not_le.mpr (show a < u from hu)]
        have hd := hev.deriv
        exact (hg.continuous_deriv (by norm_num)).continuousAt.congr hd.symm
      · have hteq : t = a := le_antisymm (le_of_not_gt hta') (le_of_not_gt hta)
        subst t
        have hd : deriv F =ᶠ[𝓝 a] (fun _ => 0) := by
          simpa using hconst.deriv
        exact continuousAt_const.congr hd.symm
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩

lemma cont_diff_glue_zero {f g : ℝ → ℝ} (a : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfa : HasDerivAt f 0 a) (hga : HasDerivAt g 0 a) (heq : f a = g a) :
    ContDiff ℝ 1 (fun t => if t ≤ a then f t else g t) := by
  let F : ℝ → ℝ := fun t => if t ≤ a then f t else g t
  have hFa : F a = f a := by simp [F]
  have hder : HasDerivAt F 0 a := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hfl := hasDerivAt_iff_tendsto_slope.mp hfa
    have hgl := hasDerivAt_iff_tendsto_slope.mp hga
    have hsum : Filter.Tendsto (fun t => ‖slope f a t‖ + ‖slope g a t‖)
        (𝓝[≠] a) (𝓝 (0 : ℝ)) := by
      simpa using hfl.norm.add hgl.norm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun t => ‖slope F a t‖) (g := fun _ => (0 : ℝ))
      (h := fun t => ‖slope f a t‖ + ‖slope g a t‖)
      (tendsto_const_nhds (x := (0 : ℝ))) hsum
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ a := ht
      by_cases hta : t ≤ a
      · have he : slope F a t = slope f a t := by
          simp [F, hta, slope_def_field, heq]
        rw [he]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · have he : slope F a t = slope g a t := by
          simp [F, hta, slope_def_field, ← heq]
        rw [he]
        exact le_add_of_nonneg_left (norm_nonneg _)
  have hdiff : Differentiable ℝ F := by
    intro t
    by_cases hta : t < a
    · have hev : F =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hta] with u hu
        simp [F, (show u < a from hu).le]
      exact (hf.differentiable (by norm_num) t).congr_of_eventuallyEq hev
    · by_cases hta' : a < t
      · have hev : F =ᶠ[𝓝 t] g := by
          filter_upwards [Ioi_mem_nhds hta'] with u hu
          simp [F, not_le.mpr (show a < u from hu)]
        exact (hg.differentiable (by norm_num) t).congr_of_eventuallyEq hev
      · have hteq : t = a := le_antisymm (le_of_not_gt hta') (le_of_not_gt hta)
        subst t
        exact hder.differentiableAt
  have hbound (t : ℝ) : ‖deriv F t‖ ≤ ‖deriv f t‖ + ‖deriv g t‖ := by
    by_cases hta : t < a
    · have hev : F =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hta] with u hu
        simp [F, (show u < a from hu).le]
      have he : deriv F t = deriv f t := hev.deriv.eq_of_nhds
      rw [he]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · by_cases hta' : a < t
      · have hev : F =ᶠ[𝓝 t] g := by
          filter_upwards [Ioi_mem_nhds hta'] with u hu
          simp [F, not_le.mpr (show a < u from hu)]
        have he : deriv F t = deriv g t := hev.deriv.eq_of_nhds
        rw [he]
        exact le_add_of_nonneg_left (norm_nonneg _)
      · have hteq : t = a := le_antisymm (le_of_not_gt hta') (le_of_not_gt hta)
        subst t
        rw [hder.deriv, hfa.deriv, hga.deriv]
        simp
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  have hlim : Filter.Tendsto (fun t => ‖deriv F t‖) (𝓝 a) (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0 : ℝ))
      (h := fun t => ‖deriv f t‖ + ‖deriv g t‖)
      (tendsto_const_nhds (x := (0 : ℝ)))
      (by
        have hc : ContinuousAt (fun t => ‖deriv f t‖ + ‖deriv g t‖) a :=
          hdf.continuousAt.norm.add hdg.continuousAt.norm
        simpa [ContinuousAt, hfa.deriv, hga.deriv] using hc)
      (Filter.Eventually.of_forall fun t => norm_nonneg _)
      (Filter.Eventually.of_forall hbound)
  have hcont : Continuous (deriv F) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hta : t < a
    · have hev : F =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds hta] with u hu
        simp [F, (show u < a from hu).le]
      exact (hdf.continuousAt.congr hev.deriv.symm)
    · by_cases hta' : a < t
      · have hev : F =ᶠ[𝓝 t] g := by
          filter_upwards [Ioi_mem_nhds hta'] with u hu
          simp [F, not_le.mpr (show a < u from hu)]
        exact (hdg.continuousAt.congr hev.deriv.symm)
      · have hteq : t = a := le_antisymm (le_of_not_gt hta') (le_of_not_gt hta)
        subst t
        change Filter.Tendsto (deriv F) (𝓝 a) (𝓝 (deriv F a))
        simpa only [hder.deriv] using tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩

/-- Concatenate two paths, flattening both at the joining point. -/
noncomputable def join_path (γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group) (t : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  if t ≤ (1 / 2 : ℝ) then γ (ramp (2 * t)) else δ (ramp (2 * t - 1))

lemma cont_diff_join_path {γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hγx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hγy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hγz : ContDiff ℝ 1 (fun s => (γ s).z))
    (hδx : ContDiff ℝ 1 (fun s => (δ s).x))
    (hδy : ContDiff ℝ 1 (fun s => (δ s).y))
    (hδz : ContDiff ℝ 1 (fun s => (δ s).z))
    (hjoin : γ 1 = δ 0) :
    ContDiff ℝ 1 (fun s => (join_path γ δ s).x) ∧
    ContDiff ℝ 1 (fun s => (join_path γ δ s).y) ∧
    ContDiff ℝ 1 (fun s => (join_path γ δ s).z) := by
  have hα (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun t => f (ramp (2 * t))) := by
    have hi : ContDiff ℝ 1 (fun t : ℝ => ramp (2 * t)) := by
      simpa only [Function.comp_def] using
        (ramp_cont_diff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2 * t) by fun_prop)).of_le (by simp)
    simpa only [Function.comp_def] using hf.comp hi
  have hβ (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun t => f (ramp (2 * t - 1))) := by
    have hi : ContDiff ℝ 1 (fun t : ℝ => ramp (2 * t - 1)) := by
      simpa only [Function.comp_def] using
        (ramp_cont_diff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2 * t - 1) by fun_prop)).of_le (by simp)
    simpa only [Function.comp_def] using hf.comp hi
  have hα0 (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
      HasDerivAt (fun t => f (ramp (2 * t))) 0 (1 / 2 : ℝ) := by
    have hr : HasDerivAt ramp (deriv ramp 1) (2 * (1 / 2 : ℝ)) := by
      simpa using ramp_has_deriv_at (2 * (1 / 2 : ℝ))
    have hi : HasDerivAt (fun t : ℝ => 2 * t) 2 (1 / 2 : ℝ) := hasDerivAt_const_mul 2
    have hru : HasDerivAt (fun u : ℝ => f (ramp u))
        (deriv f 1 * deriv ramp 1) (2 * (1 / 2 : ℝ)) :=
      HasDerivAt.comp_of_eq (2 * (1 / 2 : ℝ)) (y := (1 : ℝ))
        (hf.differentiable (by norm_num) 1).hasDerivAt hr (by simp [ramp_one])
    have h := HasDerivAt.comp (x := (1 / 2 : ℝ)) (h := fun t : ℝ => 2 * t)
      (h₂ := fun u : ℝ => f (ramp u)) hru hi
    simpa [Function.comp_def, deriv_ramp_one] using h
  have hβ0 (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
      HasDerivAt (fun t => f (ramp (2 * t - 1))) 0 (1 / 2 : ℝ) := by
    have hr : HasDerivAt ramp (deriv ramp 0) (2 * (1 / 2 : ℝ) - 1) := by
      simpa using ramp_has_deriv_at (2 * (1 / 2 : ℝ) - 1)
    have hi : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (1 / 2 : ℝ) :=
      (hasDerivAt_const_mul (2 : ℝ)).sub_const 1
    have hru : HasDerivAt (fun u : ℝ => f (ramp u))
        (deriv f 0 * deriv ramp 0) (2 * (1 / 2 : ℝ) - 1) :=
      HasDerivAt.comp_of_eq (2 * (1 / 2 : ℝ) - 1) (y := (0 : ℝ))
        (hf.differentiable (by norm_num) 0).hasDerivAt hr (by simp [ramp_zero])
    have h := HasDerivAt.comp (x := (1 / 2 : ℝ)) (h := fun t : ℝ => 2 * t - 1)
      (h₂ := fun u : ℝ => f (ramp u)) hru hi
    simpa [Function.comp_def, deriv_ramp_zero] using h
  refine ⟨?_, ?_, ?_⟩
  · simpa [join_path, apply_ite] using cont_diff_glue_zero (1 / 2) (hα _ hγx) (hβ _ hδx)
      (hα0 _ hγx) (hβ0 _ hδx) (by simp [ramp_one, ramp_zero, hjoin])
  · simpa [join_path, apply_ite] using cont_diff_glue_zero (1 / 2) (hα _ hγy) (hβ _ hδy)
      (hα0 _ hγy) (hβ0 _ hδy) (by simp [ramp_one, ramp_zero, hjoin])
  · simpa [join_path, apply_ite] using cont_diff_glue_zero (1 / 2) (hα _ hγz) (hβ _ hδz)
      (hα0 _ hγz) (hβ0 _ hδz) (by simp [ramp_one, ramp_zero, hjoin])

lemma join_path_zero (γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group) : join_path γ δ 0 = γ 0 := by
  simp [join_path, ramp_zero]

lemma join_path_one (γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group) : join_path γ δ 1 = δ 1 := by
  norm_num [join_path, ramp_one]

lemma cont_diff_comp_ramp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun t => f (ramp t)) := by
  simpa only [Function.comp_def] using hf.comp (ramp_cont_diff.of_le (by simp))

lemma cont_diff_comp_ramp_two {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun t => f (ramp (2 * t))) := by
  have hi : ContDiff ℝ 1 (fun t : ℝ => ramp (2 * t)) := by
    simpa only [Function.comp_def] using
      (ramp_cont_diff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2 * t) by fun_prop)).of_le (by simp)
  simpa only [Function.comp_def] using hf.comp hi

lemma cont_diff_comp_ramp_two_sub_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun t => f (ramp (2 * t - 1))) := by
  have hi : ContDiff ℝ 1 (fun t : ℝ => ramp (2 * t - 1)) := by
    simpa only [Function.comp_def] using
      (ramp_cont_diff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2 * t - 1) by fun_prop)).of_le (by simp)
  simpa only [Function.comp_def] using hf.comp hi

lemma velocity_congr_of_eventually_eq {f g : ℝ → MobiusHeisenberg.Heisenberg.Group} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) : MobiusHeisenberg.Heisenberg.Group.velocity f t = MobiusHeisenberg.Heisenberg.Group.velocity g t := by
  have hx : (fun u => (f u).x) =ᶠ[𝓝 t] (fun u => (g u).x) := h.mono fun u hu => congrArg MobiusHeisenberg.Heisenberg.Group.x hu
  have hy : (fun u => (f u).y) =ᶠ[𝓝 t] (fun u => (g u).y) := h.mono fun u hu => congrArg MobiusHeisenberg.Heisenberg.Group.y hu
  have hz : (fun u => (f u).z) =ᶠ[𝓝 t] (fun u => (g u).z) := h.mono fun u hu => congrArg MobiusHeisenberg.Heisenberg.Group.z hu
  have hxv := hx.eq_of_nhds
  have hyv := hy.eq_of_nhds
  have hxd := hx.deriv.eq_of_nhds
  have hyd := hy.deriv.eq_of_nhds
  have hzd := hz.deriv.eq_of_nhds
  funext i
  fin_cases i <;> simp [MobiusHeisenberg.Heisenberg.Group.velocity, hxd, hyd, hzd, hxv]

lemma speed_join_path_left_strict {γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hγx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hγy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hγz : ContDiff ℝ 1 (fun s => (γ s).z))
    {t : ℝ} (ht : t < (1 / 2 : ℝ)) :
    MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t =
      2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => γ (ramp s)) (2 * t) := by
  have h := speed_comp (B := B) (γ := fun s => γ (ramp s)) (η := fun u => 2 * u) 2
    (cont_diff_comp_ramp hγx) (cont_diff_comp_ramp hγy) (cont_diff_comp_ramp hγz)
    (hasDerivAt_const_mul (x := t) 2)
  have ht' : t < (2 : ℝ)⁻¹ := by norm_num at ht ⊢; exact ht
  have hev : join_path γ δ =ᶠ[𝓝 t] (fun s => γ (ramp (2 * s))) := by
    filter_upwards [Iio_mem_nhds ht'] with u hu
    have hu' : u < (2 : ℝ)⁻¹ := hu
    simp [join_path, hu'.le]
  unfold MobiusHeisenberg.Heisenberg.Group.speed at h ⊢
  rw [velocity_congr_of_eventually_eq hev]
  simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h

lemma speed_join_path_right {γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hδx : ContDiff ℝ 1 (fun s => (δ s).x))
    (hδy : ContDiff ℝ 1 (fun s => (δ s).y))
    (hδz : ContDiff ℝ 1 (fun s => (δ s).z))
    {t : ℝ} (ht : (1 / 2 : ℝ) < t) :
    MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t =
      2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => δ (ramp s)) (2 * t - 1) := by
  have h := speed_comp (B := B) (γ := fun s => δ (ramp s)) (η := fun u => 2 * u - 1) 2
    (cont_diff_comp_ramp hδx) (cont_diff_comp_ramp hδy)
    (cont_diff_comp_ramp hδz)
    ((hasDerivAt_const_mul (x := t) (2 : ℝ)).sub_const 1)
  have ht' : (2 : ℝ)⁻¹ < t := by norm_num at ht ⊢; exact ht
  have hev : join_path γ δ =ᶠ[𝓝 t] (fun s => δ (ramp (2 * s - 1))) := by
    filter_upwards [Ioi_mem_nhds ht'] with u hu
    have hu' : (2 : ℝ)⁻¹ < u := hu
    simp [join_path, not_le.mpr hu']
  unfold MobiusHeisenberg.Heisenberg.Group.speed at h ⊢
  rw [velocity_congr_of_eventually_eq hev]
  simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h

lemma path_length_comp_ramp {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z)) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (fun s => γ (ramp s)) = MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
  unfold MobiusHeisenberg.Heisenberg.Group.path_length
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := (1 : ℝ)) (f := ramp) (f' := deriv ramp)
    (g := MobiusHeisenberg.Heisenberg.Group.speed B γ)
    (fun t ht => ramp_has_deriv_at t)
    (ramp_cont_diff.continuous_deriv (by simp)).continuousOn (continuous_speed hx hy hz)
  rw [ramp_zero, ramp_one] at hsub
  apply Eq.trans _ hsub
  apply intervalIntegral.integral_congr
  intro t ht
  change MobiusHeisenberg.Heisenberg.Group.speed B (fun s => γ (ramp s)) t =
    (MobiusHeisenberg.Heisenberg.Group.speed B γ ∘ ramp) t * deriv ramp t
  rw [speed_comp (deriv ramp t) hx hy hz (ramp_has_deriv_at t),
    abs_of_nonneg (deriv_ramp_nonneg t)]
  simp [Function.comp_apply, mul_comm]

lemma path_length_join_path {γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hγx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hγy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hγz : ContDiff ℝ 1 (fun s => (γ s).z))
    (hδx : ContDiff ℝ 1 (fun s => (δ s).x))
    (hδy : ContDiff ℝ 1 (fun s => (δ s).y))
    (hδz : ContDiff ℝ 1 (fun s => (δ s).z))
    (hjoin : γ 1 = δ 0) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (join_path γ δ) = MobiusHeisenberg.Heisenberg.Group.path_length B γ + MobiusHeisenberg.Heisenberg.Group.path_length B δ := by
  have hc := cont_diff_join_path hγx hγy hγz hδx hδy hδz hjoin
  have hcont : Continuous (MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ)) := continuous_speed hc.1 hc.2.1 hc.2.2
  have hleft : (∫ t in (0 : ℝ)..(1 / 2), MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t) =
      MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
    calc
      (∫ t in (0 : ℝ)..(1 / 2), MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t) =
          ∫ t in (0 : ℝ)..(1 / 2),
            2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => γ (ramp s)) (2 * t) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 / 2 : ℝ))] with t htne ht
        have ht' : t < (1 / 2 : ℝ) := by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          exact lt_of_le_of_ne ht.2 htne
        rw [speed_join_path_left_strict hγx hγy hγz ht']
      _ = (2 : ℝ)⁻¹ • ∫ u in (0 : ℝ)..1,
            2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => γ (ramp s)) u := by
        rw [intervalIntegral.integral_comp_mul_left
          (f := fun u => 2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => γ (ramp s)) u)
          (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      _ = MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
        rw [intervalIntegral.integral_const_mul]
        change (2 : ℝ)⁻¹ • (2 * MobiusHeisenberg.Heisenberg.Group.path_length B (fun s => γ (ramp s))) = _
        rw [path_length_comp_ramp hγx hγy hγz]
        simp
  have hright : (∫ t in (1 / 2 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t) =
      MobiusHeisenberg.Heisenberg.Group.path_length B δ := by
    calc
      (∫ t in (1 / 2 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t) =
          ∫ t in (1 / 2 : ℝ)..1,
            2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => δ (ramp s)) (2 * t - 1) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with t ht
        have ht' : (1 / 2 : ℝ) < t := by
          rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          exact ht.1
        rw [speed_join_path_right hδx hδy hδz ht']
      _ = (2 : ℝ)⁻¹ • ∫ u in (0 : ℝ)..1,
            2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => δ (ramp s)) u := by
        simp_rw [sub_eq_add_neg]
        rw [intervalIntegral.integral_comp_mul_add
          (f := fun u => 2 * MobiusHeisenberg.Heisenberg.Group.speed B (fun s => δ (ramp s)) u)
          (by norm_num : (2 : ℝ) ≠ 0) (-1)]
        norm_num
      _ = MobiusHeisenberg.Heisenberg.Group.path_length B δ := by
        rw [intervalIntegral.integral_const_mul]
        change (2 : ℝ)⁻¹ • (2 * MobiusHeisenberg.Heisenberg.Group.path_length B (fun s => δ (ramp s))) = _
        rw [path_length_comp_ramp hδx hδy hδz]
        simp
  change (∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B (join_path γ δ) t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1), hleft, hright]

/-- Paths in the three coordinate directions. -/
def z_path (z : ℝ) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group := ⟨0, 0, s * z⟩
def y_path (y : ℝ) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group := ⟨0, s * y, 0⟩
def x_path (x : ℝ) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group := ⟨s * x, 0, 0⟩

lemma z_path_cont_diff (z : ℝ) :
    ContDiff ℝ 1 (fun s => (z_path z s).x) ∧
    ContDiff ℝ 1 (fun s => (z_path z s).y) ∧
    ContDiff ℝ 1 (fun s => (z_path z s).z) := by
  refine ⟨contDiff_const, contDiff_const, ?_⟩
  exact contDiff_id.mul contDiff_const

lemma y_path_cont_diff (y : ℝ) :
    ContDiff ℝ 1 (fun s => (y_path y s).x) ∧
    ContDiff ℝ 1 (fun s => (y_path y s).y) ∧
    ContDiff ℝ 1 (fun s => (y_path y s).z) := by
  refine ⟨contDiff_const, ?_, contDiff_const⟩
  exact contDiff_id.mul contDiff_const

lemma x_path_cont_diff (x : ℝ) :
    ContDiff ℝ 1 (fun s => (x_path x s).x) ∧
    ContDiff ℝ 1 (fun s => (x_path x s).y) ∧
    ContDiff ℝ 1 (fun s => (x_path x s).z) := by
  refine ⟨?_, contDiff_const, contDiff_const⟩
  exact contDiff_id.mul contDiff_const

lemma velocity_z_path (z : ℝ) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group.velocity (z_path z) s = z • Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp [z_path, MobiusHeisenberg.Heisenberg.Group.velocity]

lemma velocity_y_path (y : ℝ) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group.velocity (y_path y) s = y • Pi.single 1 1 := by
  funext i
  fin_cases i <;> simp [y_path, MobiusHeisenberg.Heisenberg.Group.velocity]

lemma velocity_x_path (x : ℝ) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group.velocity (x_path x) s = x • Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [x_path, MobiusHeisenberg.Heisenberg.Group.velocity]

lemma path_length_of_velocity_eq {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} {v : Fin 3 → ℝ}
    (h : ∀ t, MobiusHeisenberg.Heisenberg.Group.velocity γ t = v) : MobiusHeisenberg.Heisenberg.Group.path_length B γ = MobiusHeisenberg.Heisenberg.Group.bnorm B v := by
  unfold MobiusHeisenberg.Heisenberg.Group.path_length
  calc
    (∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B γ t) =
        ∫ _t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.bnorm B v := by
      apply intervalIntegral.integral_congr
      intro t ht
      unfold MobiusHeisenberg.Heisenberg.Group.speed
      rw [h]
    _ = MobiusHeisenberg.Heisenberg.Group.bnorm B v := by simp

lemma l1norm_single (i : Fin 3) : l1norm (Pi.single i (1 : ℝ)) = 1 := by
  fin_cases i <;> simp [l1norm]

lemma path_length_z_path (z : ℝ) : MobiusHeisenberg.Heisenberg.Group.path_length B (z_path z) = |z| * MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 2 1) := by
  rw [path_length_of_velocity_eq (velocity_z_path z), bnorm_smul]

lemma path_length_y_path (y : ℝ) : MobiusHeisenberg.Heisenberg.Group.path_length B (y_path y) = |y| * MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 1 1) := by
  rw [path_length_of_velocity_eq (velocity_y_path y), bnorm_smul]

lemma path_length_x_path (x : ℝ) : MobiusHeisenberg.Heisenberg.Group.path_length B (x_path x) = |x| * MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 0 1) := by
  rw [path_length_of_velocity_eq (velocity_x_path x), bnorm_smul]

lemma path_length_z_path_le (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (z : ℝ) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (z_path z) ≤ M * |z| := by
  rw [path_length_z_path]
  have h : MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 2 (1 : ℝ)) ≤ M := by
    simpa [l1norm] using hB.upper (Pi.single 2 (1 : ℝ))
  calc
    |z| * MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 2 1) ≤ |z| * M :=
      mul_le_mul_of_nonneg_left h (abs_nonneg z)
    _ = M * |z| := mul_comm _ _

lemma path_length_y_path_le (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (y : ℝ) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (y_path y) ≤ M * |y| := by
  rw [path_length_y_path]
  have h : MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 1 (1 : ℝ)) ≤ M := by
    simpa [l1norm] using hB.upper (Pi.single 1 (1 : ℝ))
  calc
    |y| * MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 1 1) ≤ |y| * M :=
      mul_le_mul_of_nonneg_left h (abs_nonneg y)
    _ = M * |y| := mul_comm _ _

lemma path_length_x_path_le (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (x : ℝ) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (x_path x) ≤ M * |x| := by
  rw [path_length_x_path]
  have h : MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single (0 : Fin 3) (1 : ℝ)) ≤ M := by
    simpa [l1norm] using hB.upper (Pi.single (0 : Fin 3) (1 : ℝ))
  calc
    |x| * MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single 0 1) ≤ |x| * M :=
      mul_le_mul_of_nonneg_left h (abs_nonneg x)
    _ = M * |x| := mul_comm _ _

/-- The three coordinate hypotheses appearing in `MobiusHeisenberg.Heisenberg.Group.path_lengths`. -/
def IsC1Path (γ : ℝ → MobiusHeisenberg.Heisenberg.Group) : Prop :=
  ContDiff ℝ 1 (fun s => (γ s).x) ∧
  ContDiff ℝ 1 (fun s => (γ s).y) ∧
  ContDiff ℝ 1 (fun s => (γ s).z)

lemma IsC1Path.join {γ δ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ) (hδ : IsC1Path δ)
    (hjoin : γ 1 = δ 0) : IsC1Path (join_path γ δ) :=
  cont_diff_join_path hγ.1 hγ.2.1 hγ.2.2 hδ.1 hδ.2.1 hδ.2.2 hjoin

lemma IsC1Path.left_mul (g : MobiusHeisenberg.Heisenberg.Group) {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ) :
    IsC1Path (fun s => g * γ s) := cont_diff_coord_left_mul g hγ.1 hγ.2.1 hγ.2.2

lemma IsC1Path.z_path (z : ℝ) : IsC1Path (z_path z) := z_path_cont_diff z
lemma IsC1Path.y_path (y : ℝ) : IsC1Path (y_path y) := y_path_cont_diff y
lemma IsC1Path.x_path (x : ℝ) : IsC1Path (x_path x) := x_path_cont_diff x

/-- A path from `1` to `k`, moving first in the central, then the `y`, then the `x` direction. -/
noncomputable def coord_path (k : MobiusHeisenberg.Heisenberg.Group) : ℝ → MobiusHeisenberg.Heisenberg.Group :=
  join_path
    (join_path (z_path k.z)
      (fun s => (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * y_path k.y s))
    (fun s => (⟨0, k.y, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * x_path k.x s)

lemma coord_path_zero (k : MobiusHeisenberg.Heisenberg.Group) : coord_path k 0 = 1 := by
  simp only [coord_path, join_path_zero]
  ext <;> simp [z_path]

lemma coord_path_one (k : MobiusHeisenberg.Heisenberg.Group) : coord_path k 1 = k := by
  simp [coord_path, join_path_one, y_path, x_path]
  ext <;> simp

lemma coord_path_is_c1 (k : MobiusHeisenberg.Heisenberg.Group) : IsC1Path (coord_path k) := by
  have hz := IsC1Path.z_path k.z
  have hy := (IsC1Path.y_path k.y).left_mul (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group)
  have hx := (IsC1Path.x_path k.x).left_mul (⟨0, k.y, k.z⟩ : MobiusHeisenberg.Heisenberg.Group)
  have h1 : z_path k.z 1 = (fun s => (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * y_path k.y s) 0 := by
    ext <;> simp [z_path, y_path]
  have hzy := hz.join hy h1
  have h2 : join_path (z_path k.z) (fun s => (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * y_path k.y s) 1 =
      (fun s => (⟨0, k.y, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * x_path k.x s) 0 := by
    rw [join_path_one]
    ext <;> simp [y_path, x_path]
  exact hzy.join hx h2

lemma path_length_coord_path_le (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (k : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (coord_path k) ≤ M * (MobiusHeisenberg.Heisenberg.Group.nrm k : ℝ) := by
  have hz := IsC1Path.z_path k.z
  have hy := (IsC1Path.y_path k.y).left_mul (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group)
  have hx := (IsC1Path.x_path k.x).left_mul (⟨0, k.y, k.z⟩ : MobiusHeisenberg.Heisenberg.Group)
  have h1 : z_path k.z 1 = (fun s => (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * y_path k.y s) 0 := by
    ext <;> simp [z_path, y_path]
  have hzy := hz.join hy h1
  have h2 : join_path (z_path k.z) (fun s => (⟨0, 0, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * y_path k.y s) 1 =
      (fun s => (⟨0, k.y, k.z⟩ : MobiusHeisenberg.Heisenberg.Group) * x_path k.x s) 0 := by
    rw [join_path_one]
    ext <;> simp [y_path, x_path]
  unfold coord_path
  rw [path_length_join_path hzy.1 hzy.2.1 hzy.2.2 hx.1 hx.2.1 hx.2.2 h2,
    path_length_join_path hz.1 hz.2.1 hz.2.2 hy.1 hy.2.1 hy.2.2 h1,
    path_length_left_mul _ (IsC1Path.x_path k.x).1 (IsC1Path.x_path k.x).2.1
      (IsC1Path.x_path k.x).2.2,
    path_length_left_mul _ (IsC1Path.y_path k.y).1 (IsC1Path.y_path k.y).2.1
      (IsC1Path.y_path k.y).2.2,
    path_length_z_path, path_length_y_path, path_length_x_path, MobiusHeisenberg.Heisenberg.Group.coe_nrm]
  have hz' := path_length_z_path_le hB k.z
  have hy' := path_length_y_path_le hB k.y
  have hx' := path_length_x_path_le hB k.x
  rw [path_length_z_path] at hz'
  rw [path_length_y_path] at hy'
  rw [path_length_x_path] at hx'
  nlinarith

lemma path_length_nonneg (γ : ℝ → MobiusHeisenberg.Heisenberg.Group) : 0 ≤ MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
  unfold MobiusHeisenberg.Heisenberg.Group.path_length
  exact intervalIntegral.integral_nonneg (by norm_num) fun t ht => bnorm_nonneg B _

lemma path_lengths_bdd_below (g h : MobiusHeisenberg.Heisenberg.Group) : BddBelow (MobiusHeisenberg.Heisenberg.Group.path_lengths B g h) :=
  ⟨0, fun r hr => by
    rcases hr with ⟨γ, hx, hy, hz, h0, h1, rfl⟩
    exact path_length_nonneg γ⟩

lemma rdist_le_path_length {g h : MobiusHeisenberg.Heisenberg.Group} {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hz : ContDiff ℝ 1 (fun s => (γ s).z))
    (h0 : γ 0 = g) (h1 : γ 1 = h) :
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
  exact csInf_le (path_lengths_bdd_below g h) ⟨γ, hx, hy, hz, h0, h1, rfl⟩

lemma rdist_le_mul_nrm (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (g h : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ M * (MobiusHeisenberg.Heisenberg.Group.nrm (g⁻¹ * h) : ℝ) := by
  let k : MobiusHeisenberg.Heisenberg.Group := g⁻¹ * h
  let γ : ℝ → MobiusHeisenberg.Heisenberg.Group := fun t => g * coord_path k t
  have hγ : IsC1Path γ := (coord_path_is_c1 k).left_mul g
  have h0 : γ 0 = g := by simp [γ, coord_path_zero]
  have h1 : γ 1 = h := by simp [γ, coord_path_one, k]
  calc
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ MobiusHeisenberg.Heisenberg.Group.path_length B γ := rdist_le_path_length hγ.1 hγ.2.1 hγ.2.2 h0 h1
    _ = MobiusHeisenberg.Heisenberg.Group.path_length B (coord_path k) :=
      path_length_left_mul g (coord_path_is_c1 k).1 (coord_path_is_c1 k).2.1 (coord_path_is_c1 k).2.2
    _ ≤ M * (MobiusHeisenberg.Heisenberg.Group.nrm k : ℝ) := path_length_coord_path_le hB k
    _ = M * (MobiusHeisenberg.Heisenberg.Group.nrm (g⁻¹ * h) : ℝ) := rfl

/-- Reverse a path on `[0,1]`. -/
def rev_path (γ : ℝ → MobiusHeisenberg.Heisenberg.Group) (t : ℝ) : MobiusHeisenberg.Heisenberg.Group := γ (1 - t)

lemma IsC1Path.rev {γ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hγ : IsC1Path γ) : IsC1Path (rev_path γ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hγ.1.comp (contDiff_const.sub contDiff_id)
  · exact hγ.2.1.comp (contDiff_const.sub contDiff_id)
  · exact hγ.2.2.comp (contDiff_const.sub contDiff_id)

lemma velocity_rev_path {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hγx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hγy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hγz : ContDiff ℝ 1 (fun s => (γ s).z)) (t : ℝ) :
    MobiusHeisenberg.Heisenberg.Group.velocity (rev_path γ) t = -MobiusHeisenberg.Heisenberg.Group.velocity γ (1 - t) := by
  have hη : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field]
    have hne : u ≠ t := hu
    field_simp
    ring
  have h := velocity_comp (γ := γ) (η := fun u => 1 - u) (-1) hγx hγy hγz hη
  change MobiusHeisenberg.Heisenberg.Group.velocity (fun s => γ (1 - s)) t = -MobiusHeisenberg.Heisenberg.Group.velocity γ (1 - t)
  simpa using h

lemma path_length_rev_path {γ : ℝ → MobiusHeisenberg.Heisenberg.Group}
    (hγx : ContDiff ℝ 1 (fun s => (γ s).x))
    (hγy : ContDiff ℝ 1 (fun s => (γ s).y))
    (hγz : ContDiff ℝ 1 (fun s => (γ s).z)) :
    MobiusHeisenberg.Heisenberg.Group.path_length B (rev_path γ) = MobiusHeisenberg.Heisenberg.Group.path_length B γ := by
  unfold MobiusHeisenberg.Heisenberg.Group.path_length
  calc
    (∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B (rev_path γ) t) =
        ∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B γ (1 - t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      unfold MobiusHeisenberg.Heisenberg.Group.speed
      rw [velocity_rev_path hγx hγy hγz]
      unfold MobiusHeisenberg.Heisenberg.Group.bnorm
      rw [show -MobiusHeisenberg.Heisenberg.Group.velocity γ (1 - t) = (-1 : ℝ) • MobiusHeisenberg.Heisenberg.Group.velocity γ (1 - t) by simp,
        quad_smul (c := (-1 : ℝ))]
      norm_num
    _ = ∫ t in (0 : ℝ)..1, MobiusHeisenberg.Heisenberg.Group.speed B γ t := by
      simp [intervalIntegral.integral_comp_sub_left (f := MobiusHeisenberg.Heisenberg.Group.speed B γ) 1]

lemma path_lengths_nonempty (g h : MobiusHeisenberg.Heisenberg.Group) : (MobiusHeisenberg.Heisenberg.Group.path_lengths B g h).Nonempty := by
  let k : MobiusHeisenberg.Heisenberg.Group := g⁻¹ * h
  let γ : ℝ → MobiusHeisenberg.Heisenberg.Group := fun t => g * coord_path k t
  have hγ : IsC1Path γ := (coord_path_is_c1 k).left_mul g
  refine ⟨MobiusHeisenberg.Heisenberg.Group.path_length B γ, γ, hγ.1, hγ.2.1, hγ.2.2, ?_, ?_, rfl⟩
  · simp [γ, coord_path_zero]
  · simp [γ, coord_path_one, k]

lemma rdist_comm (g h : MobiusHeisenberg.Heisenberg.Group) : MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h = MobiusHeisenberg.Heisenberg.Group.riemannian_distance B h g := by
  apply le_antisymm
  · apply le_csInf (path_lengths_nonempty h g)
    intro r hr
    rcases hr with ⟨γ, hγx, hγy, hγz, h0, h1, rfl⟩
    have hrev := rdist_le_path_length (B := B)
      (hγx.comp (contDiff_const.sub contDiff_id))
      (hγy.comp (contDiff_const.sub contDiff_id))
      (hγz.comp (contDiff_const.sub contDiff_id))
      (by simpa [rev_path] using h1) (by simpa [rev_path] using h0)
    change MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ MobiusHeisenberg.Heisenberg.Group.path_length B (rev_path γ) at hrev
    rw [path_length_rev_path hγx hγy hγz] at hrev
    exact hrev
  · apply le_csInf (path_lengths_nonempty g h)
    intro r hr
    rcases hr with ⟨γ, hγx, hγy, hγz, h0, h1, rfl⟩
    have hrev := rdist_le_path_length (B := B)
      (hγx.comp (contDiff_const.sub contDiff_id))
      (hγy.comp (contDiff_const.sub contDiff_id))
      (hγz.comp (contDiff_const.sub contDiff_id))
      (by simpa [rev_path] using h1) (by simpa [rev_path] using h0)
    change MobiusHeisenberg.Heisenberg.Group.riemannian_distance B h g ≤ MobiusHeisenberg.Heisenberg.Group.path_length B (rev_path γ) at hrev
    rw [path_length_rev_path hγx hγy hγz] at hrev
    exact hrev

lemma rdist_le_mul_gauge (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (g h : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ M * (MobiusHeisenberg.Heisenberg.Group.gauge g h : ℝ) := by
  rw [MobiusHeisenberg.Heisenberg.Group.coe_gauge, mul_min_of_nonneg _ _ hB.M_nonneg]
  apply le_min
  · exact rdist_le_mul_nrm hB g h
  · rw [← rdist_comm h g]
    exact rdist_le_mul_nrm hB h g

lemma rdist_triangle (g h k : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g k ≤ MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h + MobiusHeisenberg.Heisenberg.Group.riemannian_distance B h k := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (path_lengths_nonempty g h)
    (show MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h < MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h + ε / 2 by linarith)
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt (path_lengths_nonempty h k)
    (show MobiusHeisenberg.Heisenberg.Group.riemannian_distance B h k < MobiusHeisenberg.Heisenberg.Group.riemannian_distance B h k + ε / 2 by linarith)
  rcases hr with ⟨γ, hγx, hγy, hγz, hγ0, hγ1, rfl⟩
  rcases hs with ⟨δ, hδx, hδy, hδz, hδ0, hδ1, rfl⟩
  have hjoin : γ 1 = δ 0 := hγ1.trans hδ0.symm
  have hc1 := cont_diff_join_path hγx hγy hγz hδx hδy hδz hjoin
  have hupper := rdist_le_path_length (B := B) hc1.1 hc1.2.1 hc1.2.2
    (by simpa [join_path_zero] using hγ0) (by simpa [join_path_one] using hδ1)
  rw [path_length_join_path hγx hγy hγz hδx hδy hδz hjoin] at hupper
  linarith

lemma Chain.cost_cons {X : Type*} (d : X → X → ℝ≥0) (g a : X) (l : List X) (h : X) :
    MobiusHeisenberg.Heisenberg.Chain.cost d g (a :: l) h = d g a + MobiusHeisenberg.Heisenberg.Chain.cost d a l h := by
  rfl

lemma rdist_le_mul_cost (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (g h : MobiusHeisenberg.Heisenberg.Group) (l : List MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ M * (MobiusHeisenberg.Heisenberg.Chain.cost MobiusHeisenberg.Heisenberg.Group.gauge g l h : ℝ) := by
  induction l generalizing g with
  | nil =>
      simpa [MobiusHeisenberg.Heisenberg.Chain.cost] using rdist_le_mul_gauge hB g h
  | cons a l ih =>
      rw [Chain.cost_cons]
      have hleft := rdist_le_mul_gauge hB g a
      have hright := ih a
      have htri := rdist_triangle (B := B) g a h
      calc
        MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g a + MobiusHeisenberg.Heisenberg.Group.riemannian_distance B a h := htri
        _ ≤ M * (MobiusHeisenberg.Heisenberg.Group.gauge g a : ℝ) + M *
            (MobiusHeisenberg.Heisenberg.Chain.cost MobiusHeisenberg.Heisenberg.Group.gauge a l h : ℝ) := add_le_add hleft hright
        _ = M * ((MobiusHeisenberg.Heisenberg.Group.gauge g a : ℝ) +
            (MobiusHeisenberg.Heisenberg.Chain.cost MobiusHeisenberg.Heisenberg.Group.gauge a l h : ℝ)) := by ring

lemma metric_bounds_m_pos (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) : 0 < M := by
  by_contra hnot
  have hM : M = 0 := le_antisymm (le_of_not_gt hnot) hB.M_nonneg
  have hu := hB.upper (Pi.single (0 : Fin 3) (1 : ℝ))
  rw [hM, zero_mul] at hu
  have hb : MobiusHeisenberg.Heisenberg.Group.bnorm B (Pi.single (0 : Fin 3) (1 : ℝ)) = 0 := le_antisymm hu (bnorm_nonneg B _)
  have hl := hB.lower (Pi.single (0 : Fin 3) (1 : ℝ))
  rw [hb, mul_zero] at hl
  norm_num [Pi.single_apply] at hl

lemma rdist_le_mul_cdist (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (g h : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h ≤ M * (MobiusHeisenberg.Heisenberg.Group.cdist g h : ℝ) := by
  have hM : 0 < M := metric_bounds_m_pos hB
  have hC : MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h / M ≤ (MobiusHeisenberg.Heisenberg.Group.cdist g h : ℝ) := by
    rw [MobiusHeisenberg.Heisenberg.Group.cdist, MobiusHeisenberg.Heisenberg.Chain.cdist, NNReal.coe_iInf]
    refine le_ciInf (α := ℝ) (ι := List MobiusHeisenberg.Heisenberg.Group)
      (f := fun l => (MobiusHeisenberg.Heisenberg.Chain.cost MobiusHeisenberg.Heisenberg.Group.gauge g l h : ℝ)) ?_
    intro l
    exact (div_le_iff₀ hM).mpr (by simpa [mul_comm] using rdist_le_mul_cost hB g h l)
  have hm := mul_le_mul_of_nonneg_left hC hM.le
  simpa only [mul_div_cancel₀ _ hM.ne'] using hm

lemma rdist_nonneg (g h : MobiusHeisenberg.Heisenberg.Group) : 0 ≤ MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h := by
  apply Real.sInf_nonneg
  intro r hr
  rcases hr with ⟨γ, hx, hy, hz, h0, h1, rfl⟩
  exact path_length_nonneg γ

lemma rep_dists_bdd_below (p q : MobiusHeisenberg.Heisenberg.Nilmanifold) : BddBelow (MobiusHeisenberg.Heisenberg.Nilmanifold.rep_dists B p q) :=
  ⟨0, fun r hr => by
    rcases hr with ⟨g, h, hg, hh, rfl⟩
    exact rdist_nonneg g h⟩

lemma quotient_rdist_le_mul_dist (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) (p q : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B p q ≤ max 1 M * dist p q := by
  let C : ℝ := max 1 M
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMC : M ≤ C := le_max_right _ _
  induction p using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
  | h g =>
    induction q using MobiusHeisenberg.Heisenberg.Nilmanifold.ind_mk with
    | h h' =>
      change MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') ≤ C * dist (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h')
      rw [MobiusHeisenberg.Heisenberg.Metric.dist_heis_nil, MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_mk]
      apply le_of_forall_pos_lt_add
      intro ε hε
      let δ : ℝ := ε / (C + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨γ, hγ⟩ := MobiusHeisenberg.Heisenberg.Group.exists_cdist_lt_of_qdist_lt
        (g := g) (h := h') (r := MobiusHeisenberg.Heisenberg.Group.qdist g h' + ⟨δ, hδ.le⟩)
        (by
          have hlt : (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) < (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) + δ := lt_add_of_pos_right _ hδ
          exact_mod_cast hlt)
      have hγreal : (MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h' : ℝ) < (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) + δ := by
        exact_mod_cast hγ
      have hupper := rdist_le_mul_cdist hB ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h'
      have hmem : MobiusHeisenberg.Heisenberg.Group.riemannian_distance B ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h' ∈ MobiusHeisenberg.Heisenberg.Nilmanifold.rep_dists B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') :=
        ⟨(γ : MobiusHeisenberg.Heisenberg.Group) * g, h', MobiusHeisenberg.Heisenberg.Nilmanifold.mk_heis_z_mul γ g, rfl, rfl⟩
      have hs := csInf_le (rep_dists_bdd_below (B := B) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h')) hmem
      change MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) (MobiusHeisenberg.Heisenberg.Nilmanifold.mk h') ≤ _ at hs
      have hbound : MobiusHeisenberg.Heisenberg.Group.riemannian_distance B ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h' <
          C * (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) + ε := by
        calc
          MobiusHeisenberg.Heisenberg.Group.riemannian_distance B ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h' ≤ M * (MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h' : ℝ) := hupper
          _ ≤ C * (MobiusHeisenberg.Heisenberg.Group.cdist ((γ : MobiusHeisenberg.Heisenberg.Group) * g) h' : ℝ) :=
            mul_le_mul_of_nonneg_right hMC (NNReal.coe_nonneg _)
          _ < C * ((MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) + δ) := mul_lt_mul_of_pos_left hγreal hCpos
          _ = C * (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) + C * δ := by ring
          _ ≤ C * (MobiusHeisenberg.Heisenberg.Group.qdist g h' : ℝ) + ε := by
            have hC1 : 0 < C + 1 := by linarith
            have hfrac : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
            have hCe : C * δ < ε := by
              calc
                C * δ = (C / (C + 1)) * ε := by dsimp [δ]; ring
                _ < 1 * ε := mul_lt_mul_of_pos_right hfrac hε
                _ = ε := one_mul _
            linarith
      exact lt_of_le_of_lt hs hbound

lemma dist_ty_le_mul_sum (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M)
    (t t' : UnitAddCircle) (y y' : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    MobiusHeisenberg.Heisenberg.Metric.circle_nilmanifold_distance B (t, y) (t', y') ≤ max 1 M * (dist t t' + dist y y') := by
  let C : ℝ := max 1 M
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := by linarith
  have hy := quotient_rdist_le_mul_dist hB y y'
  have ht : dist t t' ≤ C * dist t t' := by
    nlinarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist t t')]
  change max (dist t t') (MobiusHeisenberg.Heisenberg.Nilmanifold.riemannian_distance B y y') ≤ C * (dist t t' + dist y y')
  apply max_le
  · exact ht.trans (by nlinarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist y y')])
  · exact hy.trans (by nlinarith [mul_nonneg hC (dist_nonneg : 0 ≤ dist t t')])

lemma dist_ty_le_sum_of_lipschitz (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M)
    {Z : Type*} [PseudoMetricSpace Z] {F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → Z} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p q, dist (F p) (F q) ≤ L * MobiusHeisenberg.Heisenberg.Metric.circle_nilmanifold_distance B p q)
    (t : UnitAddCircle) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (t' : UnitAddCircle) (y' : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    dist (F (t, y)) (F (t', y')) ≤ L * max 1 M * (dist t t' + dist y y') := by
  calc
    dist (F (t, y)) (F (t', y')) ≤ L * MobiusHeisenberg.Heisenberg.Metric.circle_nilmanifold_distance B (t, y) (t', y') := h _ _
    _ ≤ L * (max 1 M * (dist t t' + dist y y')) :=
      mul_le_mul_of_nonneg_left (dist_ty_le_mul_sum hB t t' y y') hL
    _ = L * max 1 M * (dist t t' + dist y y') := by ring

end MobiusHeisenberg.Heisenberg.Riemannian
