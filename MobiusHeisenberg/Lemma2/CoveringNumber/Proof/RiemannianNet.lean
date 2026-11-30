import MobiusHeisenberg.Lemma2.CoveringNumber.Proof.ChartLipschitz
import MobiusHeisenberg.Lemma2.CoveringNumber.Proof.FiniteDimNet

open Bundle Set Manifold Filter Metric Module

open scoped ENNReal ContDiff Topology NNReal

noncomputable section

namespace MobiusHeisenberg.PeriodicModel.Net

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

include I

/-- Covering-number estimate obtained by pulling back finite-dimensional nets through a finite
cover by small Lipschitz charts. -/
lemma exists_net_card_le_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ s : Finset M,
      (s.card : ℝ) ≤ C * (1 + 1 / δ) ^ finrank ℝ E ∧
      ∀ x : M, ∃ y ∈ s, edist x y ≤ ENNReal.ofReal δ := by
  classical
  have hlocal : ∀ x : M, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, 0 < K ∧
      LipschitzOnWith K (extChartAt I x).symm
        (Metric.ball (extChartAt I x x) r ∩ range I) :=
    exists_lipschitz_on_with_ext_chart_at_symm (I := I) (M := M)
  choose r hr K hKpos hK using hlocal
  let c (x : M) : E := extChartAt I x x
  let A (x : M) : Set E := (extChartAt I x).target ∩
    (Metric.ball (c x) (r x) ∩ range I)
  let U (x : M) : Set M := (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' A x
  have hA_nhds : ∀ x : M, A x ∈ 𝓝[range I] (c x) := by
    intro x
    have hball : Metric.ball (c x) (r x) ∩ range I ∈ 𝓝[range I] (c x) := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (hr x))
    simpa [A, inter_comm] using
      inter_mem hball (extChartAt_target_mem_nhdsWithin (I := I) x)
  have hU_nhds : ∀ x : M, U x ∈ 𝓝 x := by
    intro x
    apply inter_mem (extChartAt_source_mem_nhds (I := I) x)
    exact extChartAt_preimage_mem_nhds_of_mem_nhdsWithin
      (mem_extChartAt_source x) (hA_nhds x)
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hU_nhds x)
  let R (x : M) : ℝ := ‖c x‖ + r x
  have hR : ∀ x : M, 0 ≤ R x := by
    intro x
    dsimp [R]
    exact add_nonneg (norm_nonneg _) (hr x).le
  have hA_subset : ∀ x : M, A x ⊆ Metric.closedBall (0 : E) (R x) := by
    intro x a ha
    rcases ha with ⟨_hat, ha_ball, _⟩
    have ha_dist : dist a (c x) < r x := Metric.mem_ball.mp ha_ball
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    apply le_of_lt
    calc
      ‖a‖ = ‖a - c x + c x‖ := by congr 1; abel
      _ ≤ ‖a - c x‖ + ‖c x‖ := norm_add_le _ _
      _ = dist a (c x) + ‖c x‖ := by rw [dist_eq_norm]
      _ < r x + ‖c x‖ := add_lt_add_left ha_dist _
      _ = R x := by dsimp [R]; ring
  let B (x : M) : ℝ := 8 * (K x : ℝ) * R x
  let Btot : ℝ := ∑ x ∈ t, B x
  have hBtot : 0 ≤ Btot := by
    apply Finset.sum_nonneg
    intro x hx
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) (K x).coe_nonneg) (hR x)
  refine ⟨(t.card : ℝ) * (1 + Btot) ^ finrank ℝ E + 1, by positivity, ?_⟩
  intro δ hδ
  let η (x : M) : ℝ := δ / (4 * (K x : ℝ))
  have hη : ∀ x : M, 0 < η x := by
    intro x
    have hKx : (0 : ℝ) < (K x : ℝ) := by exact_mod_cast hKpos x
    dsimp [η]
    positivity
  choose T hTsubset hTnet hTcard using fun x : M ↦
    exists_finset_net_card_le (A x) (hA_subset x) (hR x) (hη x)
  let ψ (x : M) : E → M := (extChartAt I x).symm
  let S (x : M) : Finset M := (T x).image (ψ x)
  let s : Finset M := t.biUnion S
  have hcover : ∀ x : M, ∃ y ∈ s, edist x y ≤ ENNReal.ofReal δ := by
    intro y
    have hyU : ∃ z ∈ t, y ∈ U z := by
      have hy : y ∈ ⋃ z ∈ t, U z := ht (Set.mem_univ y)
      rcases Set.mem_iUnion₂.mp hy with ⟨z, hzt, hyz⟩
      exact ⟨z, hzt, hyz⟩
    obtain ⟨z, hzt, hyz⟩ := hyU
    have hysource : y ∈ (extChartAt I z).source := hyz.1
    have hya : extChartAt I z y ∈ A z := hyz.2
    obtain ⟨a, haT, hya_dist⟩ := hTnet z (extChartAt I z y) hya
    have haA : a ∈ A z := hTsubset z haT
    have hyaB : extChartAt I z y ∈ Metric.ball (c z) (r z) ∩ range I := hya.2
    have haB : a ∈ Metric.ball (c z) (r z) ∩ range I := haA.2
    refine ⟨ψ z a, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨z, hzt, Finset.mem_image.mpr ⟨a, haT, rfl⟩⟩
    · have hleft : ψ z (extChartAt I z y) = y :=
        (extChartAt I z).left_inv hysource
      calc
        edist y (ψ z a) = edist (ψ z (extChartAt I z y)) (ψ z a) := by rw [hleft]
        _ ≤ (K z : ℝ≥0∞) * edist (extChartAt I z y) a := hK z hyaB haB
        _ = (K z : ℝ≥0∞) * ENNReal.ofReal (dist (extChartAt I z y) a) := by
          rw [edist_dist]
        _ ≤ (K z : ℝ≥0∞) * ENNReal.ofReal (2 * η z) := by
          gcongr
        _ = ENNReal.ofReal (δ / 2) := by
          have hKz : (0 : ℝ) < (K z : ℝ) := by exact_mod_cast hKpos z
          rw [← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (K z : ℝ) by positivity)]
          congr 1
          dsimp [η]
          field_simp [hKz.ne']
          ring
        _ ≤ ENNReal.ofReal δ := by
          gcongr
          linarith
  have hB_le (x : M) (hx : x ∈ t) : B x ≤ Btot := by
    apply Finset.single_le_sum
    · intro y hy
      dsimp [B]
      exact mul_nonneg (mul_nonneg (by norm_num) (K y).coe_nonneg) (hR y)
    · exact hx
  have hη_formula (x : M) : 2 * R x / η x = B x / δ := by
    dsimp [η, B]
    field_simp
    ring
  have hpow_bound (x : M) (hx : x ∈ t) :
      (1 + 2 * R x / η x) ^ finrank ℝ E ≤
        (1 + Btot / δ) ^ finrank ℝ E := by
    apply pow_le_pow_left₀ (add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (hR x)) (hη x).le))
    rw [hη_formula]
    have hdiv := div_le_div_of_nonneg_right (hB_le x hx) hδ.le
    linarith
  have hcard_union : (s.card : ℝ) ≤ ∑ x ∈ t, ((T x).card : ℝ) := by
    calc
      (s.card : ℝ) ≤ ∑ x ∈ t, ((S x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ x ∈ t, ((T x).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact_mod_cast Finset.card_image_le
  have hcard : (s.card : ℝ) ≤ (t.card : ℝ) * (1 + Btot / δ) ^ finrank ℝ E := by
    calc
      (s.card : ℝ) ≤ ∑ x ∈ t, ((T x).card : ℝ) := hcard_union
      _ ≤ ∑ x ∈ t, (1 + Btot / δ) ^ finrank ℝ E := by
        apply Finset.sum_le_sum
        intro x hx
        exact (hTcard x).trans (hpow_bound x hx)
      _ = (t.card : ℝ) * (1 + Btot / δ) ^ finrank ℝ E := by
        simp [nsmul_eq_mul]
  have hbase : 1 + Btot / δ ≤ (1 + Btot) * (1 + 1 / δ) := by
    have hdiv : Btot / δ ≤ (1 + Btot) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    calc
      1 + Btot / δ ≤ 1 + (1 + Btot) / δ := add_le_add_right hdiv 1
      _ ≤ 1 + Btot + (1 + Btot) / δ := by linarith
      _ = (1 + Btot) * (1 + 1 / δ) := by ring
  refine ⟨s, ?_, hcover⟩
  calc
    (s.card : ℝ) ≤ (t.card : ℝ) * (1 + Btot / δ) ^ finrank ℝ E := hcard
    _ ≤ (t.card : ℝ) * (((1 + Btot) * (1 + 1 / δ)) ^ finrank ℝ E) := by
      gcongr
    _ = ((t.card : ℝ) * (1 + Btot) ^ finrank ℝ E) * (1 + 1 / δ) ^ finrank ℝ E := by
      rw [mul_pow]
      ring
    _ ≤ ((t.card : ℝ) * (1 + Btot) ^ finrank ℝ E + 1) *
        (1 + 1 / δ) ^ finrank ℝ E := by
      gcongr
      linarith

end MobiusHeisenberg.PeriodicModel.Net

end
