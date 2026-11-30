import Mathlib

open Metric Set MeasureTheory Function Module

open scoped ENNReal NNReal

noncomputable section

namespace MobiusHeisenberg.PeriodicModel.Net

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def Packed (η : ℝ) (s : Finset E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → η ≤ dist x y

/-- A bounded subset of a finite-dimensional normed space has a net whose cardinality grows
polynomially in the inverse mesh. -/
lemma exists_finset_net_card_le (A : Set E) {R η : ℝ}
    (hA : A ⊆ Metric.closedBall (0 : E) R) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ T : Finset E, (T : Set E) ⊆ A ∧
      (∀ a ∈ A, ∃ t ∈ T, dist a t ≤ 2 * η) ∧
      (T.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E := by
  classical
  let ε : ℝ≥0 := ⟨η, hη.le⟩
  have hε : ε ≠ 0 := by
    intro h
    apply hη.ne'
    exact congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) h
  have htb : TotallyBounded A :=
    (isCompact_closedBall (0 : E) R).totallyBounded.subset hA
  obtain ⟨N, hNA, hNfin, hNcover⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hε htb
  let Nf : Finset E := hNfin.toFinset
  have hNfA : (Nf : Set E) ⊆ A := by simpa [Nf] using hNA
  have hNfcover : Metric.IsCover ε A (Nf : Set E) := by simpa [Nf] using hNcover
  let P : Finset (Finset E) := Nf.powerset.filter (Packed η)
  have hPne : P.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [P, Packed]
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card hPne
  have hSN : S ∈ Nf.powerset := (Finset.mem_filter.mp hSP).1
  have hSpacked : Packed η S := (Finset.mem_filter.mp hSP).2
  have hSA : (S : Set E) ⊆ A := fun c hc ↦ hNfA (Finset.mem_powerset.mp hSN hc)
  have hnet : ∀ a ∈ A, ∃ t ∈ S, dist a t ≤ 2 * η := by
    intro a ha
    obtain ⟨n, hn, han⟩ := hNfcover ha
    have hnN : n ∈ Nf := hn
    have han' : dist a n ≤ η := by
      have h : ENNReal.ofReal (dist a n) ≤ (ε : ℝ≥0∞) := by
        simpa [edist_dist] using han
      rw [← ENNReal.ofReal_coe_nnreal] at h
      have hεcoe : (ε : ℝ) = η := rfl
      rw [hεcoe] at h
      exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp h
    by_cases hnS : n ∈ S
    · exact ⟨n, hnS, han'.trans (by linarith)⟩
    · have hnot : ¬ Packed η (insert n S) := by
        intro hins
        have hmem : insert n S ∈ P := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hnN (Finset.mem_powerset.mp hSN)), hins⟩
        have hle := hSmax _ hmem
        rw [Finset.card_insert_of_notMem hnS] at hle
        omega
      unfold Packed at hnot
      push Not at hnot
      obtain ⟨x, hx, y, hy, hxy, hdist⟩ := hnot
      simp only [Finset.mem_insert] at hx hy
      have hex : ∃ s ∈ S, dist n s < η := by
        rcases hx with rfl | hxS
        · rcases hy with rfl | hyS
          · exact (hxy rfl).elim
          · exact ⟨y, hyS, hdist⟩
        · rcases hy with rfl | hyS
          · exact ⟨x, hxS, by simpa [dist_comm] using hdist⟩
          · exact (not_le_of_gt hdist (hSpacked x hxS y hyS hxy)).elim
      obtain ⟨s, hsS, hns⟩ := hex
      refine ⟨s, hsS, ?_⟩
      calc
        dist a s ≤ dist a n + dist n s := dist_triangle _ _ _
        _ ≤ η + η := add_le_add han' hns.le
        _ = 2 * η := by ring
  have hcard : (S.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E := by
    borelize E
    let μ : Measure E := Measure.addHaar
    let ρ : ℝ := R + η / 2
    have hη2 : 0 < η / 2 := by positivity
    have hρ : 0 < ρ := by positivity
    let U : Set E := ⋃ c ∈ (S : Set E), Metric.ball c (η / 2)
    have hdisj : (S : Set E).Pairwise (Disjoint on fun c => Metric.ball c (η / 2)) := by
      intro c hc d hd hcd
      apply Metric.ball_disjoint_ball
      have hsep := hSpacked c hc d hd hcd
      rw [dist_eq_norm] at hsep ⊢
      convert hsep using 1 ; norm_num
    have hUsub : U ⊆ Metric.ball (0 : E) ρ := by
      intro z hz
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
      have hcR : ‖c‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hA (hSA hc)
      have hzc' : ‖z - c‖ < η / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hzc
      apply Metric.mem_ball.mpr
      rw [dist_zero_right]
      calc
        ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add _ _
        _ < η / 2 + R := by linarith
        _ = ρ := by dsimp [ρ]; ring
    have hmeasure :
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((η / 2) ^ finrank ℝ E) * μ (Metric.ball 0 1) ≤
          ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (Metric.ball 0 1) := by
      calc
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((η / 2) ^ finrank ℝ E) * μ (Metric.ball 0 1) =
            μ U := by
          rw [show U = ⋃ c ∈ S, Metric.ball c (η / 2) by rfl,
            measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
          simp only [μ.addHaar_ball_of_pos _ hη2, Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ μ (Metric.ball (0 : E) ρ) := measure_mono hUsub
        _ = ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (Metric.ball 0 1) := by
          exact μ.addHaar_ball_of_pos _ hρ
    have hcancel :
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((η / 2) ^ finrank ℝ E) ≤
          ENNReal.ofReal (ρ ^ finrank ℝ E) :=
      (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 zero_lt_one).ne'
        measure_ball_lt_top.ne).mp hmeasure
    have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hcancel
    have hpow_nonneg : 0 ≤ (η / 2) ^ finrank ℝ E := pow_nonneg hη2.le _
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow_nonneg] at hreal
    have hdiv :
        (S.card * (η / 2) ^ finrank ℝ E) / (η / 2) ^ finrank ℝ E ≤
          ρ ^ finrank ℝ E / (η / 2) ^ finrank ℝ E :=
      div_le_div_of_nonneg_right hreal (pow_nonneg hη2.le _)
    calc
      (S.card : ℝ) = (S.card * (η / 2) ^ finrank ℝ E) / (η / 2) ^ finrank ℝ E := by
        field_simp
      _ ≤ ρ ^ finrank ℝ E / (η / 2) ^ finrank ℝ E := hdiv
      _ = (ρ / (η / 2)) ^ finrank ℝ E := (div_pow _ _ _).symm
      _ = (1 + 2 * R / η) ^ finrank ℝ E := by
        congr 1
        dsimp [ρ]
        field_simp
        ring
  exact ⟨S, hSA, hnet, hcard⟩

end MobiusHeisenberg.PeriodicModel.Net

end
