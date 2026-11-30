import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.RiemannianComparison
import MobiusHeisenberg.Lemma5.Proof
import MobiusHeisenberg.Heisenberg.ProductEstimates
import MobiusHeisenberg.Lemma6.Proof
import MobiusHeisenberg.Heisenberg.MetricTransfer.MetricBridge


section

open scoped NNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

/-- Lemma 5 for an arbitrary positive-definite Gram matrix, transferred from the chain metric by metric comparison. -/
theorem Heisenberg.MetricTransfer.reduction_with_transfer (a b c : UnitAddCircle → ℝ)
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t)
    (hb : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t)
    (hc : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosDef) :
    ∃ C c₀ δ₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < δ₀ ∧
      (∀ (K : ℕ) (α : ℝ) (j : ℕ),
        (GenContFract.of α).dens j ≤ 2 * (K : ℝ) → 2 * (K : ℝ) < (GenContFract.of α).dens (j + 1) →
        ∃ (BK : UnitAddCircle → Heisenberg.Group) (CK : Heisenberg.Group),
          Heisenberg.Fourier.IsTrigonometricPolynomial (fun t => (BK t).x) ∧
          Heisenberg.Fourier.IsTrigonometricPolynomial (fun t => (BK t).y) ∧
          Heisenberg.Fourier.IsTrigonometricPolynomial (fun t => (BK t).z) ∧
          (∀ t : UnitAddCircle,
            Heisenberg.Cocycle.of_components (Heisenberg.Fourier.truncation K a) (Heisenberg.Fourier.truncation K b) (Heisenberg.Fourier.truncation K c) t *
              BK (t + (α : UnitAddCircle)) = BK t * CK) ∧
          ∀ F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ,
            (∀ M : ℝ, (∀ p, ‖F p‖ ≤ M) → ∀ p : UnitAddCircle × Heisenberg.Nilmanifold,
              ‖F (p.1, p.2.rmul (BK p.1)⁻¹)‖ ≤ M) ∧
            (∀ L : ℝ, Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B) F L →
              Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B) (fun p : UnitAddCircle × Heisenberg.Nilmanifold => F (p.1, p.2.rmul (BK p.1)⁻¹))
                (C * (GenContFract.of α).dens (j + 1) ^ 2 * L))) ∧
      (∀ (K N : ℕ), C * (N : ℝ) ^ 2 * Real.exp (-c₀ * K) ≤ δ₀ →
        ∀ (F : UnitAddCircle × Heisenberg.Nilmanifold → ℂ) (L : ℝ), Heisenberg.lip_norm_le (Heisenberg.Metric.circle_nilmanifold_distance B) F L →
        ∀ (α : ℝ) (x : UnitAddCircle × Heisenberg.Nilmanifold) (m : ℕ), m ≤ 3 * N →
          ‖F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
              F ((Heisenberg.Skew.skew_product (Heisenberg.Cocycle.of_components (Heisenberg.Fourier.truncation K a) (Heisenberg.Fourier.truncation K b) (Heisenberg.Fourier.truncation K c)) α)^[m] x)‖
            ≤ L * (C * (N : ℝ) ^ 2 * Real.exp (-c₀ * K))) := by
  have haA : AnalyticOnNhd ℝ (fun t : ℝ => a t) Set.univ := fun t _ => ha t
  have hbA : AnalyticOnNhd ℝ (fun t : ℝ => b t) Set.univ := fun t _ => hb t
  have hcA : AnalyticOnNhd ℝ (fun t : ℝ => c t) Set.univ := fun t _ => hc t
  obtain ⟨A, c₁, hc₁, htransfer, htail⟩ :=
    Heisenberg.Fourier.reduction_with_transfer_of_analytic a b c haA hbA hcA
  obtain ⟨κ, M, hκ, hM, hbounds⟩ := Heisenberg.Group.exists_metric_bounds hB
  let D : ℝ := max 1 M
  let E : ℝ := max 1 κ
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ E := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  let C₀ : ℝ := (A : ℝ) * E * D * 2
  let C : ℝ := C₀ * 2 + 1
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c₁, 1, hC, hc₁, zero_lt_one, ?_, ?_⟩
  · intro K α j hK hK'
    obtain ⟨BK, CK, hx, hy, hz, hco, hF⟩ := htransfer K α j hK hK'
    refine ⟨BK, CK,
      Heisenberg.MetricTransfer.trig_poly_of_lemma5 hx,
      Heisenberg.MetricTransfer.trig_poly_of_lemma5 hy,
      Heisenberg.MetricTransfer.trig_poly_of_lemma5 hz, hco, ?_⟩
    intro F
    refine ⟨(hF F).1, ?_⟩
    intro L hL
    rcases hL with ⟨Fb, Lf, hLf, hbound, hlip, hFL⟩
    have hFb0 : 0 ≤ Fb :=
      (norm_nonneg (F (0, Heisenberg.Nilmanifold.mk 1))).trans (hbound _)
    have hL0 : 0 ≤ L := by linarith
    have hLfL : Lf ≤ L := by linarith
    let l : ℝ≥0 := ⟨2 * (L * D), by positivity⟩
    have hl : (l : ℝ) = 2 * (L * D) := rfl
    have hlF : LipschitzWith l F := by
      apply LipschitzWith.of_dist_le_mul
      intro p q
      calc
        dist (F p) (F q) ≤ 2 * (Lf * D) * dist p q :=
          Heisenberg.Metric.dist_le_of_dist_ty hbounds hLf
            (fun p q => by simpa only [dist_eq_norm] using hlip p q) p q
        _ ≤ (2 * (L * D)) * dist p q := by gcongr
    have hchain := (hF F).2 l hlF
    let G : UnitAddCircle × Heisenberg.Nilmanifold → ℂ :=
      fun p => F (p.1, p.2.rmul (BK p.1)⁻¹)
    have hboundG : ∀ p, ‖G p‖ ≤ Fb := (hF F).1 Fb hbound
    have hdens0 : 0 ≤ (GenContFract.of α).dens (j + 1) :=
      zero_le_one.trans (Heisenberg.MetricTransfer.one_le_dens _)
    have hdCoeff : (((GenContFract.of α).dens (j + 1)).toNNReal : ℝ) =
        (GenContFract.of α).dens (j + 1) := Real.coe_toNNReal _ hdens0
    have hlipG : ∀ p q, ‖G p - G q‖ ≤ (C₀ * (GenContFract.of α).dens (j + 1) ^ 2 * L) *
        Heisenberg.Metric.circle_nilmanifold_distance B p q := by
      intro p q
      have hcomp := Heisenberg.Metric.dist_le_mul_dist_ty hbounds p q
      have hdiff := hchain.dist_le_mul p q
      change dist (G p) (G q) ≤ _ at hdiff
      rw [dist_eq_norm] at hdiff
      calc
        ‖G p - G q‖ ≤
            ((A : ℝ) * (GenContFract.of α).dens (j + 1) ^ 2 * (2 * (L * D))) *
              dist p q := by
          simpa only [NNReal.coe_mul, NNReal.coe_pow, hl, hdCoeff] using hdiff
        _ ≤ ((A : ℝ) * (GenContFract.of α).dens (j + 1) ^ 2 * (2 * (L * D))) *
            (E * Heisenberg.Metric.circle_nilmanifold_distance B p q) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = (C₀ * (GenContFract.of α).dens (j + 1) ^ 2 * L) * Heisenberg.Metric.circle_nilmanifold_distance B p q := by
          dsimp [C₀]
          ring
    have hd2 : 1 ≤ (GenContFract.of α).dens (j + 1) ^ 2 :=
      one_le_pow₀ (Heisenberg.MetricTransfer.one_le_dens _)
    refine ⟨Fb, C₀ * (GenContFract.of α).dens (j + 1) ^ 2 * L,
      by positivity, hboundG, ?_, ?_⟩
    · intro p q
      simpa only [dist_eq_norm] using hlipG p q
    · have hFbL : Fb ≤ L := by linarith
      calc
        Fb + C₀ * (GenContFract.of α).dens (j + 1) ^ 2 * L ≤
            L + C₀ * (GenContFract.of α).dens (j + 1) ^ 2 * L := by gcongr
        _ ≤ (GenContFract.of α).dens (j + 1) ^ 2 * L +
            C₀ * (GenContFract.of α).dens (j + 1) ^ 2 * L :=
          add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd2 hL0) le_rfl
        _ = (C₀ + 1) * (GenContFract.of α).dens (j + 1) ^ 2 * L := by ring
        _ ≤ C * (GenContFract.of α).dens (j + 1) ^ 2 * L := by
          dsimp [C]
          gcongr
          linarith
  · intro K N hsmall F L hL α x m hm
    rcases hL with ⟨Fb, Lf, hLf, hbound, hlip, hFL⟩
    have hFb0 : 0 ≤ Fb :=
      (norm_nonneg (F (0, Heisenberg.Nilmanifold.mk 1))).trans (hbound _)
    have hLfL : Lf ≤ L := by linarith
    have hL0 : 0 ≤ L := hLf.trans hLfL
    let l : ℝ≥0 := ⟨2 * (L * D), by positivity⟩
    have hl : (l : ℝ) = 2 * (L * D) := rfl
    have hlF : LipschitzWith l F := by
      apply LipschitzWith.of_dist_le_mul
      intro p q
      calc
        dist (F p) (F q) ≤ 2 * (Lf * D) * dist p q :=
          Heisenberg.Metric.dist_le_of_dist_ty hbounds hLf
            (fun p q => by simpa only [dist_eq_norm] using hlip p q) p q
        _ ≤ (2 * (L * D)) * dist p q := by gcongr
    have ht := htail K N α F l hlF m hm x
    change _ ≤ (l : ℝ) * ((A : ℝ) * (N : ℝ) ^ 2 * Real.exp (-c₁ * (K : ℝ))) at ht
    calc
      _ ≤ (l : ℝ) * ((A : ℝ) * (N : ℝ) ^ 2 * Real.exp (-c₁ * (K : ℝ))) := ht
      _ = L * (((A : ℝ) * D * 2) * (N : ℝ) ^ 2 * Real.exp (-c₁ * (K : ℝ))) := by
        rw [hl]
        ring
      _ ≤ L * (C * (N : ℝ) ^ 2 * Real.exp (-c₁ * (K : ℝ))) := by
        gcongr
        dsimp [C]
        nlinarith [sq_nonneg (N : ℝ), Real.exp_pos (-c₁ * (K : ℝ))]

end MobiusHeisenberg

end

section

open scoped MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Heisenberg.MetricTransfer

/-- Lemma 6 for an arbitrary positive-definite Gram matrix, transferred from the chain metric by metric comparison. -/
theorem observable (a b c : UnitAddCircle → ℝ)
    (ha : ContDiff ℝ 1 (fun s : ℝ => a (s : UnitAddCircle)))
    (hb : ContDiff ℝ 1 (fun s : ℝ => b (s : UnitAddCircle)))
    (hc : ContDiff ℝ 1 (fun s : ℝ => c (s : UnitAddCircle)))
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q : ℕ, P ≤ Q → 1 ≤ Q → ∀ F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ,
      ∃ FPQ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ,
        (∀ M : ℝ, (∀ p, ‖F p‖ ≤ M) → ∀ p, ‖FPQ p‖ ≤ M) ∧
        (∀ L : ℝ, MobiusHeisenberg.Heisenberg.lip_norm_le (MobiusHeisenberg.Heisenberg.Metric.circle_nilmanifold_distance B) F L → MobiusHeisenberg.Heisenberg.lip_norm_le (MobiusHeisenberg.Heisenberg.Metric.nilmanifold_circle_sq_distance B) FPQ (C * (Q : ℝ) ^ 2 * L)) ∧
        ∀ (t : UnitAddCircle) (g R : MobiusHeisenberg.Heisenberg.Group),
          R ^ Q = ((List.range Q).map fun j : ℕ =>
            MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c (t + (((j : ℝ) * P / Q : ℝ) : UnitAddCircle))).prod →
          ∀ h : ℕ, F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) ((P : ℝ) / Q))^[h] (t, MobiusHeisenberg.Heisenberg.Nilmanifold.mk g)) =
            FPQ (MobiusHeisenberg.Heisenberg.Nilmanifold.mk (g * R ^ h), (((h : ℝ) / Q : ℝ) : UnitAddCircle), t) := by
  obtain ⟨A, hobs⟩ :=
    MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.observable_lipschitz_with MobiusHeisenberg.Heisenberg.Skew.ProductEstimates.right_translation_metric_action a b c ha hb hc
  obtain ⟨κ, M, hκ, hM, hbounds⟩ := MobiusHeisenberg.Heisenberg.Group.exists_metric_bounds hB
  let D : ℝ := max 1 M
  let E : ℝ := max 1 κ
  let C : ℝ := (A : ℝ) * D * E * 2 + 1
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hE : 1 ≤ E := le_max_left _ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro P Q hPQ hQ F
  obtain ⟨FPQ, hbound, hLip, horbit⟩ := hobs P Q hPQ hQ F
  refine ⟨FPQ, hbound, ?_, ?_⟩
  · intro L hL
    rcases hL with ⟨Fb, Lf, hLf, hF, hLipF, hFL⟩
    have hFb0 : 0 ≤ Fb :=
      (norm_nonneg (F (0, MobiusHeisenberg.Heisenberg.Nilmanifold.mk 1))).trans (hF _)
    have hLfL : Lf ≤ L := by linarith
    have hL0 : 0 ≤ L := hLf.trans hLfL
    let l : NNReal := ⟨2 * (L * D), by positivity⟩
    have hl : (l : ℝ) = 2 * (L * D) := rfl
    have hlF : LipschitzWith l F := by
      apply LipschitzWith.of_dist_le_mul
      intro p q
      calc
        dist (F p) (F q) ≤ 2 * (Lf * D) * dist p q :=
          MobiusHeisenberg.Heisenberg.Metric.dist_le_of_dist_ty hbounds hLf
            (fun p q => by simpa only [dist_eq_norm] using hLipF p q) p q
        _ ≤ (2 * (L * D)) * dist p q := by gcongr
    have hchain := hLip l hlF
    let K : ℝ := (A : ℝ) * (Q : ℝ) ^ 2 * (2 * (L * D)) * E
    have hK : (((A * (Q : NNReal) ^ 2 * l : NNReal)) : ℝ) =
        (A : ℝ) * (Q : ℝ) ^ 2 * (2 * (L * D)) := by
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, hl]
    have hLipFPQ : ∀ p q, ‖FPQ p - FPQ q‖ ≤ K * MobiusHeisenberg.Heisenberg.Metric.nilmanifold_circle_sq_distance B p q := by
      intro p q
      have hdiff := hchain.dist_le_mul p q
      rw [hK, Prod.dist_eq, Prod.dist_eq] at hdiff
      have hcomp := MobiusHeisenberg.Heisenberg.Metric.max_le_mul_dist_ytt hbounds p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2
      calc
        ‖FPQ p - FPQ q‖ = dist (FPQ p) (FPQ q) := (dist_eq_norm _ _).symm
        _ ≤ ((A : ℝ) * (Q : ℝ) ^ 2 * (2 * (L * D))) *
            max (dist p.1 q.1) (max (dist p.2.1 q.2.1) (dist p.2.2 q.2.2)) := hdiff
        _ ≤ ((A : ℝ) * (Q : ℝ) ^ 2 * (2 * (L * D))) * (E * MobiusHeisenberg.Heisenberg.Metric.nilmanifold_circle_sq_distance B p q) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = K * MobiusHeisenberg.Heisenberg.Metric.nilmanifold_circle_sq_distance B p q := by dsimp [K, MobiusHeisenberg.Heisenberg.Metric.nilmanifold_circle_sq_distance]; ring
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1
    have hFbL : Fb ≤ L := by linarith
    refine ⟨Fb, K, by dsimp [K]; positivity, hbound Fb hF, ?_, ?_⟩
    · intro p q
      simpa only [dist_eq_norm] using hLipFPQ p q
    · calc
        Fb + K ≤ L + K := add_le_add hFbL le_rfl
        _ ≤ (Q : ℝ) ^ 2 * L + K :=
          add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ2 hL0) le_rfl
        _ ≤ (Q : ℝ) ^ 2 * L + ((A : ℝ) * (E * (D * 2))) * (Q : ℝ) ^ 2 * L := by
          apply le_of_eq
          dsimp [K]
          ring
        _ = C * (Q : ℝ) ^ 2 * L := by dsimp [C]; ring
  · intro t g R hR h
    induction t using QuotientAddGroup.induction_on with
    | H r =>
      have hroot : R ^ Q = ((List.range Q).map fun j : ℕ =>
          MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((r : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle))).prod := by
        convert hR using 1
        congr 2
        funext j
        calc
          MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((r : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle)) =
              MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((r : UnitAddCircle) +
                (((j : ℝ) * (P / Q) : ℝ) : UnitAddCircle)) := by
            exact congrArg (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) (congrArg
              (fun s : UnitAddCircle => (r : UnitAddCircle) + s)
              (circle_nsmul_coe j (P / Q)).symm)
          _ = MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((r : UnitAddCircle) +
              (((j : ℝ) * P / Q : ℝ) : UnitAddCircle)) := by
            congr 2
            congr 1
            ring
      rw [MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.iterate_mk_eq_cocycle_product, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.product_lift_eq_list_product, MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_mk]
      exact horbit r (MobiusHeisenberg.Heisenberg.Nilmanifold.mk g) h R hroot

end Heisenberg.MetricTransfer

end MobiusHeisenberg

end
