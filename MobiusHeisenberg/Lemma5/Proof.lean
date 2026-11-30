import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma5.Assembly
import MobiusHeisenberg.Lemma5.Cohomological
import MobiusHeisenberg.Lemma5.FourierTail
import MobiusHeisenberg.Lemma5.FourierTruncPoly
import MobiusHeisenberg.Lemma5.Main
import MobiusHeisenberg.Lemma5.Proof.Auxiliary
import MobiusHeisenberg.Lemma5.Proof.MainAssembly

/-! Lemma 5: exact orbit model (18), Fourier-decay transfer estimates, and the analytic case. -/


section

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Fourier

/-- The cohomological identity (16) gives the exact orbit model (18). -/
theorem exact_coboundary_model {φ B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {α : ℝ} {C : MobiusHeisenberg.Heisenberg.Group}
    (h : ∀ t, φ t * B (t + (α : UnitAddCircle)) = B t * C)
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (m : ℕ) (t : UnitAddCircle) (y : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    F ((MobiusHeisenberg.Heisenberg.Skew.skew_product φ α)^[m] (t, y)) =
      transferred_observable B F (t + m • (α : UnitAddCircle), y.rmul (B t * C ^ m)) := by
  rw [Construction.iter_skew]
  simp only [transferred_observable]
  congr 2
  have hh := Construction.coc_prod_mul_b h m t
  have hconvert : (B t * C ^ m) * (B (t + m • (α : UnitAddCircle)))⁻¹ =
      cocycle_product φ α m t := by
    calc
      _ = (cocycle_product φ α m t * B (t + m • (α : UnitAddCircle))) *
          (B (t + m • (α : UnitAddCircle)))⁻¹ := by rw [hh]
      _ = cocycle_product φ α m t := by rw [mul_assoc, mul_inv_cancel, mul_one]
  exact (congrArg (fun g => y.rmul g) hconvert.symm).trans
    (Construction.rmul_mul y (B t * C ^ m)
      (B (t + m • (α : UnitAddCircle)))⁻¹)

end Heisenberg.Fourier

end MobiusHeisenberg

end

section

open scoped Real

open Complex Filter Topology

noncomputable section

namespace MobiusHeisenberg.Heisenberg.Fourier

variable {a : UnitAddCircle → ℝ}

local notation "𝔠" => fun (a : UnitAddCircle → ℝ) (k : ℤ) => fourierCoeff (fun t => (a t : ℂ)) k

section decay

variable {C c β : ℝ}

/-- Stretched-exponential Fourier decay permits termwise differentiation and yields a smooth periodic lift. -/
theorem cont_diff_of_stretched_exponential_decay (ha : Continuous a) (hc : 0 < c) (hβ : 0 < β)
    (hdec : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤ C * Real.exp (-c * |(k : ℝ)| ^ β)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => a (s : UnitAddCircle)) := by
  let F : C(UnitAddCircle, ℂ) := ⟨fun t => (a t : ℂ), Complex.continuous_ofReal.comp ha⟩
  have hs := Construction.Fourier.summable_coefficient_of_decay hc hβ hdec
  have hseries := Construction.Fourier.cont_diff_series_of_decay hc hβ hdec
  have hsum := hasSum_fourier_series_of_summable (f := F) hs
  have hpt (s : ℝ) : (∑' k : ℤ,
      fourierCoeff (fun t => (a t : ℂ)) k * fourier k (s : UnitAddCircle)) =
        (a (s : UnitAddCircle) : ℂ) := by
    have hh := (ContinuousMap.evalCLM ℂ (s : UnitAddCircle)).hasSum hsum
    simpa [F, smul_eq_mul, fourier_coe_apply] using hh.tsum_eq
  have heq : (fun s : ℝ => a (s : UnitAddCircle)) =
      fun s : ℝ => (∑' k : ℤ,
        fourierCoeff (fun t => (a t : ℂ)) k * fourier k (s : UnitAddCircle)).re := by
    ext s
    rw [hpt]
    simp
  rw [heq]
  exact Complex.reCLM.contDiff.comp hseries

end decay

end MobiusHeisenberg.Heisenberg.Fourier

end

end

section

open scoped NNReal

open scoped MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg

namespace Heisenberg.Fourier

open Fourier

/-- Lemma 5 under the Fourier-decay hypothesis of Corollary 7, with an orbit error of order `N² exp(-cK^β)`. -/
theorem reduction_with_transfer_of_fourier_decay {a b c : UnitAddCircle → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) {C₀ c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hda : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdb : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (hdc : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β)) :
    ∃ C : ℝ≥0,
      (∀ (K : ℕ) (α : ℝ) (n : ℕ), (GenContFract.of α).dens n ≤ 2 * (K : ℝ) →
        2 * (K : ℝ) < (GenContFract.of α).dens (n + 1) →
        ∃ (B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (CK : MobiusHeisenberg.Heisenberg.Group),
          IsFiniteFourierTrigonometricPolynomial (fun t => (B t).x) ∧ IsFiniteFourierTrigonometricPolynomial (fun t => (B t).y) ∧
          IsFiniteFourierTrigonometricPolynomial (fun t => (B t).z) ∧
          (∀ t : UnitAddCircle,
            MobiusHeisenberg.Heisenberg.Cocycle.of_components (truncation K a) (truncation K b) (truncation K c) t *
              B (t + (α : UnitAddCircle)) = B t * CK) ∧
          ∀ (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ),
            (∀ (R : ℝ), (∀ p, ‖F p‖ ≤ R) →
              ∀ p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold, ‖F (p.1, p.2.rmul (B p.1)⁻¹)‖ ≤ R) ∧
            ∀ L : ℝ≥0, LipschitzWith L F →
              LipschitzWith (C * Real.toNNReal ((GenContFract.of α).dens (n + 1)) ^ 2 * L)
                (fun p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold => F (p.1, p.2.rmul (B p.1)⁻¹))) ∧
      (∀ (K N : ℕ) (α : ℝ) (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L : ℝ≥0), LipschitzWith L F →
        ∀ m : ℕ, m ≤ 3 * N → ∀ x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold,
          ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
              F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components (truncation K a) (truncation K b) (truncation K c))
                α)^[m] x)‖
            ≤ L * (C * (N : ℝ) ^ 2 * Real.exp (-(c₀ / 2) * (K : ℝ) ^ β))) := by
  let W := ∑' k : ℤ, Construction.Fourier.decay_weight 1 C₀ c₀ β k
  let CT := Real.toNNReal (1 + 2 + 12 * Real.pi) * Real.toNNReal (1 + W) ^ 4
  let CO := Real.toNNReal (Construction.Orbit.orbit_constant C₀ c₀ β)
  let Cmax : ℝ≥0 := max CT CO
  refine ⟨Cmax, ?_, ?_⟩
  · intro K α n h1 h2
    obtain ⟨B, CK, hx, hy, hz, hcoc, hf⟩ := Construction.Assembly.transfer_model hc₀ hβ hda hdb hdc K α n h1 h2
    refine ⟨B, CK, hx, hy, hz, hcoc, ?_⟩
    intro F
    constructor
    · exact (hf F).1
    · intro L hLip
      have hh := (hf F).2 L hLip
      apply LipschitzWith.of_dist_le_mul
      intro p q
      apply (hh.dist_le_mul p q).trans
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      have hm : CT ≤ Cmax := le_max_left _ _
      gcongr
  · intro K N α F L hLip m hm x
    have ho := Construction.Orbit.orbit_error K N α ha hb hc hc₀ hβ hda hdb hdc F L hLip m hm x
    have hCO : Construction.Orbit.orbit_constant C₀ c₀ β ≤ (Cmax : ℝ) := by
      have hh : (CO : ℝ) ≤ (Cmax : ℝ) := by
        exact_mod_cast (le_max_right CT CO)
      rw [← Real.coe_toNNReal _ (Construction.Orbit.orbit_constant_nonneg C₀ c₀ β)]
      simpa only [CO] using hh
    change ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
        F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components (truncation K a) (truncation K b) (truncation K c)) α)^[m] x)‖ ≤
      (L : ℝ) * ((Cmax : ℝ) * (N : ℝ) ^ 2 * Real.exp (-(c₀ / 2) * (K : ℝ) ^ β))
    calc
      _ ≤ (L : ℝ) * (Construction.Orbit.orbit_constant C₀ c₀ β * (N : ℝ) ^ 2 *
          Real.exp (-(c₀ / 2) * (K : ℝ) ^ β)) := ho
      _ ≤ _ := by gcongr

/-- Lemma 5 for analytic entries, using exponential coefficient decay. -/
theorem reduction_with_transfer_of_analytic (a b c : UnitAddCircle → ℝ)
    (ha : AnalyticOnNhd ℝ (fun t : ℝ => a t) Set.univ)
    (hb : AnalyticOnNhd ℝ (fun t : ℝ => b t) Set.univ)
    (hc : AnalyticOnNhd ℝ (fun t : ℝ => c t) Set.univ) :
    ∃ C : ℝ≥0, ∃ c₁ : ℝ, 0 < c₁ ∧
      (∀ (K : ℕ) (α : ℝ) (n : ℕ), (GenContFract.of α).dens n ≤ 2 * (K : ℝ) →
        2 * (K : ℝ) < (GenContFract.of α).dens (n + 1) →
        ∃ (B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (CK : MobiusHeisenberg.Heisenberg.Group),
          IsFiniteFourierTrigonometricPolynomial (fun t => (B t).x) ∧ IsFiniteFourierTrigonometricPolynomial (fun t => (B t).y) ∧
          IsFiniteFourierTrigonometricPolynomial (fun t => (B t).z) ∧
          (∀ t : UnitAddCircle,
            MobiusHeisenberg.Heisenberg.Cocycle.of_components (truncation K a) (truncation K b) (truncation K c) t *
              B (t + (α : UnitAddCircle)) = B t * CK) ∧
          ∀ (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ),
            (∀ (R : ℝ), (∀ p, ‖F p‖ ≤ R) →
              ∀ p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold, ‖F (p.1, p.2.rmul (B p.1)⁻¹)‖ ≤ R) ∧
            ∀ L : ℝ≥0, LipschitzWith L F →
              LipschitzWith (C * Real.toNNReal ((GenContFract.of α).dens (n + 1)) ^ 2 * L)
                (fun p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold => F (p.1, p.2.rmul (B p.1)⁻¹))) ∧
      (∀ (K N : ℕ) (α : ℝ) (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L : ℝ≥0), LipschitzWith L F →
        ∀ m : ℕ, m ≤ 3 * N → ∀ x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold,
          ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
              F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components (truncation K a) (truncation K b) (truncation K c))
                α)^[m] x)‖
            ≤ L * (C * (N : ℝ) ^ 2 * Real.exp (-c₁ * K))) := by
  have haA : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t :=
    fun t => ha t (Set.mem_univ t)
  have hbA : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t :=
    fun t => hb t (Set.mem_univ t)
  have hcA : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t :=
    fun t => hc t (Set.mem_univ t)
  obtain ⟨Ca, ca, hCa, hca, hda⟩ := Decay.exists_fourier_coefficient_decay_rpow_one haA
  obtain ⟨Cb, cb, hCb, hcb, hdb⟩ := Decay.exists_fourier_coefficient_decay_rpow_one hbA
  obtain ⟨Cc, cc, hCc, hcc, hdc⟩ := Decay.exists_fourier_coefficient_decay_rpow_one hcA
  let A := max Ca (max Cb Cc)
  let c' := min ca (min cb cc)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact hCa.le.trans (le_max_left _ _)
  have hc' : 0 < c' := by
    dsimp [c']
    exact lt_min hca (lt_min hcb hcc)
  have hCaA : Ca ≤ A := le_max_left _ _
  have hCbA : Cb ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hCcA : Cc ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hcaca : c' ≤ ca := min_le_left _ _
  have hcbcb : c' ≤ cb := (min_le_right _ _).trans (min_le_left _ _)
  have hcccc : c' ≤ cc := (min_le_right _ _).trans (min_le_right _ _)
  have hda' : ∀ k : ℤ, ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      A * Real.exp (-c' * |(k : ℝ)| ^ (1 : ℝ)) := by
    intro k
    apply (hda k).trans
    apply mul_le_mul hCaA _ (Real.exp_pos _).le hA
    apply Real.exp_le_exp.mpr
    have hh : |(k : ℝ)| ^ (1 : ℝ) = |(k : ℝ)| := Real.rpow_one _
    rw [hh]
    nlinarith [abs_nonneg (k : ℝ)]
  have hdb' : ∀ k : ℤ, ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      A * Real.exp (-c' * |(k : ℝ)| ^ (1 : ℝ)) := by
    intro k
    apply (hdb k).trans
    apply mul_le_mul hCbA _ (Real.exp_pos _).le hA
    apply Real.exp_le_exp.mpr
    have hh : |(k : ℝ)| ^ (1 : ℝ) = |(k : ℝ)| := Real.rpow_one _
    rw [hh]
    nlinarith [abs_nonneg (k : ℝ)]
  have hdc' : ∀ k : ℤ, ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      A * Real.exp (-c' * |(k : ℝ)| ^ (1 : ℝ)) := by
    intro k
    apply (hdc k).trans
    apply mul_le_mul hCcA _ (Real.exp_pos _).le hA
    apply Real.exp_le_exp.mpr
    have hh : |(k : ℝ)| ^ (1 : ℝ) = |(k : ℝ)| := Real.rpow_one _
    rw [hh]
    nlinarith [abs_nonneg (k : ℝ)]
  have hac := Decay.continuous_of_analytic_at haA
  have hbc := Decay.continuous_of_analytic_at hbA
  have hcc := Decay.continuous_of_analytic_at hcA
  obtain ⟨C', hpart, horbit⟩ := reduction_with_transfer_of_fourier_decay hac hbc hcc hc' zero_lt_one hda' hdb' hdc'
  refine ⟨C', c' / 2, by positivity, hpart, ?_⟩
  intro K N α F L hLip m hm x
  simpa only [Real.rpow_one] using horbit K N α F L hLip m hm x

end Heisenberg.Fourier

end MobiusHeisenberg

end
