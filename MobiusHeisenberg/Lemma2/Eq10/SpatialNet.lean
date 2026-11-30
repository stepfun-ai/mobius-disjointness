import MobiusHeisenberg.Lemma2.Eq10.MomentNet

open Finset Filter

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

/-- The real-valued distance associated with a pseudo-extended metric space. -/
noncomputable def e_dist {X : Type*} [PseudoEMetricSpace X] (x y : X) : ℝ :=
  (edist x y).toReal

lemma e_dist_nonneg {X : Type*} [PseudoEMetricSpace X] (x y : X) : 0 ≤ e_dist x y :=
  ENNReal.toReal_nonneg

lemma of_real_e_dist {X : Type*} [PseudoEMetricSpace X] (x y : X)
    (hne : edist x y ≠ ⊤) : ENNReal.ofReal (e_dist x y) = edist x y :=
  ENNReal.ofReal_toReal hne

lemma e_dist_le_of_edist_le_of_real {X : Type*} [PseudoEMetricSpace X] {x y : X} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : edist x y ≤ ENNReal.ofReal δ) : e_dist x y ≤ δ := by
  dsimp [e_dist]
  calc
    (edist x y).toReal ≤ (ENNReal.ofReal δ).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = δ := ENNReal.toReal_ofReal hδ

lemma norm_sub_le_mul_e_dist {X : Type*} [PseudoEMetricSpace X] {F : X → ℂ} {KF : ℝ≥0}
    (hF : LipschitzWith KF F) (x y : X) (hne : edist x y ≠ ⊤) :
    ‖F x - F y‖ ≤ (KF : ℝ) * e_dist x y := by
  have h := hF.edist_le_mul x y
  rw [edist_dist, Complex.dist_eq] at h
  have hnonneg : 0 ≤ (KF : ℝ) * e_dist x y := mul_nonneg KF.coe_nonneg (e_dist_nonneg x y)
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  rw [ENNReal.ofReal_mul KF.coe_nonneg, of_real_e_dist x y hne]
  simpa only [ENNReal.ofReal_coe_nnreal] using h

lemma rpow_div_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℝ) :
    (a / b) ^ (-m) = b ^ m * a ^ (-m) := by
  rw [Real.rpow_neg (div_nonneg ha hb), Real.div_rpow ha hb, inv_div,
    div_eq_mul_inv, Real.rpow_neg ha]

section SpatialNet

variable {X : Type*} [PseudoEMetricSpace X] {ι : Type*}

/-- A polynomial spatial net with mesh chosen so that all length-`dL` patterns are `η/4`-close. -/
lemma poly_net {CX m : ℝ} (hCX : 0 ≤ CX) (hm : 0 ≤ m) (hX : MobiusHeisenberg.PeriodicModel.has_poly_cover X CX m)
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s) (hS : MobiusHeisenberg.PeriodicModel.poly_lip S K s)
    {F : X → ℂ} {KF : ℝ≥0} (hF : LipschitzWith KF F)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {d L : ℕ} (hdL : 1 ≤ d * L) :
    ∃ T : Finset X,
      (T.card : ℝ) ≤ (CX * (4 * ((KF : ℝ) + 1) * ((K : ℝ) + 1) * (2 : ℝ) ^ s) ^ m) *
        η ^ (-m) * ((d * L : ℕ) : ℝ) ^ (s * m) ∧
      ∀ (α : ι) (x : X), ∃ y ∈ T, ∀ (j : ℕ), j ≤ d * L →
        ‖F ((S α)^[j] x) - F ((S α)^[j] y)‖ ≤ η / 4 := by
  classical
  let t : ℝ := ((d * L : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; exact_mod_cast (by omega : 0 < d * L)
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast hdL
  let Cδ : ℝ := 4 * ((KF : ℝ) + 1) * ((K : ℝ) + 1) * (2 : ℝ) ^ s
  have hCδ : 0 < Cδ := by dsimp [Cδ]; positivity
  have hCδ1 : 1 ≤ Cδ := by
    dsimp [Cδ]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := by
      simpa using Real.rpow_le_rpow (by norm_num) (by norm_num : (1 : ℝ) ≤ 2) hs
    have hK : (1 : ℝ) ≤ (KF : ℝ) + 1 := by linarith [KF.coe_nonneg]
    have hKK : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [K.coe_nonneg]
    have hKF0 : (0 : ℝ) ≤ (KF : ℝ) + 1 := by positivity
    have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    have hAB : (1 : ℝ) ≤ ((KF : ℝ) + 1) * ((K : ℝ) + 1) := by
      simpa only [one_mul] using mul_le_mul hK hKK zero_le_one hKF0
    have h4 : (4 : ℝ) ≤ 4 * (((KF : ℝ) + 1) * ((K : ℝ) + 1)) := by nlinarith
    have h4C := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
    nlinarith
  have hts : 1 ≤ t ^ s := by
    simpa using Real.rpow_le_rpow zero_le_one ht1 hs
  let δ : ℝ := η / (Cδ * t ^ s)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD1 : 1 ≤ Cδ * t ^ s := by
    have hts0 : 0 ≤ t ^ s := Real.rpow_nonneg ht.le s
    nlinarith
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr (hη1.trans hD1)
  obtain ⟨T, hTcard, hTcover⟩ := hX δ hδ hδ1
  refine ⟨T, ?_, ?_⟩
  · have hδpow : δ ^ (-m) = Cδ ^ m * η ^ (-m) * t ^ (s * m) := by
      dsimp [δ]
      rw [rpow_div_neg hη.le (mul_nonneg hCδ.le (Real.rpow_nonneg ht.le s))]
      rw [Real.mul_rpow hCδ.le (Real.rpow_nonneg ht.le s), ← Real.rpow_mul ht.le]
      ring
    rw [hδpow] at hTcard
    nlinarith [hTcard]
  · intro α x
    obtain ⟨y, hyT, hxy⟩ := hTcover x
    refine ⟨y, hyT, ?_⟩
    have hdist : e_dist x y ≤ δ := e_dist_le_of_edist_le_of_real hδ.le hxy
    have hxy_ne : edist x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
    intro j hj
    have hiter : e_dist ((S α)^[j] x) ((S α)^[j] y) ≤
        (K : ℝ) * (1 + (j : ℝ)) ^ s * e_dist x y := by
      have he := (hS α j).edist_le_mul x y
      have hcoef : (0 : ℝ) ≤ (K : ℝ) * (1 + (j : ℝ)) ^ s * e_dist x y :=
        mul_nonneg (mul_nonneg K.coe_nonneg (Real.rpow_nonneg (by positivity) s)) (e_dist_nonneg x y)
      have hout_ne : edist ((S α)^[j] x) ((S α)^[j] y) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hxy_ne) he
      apply (ENNReal.ofReal_le_ofReal_iff hcoef).mp
      rw [ENNReal.ofReal_mul (by positivity), of_real_e_dist _ _ hout_ne,
        of_real_e_dist x y hxy_ne]
      have hcoe : (((K * (1 + (j : ℝ≥0)) ^ s : ℝ≥0) : ℝ)) =
          (K : ℝ) * (1 + (j : ℝ)) ^ s := by
        simp [NNReal.coe_mul, NNReal.coe_rpow]
      rw [← hcoe]
      simpa only [ENNReal.ofReal_coe_nnreal] using he
    have hjreal : (j : ℝ) ≤ t := by dsimp [t]; exact_mod_cast hj
    have hcoef : (K : ℝ) * (1 + (j : ℝ)) ^ s ≤ (K : ℝ) * (2 * t) ^ s := by
      gcongr
      linarith
    have hstep : (K : ℝ) * (1 + (j : ℝ)) ^ s * e_dist x y ≤ η / (4 * ((KF : ℝ) + 1)) := by
      calc
        _ ≤ ((K : ℝ) * (2 * t) ^ s) * δ :=
          mul_le_mul hcoef hdist (e_dist_nonneg x y) (by positivity)
        _ = (K : ℝ) * (2 : ℝ) ^ s * t ^ s * (η / (Cδ * t ^ s)) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
          dsimp [δ]
          ring
        _ = (K : ℝ) * (2 : ℝ) ^ s * η / Cδ := by
          field_simp
        _ ≤ η / (4 * ((KF : ℝ) + 1)) := by
          have hK : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
          have hpos : 0 ≤ (2 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) s
          dsimp [Cδ]
          apply (div_le_iff₀ hCδ).mpr
          have hright : 0 ≤ η / (4 * ((KF : ℝ) + 1)) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hK (mul_nonneg hη.le hpos)
          have hKF : (KF : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          nlinarith
    calc
      _ ≤ (KF : ℝ) * e_dist ((S α)^[j] x) ((S α)^[j] y) :=
        norm_sub_le_mul_e_dist hF _ _
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hxy_ne)
            ((hS α j).edist_le_mul x y))
      _ ≤ (KF : ℝ) * ((K : ℝ) * (1 + (j : ℝ)) ^ s * e_dist x y) :=
        mul_le_mul_of_nonneg_left hiter KF.coe_nonneg
      _ ≤ (KF : ℝ) * (η / (4 * ((KF : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hstep KF.coe_nonneg
      _ ≤ η / 4 := by
        have hle : (KF : ℝ) / ((KF : ℝ) + 1) ≤ 1 := by
          apply (div_le_one (by positivity : (0 : ℝ) < (KF : ℝ) + 1)).mpr
          linarith
        calc
          (KF : ℝ) * (η / (4 * ((KF : ℝ) + 1))) =
              (η / 4) * ((KF : ℝ) / ((KF : ℝ) + 1)) := by
            field_simp
          _ ≤ η / 4 := mul_le_of_le_one_right (by positivity) hle

end SpatialNet

end MobiusHeisenberg.PeriodicModel.LargeConductor
