import Mathlib
import MobiusHeisenberg.Theorem1.Proof.DyadicMain
import MobiusHeisenberg.Theorem1.Proof.Prefix
import MobiusHeisenberg.Theorem1.Proof.Approx

open scoped NNReal ArithmeticFunction.Moebius Topology
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset Filter

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma corollary_7_bound
    (hL2 : MobiusHeisenberg.Heisenberg.Skew.lemma2_heis) (h3₂ : MobiusHeisenberg.Heisenberg.Skew.lemma3_ytt) (h4 : MobiusHeisenberg.Heisenberg.Skew.lemma4_ytt)
    (a b c : UnitAddCircle → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (β c₀ C₀ : ℝ) (hβ : 0 < β) (hc₀ : 0 < c₀)
    (hdecay : ∀ k : ℤ,
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  intro ε hε
  let Fcm : C(UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold, ℂ) := ⟨F, hF⟩
  let R : ℝ := ‖Fcm‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hFR : ∀ p, ‖F p‖ ≤ R := by
    intro p
    have hp := Fcm.norm_coe_le_norm p
    change ‖F p‖ ≤ ‖Fcm‖ at hp
    dsimp [R]
    linarith
  let η : ℝ := ε / (4 * R)
  have hη : 0 < η := by dsimp [η]; positivity
  let f0 : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ := fun p => (R : ℂ)⁻¹ * F p
  have hf0c : Continuous f0 := hF.const_mul _
  have hf0 : ∀ p, ‖f0 p‖ ≤ 1 := by
    intro p
    dsimp [f0]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    calc
      R⁻¹ * ‖F p‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hFR p) (by positivity)
      _ = 1 := by field_simp
  obtain ⟨G, K, hGc, hGlip, hGapprox⟩ := exists_lipschitz_approx f0 hf0c η hη
  let B : ℝ := 1 + η
  have hB : 0 < B := by dsimp [B]; positivity
  have hGB : ∀ p, ‖G p‖ ≤ B := by
    intro p
    have h1 : ‖f0 p - G p‖ ≤ η := by
      simpa only [norm_sub_rev] using (hGapprox p).le
    have h2 := hf0 p
    have heq : G p = f0 p - (f0 p - G p) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by dsimp [B]; linarith)
  let H : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ := fun p => (B : ℂ)⁻¹ * G p
  let K2 : ℝ≥0 := ⟨(K : ℝ) / B, by positivity⟩
  have hHlip : LipschitzWith K2 H := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have hh := hGlip.dist_le_mul p q
    calc
      dist (H p) (H q) = B⁻¹ * dist (G p) (G q) := by
        simp only [H, dist_eq_norm]
        rw [show (B : ℂ)⁻¹ * G p - (B : ℂ)⁻¹ * G q =
          (B : ℂ)⁻¹ * (G p - G q) by ring, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
      _ ≤ B⁻¹ * ((K : ℝ) * dist p q) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (K2 : ℝ) * dist p q := by
        change B⁻¹ * ((K : ℝ) * dist p q) = ((K : ℝ) / B) * dist p q
        ring
  have hHbound : ∀ p, ‖H p‖ ≤ 1 := by
    intro p
    dsimp [H]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    calc
      B⁻¹ * ‖G p‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hGB p) (by positivity)
      _ = 1 := by field_simp
  have hdiff : ∀ p, ‖F p - (R : ℂ) * H p‖ ≤ 2 * R * η := by
    intro p
    have hscale : ‖G p - H p‖ ≤ η := by
      change ‖G p - (B : ℂ)⁻¹ * G p‖ ≤ η
      rw [show G p - (B : ℂ)⁻¹ * G p = (1 - (B : ℂ)⁻¹) * G p by ring,
        norm_mul]
      have habs : ‖(1 : ℂ) - (B : ℂ)⁻¹‖ = 1 - B⁻¹ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
            have hh : B⁻¹ ≤ 1 := (inv_le_one₀ hB).mpr (by dsimp [B]; linarith)
            linarith)]
      rw [habs]
      calc
        (1 - B⁻¹) * ‖G p‖ ≤ (1 - B⁻¹) * B :=
          mul_le_mul_of_nonneg_left (hGB p) (by
            have : B⁻¹ ≤ 1 := (inv_le_one₀ hB).mpr (by dsimp [B]; linarith)
            linarith)
        _ = η := by dsimp [B]; field_simp; ring
    have hf0H : ‖f0 p - H p‖ ≤ 2 * η := by
      calc
        ‖f0 p - H p‖ ≤ ‖f0 p - G p‖ + ‖G p - H p‖ := by
          have hh := norm_add_le (f0 p - G p) (G p - H p)
          convert hh using 1 ; congr 1 ; abel
        _ ≤ η + η := add_le_add (by simpa only [norm_sub_rev] using (hGapprox p).le) hscale
        _ = 2 * η := by ring
    have hEq : F p - (R : ℂ) * H p = (R : ℂ) * (f0 p - H p) := by
      dsimp [f0]
      field_simp [hR.ne']
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    calc
      R * ‖f0 p - H p‖ ≤ R * (2 * η) := mul_le_mul_of_nonneg_left hf0H hR.le
      _ = 2 * R * η := by ring
  let X := UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold
  let seq : (ℝ × X) → ℕ → ℂ := fun ix m =>
    ((μ m : ℤ) : ℂ) * H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) ix.1)^[m] ix.2)
  have hseq : ∀ ix m, ‖seq ix m‖ ≤ 1 := by
    intro ix m
    dsimp [seq]
    rw [norm_mul]
    calc
      ‖((μ m : ℤ) : ℂ)‖ * ‖H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) ix.1)^[m] ix.2)‖ ≤ 1 * 1 :=
        mul_le_mul (norm_moebius_complex_le_one m) (hHbound _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hpref := exists_prefix_bound_of_dyadic seq hseq (by
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := eventually_dyadic_of_lipschitz_decay hL2 h3₂ h4 ha hb hc hc₀ hβ
      hdecay H K2 hHlip hHbound δ hδ
    exact ⟨N₀, fun ix N hN => hN₀ N hN ix.1 ix.2⟩)
  obtain ⟨N₀, hN₀⟩ := hpref (ε / (2 * R)) (by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro N hN α x
  have hN0' : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  let ix : ℝ × X := (α, x)
  have hp := hN₀ ix N hN0' hN1
  change ‖(1 / (N : ℂ)) * ∑ m ∈ Icc 1 N,
    ((μ m : ℤ) : ℂ) * H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε / (2 * R) at hp
  let SF : ℂ := ∑ m ∈ Icc 1 N, ((μ m : ℤ) : ℂ) *
    F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)
  let SH : ℂ := ∑ m ∈ Icc 1 N, ((μ m : ℤ) : ℂ) *
    H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)
  let SD : ℂ := ∑ m ∈ Icc 1 N, ((μ m : ℤ) : ℂ) *
    (F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
      (R : ℂ) * H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x))
  have hsplit : SF = (R : ℂ) * SH + SD := by
    dsimp [SF, SH, SD]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hSDnorm : ‖SD‖ ≤ (N : ℝ) * (2 * R * η) := by
    calc
      ‖SD‖ ≤ ∑ m ∈ Icc 1 N,
          ‖((μ m : ℤ) : ℂ) * (F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
            (R : ℂ) * H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 N, 2 * R * η := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul]
        calc
          ‖((μ m : ℤ) : ℂ)‖ * ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
              (R : ℂ) * H ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ 1 * (2 * R * η) :=
            mul_le_mul (norm_moebius_complex_le_one m) (hdiff _) (norm_nonneg _) zero_le_one
          _ = 2 * R * η := one_mul _
      _ = (N : ℝ) * (2 * R * η) := by simp
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSDscaled : ‖(1 / (N : ℂ)) * SD‖ ≤ ε / 2 := by
    rw [norm_mul, norm_div, norm_one, norm_natCast]
    calc
      1 / (N : ℝ) * ‖SD‖ ≤ 1 / (N : ℝ) * ((N : ℝ) * (2 * R * η)) :=
        mul_le_mul_of_nonneg_left hSDnorm (by positivity)
      _ = 2 * R * η := by field_simp
      _ = ε / 2 := by dsimp [η]; field_simp; ring
  have hSHscaled : ‖(R : ℂ) * ((1 / (N : ℂ)) * SH)‖ ≤ ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    calc
      R * ‖(1 / (N : ℂ)) * SH‖ ≤ R * (ε / (2 * R)) :=
        mul_le_mul_of_nonneg_left hp hR.le
      _ = ε / 2 := by field_simp
  have heq : (1 / (N : ℂ)) * SF =
      (R : ℂ) * ((1 / (N : ℂ)) * SH) + (1 / (N : ℂ)) * SD := by
    rw [hsplit]
    ring
  change ‖(1 / (N : ℂ)) * SF‖ ≤ ε
  rw [heq]
  calc
    ‖(R : ℂ) * ((1 / (N : ℂ)) * SH) + (1 / (N : ℂ)) * SD‖ ≤
        ‖(R : ℂ) * ((1 / (N : ℂ)) * SH)‖ + ‖(1 / (N : ℂ)) * SD‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hSHscaled hSDscaled
    _ = ε := by ring

lemma theorem_1_bound
    (hL2 : MobiusHeisenberg.Heisenberg.Skew.lemma2_heis) (h3₂ : MobiusHeisenberg.Heisenberg.Skew.lemma3_ytt) (h4 : MobiusHeisenberg.Heisenberg.Skew.lemma4_ytt)
    (a b c : UnitAddCircle → ℝ)
    (ha : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => a (s : UnitAddCircle)) t)
    (hb : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => b (s : UnitAddCircle)) t)
    (hc : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => c (s : UnitAddCircle)) t)
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (hF : Continuous F) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Icc 1 N,
        ((μ m : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  obtain ⟨Ca, ca, hCa, hca, hda⟩ := MobiusHeisenberg.Heisenberg.Fourier.Decay.exists_fourier_coefficient_decay_rpow_one ha
  obtain ⟨Cb, cb, hCb, hcb, hdb⟩ := MobiusHeisenberg.Heisenberg.Fourier.Decay.exists_fourier_coefficient_decay_rpow_one hb
  obtain ⟨Cc, cc, hCc, hcc, hdc⟩ := MobiusHeisenberg.Heisenberg.Fourier.Decay.exists_fourier_coefficient_decay_rpow_one hc
  let C : ℝ := Ca + Cb + Cc
  let cdec : ℝ := min ca (min cb cc)
  have hC : 0 < C := by dsimp [C]; positivity
  have hcpos : 0 < cdec := by dsimp [cdec]; positivity
  have hda' (k : ℤ) : ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C * Real.exp (-cdec * |(k : ℝ)|) := by
    have hx : 0 ≤ |(k : ℝ)| := abs_nonneg _
    have hci : cdec ≤ ca := min_le_left _ _
    have hexp : Real.exp (-ca * |(k : ℝ)|) ≤ Real.exp (-cdec * |(k : ℝ)|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤ Ca * Real.exp (-ca * |(k : ℝ)|) := by
        simpa using hda k
      _ ≤ C * Real.exp (-cdec * |(k : ℝ)|) := by
        apply mul_le_mul _ hexp (Real.exp_nonneg _) (by positivity)
        dsimp [C]
        linarith
  have hdb' (k : ℤ) : ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C * Real.exp (-cdec * |(k : ℝ)|) := by
    have hx : 0 ≤ |(k : ℝ)| := abs_nonneg _
    have hci : cdec ≤ cb := (min_le_right _ _).trans (min_le_left _ _)
    have hexp : Real.exp (-cb * |(k : ℝ)|) ≤ Real.exp (-cdec * |(k : ℝ)|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤ Cb * Real.exp (-cb * |(k : ℝ)|) := by
        simpa using hdb k
      _ ≤ C * Real.exp (-cdec * |(k : ℝ)|) := by
        apply mul_le_mul _ hexp (Real.exp_nonneg _) (by positivity)
        dsimp [C]
        linarith
  have hdc' (k : ℤ) : ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C * Real.exp (-cdec * |(k : ℝ)|) := by
    have hx : 0 ≤ |(k : ℝ)| := abs_nonneg _
    have hci : cdec ≤ cc := (min_le_right _ _).trans (min_le_right _ _)
    have hexp : Real.exp (-cc * |(k : ℝ)|) ≤ Real.exp (-cdec * |(k : ℝ)|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ Cc * Real.exp (-cc * |(k : ℝ)|) := by
        simpa using hdc k
      _ ≤ C * Real.exp (-cdec * |(k : ℝ)|) := by
        apply mul_le_mul _ hexp (Real.exp_nonneg _) (by positivity)
        dsimp [C]
        linarith
  have hdecay (k : ℤ) :
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ (3 * C) * Real.exp (-cdec * |(k : ℝ)| ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
    calc
      _ ≤ C * Real.exp (-cdec * |(k : ℝ)|) + C * Real.exp (-cdec * |(k : ℝ)|) +
          C * Real.exp (-cdec * |(k : ℝ)|) := add_le_add (add_le_add (hda' k) (hdb' k)) (hdc' k)
      _ = (3 * C) * Real.exp (-cdec * |(k : ℝ)|) := by ring
  exact corollary_7_bound hL2 h3₂ h4 a b c
    (MobiusHeisenberg.Heisenberg.Fourier.Decay.continuous_of_analytic_at ha) (MobiusHeisenberg.Heisenberg.Fourier.Decay.continuous_of_analytic_at hb)
    (MobiusHeisenberg.Heisenberg.Fourier.Decay.continuous_of_analytic_at hc) 1 cdec (3 * C) (by norm_num) hcpos hdecay F hF

end MobiusHeisenberg.Heisenberg.Skew.Assembly
