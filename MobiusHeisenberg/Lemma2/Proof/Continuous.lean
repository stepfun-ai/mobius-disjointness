import MobiusHeisenberg.Lemma2.Proof.Bound

open Finset Filter
open scoped NNReal ENNReal ArithmeticFunction.Moebius Manifold ContDiff Topology

namespace MobiusHeisenberg.PeriodicModel.Removal

lemma lipschitz_div_real {X : Type*} [PseudoEMetricSpace X] {G : X → ℂ}
    {K : ℝ≥0} (hG : LipschitzWith K G) {R : ℝ} (hR : 0 < R) :
    LipschitzWith (K / ⟨R, hR.le⟩) (fun x => G x / R) := by
  let Rn : ℝ≥0 := ⟨R, hR.le⟩
  intro x y
  have hd : dist (G x / R) (G y / R) ≤ R⁻¹ * dist (G x) (G y) := by
    rw [dist_eq_norm, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR, div_eq_mul_inv, mul_comm]
  calc
    edist (G x / R) (G y / R) = ENNReal.ofReal (dist (G x / R) (G y / R)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (R⁻¹ * dist (G x) (G y)) := ENNReal.ofReal_le_ofReal hd
    _ = ((Rn⁻¹ : ℝ≥0) : ℝ≥0∞) * edist (G x) (G y) := by
      rw [edist_dist, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
      congr 1
      have hRn : Rn ≠ 0 := by
        rw [← NNReal.coe_ne_zero]
        change (R : ℝ) ≠ 0
        exact ne_of_gt hR
      rw [ENNReal.coe_inv hRn]
      have hcoe : ((Rn : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal R :=
        ENNReal.coe_nnreal_eq Rn
      rw [hcoe]
      exact ENNReal.ofReal_inv_of_pos hR
    _ ≤ ((Rn⁻¹ : ℝ≥0) : ℝ≥0∞) * ((K : ℝ≥0∞) * edist x y) :=
      mul_le_mul_of_nonneg_left (hG x y) (by positivity)
    _ = ((Rn⁻¹ * K : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring
    _ = ((K / Rn : ℝ≥0) : ℝ≥0∞) * edist x y := by
      congr 2
      rw [div_eq_mul_inv, mul_comm]

lemma continuous_correlation_of_s_wmu [Fact MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound] {X : Type*} [EMetricSpace X] [CompactSpace X]
    {ι : Type*} (hM : MobiusHeisenberg.PeriodicModel.moment_bound)
    {CX m : ℝ} (hCX : 0 ≤ CX) (hm : 0 ≤ m)
    (hX : MobiusHeisenberg.PeriodicModel.has_poly_cover X CX m)
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s)
    (hS : MobiusHeisenberg.PeriodicModel.poly_lip S K s)
    (F : X → ℂ) (hF : Continuous F) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ (α : ι) (z : X),
      ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((S α)^[n] z)‖ ≤ ε := by
  classical
  intro ε hε
  obtain ⟨G₀, KG₀, M₀, hG₀, hG₀b, hFG₀⟩ :=
    (is_uniform_limit_of_lipschitz_of_continuous F hF) 1 zero_lt_one
  let B : ℝ := |M₀| + 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hFB : ∀ x, ‖F x‖ ≤ B := by
    intro x
    calc
      ‖F x‖ ≤ ‖F x - G₀ x‖ + ‖G₀ x‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M₀ := add_le_add (hFG₀ x) (hG₀b x)
      _ ≤ B := by dsimp [B]; linarith [le_abs_self M₀]
  have hFB' : Continuous (fun x => F x / B) := hF.div_const B
  have hεB : 0 < ε / (8 * B) := by positivity
  obtain ⟨G, KG, M, hG, hGb, hGapprox⟩ :=
    (is_uniform_limit_of_lipschitz_of_continuous (fun x => F x / B) hFB') (ε / (8 * B)) hεB
  have hFG : ∀ x, ‖F x - B * G x‖ ≤ ε / 8 := by
    intro x
    have heq : F x - B * G x = B * (F x / B - G x) := by
      field_simp [ne_of_gt hB]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    calc
      B * ‖F x / B - G x‖ ≤ B * (ε / (8 * B)) :=
        mul_le_mul_of_nonneg_left (hGapprox x) hB.le
      _ = ε / 8 := by field_simp
  let R : ℝ := |M| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hMR : M ≤ R := by dsimp [R]; linarith [le_abs_self M]
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg M]
  have hGone : ∀ x, ‖G x / R‖ ≤ 1 := by
    intro x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    calc
      ‖G x‖ / R ≤ M / R := div_le_div_of_nonneg_right (hGb x) hR.le
      _ ≤ 1 := (div_le_one hR).mpr hMR
  have hGlip : LipschitzWith (KG / ⟨R, hR.le⟩) (fun x => G x / R) :=
    lipschitz_div_real hG hR
  have hεR : 0 < ε / (2 * B * R) := by positivity
  obtain ⟨N₀, hN₀⟩ := lipschitz_correlation_of_s_wmu hM hCX hm hX hs hS hGlip hGone
    (ε / (2 * B * R)) hεR
  refine ⟨max N₀ 3, ?_⟩
  intro N hN q hq hqN θ hθ α z
  have hN1 : 1 ≤ N := by omega
  have hlip := hN₀ N (le_trans (le_max_left _ _) hN) q hq hqN θ hθ α z
  have herr := corr_sub_norm_le S hN1 hq θ hθ F (fun x => B * G x) (ε / 8) hFG α z
  have hsum : (∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * (G ((S α)^[n] z) / R)) =
      (R : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * G ((S α)^[n] z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    push_cast
    ring
  have hsumB : (∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * (B * G ((S α)^[n] z))) =
      (B : ℂ) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * G ((S α)^[n] z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hGcorr : ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
      (θ n : ℂ) * (B * G ((S α)^[n] z))‖ ≤ ε / 2 := by
    have heq : (1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
        (θ n : ℂ) * (B * G ((S α)^[n] z)) =
        ((B : ℂ) * (R : ℂ)) * ((1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * (G ((S α)^[n] z) / R)) := by
      rw [hsumB, hsum]
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hR)
      field_simp
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hB, abs_of_pos hR]
    calc
      (B * R) * _ ≤ (B * R) * (ε / (2 * B * R)) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = ε / 2 := by field_simp
  have hNpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) := by
    have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num : (1 / 10 : ℝ) ≤ 1))
  have hqN' : (q : ℝ) ≤ (N : ℝ) := hqN.trans hNpow
  have hfactor : 1 + (q : ℝ) / (3 * (N : ℝ)) ≤ 2 := by
    have hr : (q : ℝ) / (3 * (N : ℝ)) ≤ 1 := by
      apply (div_le_one (by positivity : (0 : ℝ) < 3 * (N : ℝ))).mpr
      nlinarith
    linarith
  calc
    _ ≤ ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * (B * G ((S α)^[n] z))‖ +
        ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((S α)^[n] z) -
          (1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * (B * G ((S α)^[n] z))‖ := by
      calc
        _ = ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
              (θ n : ℂ) * (B * G ((S α)^[n] z)) +
            ((1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
              (θ n : ℂ) * F ((S α)^[n] z) -
              (1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
              (θ n : ℂ) * (B * G ((S α)^[n] z)))‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + (1 + (q : ℝ) / (3 * (N : ℝ))) * (ε / 8) := add_le_add hGcorr herr
    _ ≤ ε := by nlinarith

end MobiusHeisenberg.PeriodicModel.Removal
