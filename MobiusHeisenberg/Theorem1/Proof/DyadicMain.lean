import Mathlib
import MobiusHeisenberg.Theorem1.Proof.Asymptotics
import MobiusHeisenberg.Theorem1.Proof.GlobalModel
import MobiusHeisenberg.Theorem1.Proof.WindowBound

open scoped NNReal ArithmeticFunction.Moebius Topology
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset Filter

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma eventually_dyadic_of_lipschitz_decay
    (hL2 : MobiusHeisenberg.Heisenberg.Skew.lemma2_heis) (h3₂ : MobiusHeisenberg.Heisenberg.Skew.lemma3_ytt) (h4 : MobiusHeisenberg.Heisenberg.Skew.lemma4_ytt)
    {a b c : UnitAddCircle → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    {C₀ c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β)
    (hdecay : ∀ k : ℤ,
      ‖fourierCoeff (fun t => (a t : ℂ)) k‖ + ‖fourierCoeff (fun t => (b t : ℂ)) k‖ +
        ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤ C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L : ℝ≥0) (hFL : LipschitzWith L F)
    (hF : ∀ p, ‖F p‖ ≤ 1) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : ℝ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖(1 / (N : ℂ)) * ∑ m ∈ Ioc N (2 * N),
        ((μ m : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ ε := by
  have hda (k : ℤ) : ‖fourierCoeff (fun t => (a t : ℂ)) k‖ ≤
      C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β) := by
    have hz1 := norm_nonneg (fourierCoeff (fun t => (b t : ℂ)) k)
    have hz2 := norm_nonneg (fourierCoeff (fun t => (c t : ℂ)) k)
    have hh := hdecay k
    linarith
  have hdb (k : ℤ) : ‖fourierCoeff (fun t => (b t : ℂ)) k‖ ≤
      C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β) := by
    have hz1 := norm_nonneg (fourierCoeff (fun t => (a t : ℂ)) k)
    have hz2 := norm_nonneg (fourierCoeff (fun t => (c t : ℂ)) k)
    have hh := hdecay k
    linarith
  have hdc (k : ℤ) : ‖fourierCoeff (fun t => (c t : ℂ)) k‖ ≤
      C₀ * Real.exp (-c₀ * |(k : ℝ)| ^ β) := by
    have hz1 := norm_nonneg (fourierCoeff (fun t => (a t : ℂ)) k)
    have hz2 := norm_nonneg (fourierCoeff (fun t => (b t : ℂ)) k)
    have hh := hdecay k
    linarith
  have ha1 : ContDiff ℝ 1 (fun t : ℝ => a (t : UnitAddCircle)) :=
    (MobiusHeisenberg.Heisenberg.Fourier.cont_diff_of_stretched_exponential_decay ha hc₀ hβ hda).of_le (by simp)
  have hb1 : ContDiff ℝ 1 (fun t : ℝ => b (t : UnitAddCircle)) :=
    (MobiusHeisenberg.Heisenberg.Fourier.cont_diff_of_stretched_exponential_decay hb hc₀ hβ hdb).of_le (by simp)
  have hc1 : ContDiff ℝ 1 (fun t : ℝ => c (t : UnitAddCircle)) :=
    (MobiusHeisenberg.Heisenberg.Fourier.cont_diff_of_stretched_exponential_decay hc hc₀ hβ hdc).of_le (by simp)
  have hL2p := hL2 a b c ha1 hb1 hc1
  obtain ⟨C5, h5trans, h5tail⟩ := MobiusHeisenberg.Heisenberg.Fourier.reduction_with_transfer_of_fourier_decay ha hb hc hc₀ hβ hda hdb hdc
  obtain ⟨C6, h6⟩ := exists_rational_observable ha1 hb1 hc1 F L hFL hF
  obtain ⟨D, hD, hbase⟩ := exists_observable_base_change ha1 hb1 hc1 F L hFL
  obtain ⟨C3, h3fun⟩ := h3₂
  intro ε hε
  let ds : ℝ := ε / (8 * (|C3| + 1))
  let p : ℝ := min (ds ^ 2) (1 / 4)
  have hds : 0 < ds := by dsimp [ds]; positivity
  have hp : 0 < p := lt_min (sq_pos_of_pos hds) (by norm_num)
  have hp_half : p < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hsqrt : Real.sqrt p ≤ ds := by
    apply (Real.sqrt_le_left hds.le).mpr
    exact min_le_left _ _
  have hCsqrt : C3 * Real.sqrt p ≤ ε / 8 := by
    calc
      C3 * Real.sqrt p ≤ |C3| * Real.sqrt p :=
        mul_le_mul_of_nonneg_right (le_abs_self C3) (Real.sqrt_nonneg _)
      _ ≤ |C3| * ds := mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
      _ = ε * |C3| / (8 * (|C3| + 1)) := by dsimp [ds]; field_simp
      _ ≤ ε / 8 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        nlinarith [abs_nonneg C3]
  obtain ⟨ρ, hρ, h3cases⟩ := h3fun p hp hp_half
  obtain ⟨N3, h3N⟩ := h3cases (ε / 8) (by positivity)
  obtain ⟨N2, h2N⟩ := hL2p F hFL.continuous (ε / 8) (by positivity)
  let d : ℝ := min ρ (1 / 2) / 8
  let η : ℝ := d / 6
  have hd : 0 < d := by dsimp [d]; positivity
  have hdρ : d < ρ := by
    dsimp [d]
    have hm : min ρ (1 / 2) ≤ ρ := min_le_left _ _
    nlinarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hηq : η < 1 / 4 := by
    dsimp [η, d]
    have hm : min ρ (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
    nlinarith
  have hη1 : η < 1 := by linarith
  have h3ηd : 3 * η < d := by dsimp [η]; nlinarith
  let B4 : ℝ := 2 * (1 / β) + 2
  have hB4 : 0 < B4 := by dsimp [B4]; positivity
  have hεη : 0 < η / 2 := by positivity
  have hεηhalf : η / 2 < 1 / 2 := by linarith
  let τ : ℝ := ε / 4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨C4, N4, h4N⟩ := h4 B4 hB4 (η / 2) hεη hεηhalf τ hτ
  obtain ⟨Npack, hpack⟩ := exists_rational_lipschitz_bound hc₀ hβ C6 L
  have hgap : 0 < ρ - 2 * d := by
    dsimp [d]
    have hm : min ρ (1 / 2) ≤ ρ := min_le_left _ _
    nlinarith
  have hdomTop := (tendsto_rpow_atTop hgap).comp tendsto_nat_cast_at_top
  have hdom := hdomTop.eventually_ge_atTop ((C5 : ℝ) * (L : ℝ))
  have htail := tendsto_truncation_tail hc₀ hβ (by positivity : 0 ≤ (L : ℝ)) (by positivity : 0 ≤ (C5 : ℝ))
  have htailSmall := htail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 24 by positivity))
  have hH := eventually_window_len_bounds hη hηq
  have hTr := eventually_truncation_len_pow_ge hc₀ hβ
  have hlogTop := Real.tendsto_log_atTop.comp tendsto_nat_cast_at_top
  have hlogInv : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlogTop
  have hlogSq : Tendsto (fun N : ℕ => 1 / (Real.log (N : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hh := hlogInv.pow 2
    simpa [one_div, div_pow] using hh
  have hlogTerm : Tendsto (fun N : ℕ => (max C4 0) / Real.log (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hh := hlogSq.mul_const (max C4 0)
    simpa [div_eq_mul_inv, mul_comm] using hh
  have hRat : Tendsto (fun N : ℕ =>
      2 * ((window_len η N : ℝ) / N) +
        D * ((window_len η N : ℝ) ^ 3 / (N : ℝ) ^ d) +
          (max C4 0) / Real.log (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_window_len_div hη hη1).const_mul 2
    have h2 := (tendsto_window_len_pow_div hη h3ηd).const_mul D
    simpa using (h1.add h2).add hlogTerm
  have hRatSmall := hRat.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have hall : ∀ᶠ N : ℕ in atTop,
      1 < N ∧ N2 ≤ N ∧ N3 ≤ N ∧ N4 ≤ N ∧ Npack ≤ N ∧
      (C5 : ℝ) * (L : ℝ) ≤ (N : ℝ) ^ (ρ - 2 * d) ∧
      (L : ℝ) * ((C5 : ℝ) * (N : ℝ) ^ 2 *
        Real.exp (-(c₀ / 2) * (truncation_len c₀ β N : ℝ) ^ β)) < ε / 24 ∧
      (0 < window_len η N ∧
        (N : ℝ) ^ (η / 2) ≤ (window_len η N : ℝ) ∧
        (window_len η N : ℝ) ≤ (N : ℝ) ^ (1 - η / 2)) ∧
      1 ≤ (truncation_len c₀ β N : ℝ) ∧
      (6 / c₀) * Real.log (N : ℝ) ≤ (truncation_len c₀ β N : ℝ) ^ β ∧
      2 * ((window_len η N : ℝ) / N) +
        D * ((window_len η N : ℝ) ^ 3 / (N : ℝ) ^ d) +
          (max C4 0) / Real.log (N : ℝ) ^ 2 < ε / 4 := by
    filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop N2, eventually_ge_atTop N3, eventually_ge_atTop N4,
      eventually_ge_atTop Npack, hdom, htailSmall, hH, hTr, hRatSmall] with
      N hN hN2 hN3 hN4 hNpack hdom' htail' hH' hTr' hRat'
    exact ⟨hN, hN2, hN3, hN4, hNpack, hdom', htail', hH', hTr'.1, hTr'.2, hRat'⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨Nbig, hNbig⟩ := hall
  refine ⟨Nbig, ?_⟩
  intro N hN α x
  obtain ⟨hN1, hN2', hN3', hN4', hNpack', hdom', htail', hH', hK1, hKpow, hRat'⟩ :=
    hNbig N hN
  let K : ℕ := truncation_len c₀ β N
  let H : ℕ := window_len η N
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := hK1
  have hKpos : 1 ≤ K := by exact_mod_cast hKreal
  have hKpow : (6 / c₀) * Real.log (N : ℝ) ≤ (K : ℝ) ^ β := hKpow
  have hHpos : 0 < H := hH'.1
  have hHlow : (N : ℝ) ^ (η / 2) ≤ (H : ℝ) := hH'.2.1
  have hHhigh : (H : ℝ) ≤ (N : ℝ) ^ (1 - η / 2) := hH'.2.2
  have hRatH : 2 * (H : ℝ) / (N : ℝ) +
      D * ((H : ℝ) ^ 3 / (N : ℝ) ^ d) +
        (max C4 0) / Real.log (N : ℝ) ^ 2 < ε / 4 := by
      dsimp [H]
      convert hRat' using 1 ; ring
  let bs : ℕ → ℂ := fun m =>
    ((μ m : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)
  have hb (m : ℕ) : ‖bs m‖ ≤ 1 := by
    dsimp [bs]
    rw [norm_mul]
    calc
      ‖((μ m : ℤ) : ℂ)‖ * ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x)‖ ≤ 1 * 1 :=
        mul_le_mul (norm_moebius_complex_le_one m) (hF _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  change ‖(1 / (N : ℂ)) * ∑ m ∈ Ioc N (2 * N), bs m‖ ≤ ε
  rcases exists_rational_approx_shift α (2 * K) (by omega) with
    ⟨P, Q, γ, k, hQ1, hQK, hPQ, hγα, happrox⟩
  change (γ : UnitAddCircle) = (α : UnitAddCircle) at hγα
  change Q ≤ 2 * K at hQK
  have hKlip : ((C6 * (Q : ℝ≥0) ^ 2 * L : ℝ≥0) : ℝ) ≤
      Real.log (N : ℝ) ^ B4 := by
    have hh := hpack N hNpack' Q hQK
    simpa [B4, NNReal.coe_mul, NNReal.coe_pow] using hh
  obtain ⟨Ψ, Klip, hΨbound, hKlipcoef, hΨlip, hΨ⟩ := h6 P Q hPQ hQ1
  have hWindow (e : ℝ) (he : 0 ≤ e) (heD : e ≤ D * ((H : ℝ) ^ 3 / (N : ℝ) ^ d))
      (hmodel : ∀ M ∈ Ico N (2 * N), ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
        ∀ n ∈ Ioc M (M + H), ‖bs n - ((μ n : ℤ) : ℂ) * Ψ (o n)‖ ≤ e) :
      ‖(1 / (N : ℂ)) * ∑ m ∈ Ioc N (2 * N), bs m‖ ≤ ε := by
    have hvol := h4N N hN4' H hHlow hHhigh Ψ Klip hΨbound
      (hKlipcoef.trans hKlip) hΨlip
    have hh := dyadic_bound_window_case bs Ψ N H (by omega) hN1 hHpos τ e C4 hτ he hb hmodel hvol
    have hDterm : 0 ≤ D * ((H : ℝ) ^ 3 / (N : ℝ) ^ d) := by positivity
    dsimp [τ] at hh
    exact hh.trans (by linarith [hRatH, hDterm, heD])
  rcases happrox with heq | ⟨nconv, Q', hQ'K, hQ'den, hQden, happrox'⟩
  · have heqR : γ = (P : ℝ) / Q := heq
    have hdiff0 : γ - (P : ℝ) / Q = 0 := by rw [heqR]; ring
    let e : ℝ := D * (H : ℝ) ^ 3 * |γ - (P : ℝ) / Q|
    have heval : e = D * (H : ℝ) ^ 3 * |γ - (P : ℝ) / Q| := rfl
    have he_nonneg : 0 ≤ e := by dsimp [e]; positivity
    have hmodel := window_model_of_rational_observable F Ψ α ((P : ℝ) / Q) γ hγα
      D hD hbase hΨ N H e heval x
    have hezero : e = 0 := by simp [e, hdiff0]
    apply hWindow e he_nonneg (by rw [hezero]; positivity)
    intro M hM
    obtain ⟨o, ho, hh⟩ := hmodel M hM
    refine ⟨o, ho, ?_⟩
    intro n hn
    have hh' := hh n hn
    simpa only [bs, hezero] using hh'
  · by_cases hQ'le : (Q' : ℝ) ≤ (N : ℝ) ^ d
    · -- Lemma 5 global model (Case 1)
      have hden1 : MobiusHeisenberg.Heisenberg.ContinuedFraction.den α nconv ≤ 2 * K := by
        have hh : (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α nconv : ℝ) ≤ 2 * (K : ℝ) := by
          rw [hQden]
          exact_mod_cast hQK
        exact_mod_cast hh
      have hden2 : 2 * K < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (nconv + 1) := by rwa [← hQ'den]
      have hdens1 : (GenContFract.of α).dens nconv ≤ 2 * (K : ℝ) := by
        rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq]
        exact_mod_cast hden1
      have hdens2 : 2 * (K : ℝ) < (GenContFract.of α).dens (nconv + 1) := by
        rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq]
        exact_mod_cast hden2
      obtain ⟨B, CK, _hBx, _hBy, _hBz, hconj, hFb⟩ := h5trans K α nconv hdens1 hdens2
      have hFbF := hFb F
      have hQ'sq : (Q' : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * d) := by
        calc
          (Q' : ℝ) ^ 2 ≤ ((N : ℝ) ^ d) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hQ'le 2
          _ = (N : ℝ) ^ (2 * d) := by
            calc
              ((N : ℝ) ^ d) ^ 2 = ((N : ℝ) ^ d) ^ (2 : ℝ) :=
                (Real.rpow_natCast ((N : ℝ) ^ d) 2).symm
              _ = (N : ℝ) ^ (d * 2) :=
                (Real.rpow_mul (x := (N : ℝ)) (y := d) (z := (2 : ℝ)) (by positivity)).symm
              _ = (N : ℝ) ^ (2 * d) := by congr 1; ring
      have hbasebound : (C5 : ℝ) * (L : ℝ) * (N : ℝ) ^ (2 * d) ≤ (N : ℝ) ^ ρ := by
        calc
          (C5 : ℝ) * (L : ℝ) * (N : ℝ) ^ (2 * d) ≤
              (N : ℝ) ^ (ρ - 2 * d) * (N : ℝ) ^ (2 * d) :=
            mul_le_mul_of_nonneg_right hdom' (by positivity)
          _ = (N : ℝ) ^ ρ := by
            rw [← Real.rpow_add (by positivity)]
            congr 1
            ring
      have hQmodel : ((C5 * Real.toNNReal (Q' : ℝ) ^ 2 * L : ℝ≥0) : ℝ) ≤
          (N : ℝ) ^ ρ := by
        simp only [NNReal.coe_mul, NNReal.coe_pow]
        rw [Real.coe_toNNReal _ (by positivity)]
        calc
          (C5 : ℝ) * (Q' : ℝ) ^ 2 * (L : ℝ) =
              (C5 : ℝ) * (L : ℝ) * (Q' : ℝ) ^ 2 := by ring
          _ ≤ (C5 : ℝ) * (L : ℝ) * (N : ℝ) ^ (2 * d) :=
            mul_le_mul_of_nonneg_left hQ'sq (by positivity)
          _ ≤ (N : ℝ) ^ ρ := hbasebound
      have hPsiT : LipschitzWith (C5 * Real.toNNReal (Q' : ℝ) ^ 2 * L)
          (MobiusHeisenberg.Heisenberg.Fourier.transferred_observable B F) := by
        have hh := hFbF.2 L hFL
        rw [MobiusHeisenberg.Heisenberg.ContinuedFraction.dens_eq, ← hQ'den] at hh
        exact hh
      let err : ℝ := Real.exp (-(c₀ / 2) * (K : ℝ) ^ β)
      have hmodelTY := global_model_of_transfer F L C5 hF K N B CK hconj hFbF.1
        (Q' : ℝ) ((N : ℝ) ^ ρ) err hPsiT (h5tail K N α F L hFL) hQmodel x
      have hmodelYTT := global_model_ty_to_ytt hmodelTY
      obtain ⟨Ψ2, K2, hΨ2, hK2, hLip2, o, ho, herr2⟩ := hmodelYTT
      have hspec := h3N N hN3' Ψ2 K2 hΨ2 hK2 hLip2 o ho
      have hL2spec : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
          ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ‖(1 / (N : ℂ)) *
            ∑ n ∈ Ioc N (2 * N),
              (θ n : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)‖ ≤ ε / 8 := by
        intro q hq1 hqN θ hθ
        exact h2N N hN2' q hq1 hqN θ hθ α x
      have hbound := dyadic_bound_of_global_model_at F α x Ψ2 K2 o N p (ε / 8) (ε / 8)
        C3 ρ (by positivity) hK2 hL2spec ((L : ℝ) * ((C5 : ℝ) * (N : ℝ) ^ 2 * err)) hspec herr2
      have htailE : (L : ℝ) * ((C5 : ℝ) * (N : ℝ) ^ 2 * err) < ε / 24 := by
        simpa only [err, K] using htail'
      dsimp only [bs]
      linarith [hCsqrt, htailE]
    · -- Rational local model (Case 2)
      let βr : ℝ := (P : ℝ) / Q
      let e : ℝ := D * (H : ℝ) ^ 3 * |γ - βr|
      have he_nonneg : 0 ≤ e := by dsimp [e]; positivity
      have hmodel := window_model_of_rational_observable F Ψ α βr γ hγα
        D hD hbase hΨ N H e rfl x
      have hprod : (N : ℝ) ^ d ≤ (Q : ℝ) * (Q' : ℝ) := by
        have hQr : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        have hle' : (N : ℝ) ^ d ≤ (Q' : ℝ) := le_of_not_ge hQ'le
        calc
          (N : ℝ) ^ d ≤ (Q' : ℝ) := hle'
          _ = 1 * (Q' : ℝ) := by ring
          _ ≤ (Q : ℝ) * (Q' : ℝ) :=
            mul_le_mul_of_nonneg_right hQr (by positivity)
      have hNd : (0 : ℝ) < (N : ℝ) ^ d := by positivity
      have heD : e ≤ D * ((H : ℝ) ^ 3 / (N : ℝ) ^ d) := by
        dsimp [e, βr]
        have ha : |γ - (P : ℝ) / Q| ≤ 1 / ((Q : ℝ) * (Q' : ℝ)) := happrox'
        have ha' : |γ - (P : ℝ) / Q| ≤ 1 / (N : ℝ) ^ d :=
          ha.trans (one_div_le_one_div_of_le hNd hprod)
        calc
          D * (H : ℝ) ^ 3 * |γ - (P : ℝ) / Q| ≤
              D * (H : ℝ) ^ 3 * (1 / (N : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left ha' (by positivity)
          _ = D * ((H : ℝ) ^ 3 / (N : ℝ) ^ d) := by ring
      exact hWindow e he_nonneg heD hmodel

end MobiusHeisenberg.Heisenberg.Skew.Assembly
