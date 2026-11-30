import Mathlib
import MobiusHeisenberg.Theorem1.Proof.Averaging

open Filter
open scoped Topology NNReal

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

noncomputable def window_len (η : ℝ) (N : ℕ) : ℕ := Nat.ceil ((N : ℝ) ^ η)

noncomputable def truncation_len (c β : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil (((6 / c) * Real.log (N : ℝ)) ^ (1 / β))

lemma tendsto_nat_cast_at_top : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

lemma eventually_window_len_le_two_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (window_len η N : ℝ) ≤ 2 * (N : ℝ) ^ η := by
  have htop : Tendsto (fun N : ℕ => (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_nat_cast_at_top
  filter_upwards [htop.eventually_ge_atTop 1] with N hN
  have hx : 0 ≤ (N : ℝ) ^ η := by positivity
  have hc := Nat.ceil_lt_add_one hx
  dsimp [window_len]
  linarith

lemma eventually_window_len_bounds {η : ℝ} (hη : 0 < η) (hηq : η < 1 / 4) :
    ∀ᶠ N : ℕ in atTop, 0 < window_len η N ∧
      (N : ℝ) ^ (η / 2) ≤ (window_len η N : ℝ) ∧
      (window_len η N : ℝ) ≤ (N : ℝ) ^ (1 - η / 2) := by
  have htop : Tendsto (fun N : ℕ => (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_nat_cast_at_top
  have hgap : 0 < 1 - 3 * η / 2 := by linarith
  have hgapTop : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 3 * η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_nat_cast_at_top
  filter_upwards [htop.eventually_ge_atTop 1, hgapTop.eventually_ge_atTop 2] with N hN hgapN
  have hNnat : 0 < N := by
    by_contra hn
    have hN0 : N = 0 := by omega
    subst N
    simp only [Nat.cast_zero, Real.zero_rpow hη.ne'] at hN
    norm_num at hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNnat
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNnat
  have hHceil : (N : ℝ) ^ η ≤ (Nat.ceil ((N : ℝ) ^ η) : ℝ) := Nat.le_ceil _
  have hHpos : 0 < window_len η N := by
    have hx : (0 : ℝ) < (window_len η N : ℝ) := lt_of_lt_of_le (by positivity) hHceil
    exact_mod_cast hx
  refine ⟨hHpos, ?_, ?_⟩
  · apply le_trans _ hHceil
    exact Real.rpow_le_rpow_of_exponent_le hNge (by linarith)
  · have hce := Nat.ceil_lt_add_one (Real.rpow_nonneg hNr.le η)
    have hHtwo : (window_len η N : ℝ) ≤ 2 * (N : ℝ) ^ η := by
      change (Nat.ceil ((N : ℝ) ^ η) : ℝ) ≤ _
      linarith
    apply hHtwo.trans
    have hexp : 1 - 3 * η / 2 + η = 1 - η / 2 := by ring
    calc
      2 * (N : ℝ) ^ η ≤ (N : ℝ) ^ (1 - 3 * η / 2) * (N : ℝ) ^ η := by
        nlinarith [Real.rpow_pos_of_pos hNr η]
      _ = (N : ℝ) ^ (1 - η / 2) := by
        rw [← Real.rpow_add hNr, hexp]

lemma tendsto_window_len_div {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    Tendsto (fun N : ℕ => (window_len η N : ℝ) / N) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ => (N : ℝ) ^ (η - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hη1)).comp tendsto_nat_cast_at_top
    simpa [Function.comp_def, neg_sub] using h
  have htwo : Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (η - 1)) atTop (𝓝 0) := by
    simpa using hbase.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ htwo
  filter_upwards [eventually_window_len_le_two_rpow hη, eventually_gt_atTop 0] with N hN hNp
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
  calc
    (window_len η N : ℝ) / N ≤ (2 * (N : ℝ) ^ η) / N := by gcongr
    _ = 2 * (N : ℝ) ^ (η - 1) := by
      rw [Real.rpow_sub hNr, Real.rpow_one]
      ring

lemma tendsto_window_len_pow_div {η d : ℝ} (hη : 0 < η) (hηd : 3 * η < d) :
    Tendsto (fun N : ℕ => (window_len η N : ℝ) ^ 3 / (N : ℝ) ^ d) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ => (N : ℝ) ^ (3 * η - d)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hηd)).comp tendsto_nat_cast_at_top
    simpa [Function.comp_def, neg_sub] using h
  have height : Tendsto (fun N : ℕ => 8 * (N : ℝ) ^ (3 * η - d)) atTop (𝓝 0) := by
    simpa using hbase.const_mul 8
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ height
  filter_upwards [eventually_window_len_le_two_rpow hη, eventually_gt_atTop 0] with N hN hNp
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
  calc
    (window_len η N : ℝ) ^ 3 / (N : ℝ) ^ d ≤
        (2 * (N : ℝ) ^ η) ^ 3 / (N : ℝ) ^ d := by gcongr
    _ = 8 * (N : ℝ) ^ (3 * η - d) := by
      have hpow : ((N : ℝ) ^ η) ^ 3 = (N : ℝ) ^ (3 * η) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
        congr 1
        ring
      rw [Real.rpow_sub hNr, show (2 * (N : ℝ) ^ η) ^ 3 = 8 * ((N : ℝ) ^ η) ^ 3 by ring,
        hpow]
      ring

lemma eventually_truncation_len_pow_ge {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ (truncation_len c β N : ℝ) ∧
      (6 / c) * Real.log (N : ℝ) ≤ (truncation_len c β N : ℝ) ^ β := by
  have hA : 0 < (6 / c : ℝ) := by positivity
  have hlog := (Real.tendsto_log_atTop.comp tendsto_nat_cast_at_top).eventually_ge_atTop
    (c / 6)
  filter_upwards [hlog] with N hN
  change c / 6 ≤ Real.log (N : ℝ) at hN
  have hlogpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (div_pos hc (by norm_num)) hN
  have hx : 0 < (6 / c) * Real.log (N : ℝ) := mul_pos hA hlogpos
  constructor
  · have hx1 : 1 ≤ (6 / c) * Real.log (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hN hA.le
      have hcancel : (6 / c) * (c / 6) = 1 := by field_simp
      rw [hcancel] at hm
      exact hm
    have hr : (1 : ℝ) ≤ ((6 / c) * Real.log (N : ℝ)) ^ (1 / β) :=
      Real.one_le_rpow hx1 (by positivity)
    have hk : (1 : ℝ) ≤ (truncation_len c β N : ℝ) :=
      hr.trans (by simpa [truncation_len] using Nat.le_ceil (((6 / c) * Real.log (N : ℝ)) ^ (1 / β)))
    exact_mod_cast hk
  · have hceil : ((6 / c) * Real.log (N : ℝ)) ^ (1 / β) ≤ (truncation_len c β N : ℝ) := by
      simpa [truncation_len] using Nat.le_ceil (((6 / c) * Real.log (N : ℝ)) ^ (1 / β))
    have hid : (6 / c) * Real.log (N : ℝ) =
        (((6 / c) * Real.log (N : ℝ)) ^ (1 / β)) ^ β := by
      rw [← Real.rpow_mul hx.le (1 / β) β, div_mul_cancel₀ _ hβ.ne', Real.rpow_one]
    rw [hid]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hceil (by positivity)

lemma tendsto_truncation_tail {c β L C : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hL : 0 ≤ L) (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ => L * (C * (N : ℝ) ^ 2 *
      Real.exp (-(c / 2) * (truncation_len c β N : ℝ) ^ β))) atTop (𝓝 0) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_nat_cast_at_top).eventually_ge_atTop 2
  have hlim : Tendsto (fun N : ℕ => (L * C) * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L * C)
  have hall : ∀ N : ℕ,
      0 ≤ L * (C * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * (truncation_len c β N : ℝ) ^ β)) := by
    intro N
    positivity
  have hev : ∀ᶠ N : ℕ in atTop,
      L * (C * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * (truncation_len c β N : ℝ) ^ β)) ≤
        (L * C) * (1 / (N : ℝ)) := by
    filter_upwards [eventually_truncation_len_pow_ge hc hβ, hlog, eventually_gt_atTop 0] with N hN hlog2 hNp
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
    change 2 ≤ Real.log (N : ℝ) at hlog2
    have hlow : 3 * Real.log (N : ℝ) ≤ (c / 2) * (truncation_len c β N : ℝ) ^ β := by
      have hm := mul_le_mul_of_nonneg_left hN.2 (by positivity : 0 ≤ c / 2)
      have hcA : (c / 2) * (6 / c) = 3 := by field_simp ; norm_num
      rw [← mul_assoc, hcA] at hm
      nlinarith
    have hexp : Real.exp (-(c / 2) * (truncation_len c β N : ℝ) ^ β) ≤
        Real.exp (-3 * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have heq : Real.exp (-3 * Real.log (N : ℝ)) = (1 / (N : ℝ)) ^ 3 := by
      have he : Real.exp (3 * -Real.log (N : ℝ)) = (Real.exp (-Real.log (N : ℝ))) ^ 3 := by
        convert Real.exp_nat_mul (-Real.log (N : ℝ)) 3 using 1
      rw [show -3 * Real.log (N : ℝ) = 3 * (-Real.log (N : ℝ)) by ring, he,
        Real.exp_neg, Real.exp_log hNr, one_div]
    calc
      L * (C * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * (truncation_len c β N : ℝ) ^ β)) ≤
          L * (C * (N : ℝ) ^ 2 * Real.exp (-3 * Real.log (N : ℝ))) := by gcongr
      _ = (L * C) * (1 / (N : ℝ)) := by
        rw [heq]
        field_simp [hNr.ne']
  exact squeeze_zero' (hev.mono fun N h => hall N) hev hlim

lemma exists_rational_lipschitz_bound {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (Cq L : ℝ≥0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, q ≤ 2 * truncation_len c β N →
      (Cq : ℝ) * (q : ℝ) ^ 2 * (L : ℝ) ≤
        Real.log (N : ℝ) ^ (2 * (1 / β) + 2) := by
  let A : ℝ := 6 / c
  let r : ℝ := 1 / β
  let B : ℝ := 16 * (Cq : ℝ) * A ^ (2 * r) * (L : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hlog := (Real.tendsto_log_atTop.comp tendsto_nat_cast_at_top).eventually_ge_atTop 1
  have hcon := (Real.tendsto_log_atTop.comp tendsto_nat_cast_at_top).eventually_ge_atTop B
  have hxlog := (Real.tendsto_log_atTop.comp tendsto_nat_cast_at_top).eventually_ge_atTop (1 / A)
  have hev : ∀ᶠ N : ℕ in atTop,
      1 ≤ Real.log (N : ℝ) ∧ B ≤ Real.log (N : ℝ) ∧ 1 / A ≤ Real.log (N : ℝ) := by
    filter_upwards [hlog, hcon, hxlog] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, ?_⟩
  intro N hN q hqN
  obtain ⟨hlogN, hconN, hxlogN⟩ := hN₀ N hN
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith
  have hx : 0 < A * Real.log (N : ℝ) := mul_pos hA hlogpos
  have hx1 : 1 ≤ A * Real.log (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hxlogN hA.le
    have hcancel : A * (1 / A) = 1 := by field_simp
    rw [hcancel] at hm
    exact hm
  have hce : (truncation_len c β N : ℝ) ≤ 2 * (A * Real.log (N : ℝ)) ^ r := by
    have hc' := Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le r)
    have h1 : (1 : ℝ) ≤ (A * Real.log (N : ℝ)) ^ r :=
      Real.one_le_rpow hx1 hr
    dsimp [truncation_len]
    change (Nat.ceil ((A * Real.log (N : ℝ)) ^ r) : ℝ) ≤ _
    linarith
  have hqR : (q : ℝ) ≤ 4 * (A * Real.log (N : ℝ)) ^ r := by
    have hh : (q : ℝ) ≤ 2 * (truncation_len c β N : ℝ) := by exact_mod_cast hqN
    linarith
  have hAr : (A ^ r) ^ 2 = A ^ (2 * r) := by
    rw [(Real.rpow_natCast (A ^ r) 2).symm, ← Real.rpow_mul hA.le]
    congr 1
    ring
  have hlr : (Real.log (N : ℝ) ^ r) ^ 2 = Real.log (N : ℝ) ^ (2 * r) := by
    rw [(Real.rpow_natCast (Real.log (N : ℝ) ^ r) 2).symm,
      ← Real.rpow_mul hlogpos.le]
    congr 1
    ring
  have hpow : (((A * Real.log (N : ℝ)) ^ r) ^ 2) =
      A ^ (2 * r) * Real.log (N : ℝ) ^ (2 * r) := by
    rw [Real.mul_rpow hA.le hlogpos.le, mul_pow, hAr, hlr]
  calc
    (Cq : ℝ) * (q : ℝ) ^ 2 * (L : ℝ) ≤
        (Cq : ℝ) * (4 * (A * Real.log (N : ℝ)) ^ r) ^ 2 * (L : ℝ) := by
      have hq2 : (q : ℝ) ^ 2 ≤ (4 * (A * Real.log (N : ℝ)) ^ r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hqR 2
      gcongr
    _ = B * Real.log (N : ℝ) ^ (2 * r) := by
      dsimp [B]
      rw [show (4 * (A * Real.log (N : ℝ)) ^ r) ^ 2 =
        16 * ((A * Real.log (N : ℝ)) ^ r) ^ 2 by ring, hpow]
      ring
    _ ≤ Real.log (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (2 * r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hB2 : B ≤ Real.log (N : ℝ) ^ 2 :=
        hconN.trans (le_self_pow₀ hlogN (by norm_num))
      simpa [mul_comm] using hB2
    _ = Real.log (N : ℝ) ^ (2 * (1 / β) + 2) := by
      dsimp [r]
      rw [Real.rpow_add hlogpos]
      ring_nf
      rw [Real.rpow_two]
      exact mul_comm (Real.log (N : ℝ) ^ 2) (Real.log (N : ℝ) ^ (β⁻¹ * 2))

end MobiusHeisenberg.Heisenberg.Skew.Assembly
