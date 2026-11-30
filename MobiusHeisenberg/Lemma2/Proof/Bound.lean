import MobiusHeisenberg.Lemma2.Proof.Assembly

set_option maxHeartbeats 1000000

open Finset Filter
open scoped NNReal ENNReal ArithmeticFunction.Moebius Manifold ContDiff Topology

namespace MobiusHeisenberg.PeriodicModel.Removal

lemma lipschitz_correlation_of_s_wmu [Fact MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound] {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
    (hM : MobiusHeisenberg.PeriodicModel.moment_bound)
    {CX m : ℝ} (hCX : 0 ≤ CX) (hm : 0 ≤ m)
    (hX : MobiusHeisenberg.PeriodicModel.has_poly_cover X CX m)
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s)
    (hS : MobiusHeisenberg.PeriodicModel.poly_lip S K s)
    {F : X → ℂ} {KF : ℝ≥0} (hF : LipschitzWith KF F) (hF1 : ∀ x, ‖F x‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ (α : ι) (z : X),
      ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((S α)^[n] z)‖ ≤ ε := by
  classical
  intro ε hε
  obtain ⟨Cg, hCg, hgcd⟩ := MobiusHeisenberg.PeriodicModel.Gcd.card_gcd_gt_le
  let B : ℝ := 8 * Cg / ε + 1
  let A : ℝ := 2 * B + 4
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by
    have h : 0 ≤ 8 * Cg / ε := by positivity
    dsimp [B]
    linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hBtail : 2 * Cg / B ≤ ε / 4 := by
    dsimp [B]
    apply (div_le_iff₀ hB).mpr
    have h : (2 * Cg) ≤ (ε / 4) * (8 * Cg / ε + 1) := by
      field_simp
      nlinarith
    exact h
  obtain ⟨E, C, Nm, hE, hC, hmodel⟩ :=
    model_sum_norm_le_of_s_wmu hM hCX hm hX hs hS hF hF1 hB hA
  have hlarge := eventually_ge_atTop (max Nm 3)
  have hlogevent := MobiusHeisenberg.PeriodicModel.Eventually.le_log 2
  have hll_event : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h₁ : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp h₁
    exact ht.eventually (eventually_ge_atTop 1)
  have h3pow := MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_le_rpow (3 : ℝ) 0
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hwindow_log := MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_le_rpow (2 : ℝ) B
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlogpowN := MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_le_rpow (1 : ℝ) 1
    (by norm_num : (0 : ℝ) < 9 / 10)
  have hAminus : 0 < A - 1 := by dsimp [A]; linarith
  have hneg1 := MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_neg_le
    (2 * C * (B + 1)) hAminus (by positivity : 0 < ε / 8)
  have hneg2 := MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_neg_le
    (10 * (B + 1)) (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < ε / 8)
  have hnegT := MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_neg_le
    (2 / B) (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < ε / 8)
  have hev : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ (α : ι) (z : X),
      ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N),
          (θ n : ℂ) * F ((S α)^[n] z)‖ ≤ ε := by
    filter_upwards [hlarge, hlogevent, hll_event, h3pow, hwindow_log, hlogpowN,
      hneg1, hneg2, hnegT] with N hNlarge hlog hll h3powN hwindowN hlogpowN' hn1 hn2 hnT
    have hN3 : 3 ≤ N := le_trans (le_max_right Nm 3) hNlarge
    have hNm : Nm ≤ N := le_trans (le_max_left Nm 3) hNlarge
    have hN1 : 1 ≤ N := by omega
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hlpos : 0 < Real.log (N : ℝ) := by linarith
    have hllpos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have hD1 : 1 < Real.log (N : ℝ) ^ B := by
      have h := Real.one_lt_rpow (by linarith : 1 < Real.log (N : ℝ)) hB
      simpa using h
    have hlogD : Real.log (Real.log (N : ℝ) ^ B) = B * Real.log (Real.log (N : ℝ)) :=
      Real.log_rpow hlpos B
    have hlogDpos : 0 < Real.log (Real.log (N : ℝ) ^ B) := by rw [hlogD]; positivity
    have hlogD1 : 1 ≤ Real.log (Real.log (N : ℝ) ^ B) := by rw [hlogD]; nlinarith
    have hNpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) := by
      have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num : (1 / 10 : ℝ) ≤ 1))
    have h3powN' : 3 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by simpa using h3powN
    intro q hq hqN θ hθ α z
    have hwindow : ∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
        2 * d ≤ N := by
      intro d hd
      have hdle : (d : ℝ) ≤ Real.log (N : ℝ) ^ B := (Finset.mem_filter.mp hd).2.2
      have hwN : 2 * Real.log (N : ℝ) ^ B ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        simpa using hwindowN
      have hwN' : 2 * Real.log (N : ℝ) ^ B ≤ (N : ℝ) := by
        have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        exact hwN.trans (by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      have hreal : (2 * (d : ℝ)) ≤ (N : ℝ) := by linarith
      exact_mod_cast hreal
    rcases hθ with ⟨χ, κ, hκ, hθeq⟩
    have hmodelN := hmodel N q hNm hN3 (by linarith) hq hqN hwindow χ κ hκ α z
    have htail' := gcd_tail_sum_norm_le S hN1 hq hD1 θ
      ⟨χ, κ, hκ, hθeq⟩ F hF1 α z Cg hgcd
    let Emod := 2 * C * Real.log (N : ℝ) ^ (-A) *
        (1 + B * Real.log (Real.log (N : ℝ))) +
      5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * Real.log (N : ℝ) ^ (-2 : ℝ) *
        (1 + B * Real.log (Real.log (N : ℝ)))
    have hmodelE : ‖∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
        ∑ mo ∈ Finset.Ioc (N / d) (2 * N / d),
          (((((μ d : ℤ) : ℝ) * κ d * χ d (mo : ZMod (q / d))) : ℝ) : ℂ) *
            F ((S α)^[d * mo] z)‖ ≤ (N : ℝ) * Emod := hmodelN
    have hnorm := normalized_corr_norm_le_of_estimates S hN1 hq (Real.log (N : ℝ) ^ B)
      θ ⟨χ, κ, hκ, hθeq⟩ F α z χ κ hκ hθeq Emod Cg hmodelE htail'
    let r := (q : ℝ) / (3 * (N : ℝ))
    let l := Real.log (N : ℝ)
    let ll := Real.log l
    let L := Real.log (Real.log (3 * (q : ℝ)))
    let H := 1 + B * ll
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r ≤ 1 := by
      have hqN' : (q : ℝ) ≤ (N : ℝ) := hqN.trans hNpow
      dsimp [r]
      apply (div_le_one (by positivity : (0 : ℝ) < 3 * (N : ℝ))).mpr
      have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact hqN'.trans (le_mul_of_one_le_left hNnonneg (by norm_num : (1 : ℝ) ≤ 3))
    have hfactor : 1 + r ≤ 2 := by linarith
    have hq3N : 3 * (q : ℝ) ≤ (N : ℝ) := by
      have ha0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 10)
      have ha2 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (2 : ℝ) = (N : ℝ) ^ (2 / 10 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        congr 1
        ring
      have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hpow2 : (N : ℝ) ^ (2 / 10 : ℝ) ≤ (N : ℝ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num : (2 / 10 : ℝ) ≤ 1))
      calc
        3 * (q : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
        _ ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (2 : ℝ) := by
          rw [Real.rpow_two, pow_two]
          exact mul_le_mul h3powN' (le_refl _) ha0 ha0
        _ = (N : ℝ) ^ (2 / 10 : ℝ) := ha2
        _ ≤ (N : ℝ) := hpow2
    have hL : L ≤ ll := by
      have hpos : 0 < Real.log (3 * (q : ℝ)) := by
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < 3 * q)
      exact Real.log_le_log hpos (Real.log_le_log (by positivity) hq3N)
    have hH : H ≤ (B + 1) * l := by
      have hllle : ll ≤ l := Real.log_le_self hlpos.le
      dsimp [H]
      nlinarith
    have hratio : L / Real.log (l ^ B) ≤ 1 / B := by
      rw [show Real.log (l ^ B) = B * ll from hlogD]
      apply (div_le_iff₀ (by positivity : 0 < B * ll)).mpr
      field_simp
      exact hL
    have hrpow1 : l ^ (-A) * l = l ^ (-(A - 1)) := by
      calc
        l ^ (-A) * l = l ^ (-A) * l ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = l ^ (-A + 1) := (Real.rpow_add hlpos _ _).symm
        _ = l ^ (-(A - 1)) := by congr 1; ring
    have hrpow2 : l ^ (-2 : ℝ) * l = l ^ (-1 : ℝ) := by
      calc
        l ^ (-2 : ℝ) * l = l ^ (-2 : ℝ) * l ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = l ^ (-2 + 1) := (Real.rpow_add hlpos _ _).symm
        _ = l ^ (-1 : ℝ) := by congr 1; norm_num
    have hE1 : 2 * C * l ^ (-A) * H ≤
        2 * C * (B + 1) * l ^ (-(A - 1)) := by
      calc
        _ ≤ 2 * C * l ^ (-A) * ((B + 1) * l) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
        _ = 2 * C * (B + 1) * (l ^ (-A) * l) := by ring
        _ = _ := by rw [hrpow1]
    have hE2 : 5 * (1 + r) * l ^ (-2 : ℝ) * H ≤
        10 * (B + 1) * l ^ (-1 : ℝ) := by
      calc
        _ ≤ 5 * 2 * l ^ (-2 : ℝ) * ((B + 1) * l) := by gcongr
        _ = 10 * (B + 1) * (l ^ (-2 : ℝ) * l) := by ring
        _ = _ := by rw [hrpow2]
    have hT1 : (1 + r) * (Cg * L / Real.log (l ^ B)) ≤ 2 * Cg / B := by
      have hmid : Cg * L / Real.log (l ^ B) ≤ Cg * (1 / B) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hratio hCg.le
      calc
        _ ≤ (1 + r) * (Cg * (1 / B)) :=
          mul_le_mul_of_nonneg_left hmid (by positivity)
        _ ≤ 2 * (Cg * (1 / B)) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = _ := by ring
    have hlogq : Real.log (q : ℝ) ≤ (q : ℝ) := Real.log_le_self (Nat.cast_nonneg q)
    have hpown : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ l ^ (-1 : ℝ) := by
      have hlogpowN'' : l ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by simpa using hlogpowN'
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      calc
        (N : ℝ) ^ (-(9 / 10 : ℝ)) = ((N : ℝ) ^ (9 / 10 : ℝ))⁻¹ :=
          Real.rpow_neg hNpos.le _
        _ ≤ l⁻¹ := (inv_le_inv₀ (Real.rpow_pos_of_pos hNpos (9 / 10)) hlpos).2 hlogpowN''
        _ = l ^ (-1 : ℝ) := (Real.rpow_neg_one l).symm
    have hT2 : (1 + r) * (Real.log (q : ℝ) / ((N : ℝ) * Real.log (l ^ B))) ≤
        (2 / B) * l ^ (-1 : ℝ) := by
      calc
        _ ≤ (2 * (N : ℝ) ^ (1 / 10 : ℝ)) /
            ((N : ℝ) * Real.log (l ^ B)) := by
          have hden0 : (0 : ℝ) ≤ (N : ℝ) * Real.log (l ^ B) :=
            mul_nonneg (Nat.cast_nonneg N) hlogDpos.le
          have hnum := div_le_div_of_nonneg_right (hlogq.trans hqN) hden0
          rw [mul_div_assoc]
          calc
            (1 + r) * (Real.log (q : ℝ) / ((N : ℝ) * Real.log (l ^ B))) ≤
                (1 + r) * ((N : ℝ) ^ (1 / 10 : ℝ) /
                  ((N : ℝ) * Real.log (l ^ B))) :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
            _ ≤ 2 * ((N : ℝ) ^ (1 / 10 : ℝ) /
                  ((N : ℝ) * Real.log (l ^ B))) :=
              mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ ≤ (2 * (N : ℝ) ^ (1 / 10 : ℝ)) / ((N : ℝ) * B) := by
          have hBlog : B ≤ Real.log (l ^ B) := by rw [hlogD]; nlinarith
          have hden : (N : ℝ) * B ≤ (N : ℝ) * Real.log (l ^ B) :=
            mul_le_mul_of_nonneg_left hBlog (Nat.cast_nonneg N)
          exact div_le_div_of_nonneg_left (by positivity)
            (by positivity : (0 : ℝ) < (N : ℝ) * B) hden
        _ = (2 / B) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          calc
            (2 * (N : ℝ) ^ (1 / 10 : ℝ)) / ((N : ℝ) * B) =
                (2 / B) * ((N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ)) := by
              field_simp [ne_of_gt hNpos, ne_of_gt hB]
            _ = (2 / B) * (N : ℝ) ^ ((1 / 10 : ℝ) - 1) := by
              rw [Real.rpow_sub hNpos, Real.rpow_one]
            _ = (2 / B) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
              congr 2
              norm_num
        _ ≤ (2 / B) * l ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left hpown (by positivity)
    have hR :
        Emod + (1 + r) *
          ((Cg * (N : ℝ) * L + Real.log (q : ℝ)) /
            ((N : ℝ) * Real.log (l ^ B))) =
        (2 * C * l ^ (-A) * H + 5 * (1 + r) * l ^ (-2 : ℝ) * H) +
          ((1 + r) * (Cg * L / Real.log (l ^ B)) +
            (1 + r) * (Real.log (q : ℝ) / ((N : ℝ) * Real.log (l ^ B)))) := by
      dsimp [Emod, H, l, ll, L, r]
      field_simp [hN0, ne_of_gt hlogDpos]
    rw [hR] at hnorm
    have hsmall1 : 2 * C * (B + 1) * l ^ (-(A - 1)) ≤ ε / 8 := by
      simpa [l] using hn1
    have hsmall2 : 10 * (B + 1) * l ^ (-1 : ℝ) ≤ ε / 8 := by
      simpa [l] using hn2
    have hsmallT : (2 / B) * l ^ (-1 : ℝ) ≤ ε / 8 := by
      simpa [l] using hnT
    have hfinal :
        (2 * C * l ^ (-A) * H + 5 * (1 + r) * l ^ (-2 : ℝ) * H) +
          ((1 + r) * (Cg * L / Real.log (l ^ B)) +
            (1 + r) * (Real.log (q : ℝ) / ((N : ℝ) * Real.log (l ^ B)))) ≤ ε := by
      have h1 := hE1.trans hsmall1
      have h2 := hE2.trans hsmall2
      have h3 := hT1.trans hBtail
      have h4 := hT2.trans hsmallT
      linarith
    exact hnorm.trans hfinal
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨N₀, hN₀⟩

end MobiusHeisenberg.PeriodicModel.Removal
