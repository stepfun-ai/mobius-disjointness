import MobiusHeisenberg.Lemma2.Eq10.CorrelationBound

set_option maxHeartbeats 10000000

open Finset Filter Asymptotics

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel

lemma eventually_log_ge_one : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have h : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h.eventually (eventually_ge_atTop 1)

lemma eventually_const_mul_log_rpow_le_log_rpow (c u v : ℝ) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, c * Real.log (N : ℝ) ^ u ≤ Real.log (N : ℝ) ^ v := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (v - u)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr huv)).comp hlog
  filter_upwards [hlog.eventually (eventually_gt_atTop 0),
    hpow.eventually (eventually_ge_atTop c)] with N hN hc
  calc
    c * Real.log (N : ℝ) ^ u ≤ Real.log (N : ℝ) ^ (v - u) * Real.log (N : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN.le u)
    _ = Real.log (N : ℝ) ^ v := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < Real.log (N : ℝ))]
      congr 1
      ring

lemma ceil_log_bounds {A : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop,
      let x := Real.log (N : ℝ)
      1 ≤ x ∧ x ^ A ≤ (Nat.ceil (x ^ A) : ℝ) ∧ (Nat.ceil (x ^ A) : ℝ) ≤ 2 * x ^ A := by
  filter_upwards [eventually_log_ge_one] with N hN
  let x := Real.log (N : ℝ)
  have hx : 1 ≤ x := hN
  have hxA : 1 ≤ x ^ A := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx hA.le
  refine ⟨hx, Nat.le_ceil _, ?_⟩
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) A)
  have hc' : (Nat.ceil (x ^ A) : ℝ) ≤ x ^ A + 1 := hc.le
  linarith

lemma rpow_rpow_inv_le {x D p : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (hDP : D ≤ x ^ p)
    (hp : 0 < p) : D ^ (1 / p) ≤ x := by
  have h := Real.rpow_le_rpow hD hDP (by positivity : (0 : ℝ) ≤ 1 / p)
  simpa only [one_div, Real.rpow_rpow_inv hx hp.ne'] using h

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

lemma eventually_log_rpow_le_rpow (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have hl : (fun N : ℕ => Real.log (N : ℝ) ^ a) =o[atTop] (fun N : ℕ => (N : ℝ) ^ b) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop a hb).comp_tendsto
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have h := hl.bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hg : 0 ≤ (N : ℝ) ^ b := Real.rpow_nonneg (by positivity) b
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hN
  simp only [one_mul] at hN
  calc
    Real.log (N : ℝ) ^ a ≤ |Real.log (N : ℝ) ^ a| := le_abs_self _
    _ ≤ |(N : ℝ) ^ b| := hN
    _ = (N : ℝ) ^ b := abs_of_nonneg hg

lemma conductor_ratio_bound {N d Q Y : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hdQ : ((d * Q : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hY : (N : ℝ) / (2 * (d : ℝ)) ≤ (Y : ℝ)) :
    (Q : ℝ) / (Y : ℝ) ≤ 2 * (N : ℝ) ^ (-9 / 10 : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hYnd : (N : ℝ) ≤ 2 * (d : ℝ) * (Y : ℝ) := by
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hY
    nlinarith
  have hdQ' : (d : ℝ) * (Q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    exact_mod_cast hdQ
  have hmul2 := mul_le_mul_of_nonneg_right hYnd
    (Real.rpow_nonneg hNpos.le (-9 / 10 : ℝ))
  have hid2 : (N : ℝ) * (N : ℝ) ^ (-9 / 10 : ℝ) = (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_add hNpos (1 : ℝ) (-9 / 10 : ℝ)
    norm_num at h
    simpa only [neg_div] using h.symm
  have htarget : (d : ℝ) * (Q : ℝ) ≤
      2 * (d : ℝ) * (Y : ℝ) * (N : ℝ) ^ (-9 / 10 : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hdQ'
      _ = (N : ℝ) * (N : ℝ) ^ (-9 / 10 : ℝ) := hid2.symm
      _ ≤ _ := hmul2
  have hYpos : (0 : ℝ) < (Y : ℝ) := by
    have : 0 < (N : ℝ) / (2 * (d : ℝ)) := by positivity
    exact this.trans_le hY
  calc
    (Q : ℝ) / (Y : ℝ) = ((d : ℝ) * (Q : ℝ)) / ((d : ℝ) * (Y : ℝ)) := by field_simp
    _ ≤ (2 * (d : ℝ) * (Y : ℝ) * (N : ℝ) ^ (-9 / 10 : ℝ)) /
        ((d : ℝ) * (Y : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact htarget
    _ = 2 * (N : ℝ) ^ (-9 / 10 : ℝ) := by field_simp


end MobiusHeisenberg.PeriodicModel.LargeConductor


namespace MobiusHeisenberg.PeriodicModel.Eventually

lemma const_mul_log_rpow_le_nat_rpow (c a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, c * Real.log (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have hl : (fun N : ℕ => c * Real.log (N : ℝ) ^ a) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ b) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop a hb).const_mul_left c |>.comp_tendsto
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have h := hl.bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hg : 0 ≤ (N : ℝ) ^ b := Real.rpow_nonneg (by positivity) b
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hN
  simp only [one_mul] at hN
  calc
    c * Real.log (N : ℝ) ^ a ≤ |c * Real.log (N : ℝ) ^ a| := le_abs_self _
    _ ≤ |(N : ℝ) ^ b| := hN
    _ = (N : ℝ) ^ b := abs_of_nonneg hg

end MobiusHeisenberg.PeriodicModel.Eventually

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

lemma window_nat_card_bounds {N d : ℕ} (hd : 1 ≤ d) (hNd : 2 * d ≤ N) :
    N / d + (2 * N / d - N / d) = 2 * N / d ∧
    (N : ℝ) / (2 * d) ≤ ((2 * N / d - N / d : ℕ) : ℝ) ∧
    ((2 * N / d - N / d : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / d) := by
  have hdpos : 0 < d := by omega
  have hab : N / d ≤ 2 * N / d := Nat.div_le_div_right (by omega)
  have hba : 2 * (N / d) ≤ 2 * N / d := by
    apply Nat.le_div_iff_mul_le hdpos |>.mpr
    nlinarith [Nat.div_mul_le_self N d]
  have hy : N / d ≤ 2 * N / d - N / d := by omega
  have ha1 : 1 ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hdpos]
    nlinarith
  have hdreal : (0 : ℝ) < (d : ℝ) := by positivity
  have hNa : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdreal).mpr
    have h := Nat.lt_mul_div_succ N hdpos
    exact_mod_cast (by simpa [Nat.cast_add, Nat.cast_mul, mul_comm] using h)
  have hdiv2 : (2 : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hdreal).mpr (by exact_mod_cast hNd)
  have hlower : (N : ℝ) / (2 * (d : ℝ)) ≤ ((2 * N / d - N / d : ℕ) : ℝ) := by
    have hy' : ((N / d : ℕ) : ℝ) ≤ ((2 * N / d - N / d : ℕ) : ℝ) := by exact_mod_cast hy
    have ha1' : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast ha1
    have hhalf : (N : ℝ) / (2 * (d : ℝ)) = ((N : ℝ) / (d : ℝ)) / 2 := by field_simp
    rw [hhalf]
    nlinarith
  have hb : 2 * N / d ≤ 2 * (N / d) + 1 := by
    have hlt : 2 * N / d < 2 * (N / d) + 2 := by
      apply (Nat.div_lt_iff_lt_mul hdpos).mpr
      have h := Nat.lt_mul_div_succ N hdpos
      nlinarith
    omega
  have hupper : ((2 * N / d - N / d : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / d) := by
    have hb' : ((2 * N / d : ℕ) : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast hb
    have ha1' : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast ha1
    have hle' : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdreal).mpr hle'
    rw [Nat.cast_sub hab]
    nlinarith
  exact ⟨by omega, hlower, hupper⟩

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

open MobiusHeisenberg.PeriodicModel
open scoped BigOperators

lemma eventually_large_conductor_sum
    {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
    (hM : MobiusHeisenberg.PeriodicModel.moment_bound) {CX m : ℝ} (hCX : 0 ≤ CX) (hm : 0 ≤ m) (hX : MobiusHeisenberg.PeriodicModel.has_poly_cover X CX m)
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s) (hS : MobiusHeisenberg.PeriodicModel.poly_lip S K s)
    {F : X → ℂ} {KF : ℝ≥0} (hF : LipschitzWith KF F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    {B A E : ℝ} (hB : 0 < B) (hA : 0 < A)
    {k : ℕ} (hk : 1 ≤ k) (hkp : s * m < (k : ℝ))
    (hAmain : ((k : ℝ) - s * m) * A > s * m * B + 2 * m + 4 * k)
    (hE : E / 4 > s * m * (B + A) + 2 * m + A * (k : ℝ) * (k * 2 - 1) + 4 * k) :
    ∀ᶠ N : ℕ in atTop, ∀ d Q : ℕ, 1 ≤ d → 1 ≤ Q →
      (d : ℝ) ≤ Real.log N ^ B → ((d * Q : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ χ : DirichletCharacter ℝ Q, Real.log N ^ E < (χ.conductor : ℝ) → ∀ (α : ι) (z : X),
      ‖∑ n ∈ Ioc (N / d) (2 * N / d), ((χ (n : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * n] z)‖
        ≤ 5 * ((N : ℝ) / d) * Real.log N ^ (-2 : ℝ) := by
  classical
  let p0 : ℝ := s * m
  let Kexp : ℕ := k * (2 * k - 1)
  let uNet : ℝ := p0 * (B + A) + 2 * m
  let vp : ℝ := -(2 : ℝ) * ((2 * k : ℕ) : ℝ)
  let C0 : ℝ := |Classical.choose (hM k hk)|
  let Cnet : ℝ := CX * (4 * ((KF : ℝ) + 1) * ((K : ℝ) + 1) * (2 : ℝ) ^ s) ^ m
  let CT : ℝ := Cnet * (2 : ℝ) ^ p0
  let CW : ℝ := CT * C0 * (2 : ℝ) ^ (Kexp : ℝ)
  let Cfac : ℝ := (((k + k).factorial : ℕ) : ℝ)
  let CD : ℝ := CT * Cfac
  let Cq : ℝ := 2 * CT * C0
  have hkcast : vp = -4 * (k : ℝ) := by
    have hc : (((2 * k : ℕ) : ℝ)) = 2 * (k : ℝ) := by norm_cast
    dsimp [vp]
    rw [hc]
    ring
  have hvk : uNet - A * (k : ℝ) < vp := by
    rw [hkcast]
    dsimp [uNet, p0]
    have hh := hAmain
    ring_nf at hh ⊢
    nlinarith [hh]
  have hvK : uNet + A * (Kexp : ℝ) - E / 4 < vp := by
    have hK : (Kexp : ℝ) = (k : ℝ) * (2 * (k : ℝ) - 1) := by
      dsimp [Kexp]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      norm_cast
    rw [hkcast, hK]
    dsimp [uNet, p0]
    have hh := hE
    ring_nf at hh ⊢
    linarith
  have hvneg : vp < 0 := by
    dsimp [vp]
    have : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    nlinarith
  filter_upwards [ceil_log_bounds hA, eventually_ge_atTop (1 : ℕ),
    eventually_const_mul_log_rpow_le_log_rpow (16 * CD) (uNet - A * (k : ℝ)) vp hvk,
    eventually_const_mul_log_rpow_le_log_rpow (16 * CW)
      (uNet + A * (Kexp : ℝ) - E / 4) vp hvK,
    eventually_log_rpow_le_rpow uNet (by norm_num : (0 : ℝ) < 9 / 20),
    MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_le_nat_rpow (8 * Cq) (-vp) (by norm_num : (0 : ℝ) < 9 / 20),
    MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_le_nat_rpow 64 (A + B + 2) (by norm_num : (0 : ℝ) < 1),
    MobiusHeisenberg.PeriodicModel.Eventually.const_mul_log_rpow_le_nat_rpow 2 B (by norm_num : (0 : ℝ) < 1)] with
    N hc hN1 hdiagPow hweilPow hq1 hq2 hslide htwo_filter
  rcases hc with ⟨hx1, hLlo, hLhi⟩
  intro d Q hd hQ hdlog hdQ χ hχr α z
  let x : ℝ := Real.log (N : ℝ)
  have hx : 0 < x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := hx.le
  let η : ℝ := x ^ (-2 : ℝ)
  let L : ℕ := Nat.ceil (x ^ A)
  let Y : ℕ := 2 * N / d - N / d
  let o : ℕ := N / d + 1
  have hη : 0 < η := Real.rpow_pos_of_pos hx _
  have hη1 : η ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hxpow : 1 ≤ x ^ A := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx1 hA.le
  have hL : 1 ≤ L := by
    have hreal : (1 : ℝ) ≤ (L : ℝ) := hxpow.trans hLlo
    exact_mod_cast hreal
  have hdL : 1 ≤ d * L := by nlinarith
  have hdCast : (d : ℝ) ≤ x ^ B := hdlog
  have htwo : (2 : ℝ) * x ^ B ≤ (N : ℝ) := by simpa using htwo_filter
  have hNd : 2 * d ≤ N := by
    have h : (d : ℝ) * 2 ≤ x ^ B * 2 := mul_le_mul_of_nonneg_right hdCast (by norm_num)
    have h' : (2 : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
      calc
        (2 : ℝ) * (d : ℝ) = (d : ℝ) * 2 := by ring
        _ ≤ x ^ B * 2 := h
        _ = 2 * x ^ B := by ring
        _ ≤ (N : ℝ) := htwo
    exact_mod_cast h' 

  obtain ⟨T, hTcard0, hcover0⟩ := poly_net (hCX := hCX) (hm := hm) (hX := hX)
    (hs := hs) (hS := hS) (hF := hF) (hη := hη) (hη1 := hη1) (hdL := hdL)
  have hwindow := window_nat_card_bounds (N := N) (d := d) hd hNd
  have hYlower : (N : ℝ) / (2 * (d : ℝ)) ≤ (Y : ℝ) := hwindow.2.1
  have hYupper : (Y : ℝ) ≤ 2 * ((N : ℝ) / (d : ℝ)) := hwindow.2.2
  have hYpos : (0 : ℝ) < (Y : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) / (2 * (d : ℝ)) := by positivity
    exact this.trans_le hYlower
  have hηpow : η ^ (2 * k) = x ^ vp := by
    dsimp [η, vp]
    rw [← Real.rpow_natCast (x ^ (-2 : ℝ)) (2 * k),
      ← Real.rpow_mul (x := x) hx0 (-2) (((2 * k : ℕ) : ℝ))]

  have hTcard : (T.card : ℝ) ≤ CT * x ^ uNet := by
    calc
      _ ≤ Cnet * η ^ (-m) * ((d * L : ℕ) : ℝ) ^ p0 := hTcard0
      _ = Cnet * x ^ (2 * m) * ((d * L : ℕ) : ℝ) ^ p0 := by
        congr 2
        dsimp [η]
        rw [← Real.rpow_mul (x := x) hx0 (-2) (-m)]
        congr 1
        ring
      _ ≤ Cnet * x ^ (2 * m) * (2 * (x ^ (A + B))) ^ p0 := by
        gcongr
        have hLd : (L : ℝ) ≤ 2 * x ^ A := hLhi
        have hprod : ((d * L : ℕ) : ℝ) ≤ 2 * x ^ (A + B) := by
          rw [Nat.cast_mul]
          calc
            (d : ℝ) * (L : ℝ) ≤ x ^ B * (2 * x ^ A) :=
              mul_le_mul hdCast hLd (by positivity) (by positivity)
            _ = 2 * x ^ (A + B) := by
              rw [show A + B = B + A by ring, Real.rpow_add hx]
              ring
        exact hprod
      _ = CT * x ^ uNet := by
        rw [Real.mul_rpow (x := 2) (y := x ^ (A + B)) (by norm_num) (Real.rpow_nonneg hx0 (A + B)),
          ← Real.rpow_mul (x := x) hx0 (A + B) p0]
        have hu : uNet = 2 * m + p0 * (A + B) := by dsimp [uNet]; ring
        rw [hu, Real.rpow_add hx]
        dsimp [CT]
        ring_nf
  let R0 : ℝ := Cfac / (L : ℝ) ^ k + C0 *
    ((L : ℝ) ^ Kexp * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) + (Q : ℝ) / (Y : ℝ))
  have hR0 : 0 ≤ R0 := by
    dsimp [R0]
    positivity
  have hdiag : (T.card : ℝ) * (Cfac / (L : ℝ) ^ k) ≤ x ^ vp / 3 := by
    have hpowle : (x ^ A) ^ k ≤ (L : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hLlo k
    have hpow : (x ^ A) ^ k = x ^ (A * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (x := x) hx0 A (k : ℝ)]
    have hdiv : Cfac / (L : ℝ) ^ k ≤ Cfac * x ^ (-A * (k : ℝ)) := by
      calc
        _ ≤ Cfac / (x ^ A) ^ k := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpowle
        _ = Cfac * x ^ (-A * (k : ℝ)) := by
          rw [hpow, div_eq_mul_inv,
            show -A * (k : ℝ) = -(A * (k : ℝ)) by ring, Real.rpow_neg hx0]
    have hTcU : (T.card : ℝ) ≤ CT * x ^ uNet := hTcard
    generalize hu : uNet = U
    calc
      _ ≤ (CT * x ^ U) * (Cfac * x ^ (-A * (k : ℝ))) := by
        rw [hu] at hTcU
        exact mul_le_mul hTcU hdiv (by positivity) (by positivity)
      _ = CD * x ^ (U - A * (k : ℝ)) := by
        calc
          _ = CT * Cfac * (x ^ U * x ^ (-A * (k : ℝ))) := by ring
          _ = CT * Cfac * x ^ (U + (-A * (k : ℝ))) := by rw [Real.rpow_add hx]
          _ = CD * x ^ (U + (-A * (k : ℝ))) := rfl
          _ = CD * x ^ (U - A * (k : ℝ)) := by
            apply congrArg (fun z : ℝ => CD * x ^ z)
            ring
      _ ≤ x ^ vp / 3 := by
        rw [← hu]
        dsimp [x] at hdiagPow ⊢
        calc
          CD * Real.log N ^ (uNet - A * (k : ℝ)) =
              (16 * CD * Real.log N ^ (uNet - A * (k : ℝ))) / 16 := by ring
          _ ≤ Real.log N ^ vp / 16 :=
            div_le_div_of_nonneg_right hdiagPow (by norm_num)
          _ ≤ Real.log N ^ vp / 3 :=
            div_le_div_of_nonneg_left
              (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ Real.log N) vp) (by norm_num) (by norm_num)
  have hχpos : (0 : ℝ) < (χ.conductor : ℝ) := by
    have hxe : 0 ≤ x ^ E := Real.rpow_nonneg hx0 E
    exact lt_of_le_of_lt hxe hχr
  have hrneg : (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) ≤ x ^ (-E / 4) := by
    calc
      _ ≤ (x ^ E) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx E) hχr.le (by norm_num)
      _ = x ^ (-E / 4) := by
        rw [← Real.rpow_mul hx0]
        congr 1
        ring
  have hLpow : (L : ℝ) ^ Kexp ≤ (2 * x ^ A) ^ Kexp :=
    pow_le_pow_left₀ (by positivity) hLhi Kexp
  have hweil : (T.card : ℝ) *
      (C0 * ((L : ℝ) ^ Kexp * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)))) ≤ x ^ vp / 3 := by
    have hprod : (2 * x ^ A) ^ Kexp =
        (2 : ℝ) ^ (Kexp : ℝ) * x ^ (A * (Kexp : ℝ)) := by
      rw [← Real.rpow_natCast (2 * x ^ A) Kexp,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hx0 A),
        ← Real.rpow_mul (x := x) hx0 A (Kexp : ℝ), Real.rpow_natCast]
    have hTcU : (T.card : ℝ) ≤ CT * x ^ uNet := hTcard
    generalize hu : uNet = U
    calc
      _ ≤ (CT * x ^ U) * (C0 * ((2 * x ^ A) ^ Kexp * x ^ (-E / 4))) := by
        rw [hu] at hTcU
        apply mul_le_mul hTcU _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul hLpow hrneg (by positivity) (by positivity)
      _ = CW * x ^ (U + A * (Kexp : ℝ) - E / 4) := by
        rw [hprod]
        calc
          _ = CT * C0 * (2 : ℝ) ^ (Kexp : ℝ) *
              (x ^ U * x ^ (A * (Kexp : ℝ)) * x ^ (-E / 4)) := by ring
          _ = CT * C0 * (2 : ℝ) ^ (Kexp : ℝ) *
              x ^ (U + A * (Kexp : ℝ) + (-E / 4)) := by
            rw [Real.rpow_add hx, Real.rpow_add hx]
          _ = CW * x ^ (U + A * (Kexp : ℝ) + (-E / 4)) := rfl
          _ = CW * x ^ (U + A * (Kexp : ℝ) - E / 4) := by
            apply congrArg (fun z : ℝ => CW * x ^ z)
            ring
      _ ≤ x ^ vp / 3 := by
        rw [← hu]
        dsimp [x] at hweilPow ⊢
        calc
          CW * Real.log N ^ (uNet + A * (Kexp : ℝ) - E / 4) =
              (16 * CW * Real.log N ^ (uNet + A * (Kexp : ℝ) - E / 4)) / 16 := by ring
          _ ≤ Real.log N ^ vp / 16 :=
            div_le_div_of_nonneg_right hweilPow (by norm_num)
          _ ≤ Real.log N ^ vp / 3 :=
            div_le_div_of_nonneg_left
              (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ Real.log N) vp) (by norm_num) (by norm_num)
  have hqratio : (Q : ℝ) / (Y : ℝ) ≤ 2 * (N : ℝ) ^ (-9 / 10 : ℝ) :=
    conductor_ratio_bound hN1 hd hdQ hYlower
  have hq : (T.card : ℝ) * (C0 * ((Q : ℝ) / (Y : ℝ))) ≤ x ^ vp / 3 := by
    have hfirst : (T.card : ℝ) * (C0 * ((Q : ℝ) / (Y : ℝ))) ≤
        Cq * x ^ uNet * (N : ℝ) ^ (-9 / 10 : ℝ) := by
      calc
        _ ≤ (CT * x ^ uNet) * (C0 * (2 * (N : ℝ) ^ (-9 / 10 : ℝ))) :=
          mul_le_mul hTcard (mul_le_mul_of_nonneg_left hqratio (abs_nonneg _)) (by positivity) (by positivity)
        _ = Cq * x ^ uNet * (N : ℝ) ^ (-9 / 10 : ℝ) := by dsimp [Cq]; ring
    have hqprod := mul_le_mul hq1 hq2 (by positivity) (by positivity)
    have hNpow : (N : ℝ) ^ (9 / 20 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) *
        (N : ℝ) ^ (-9 / 10 : ℝ) = 1 := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N)),
        ← Real.rpow_add (by exact_mod_cast (by omega : 0 < N))]
      norm_num
    have hq8 : 8 * Cq * x ^ uNet * (N : ℝ) ^ (-9 / 10 : ℝ) ≤ x ^ vp := by
      have hh := mul_le_mul_of_nonneg_right hqprod (Real.rpow_nonneg (Nat.cast_nonneg N) (-9 / 10 : ℝ))
      rw [Real.rpow_add hx] at hh
      have hneg : x ^ (-vp) = (x ^ vp)⁻¹ := by
        rw [Real.rpow_neg hx0]
      rw [hneg, hNpow] at hh
      have hxp : 0 < x ^ vp := Real.rpow_pos_of_pos hx vp
      have hhh := mul_le_mul_of_nonneg_right hh hxp.le
      have hux : x ^ uNet = x ^ (p0 * (B + A)) * x ^ (2 * m) := by
        dsimp [uNet, p0]
        rw [show p0 * (B + A) + 2 * m = 2 * m + p0 * (B + A) by ring, Real.rpow_add hx]
        ring
      rw [← hux] at hhh
      have hhh' : 8 * Cq * x ^ uNet * (N : ℝ) ^ (-9 / 10 : ℝ) ≤ 1 * x ^ vp := by
        calc
          _ = (8 * Cq * x ^ uNet * (N : ℝ) ^ (-9 / 10 : ℝ)) *
              ((x ^ vp)⁻¹ * x ^ vp) := by field_simp [hxp.ne']
          _ = 8 * Cq * x ^ uNet * (N : ℝ) ^ (-9 / 10 : ℝ) := by
            rw [inv_mul_cancel₀ hxp.ne', mul_one]
          _ = (x ^ uNet * (8 * Cq * (x ^ vp)⁻¹) * (N : ℝ) ^ (-9 / 10 : ℝ)) * x ^ vp := by
            field_simp [hxp.ne']
          _ ≤ 1 * x ^ vp := hhh
      simpa only [one_mul] using hhh' 
    exact le_trans hfirst (by nlinarith)
  have hD : (T.card : ℝ) * R0 ≤ η ^ (2 * k) := by
    calc
      _ = (T.card : ℝ) * (Cfac / (L : ℝ) ^ k) +
          (T.card : ℝ) * (C0 * ((L : ℝ) ^ Kexp * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)))) +
          (T.card : ℝ) * (C0 * ((Q : ℝ) / (Y : ℝ))) := by dsimp [R0]; ring
      _ ≤ x ^ vp / 3 + x ^ vp / 3 + x ^ vp / 3 := add_le_add (add_le_add hdiag hweil) hq
      _ ≤ x ^ vp := by have : 0 ≤ x ^ vp := Real.rpow_nonneg hx0 vp; linarith
      _ = η ^ (2 * k) := hηpow.symm
  have hD0 : 0 ≤ (T.card : ℝ) * R0 := mul_nonneg (Nat.cast_nonneg _) hR0
  have hρ : (((T.card : ℝ) * R0) ^ (1 / ((2 * k : ℕ) : ℝ))) ≤ η := by
    have hp : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    have hDp : (T.card : ℝ) * R0 ≤ η ^ (((2 * k : ℕ) : ℝ)) := by
      simpa only [Real.rpow_natCast] using hD
    exact rpow_rpow_inv_le hη.le hD0 hDp hp
  have hslideN : 2 * (L : ℝ) + 4 ≤ (Y : ℝ) * η / 4 := by
    have hLeight : 2 * (L : ℝ) + 4 ≤ 8 * x ^ A := by
      have h4 : (4 : ℝ) ≤ 4 * x ^ A := by nlinarith
      nlinarith
    have hbase : (2 * (L : ℝ) + 4) * (8 * x ^ 2) ≤ 64 * x ^ (A + 2) := by
      calc
        _ ≤ (8 * x ^ A) * (8 * x ^ 2) := mul_le_mul_of_nonneg_right hLeight (by positivity)
        _ = 64 * x ^ (A + 2) := by
          rw [Real.rpow_add hx, ← Real.rpow_natCast x 2]
          ring_nf
    have hstepD : ((2 * (L : ℝ) + 4) * (d : ℝ)) * (8 * x ^ 2) ≤ (N : ℝ) := by
      calc
        _ = ((2 * (L : ℝ) + 4) * (8 * x ^ 2)) * (d : ℝ) := by ring
        _ ≤ (64 * x ^ (A + 2)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
        _ ≤ (64 * x ^ (A + 2)) * x ^ B :=
          mul_le_mul_of_nonneg_left hdCast (by positivity)
        _ = 64 * x ^ ((A + 2) + B) := by
          rw [Real.rpow_add (x := x) hx (A + 2) B]
          ring
        _ = 64 * x ^ (A + B + 2) := by congr 2; ring
        _ ≤ (N : ℝ) := by simpa using hslide
    have hNdY : (N : ℝ) / (d : ℝ) ≤ 2 * (Y : ℝ) := by
      calc
        (N : ℝ) / (d : ℝ) = 2 * ((N : ℝ) / (2 * (d : ℝ))) := by field_simp
        _ ≤ 2 * (Y : ℝ) := mul_le_mul_of_nonneg_left hYlower (by norm_num)
    calc
      2 * (L : ℝ) + 4 = (((2 * (L : ℝ) + 4) * (d : ℝ)) * (8 * x ^ 2)) /
          ((d : ℝ) * (8 * x ^ 2)) := by field_simp
      _ ≤ (N : ℝ) / ((d : ℝ) * (8 * x ^ 2)) :=
        div_le_div_of_nonneg_right hstepD (by positivity)
      _ = ((N : ℝ) / (d : ℝ)) / (8 * x ^ 2) := by field_simp
      _ ≤ (2 * (Y : ℝ)) / (8 * x ^ 2) :=
        div_le_div_of_nonneg_right hNdY (by positivity)
      _ = ((Y : ℝ) / 4) * (x ^ 2)⁻¹ := by
        field_simp
        ring
      _ = ((Y : ℝ) / 4) * x ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx0]
        norm_num
      _ = (Y : ℝ) * η / 4 := by dsimp [η]; ring
  have hmoment : (∑ M ∈ range Y, ∑ y ∈ T,
      ‖block_corr o χ (fun h : Fin L => F ((S α)^[d * ((h : ℕ) + 1)] y)) M / (L : ℂ)‖ ^ (2 * k)) ≤
        (Y : ℝ) * ((T.card : ℝ) * R0) := by
    let MExpr : ℝ := (((k + k).factorial : ℕ) : ℝ) * (Y : ℝ) / (L : ℝ) ^ k +
      |Classical.choose (hM k hk)| *
        ((L : ℝ) ^ (k * (2 * k - 1)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ))
    have hmax : (∑ M ∈ range Y, ∑ y ∈ T,
        ‖block_corr o χ (fun h : Fin L => F ((S α)^[d * ((h : ℕ) + 1)] y)) M / (L : ℂ)‖ ^ (2 * k)) ≤
        (T.card : ℝ) * MExpr := by
      exact max_moment_sum_net_le (T := T) (Y := Y) hM hk hQ hL (by simp [o]) χ
        (fun (y : X) (h : Fin L) => F ((S α)^[d * ((h : ℕ) + 1)] y))
        (fun (y : X) (h : Fin L) => hF1 ((S α)^[d * ((h : ℕ) + 1)] y))
    calc
      _ ≤ (T.card : ℝ) * MExpr := hmax
      _ = (Y : ℝ) * ((T.card : ℝ) * R0) := by
        dsimp [MExpr, R0]
        field_simp
        ring
  let w : X := (S α)^[d * (N / d + 1)] z
  have hdet := correlation_bound_of_net (k := k) (Q := Q) (L := L) (o := o) (Y := Y) (d := d)
    hM hk hQ hL (by simp [o]) χ hF1 hR0 T (w := w) hcover0 hmoment
  have hsum : (∑ n ∈ Ioc (N / d) (2 * N / d),
      ((χ (n : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * n] z)) =
      ∑ r ∈ range Y, ((χ ((o + r : ℕ) : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * r] w) := by
    rw [← hwindow.1]
    rw [sum_ioc_add_range]
    apply Finset.sum_congr rfl
    intro r hr
    have hidx : o + r = N / d + r + 1 := by dsimp [o]; omega
    have hiter : d * (N / d + r + 1) = d * r + d * (N / d + 1) := by ring
    rw [hidx, hiter, Function.iterate_add_apply]
  rw [hsum]
  have hfinal : ‖∑ r ∈ range Y, ((χ ((o + r : ℕ) : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * r] w)‖ ≤
      2 * (Y : ℝ) * η := by
    have hdet' : ‖∑ r ∈ range Y, ((χ ((o + r : ℕ) : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * r] w)‖ ≤
        (Y : ℝ) * η / 4 + (Y : ℝ) * η + 2 * (L : ℝ) + 4 := by
      calc
        _ ≤ (Y : ℝ) * η / 4 + (Y : ℝ) * (((T.card : ℝ) * R0) ^ (1 / ((2 * k : ℕ) : ℝ))) +
            2 * (L : ℝ) + 4 := hdet
        _ ≤ (Y : ℝ) * η / 4 + (Y : ℝ) * η + 2 * (L : ℝ) + 4 := by
          have hh := mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg Y)
          linarith
    nlinarith [hslideN]
  calc
    _ ≤ 2 * (Y : ℝ) * η := hfinal
    _ ≤ 4 * ((N : ℝ) / (d : ℝ)) * η := by nlinarith
    _ ≤ 5 * ((N : ℝ) / (d : ℝ)) * Real.log N ^ (-2 : ℝ) := by
      have hn : 0 ≤ (N : ℝ) / (d : ℝ) := by positivity
      have he : η = Real.log N ^ (-2 : ℝ) := rfl
      rw [he]
      nlinarith

end MobiusHeisenberg.PeriodicModel.LargeConductor
