import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Lemma2.LargeConductor
import MobiusHeisenberg.Lemma2.Eq10.LargeConductorAsymptotics


section

open Filter Asymptotics

namespace MobiusHeisenberg.PeriodicModel

lemma Eventually.le_log (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ Real.log (N : ℝ) := by
  have h : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h.eventually (Filter.eventually_ge_atTop c)

lemma Eventually.const_mul_log_rpow_le_rpow (c a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, c * Real.log (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have hl : (fun N : ℕ => Real.log (N : ℝ) ^ a) =o[Filter.atTop]
      (fun N : ℕ => (N : ℝ) ^ b) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop a hb).comp_tendsto
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop)
  have h := (hl.const_mul_left c).bound zero_lt_one
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hg : 0 ≤ (N : ℝ) ^ b := Real.rpow_nonneg (by positivity) b
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hN
  simp only [one_mul] at hN
  calc
    c * Real.log (N : ℝ) ^ a ≤ |c * Real.log (N : ℝ) ^ a| := le_abs_self _
    _ ≤ |(N : ℝ) ^ b| := hN
    _ = (N : ℝ) ^ b := abs_of_nonneg hg

lemma Eventually.const_mul_log_rpow_neg_le (c : ℝ) {γ c' : ℝ} (hγ : 0 < γ) (hc' : 0 < c') :
    ∀ᶠ N : ℕ in atTop, c * Real.log (N : ℝ) ^ (-γ) ≤ c' := by
  have hl : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (-γ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hγ).comp hl
  have hlt : ∀ᶠ y : ℝ in nhds 0, y < c' := eventually_lt_nhds hc'
  have hlt' : ∀ᶠ y : ℝ in nhds (c * 0), y < c' := by simpa using hlt
  have h := (hp.const_mul c).eventually hlt'
  exact h.mono fun _ hN => hN.le

end MobiusHeisenberg.PeriodicModel

end

section

open Finset Filter

open scoped NNReal ENNReal

namespace MobiusHeisenberg.PeriodicModel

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
    have hhalf : (N : ℝ) / (2 * (d : ℝ)) = ((N : ℝ) / (d : ℝ)) / 2 := by
      field_simp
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
      (le_div_iff₀ (by positivity)).mpr hle'
    rw [Nat.cast_sub hab]
    nlinarith
  exact ⟨by omega, hlower, hupper⟩

/-- The large-conductor part of Lemma 2: (8)–(10) give a `5(N/d)(log N)^{-2}` bound when `d ≤ (log N)^B` and the character conductor exceeds `(log N)^E`. -/
theorem LargeConductor.orbit_sum_bound {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
    (hM : moment_bound) {CX m : ℝ} (hCX : 0 ≤ CX) (hm : 0 ≤ m) (hX : has_poly_cover X CX m)
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s) (hS : poly_lip S K s)
    {F : X → ℂ} {KF : ℝ≥0} (hF : LipschitzWith KF F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ E : ℝ, 0 < E ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ d Q : ℕ, 1 ≤ d → 1 ≤ Q →
      (d : ℝ) ≤ Real.log N ^ B → ((d * Q : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ χ : DirichletCharacter ℝ Q, Real.log N ^ E < (χ.conductor : ℝ) → ∀ (α : ι) (z : X),
      ‖∑ n ∈ Ioc (N / d) (2 * N / d), ((χ (n : ZMod Q) : ℝ) : ℂ) * F ((S α)^[d * n] z)‖
        ≤ 5 * ((N : ℝ) / d) * Real.log N ^ (-2 : ℝ) := by
  classical
  obtain ⟨k, hkp⟩ := exists_nat_gt (s * m)
  have hk : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp [hk0] at hkp
    nlinarith
  have hkpos : (0 : ℝ) < (k : ℝ) - s * m := sub_pos.mpr hkp
  let A : ℝ := (s * m * B + 2 * m + 4 * (k : ℝ) + 1) / ((k : ℝ) - s * m)
  have hA : 0 < A := by
    have hnum : 0 < s * m * B + 2 * m + 4 * (k : ℝ) + 1 := by positivity
    exact div_pos hnum hkpos
  have hAmain : ((k : ℝ) - s * m) * A > s * m * B + 2 * m + 4 * (k : ℝ) := by
    dsimp [A]
    field_simp
    nlinarith
  let E : ℝ := 4 * (s * m * (B + A) + 2 * m + A * (k : ℝ) * (k * 2 - 1) + 4 * (k : ℝ) + 1)
  have hEpos : 0 < E := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : 0 ≤ (k : ℝ) * 2 - 1 := by nlinarith
    have ht1 : 0 ≤ s * m * (B + A) :=
      mul_nonneg (mul_nonneg hs hm) (add_nonneg hB.le hA.le)
    have ht2 : 0 ≤ A * (k : ℝ) * (k * 2 - 1) :=
      mul_nonneg (mul_nonneg hA.le (Nat.cast_nonneg k)) hk2
    have ht3 : 0 ≤ 2 * m := mul_nonneg (by norm_num) hm
    have ht4 : 0 ≤ 4 * (k : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg k)
    have hbr : 0 < s * m * (B + A) + 2 * m + A * (k : ℝ) * (k * 2 - 1) + 4 * (k : ℝ) + 1 := by
      nlinarith
    dsimp [E]
    positivity
  have hE : E / 4 > s * m * (B + A) + 2 * m + A * (k : ℝ) * (k * 2 - 1) + 4 * (k : ℝ) := by
    dsimp [E]
    nlinarith
  have hev := LargeConductor.eventually_large_conductor_sum
    (B := B) (A := A) (E := E) (k := k) hM hCX hm hX hs hS hF hF1 hB hA hk hkp hAmain hE
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨E, hEpos, N₀, fun N hN d Q hd hQ hdlog hdQ χ hχ α z =>
    hN₀ N hN d Q hd hQ hdlog hdQ χ hχ α z⟩

end MobiusHeisenberg.PeriodicModel

end
