import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Eq12.Window
import MobiusHeisenberg.External.KMT
import Mathlib
import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Eq12.Proof.WindowProof
import MobiusHeisenberg.Eq12.Proof.Estimate

/-! Derivation of (12) from the hybrid short-progression input (11). -/


section

open Finset MeasureTheory

namespace MobiusHeisenberg.ModelComparison

/-- The rounded number of points in a residue class differs from `h/k` by at most two. -/
lemma window_residue_count_sub_le {k a : ℕ} (hk : 0 < k) (ha : a < k) {x h : ℝ} (hx : 0 ≤ x)
    (hh : 0 ≤ h) : |(window_count k a x h : ℝ) - h / k| ≤ 2 := by
  exact abs_win_count_sub_le_aux hk ha hx hh

end MobiusHeisenberg.ModelComparison

end

section

open Finset MeasureTheory ArithmeticFunction

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

/-- Estimate (12) in the range needed for Lemma 3, obtained from `hybrid_subpower` by divisorwise application of (11) and a uniform rounding correction. -/
theorem windowed_average_of_hybrid_theorem (hK : MobiusHeisenberg.Literature.KMT.hybrid_subpower) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < 1 / 100 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ ρ' →
      ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ H : ℝ, (N : ℝ) ^ (1 - ρ') ≤ H → H ≤ N →
        1 / (N : ℝ) * ∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
          |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H| ≤ Real.sqrt ε * H + 4 * q := by
  classical
  obtain ⟨ρ, hρ, hρ100, X₀, hX₀⟩ := hK ε hε hε1
  let ρ' : ℝ := ρ / 2
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  have hρ'100 : ρ' < 1 / 100 := by dsimp [ρ']; linarith
  have hρ'1 : ρ' ≤ 1 := by dsimp [ρ']; linarith
  have hExp : 0 < 1 - ρ' := by linarith
  obtain ⟨nX, hnX⟩ := (((tendsto_rpow_atTop hExp).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop X₀).exists
  let N₀ : ℕ := max (Nat.ceil (max X₀ 1)) nX
  refine ⟨ρ', hρ', hρ'100, N₀, ?_⟩
  intro N hN q hq hqpow
  have hN1 : 1 ≤ N := by
    have hc : 1 ≤ Nat.ceil (max X₀ 1) := Nat.ceil_pos.mpr (by positivity)
    have hcN : Nat.ceil (max X₀ 1) ≤ N := (le_max_left _ _).trans hN
    exact hc.trans hcN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hq0 : 0 < q := by omega
  have hNpos : 0 < N := by omega
  have hnXN : nX ≤ N := (le_max_right _ _).trans hN
  have hXpow : X₀ ≤ (N : ℝ) ^ (1 - ρ') := by
    exact hnX.trans (Real.rpow_le_rpow (Nat.cast_nonneg nX)
      (by exact_mod_cast hnXN) hExp.le)
  have hqN : q ≤ 3 * N := by
    have hqR : (q : ℝ) ≤ (N : ℝ) := hqpow.trans (by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hN1R hρ'1))
    have : (q : ℝ) ≤ 3 * (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hex : ∀ d : ℕ, 0 < d → d ∣ q →
      ∃ z : (Σ χ : DirichletCharacter ℝ (q / d), ℝ),
        (z.2 = 0 ∨ z.2 = 1) ∧ ∀ h : ℝ,
          ((N : ℝ) / d) ^ (1 - ρ) ≤ h → h ≤ (N : ℝ) / d →
          (∫ y in (N : ℝ) / d..2 * ((N : ℝ) / d), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
            (kmt_residual N (q / d) d z.1 z.2
              ((N : ℝ) / d) h y b) ^ 2) ≤
            ε * (Nat.totient (q / d) : ℝ) * ((N : ℝ) / d) * (h / (q / d : ℕ)) ^ 2 := by
    intro d hd hdq
    have hprm := kmt_parameters (ρ := ρ) (ρ' := ρ') (N := N) (q := q)
      (d := d) (H := (N : ℝ) ^ (1 - ρ')) hρ (by linarith) rfl hNpos hN1R hq hd hdq hqpow
      le_rfl (by
        have hh := Real.rpow_le_rpow_of_exponent_le hN1R (show 1 - ρ' ≤ 1 by linarith)
        simpa only [Real.rpow_one] using hh)
    have hDq : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq0 hdq
    have hDpow : (d : ℝ) ≤ (N : ℝ) ^ ρ' := hDq.trans hqpow
    have hXbase : (N : ℝ) ^ (1 - ρ') ≤ (N : ℝ) / d := by
      have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hDR : (0 : ℝ) < d := by exact_mod_cast hd
      rw [Real.rpow_sub hNR, Real.rpow_one]
      exact div_le_div_of_nonneg_left hNR.le hDR hDpow
    have hrpos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd
    obtain ⟨χ, δ, hδ, hb⟩ := hX₀ ((N : ℝ) / d) (hXpow.trans hXbase)
      (q / d) d hrpos hd hprm.1
    refine ⟨⟨χ, δ⟩, hδ, ?_⟩
    intro h hh₁ hh₂
    exact hb h hh₁ hh₂
  let χδ : (d : ℕ) → (Σ χ : DirichletCharacter ℝ (q / d), ℝ) := fun d =>
    if h : 0 < d ∧ d ∣ q then Classical.choose (hex d h.1 h.2) else ⟨1, 0⟩
  let χ : (d : ℕ) → DirichletCharacter ℝ (q / d) := fun d => (χδ d).1
  let δ : ℕ → ℝ := fun d => (χδ d).2
  have hspec : ∀ d : ℕ, 0 < d → d ∣ q →
      (δ d = 0 ∨ δ d = 1) ∧ ∀ h : ℝ,
        ((N : ℝ) / d) ^ (1 - ρ) ≤ h → h ≤ (N : ℝ) / d →
        (∫ y in (N : ℝ) / d..2 * ((N : ℝ) / d), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
          (kmt_residual N (q / d) d (χ d) (δ d)
            ((N : ℝ) / d) h y b) ^ 2) ≤
          ε * (Nat.totient (q / d) : ℝ) * ((N : ℝ) / d) * (h / (q / d : ℕ)) ^ 2 := by
    intro d hd hdq
    dsimp [χ, δ, χδ]
    rw [dite_eq_left ⟨hd, hdq⟩]
    exact Classical.choose_spec (hex d hd hdq)
  have hδall : ∀ d, δ d = 0 ∨ δ d = 1 := by
    intro d
    by_cases hd : 0 < d ∧ d ∣ q
    · exact (hspec d hd.1 hd.2).1
    · left
      simp [δ, χδ, hd]
  let κ : ℕ → ℝ := fun d => δ d * MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d)
  have hκ : ∀ d, d ∣ q → κ d = δ d * MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d) := by intro d hd; rfl
  have hκprop : ∀ d : ℕ, d ∣ q → Squarefree d →
      κ d = MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d) ∨ κ d = 0 := by
    intro d hdq hsf
    rcases (hspec d (Nat.pos_of_dvd_of_pos hdq hq0) hdq).1 with h | h
    · right
      simp [κ, h]
    · left
      simp [κ, h]
  let θ : ℕ → ℝ := MobiusHeisenberg.PeriodicModel.theta q χ κ
  have hθmem : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q := MobiusHeisenberg.PeriodicModel.mem_theta_class_iff.mpr ⟨χ, κ, hκprop, rfl⟩
  have hKbound : ∀ d : ℕ, d ∈ q.divisors → 1 ≤ d → ∀ h : ℝ,
      ((N : ℝ) / d) ^ (1 - ρ) ≤ h → h ≤ (N : ℝ) / d →
      (∫ y in (N : ℝ) / d..2 * ((N : ℝ) / d), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
        (kmt_residual N (q / d) d (χ d) (δ d)
          ((N : ℝ) / d) h y b) ^ 2) ≤
        ε * (Nat.totient (q / d) : ℝ) * ((N : ℝ) / d) * (h / (q / d : ℕ)) ^ 2 := by
    intro d hd h1 h hh₁ hh₂
    exact (hspec d (by omega) (Nat.mem_divisors.mp hd).1).2 h hh₁ hh₂
  refine ⟨θ, hθmem, ?_⟩
  intro H hHlo hHN
  have hH : 0 ≤ H :=
    (Real.rpow_pos_of_pos (x := (N : ℝ)) (by exact_mod_cast hNpos) (1 - ρ')).le.trans hHlo
  have hmain := integral_sum_abs_residual_bound
    hρ (by linarith) rfl hε hN1 hq hqN hN1R hqpow hH hHlo hHN rfl hθmem hδall hκ hKbound
  let R : ℕ → ℝ → ℝ := fun a x =>
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
      θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))
  let C : ℕ → ℝ → ℝ := fun a x => θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))
  have hCint : ∀ a : ℕ, IntervalIntegrable (fun x => C a x)
      volume (N : ℝ) (2 * (N : ℝ)) := by
    intro a
    simpa only [C, mul_sub] using (intervalIntegrable_const (c := θ a * (H / (q : ℝ)))).sub
      ((interval_integrable_win_count q a hN1 hH hHN).const_mul (θ a))
  have hdecomp : ∀ (a : ℕ) (x : ℝ), |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H| =
      |R a x + C a x| := by
    intro a x
    dsimp [R, C]
    congr 1
    ring
  have hintRaw : IntervalIntegrable
      (fun x => ∑ a ∈ range q, |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H|)
      volume (N : ℝ) (2 * (N : ℝ)) := by
    have hh := IntervalIntegrable.sum (range q) (by
      intro a ha
      have hRC := (interval_integrable_residual a (Finset.mem_range.mp ha)
        hθmem hN1 hq hqN hH hHN).add (hCint a)
      have heq : Set.EqOn (fun x => R a x + C a x)
          (fun x => MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H)
          (Set.uIoc (N : ℝ) (2 * (N : ℝ))) := by
        intro x hx
        dsimp [R, C]
        ring
      exact ((intervalIntegrable_congr heq).mp hRC).abs)
    simpa only [Finset.sum_fn, hdecomp] using hh
  have hintAbsR : IntervalIntegrable (fun x => ∑ a ∈ range q, |R a x|)
      volume (N : ℝ) (2 * (N : ℝ)) := by
    simpa only [Finset.sum_fn] using (IntervalIntegrable.sum (range q) (by
      intro a ha
      exact interval_integrable_residual_abs a (Finset.mem_range.mp ha)
        hθmem hN1 hq hqN hH hHN))
  have hNle : (N : ℝ) ≤ 2 * (N : ℝ) := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have hcorr : ∀ x ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)), (∑ a ∈ range q, |C a x|) ≤ 4 * q := by
    intro x hx
    have hx0 : 0 ≤ x := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith [hx.1]
    have habs : ∀ a ∈ range q, |C a x| ≤ 4 := by
      intro a ha
      have ha' : a < q := Finset.mem_range.mp ha
      have hc := abs_win_count_sub_le_aux (k := q) (a := a)
        (by exact_mod_cast (show 0 < q by omega)) ha' hx0 hH
      have hc' : |H / (q : ℝ) - (window_count q a x H : ℝ)| ≤ 2 := by
        simpa only [abs_sub_comm] using hc
      have hθa : |θ a| ≤ 2 := MobiusHeisenberg.PeriodicModel.theta_abs_le_two hN1 (by omega) hqN hθmem a
      dsimp [C]
      rw [abs_mul]
      nlinarith [mul_le_mul hθa hc' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ ∑ _a ∈ range q, (4 : ℝ) := Finset.sum_le_sum habs
      _ = 4 * q := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; ring
  have hpoint : ∀ x ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)),
      (∑ a ∈ range q, |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H|) ≤
        (∑ a ∈ range q, |R a x|) + (4 * q : ℝ) := by
    intro x hx
    calc
      _ = ∑ a ∈ range q, |R a x + C a x| := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hdecomp a x
      _ ≤ ∑ a ∈ range q, (|R a x| + |C a x|) := by
        apply Finset.sum_le_sum
        intro a ha
        exact abs_add_le _ _
      _ = (∑ a ∈ range q, |R a x|) + ∑ a ∈ range q, |C a x| := Finset.sum_add_distrib
      _ ≤ _ := add_le_add le_rfl (hcorr x hx)
  have hInt := intervalIntegral.integral_mono_on hNle hintRaw
    (hintAbsR.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add hintAbsR intervalIntegrable_const,
    intervalIntegral.integral_const] at hInt
  have hconst : (2 * (N : ℝ) - (N : ℝ)) • (4 * (q : ℝ)) = 4 * (q : ℝ) * N := by
    simp only [smul_eq_mul]
    ring
  rw [hconst] at hInt
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  calc
    1 / (N : ℝ) * ∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H| ≤
        1 / (N : ℝ) * ((N : ℝ) * Real.sqrt ε * H + 4 * (q : ℝ) * N) :=
      mul_le_mul_of_nonneg_left (hInt.trans (add_le_add hmain le_rfl)) (by positivity)
    _ = Real.sqrt ε * H + 4 * q := by field_simp

end MobiusHeisenberg.ModelComparison

end
