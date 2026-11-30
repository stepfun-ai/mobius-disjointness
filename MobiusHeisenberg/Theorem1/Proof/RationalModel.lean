import Mathlib
import MobiusHeisenberg.Theorem1.Heisenberg
import MobiusHeisenberg.Lemma6.Proof
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Heisenberg.TopologyAndChains
import MobiusHeisenberg.Theorem1.Proof.Approx

open scoped NNReal ArithmeticFunction.Moebius
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma exists_rational_observable
    {a b c : UnitAddCircle → ℝ}
    (ha : ContDiff ℝ 1 (fun t : ℝ => a (t : UnitAddCircle)))
    (hb : ContDiff ℝ 1 (fun t : ℝ => b (t : UnitAddCircle)))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c (t : UnitAddCircle)))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L : ℝ≥0) (hL : LipschitzWith L F)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    ∃ C : ℝ≥0, ∀ (P Q : ℕ), P ≤ Q → 1 ≤ Q →
      ∃ (Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ) (K : ℝ≥0),
        (∀ z, ‖Ψ z‖ ≤ 1) ∧ (K : ℝ) ≤ (C : ℝ) * (Q : ℝ) ^ 2 * (L : ℝ) ∧
        LipschitzWith K Ψ ∧
        ∀ x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold,
          ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq, ∀ h : ℕ,
            F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) ((P : ℝ) / Q))^[h] x) = Ψ (o h) := by
  obtain ⟨C, hC⟩ := MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.observable_lipschitz_with
    (Y := MobiusHeisenberg.Heisenberg.Nilmanifold) (act := MobiusHeisenberg.Heisenberg.Nilmanifold.rmul) metric_action_rmul a b c ha hb hc
  refine ⟨C, ?_⟩
  intro P Q hPQ hQ
  obtain ⟨Ψ, hΨbound, hΨlip, hΨeq⟩ := hC P Q hPQ hQ F
  refine ⟨Ψ, C * (Q : ℝ≥0) ^ 2 * L, hΨbound 1 hF, ?_, hΨlip L hL, ?_⟩
  simp
  · intro x
    let t : ℝ := Quotient.out x.1
    let y : MobiusHeisenberg.Heisenberg.Nilmanifold := x.2
    let r : MobiusHeisenberg.Heisenberg.Group := MobiusHeisenberg.Heisenberg.Group.rpow (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.period_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) P Q t) (1 / Q)
    have ht : (t : UnitAddCircle) = x.1 := Quotient.out_eq x.1
    have hr : r ^ Q = ((List.range Q).map fun j : ℕ =>
        MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c ((t : UnitAddCircle) + j • (((P : ℝ) / Q : ℝ) : UnitAddCircle))).prod := by
      dsimp [r]
      rw [MobiusHeisenberg.Heisenberg.Group.pow_rpow_one_div _ hQ, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.period_product_eq_list_product]
    let o : ℕ → MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle := fun h =>
      (y.rmul (r ^ h), (((h : ℝ) / Q : ℝ) : UnitAddCircle), (t : UnitAddCircle))
    refine ⟨o, ?_, ?_⟩
    · dsimp [o]
      refine ⟨y, r, 0, (((1 : ℝ) / Q : ℝ) : UnitAddCircle), (t : UnitAddCircle), ?_⟩
      intro h
      simp [div_eq_mul_inv ]
    · intro h
      have hx : x = ((t : UnitAddCircle), y) := by
        apply Prod.ext
        · exact ht.symm
        · rfl
      rw [hx]
      rw [MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.iterate_eq_lifted_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) ((P : ℝ) / Q) t y h]
      simpa [o, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.product_lift_eq_list_product] using hΨeq t y h r hr

lemma exists_observable_base_change
    {a b c : UnitAddCircle → ℝ}
    (ha : ContDiff ℝ 1 (fun t : ℝ => a (t : UnitAddCircle)))
    (hb : ContDiff ℝ 1 (fun t : ℝ => b (t : UnitAddCircle)))
    (hc : ContDiff ℝ 1 (fun t : ℝ => c (t : UnitAddCircle)))
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L : ℝ≥0) (hL : LipschitzWith L F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (α β : ℝ) (h : ℕ) (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[h] x) - F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h] x)‖ ≤
        D * (h : ℝ) ^ 3 * |α - β| := by
  obtain ⟨M, hM1, hM⟩ := MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.exists_bounded_lipschitz_cocycle a b c ha hb hc
  let D : ℝ := (L : ℝ) * (1 + 5 * (1 : ℝ) * M ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro α β h x
  have hd := MobiusHeisenberg.Heisenberg.Skew.ProductEstimates.dist_iterate_base_le (Y := MobiusHeisenberg.Heisenberg.Nilmanifold)
    (act := MobiusHeisenberg.Heisenberg.Nilmanifold.rmul) (cN := 1) (cR := 1) (φ := MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c)
    metric_action_rmul hM hM1 α β h x
  rw [← MobiusHeisenberg.Heisenberg.Skew.ProductEstimates.skew_eq_gskew, ← MobiusHeisenberg.Heisenberg.Skew.ProductEstimates.skew_eq_gskew] at hd
  have hFd := hL.dist_le_mul
    ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[h] x) ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h] x)
  rw [dist_eq_norm] at hFd
  calc
    ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[h] x) - F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h] x)‖ ≤
        (L : ℝ) * dist ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[h] x)
          ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h] x) := hFd
    _ ≤ (L : ℝ) * ((1 + 5 * (1 : ℝ) * M ^ 2) * (h : ℝ) ^ 3 * |α - β|) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = D * (h : ℝ) ^ 3 * |α - β| := by dsimp [D]; ring

lemma exists_rational_approx_shift (α : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (P Q : ℕ) (γ : ℝ) (k : ℤ), 1 ≤ Q ∧ Q ≤ M ∧ P ≤ Q ∧
      (γ : UnitAddCircle) = (α : UnitAddCircle) ∧
      (γ = (P : ℝ) / Q ∨ ∃ (n : ℕ) (Q' : ℕ), M < Q' ∧
        Q' = MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) ∧
        (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n : ℝ) = (Q : ℝ) ∧
        |γ - (P : ℝ) / Q| ≤ 1 / ((Q : ℝ) * Q')) := by
  have hkzero (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨k, by simp [zsmul_eq_mul]⟩
  rcases MobiusHeisenberg.Heisenberg.ContinuedFraction.dichotomy' α hM with hsmall | hcross
  · obtain ⟨p, q, hq1, hqM, _, hpq⟩ := hsmall
    let r : ℤ := p % (q : ℤ)
    let k : ℤ := p / (q : ℤ)
    let P : ℕ := r.toNat
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have hr0 : 0 ≤ r := Int.emod_nonneg p hq0
    have hrlt : r < (q : ℤ) := Int.emod_lt_of_pos p (by omega)
    have hrP : (P : ℝ) = (r : ℝ) := by
      change (r.toNat : ℝ) = (r : ℝ)
      exact_mod_cast Int.toNat_of_nonneg hr0
    have hPQ : P ≤ q := ((Int.toNat_lt hr0).mpr hrlt).le
    have hpqr : (p : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast (Int.ediv_mul_add_emod p (q : ℤ)).symm
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have heq : (α - (k : ℝ)) - (P : ℝ) / q = 0 := by
      rw [hrP, hpq]
      field_simp
      nlinarith [hpqr]
    refine ⟨P, q, α - (k : ℝ), k, hq1, hqM, hPQ, ?_, Or.inl ?_⟩
    · rw [AddCircle.coe_sub, hkzero, sub_zero]
    · exact sub_eq_zero.mp heq
  · obtain ⟨n, hq, hq'⟩ := hcross
    let p : ℤ := MobiusHeisenberg.Heisenberg.ContinuedFraction.num α n
    let q : ℕ := MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n
    have hq1 : 1 ≤ q := MobiusHeisenberg.Heisenberg.ContinuedFraction.den_pos α n
    have hq0 : (q : ℤ) ≠ 0 := by omega
    let r : ℤ := p % (q : ℤ)
    let k : ℤ := p / (q : ℤ)
    let P : ℕ := r.toNat
    have hr0 : 0 ≤ r := Int.emod_nonneg p hq0
    have hrlt : r < (q : ℤ) := Int.emod_lt_of_pos p (by omega)
    have hrP : (P : ℝ) = (r : ℝ) := by
      change (r.toNat : ℝ) = (r : ℝ)
      exact_mod_cast Int.toNat_of_nonneg hr0
    have hPQ : P ≤ q := ((Int.toNat_lt hr0).mpr hrlt).le
    have hpqr : (p : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast (Int.ediv_mul_add_emod p (q : ℤ)).symm
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqnext : (0 : ℝ) < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := by
      exact_mod_cast MobiusHeisenberg.Heisenberg.ContinuedFraction.den_pos α (n + 1)
    have hlt : q < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) := by change MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n < _; omega
    have hMr : (M : ℝ) ≤ (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := by exact_mod_cast hq'.le
    have hbase : |(α - (k : ℝ)) - (P : ℝ) / q| ≤
        1 / ((q : ℝ) * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ)) := by
      have hid : (α - (k : ℝ)) - (P : ℝ) / q = α - (p : ℝ) / q := by
        rw [hrP]
        field_simp
        nlinarith [hpqr]
      rw [hid]
      exact MobiusHeisenberg.Heisenberg.ContinuedFraction.abs_sub_le_of_den_lt hlt
    refine ⟨P, q, α - (k : ℝ), k, hq1, show q ≤ M from hq, hPQ, ?_, Or.inr ?_⟩
    · rw [AddCircle.coe_sub, hkzero, sub_zero]
    · exact ⟨n, MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1), hq', rfl, rfl, hbase⟩

lemma orb_ytt_shift_closed : MobiusHeisenberg.Heisenberg.Skew.shift_closed MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq := by
  rintro o ⟨y, r, s, σ, t, ho⟩ M
  let y' : MobiusHeisenberg.Heisenberg.Nilmanifold := y.rmul (r ^ (-(M : ℤ)))
  let s' : UnitAddCircle := s - M • σ
  refine ⟨fun h => (y'.rmul (r ^ h), s' + h • σ, t), ?_, ?_⟩
  · exact ⟨y', r, s', σ, t, fun h => rfl⟩
  · intro h
    rw [ho]
    have hpow : r ^ (-(M : ℤ)) * r ^ (M + h) = r ^ h := by
      rw [← zpow_natCast r (M + h), ← zpow_add]
      simp
    dsimp [y', s']
    rw [MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_rmul, hpow]
    congr 2
    simp only [add_nsmul]
    abel

lemma norm_moebius_complex_le_one (n : ℕ) : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma window_model_of_rational_observable
    {a b c : UnitAddCircle → ℝ}
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ)
    (Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ)
    (α β γ : ℝ) (hγα : (γ : UnitAddCircle) = (α : UnitAddCircle))
    (D : ℝ) (hD : 0 ≤ D)
    (hbase : ∀ (u v : ℝ) (h : ℕ) (p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold),
      ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) u)^[h] p) - F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) v)^[h] p)‖ ≤
        D * (h : ℝ) ^ 3 * |u - v|)
    (hΨ : ∀ p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold, ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq, ∀ h : ℕ,
      F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h] p) = Ψ (o h))
    (N H : ℕ) (e : ℝ) (he : e = D * (H : ℝ) ^ 3 * |γ - β|)
    (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) :
    ∀ M ∈ Ico N (2 * N), ∃ o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq,
      ∀ n ∈ Ioc M (M + H),
        ‖((μ n : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) -
            ((μ n : ℤ) : ℂ) * Ψ (o n)‖ ≤
          e := by
  intro M hM
  obtain ⟨o, ho, heq⟩ := hΨ ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x)
  obtain ⟨o', ho', hshift⟩ := orb_ytt_shift_closed o ho M
  refine ⟨o', ho', ?_⟩
  intro n hn
  let h : ℕ := n - M
  have hn' := Finset.mem_Ioc.mp hn
  have hMh : M + h = n := by dsimp [h]; omega
  have hhH : h ≤ H := by dsimp [h]; omega
  have hiter : (MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x =
      (MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[h] ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x) := by
    rw [show n = h + M by omega]
    exact Function.iterate_add_apply _ _ _ _
  have hskew : MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) γ = MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α :=
    MobiusHeisenberg.Heisenberg.Skew.skew_product_congr (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) hγα
  have hdiff : ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) -
      F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h] ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x))‖ ≤
      D * (h : ℝ) ^ 3 * |γ - β| := by
    rw [hiter]
    simpa only [hskew] using hbase γ β h ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x)
  have heq' : F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h]
        ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x)) = Ψ (o' n) := by
    rw [heq, ← hMh, hshift]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_complex_le_one n
  calc
    ‖((μ n : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) -
        ((μ n : ℤ) : ℂ) * Ψ (o' n)‖ =
        ‖((μ n : ℤ) : ℂ) * (F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) -
          F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h]
            ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x)))‖ := by
      rw [heq', mul_sub]
    _ = ‖((μ n : ℤ) : ℂ)‖ * ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) -
          F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) β)^[h]
            ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[M] x))‖ := norm_mul _ _
    _ ≤ 1 * (D * (h : ℝ) ^ 3 * |γ - β|) :=
      mul_le_mul hμ hdiff (norm_nonneg _) zero_le_one
    _ ≤ e := by
      have hhR : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
      have hpow : (h : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hhR 3
      calc
        1 * (D * (h : ℝ) ^ 3 * |γ - β|) = D * (h : ℝ) ^ 3 * |γ - β| := one_mul _
        _ ≤ D * (H : ℝ) ^ 3 * |γ - β| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD) (abs_nonneg _)
        _ = e := he.symm

end MobiusHeisenberg.Heisenberg.Skew.Assembly
