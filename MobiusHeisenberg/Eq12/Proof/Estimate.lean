import MobiusHeisenberg.Eq12.Proof.CauchyAE
import MobiusHeisenberg.Eq12.Proof.KmtBound
import MobiusHeisenberg.Eq12.Proof.L2

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma integral_sum_abs_residual_bound {ρ ρ' ε : ℝ} {N q : ℕ}
    {χfam : (e : ℕ) → DirichletCharacter ℝ (q / e)} {δ : ℕ → ℝ} {κ : ℕ → ℝ}
    {θ : ℕ → ℝ} {H : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hρ' : ρ' = ρ / 2) (hε : 0 < ε)
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N)
    (hN1 : 1 ≤ (N : ℝ)) (hqpow : (q : ℝ) ≤ (N : ℝ) ^ ρ')
    (hH : 0 ≤ H) (hHlo : (N : ℝ) ^ (1 - ρ') ≤ H) (hHN : H ≤ (N : ℝ))
    (hθeq : θ = MobiusHeisenberg.PeriodicModel.theta q χfam κ) (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q)
    (hδ : ∀ d, δ d = 0 ∨ δ d = 1)
    (hκ : ∀ d, d ∣ q → κ d = δ d * MobiusHeisenberg.PeriodicModel.coefficient N q d (χfam d))
    (hbound : ∀ d : ℕ, d ∈ q.divisors → 1 ≤ d → ∀ h : ℝ,
      ((N : ℝ) / d) ^ (1 - ρ) ≤ h → h ≤ (N : ℝ) / d →
      (∫ y in (N : ℝ) / d..2 * ((N : ℝ) / d),
        ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
          (kmt_residual N (q / d) d (χfam d) (δ d) ((N : ℝ) / d) h y b) ^ 2) ≤
        ε * (Nat.totient (q / d) : ℝ) * ((N : ℝ) / d) * (h / (q / d : ℕ)) ^ 2) :
    (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))|) ≤
      (N : ℝ) * Real.sqrt ε * H := by
  classical
  let R : ℕ → ℝ → ℝ := fun a x =>
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
      θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))
  let X : ℕ → ℝ := fun d => (N : ℝ) / d
  let K : ℕ → ℝ := fun d => (d : ℝ) * (ε * (Nat.totient (q / d) : ℝ) * X d *
    ((H / (d : ℝ)) / (q / d : ℕ)) ^ 2)
  have hNle : (N : ℝ) ≤ 2 * (N : ℝ) := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have hgroup : ∀ d ∈ q.divisors,
      (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), |R (d * b) x|) ≤
        (N : ℝ) * Real.sqrt ε * (Nat.totient (q / d) : ℝ) * H / (q : ℝ) := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    by_cases hsf : Squarefree d
    · have hX1 : 1 ≤ X d := by
        have hDNat : d ≤ N := by
          have hqR : (q : ℝ) ≤ (N : ℝ) :=
            hqpow.trans (by
              simpa only [Real.rpow_one] using
                (Real.rpow_le_rpow_of_exponent_le hN1 (show ρ' ≤ 1 by rw [hρ']; linarith)))
          have hDqR : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdq
          exact_mod_cast (hDqR.trans hqR)
        dsimp [X]
        apply (le_div_iff₀ (by exact_mod_cast hdpos)).mpr
        simpa only [one_mul] using (show (d : ℝ) ≤ (N : ℝ) by exact_mod_cast hDNat)
      have hXp : X d = (N : ℝ) / d := rfl
      have hr : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hdpos
      have hHd0 : 0 ≤ H / (d : ℝ) := div_nonneg hH (Nat.cast_nonneg d)
      have hHdX : H / (d : ℝ) ≤ X d := div_le_div_of_nonneg_right hHN (Nat.cast_nonneg d)
      have hprm := kmt_parameters (ρ := ρ) (ρ' := ρ') (N := N) (q := q) (d := d) (H := H)
        hρ hρ1 hρ' (by omega) hN1 hq (by omega) hdq hqpow hHlo hHN
      have hδd : δ d = 0 ∨ δ d = 1 := hδ d
      have hbnd := hbound d hd (by omega) (H / (d : ℝ)) hprm.2.1 hprm.2.2
      have hsq_int : ∀ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
          (∫ x in (N : ℝ)..2 * (N : ℝ), (R (d * b) x) ^ 2) =
            (d : ℝ) * ∫ y in X d..2 * X d,
              (kmt_residual N (q / d) d (χfam d) (δ d) (X d) (H / (d : ℝ)) y b) ^ 2 := by
        intro b hb
        have hbr : b < q / d := (unit_res_mem.mp hb).1
        have hbc : Nat.Coprime b (q / d) := (unit_res_mem.mp hb).2
        have hdb : d * b < q := by
          have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
          rw [hqr]
          exact Nat.mul_lt_mul_of_pos_left hbr hdpos
        have hgd : Nat.gcd (d * b) q = d := by
          have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
          rw [hqr, Nat.gcd_mul_left, hbc.gcd_eq_one, Nat.mul_one]
        exact residual_sq_integral (d * b) hdpos hdq (by omega) (by omega) hbr rfl hgd hsf
          (hκ d hdq) hθeq hθ hH
      have hintR : ∀ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
          IntervalIntegrable (fun x => (R (d * b) x) ^ 2) volume (N : ℝ) (2 * (N : ℝ)) := by
        intro b hb
        have hdb : d * b < q := by
          have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
          rw [hqr]
          exact Nat.mul_lt_mul_of_pos_left (unit_res_mem.mp hb).1 hdpos
        exact interval_integrable_residual_sq (d * b) hdb hθ hN hq hqN hH hHN
      have hintE : ∀ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
          IntervalIntegrable (fun y =>
            (kmt_residual N (q / d) d (χfam d) (δ d) (X d) (H / (d : ℝ)) y b) ^ 2)
            volume (X d) (2 * X d) := by
        intro b hb
        exact interval_integrable_kmt_residual_sq hdpos hr hδd hXp hX1 hHd0 hHdX b
      have hsumintR : IntervalIntegrable (fun x => ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), (R (d * b) x) ^ 2)
          volume (N : ℝ) (2 * (N : ℝ)) := by
        simpa only [Finset.sum_fn] using IntervalIntegrable.sum (MobiusHeisenberg.Literature.KMT.reduced_residues (q / d)) hintR
      have hsumintE : IntervalIntegrable (fun y => ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
          (kmt_residual N (q / d) d (χfam d) (δ d) (X d) (H / (d : ℝ)) y b) ^ 2)
          volume (X d) (2 * X d) := by
        simpa only [Finset.sum_fn] using IntervalIntegrable.sum (MobiusHeisenberg.Literature.KMT.reduced_residues (q / d)) hintE
      have hQle : (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), (R (d * b) x) ^ 2) ≤ K d := by
        calc
          _ = ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), ∫ x in (N : ℝ)..2 * (N : ℝ), (R (d * b) x) ^ 2 :=
            intervalIntegral.integral_finsetSum hintR
          _ = ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), (d : ℝ) * ∫ y in X d..2 * X d,
              (kmt_residual N (q / d) d (χfam d) (δ d) (X d) (H / (d : ℝ)) y b) ^ 2 := by
            apply Finset.sum_congr rfl
            intro b hb
            exact hsq_int b hb
          _ = (d : ℝ) * ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), ∫ y in X d..2 * X d,
              (kmt_residual N (q / d) d (χfam d) (δ d) (X d) (H / (d : ℝ)) y b) ^ 2 := by
            rw [Finset.mul_sum]
          _ = (d : ℝ) * ∫ y in X d..2 * X d, ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d),
              (kmt_residual N (q / d) d (χfam d) (δ d) (X d) (H / (d : ℝ)) y b) ^ 2 := by
            rw [intervalIntegral.integral_finsetSum hintE]
          _ ≤ K d := mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg d)
      let C : ℝ := (∑ n ∈ range (3 * N + 1), |((μ n : ℤ) : ℝ) - θ n|) +
        4 * ((3 * N + 1 : ℕ) : ℝ)
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hbAE : ∀ᵐ x ∂(volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))),
          (∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), (R (d * b) x) ^ 2) ≤
            ((MobiusHeisenberg.Literature.KMT.reduced_residues (q / d)).card : ℝ) * C ^ 2 := by
        have hall : ∀ᵐ x ∂(volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))),
            ∀ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), (R (d * b) x) ^ 2 ≤ C ^ 2 := by
          apply (Filter.eventually_all_finset (MobiusHeisenberg.Literature.KMT.reduced_residues (q / d))).mpr
          intro b hb
          have hdb : d * b < q := by
            have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
            rw [hqr]
            exact Nat.mul_lt_mul_of_pos_left (unit_res_mem.mp hb).1 hdpos
          have hh := residual_ae_bound (d * b) hdb hθ hN hq hqN hH hHN
          filter_upwards [hh] with x hx
          change ‖R (d * b) x‖ ≤ C at hx
          rw [Real.norm_eq_abs] at hx
          have hp := pow_le_pow_left₀ (abs_nonneg (R (d * b) x)) hx 2
          simpa only [sq_abs] using hp
        filter_upwards [hall] with x hx
        calc
          _ ≤ ∑ _b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), C ^ 2 := Finset.sum_le_sum (fun b hb => hx b hb)
          _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hAmeas : Measurable (fun x => ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), |R (d * b) x|) := by
        apply Finset.measurable_sum
        intro b hb
        exact (measurable_residual (d * b) H).abs
      have hQmeas : Measurable (fun x => ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), (R (d * b) x) ^ 2) := by
        apply Finset.measurable_sum
        intro b hb
        exact (measurable_residual (d * b) H).pow_const 2
      have hc := interval_sum_abs_le_sqrt_ae (MobiusHeisenberg.Literature.KMT.reduced_residues (q / d))
        (fun b x => R (d * b) x) hNle (by positivity : 0 ≤ ((MobiusHeisenberg.Literature.KMT.reduced_residues (q / d)).card : ℝ) * C ^ 2)
        hAmeas hQmeas hbAE
      rw [unit_res_card, show 2 * (N : ℝ) - (N : ℝ) = (N : ℝ) by ring] at hc
      have hs := Real.sqrt_le_sqrt hQle
      have hfirst : (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), |R (d * b) x|) ≤
          Real.sqrt ((Nat.totient (q / d) : ℝ) * (N : ℝ)) * Real.sqrt (K d) :=
        hc.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
      have hK : K d = (ε * (Nat.totient (q / d) : ℝ) * (N : ℝ)) * (H / (q : ℝ)) ^ 2 := by
        dsimp [K, X]
        have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
        have hqR : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdq).symm
        rw [hqR]
        field_simp
      have hsq : (Real.sqrt ε * (Nat.totient (q / d) : ℝ) * (N : ℝ) * (H / (q : ℝ))) ^ 2 =
          ((Nat.totient (q / d) : ℝ) * (N : ℝ)) * K d := by
        rw [hK]
        calc
          _ = (Real.sqrt ε) ^ 2 * ((Nat.totient (q / d) : ℝ) * (N : ℝ) * (H / (q : ℝ))) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hε.le]; ring
      have heq : Real.sqrt ((Nat.totient (q / d) : ℝ) * (N : ℝ)) * Real.sqrt (K d) =
          (N : ℝ) * Real.sqrt ε * (Nat.totient (q / d) : ℝ) * H / (q : ℝ) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ (Nat.totient (q / d) : ℝ) * (N : ℝ)), ← hsq,
          Real.sqrt_sq (by positivity)]
        ring
      exact hfirst.trans_eq heq
    · have hz : (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), |R (d * b) x|) = 0 := by
        calc
          _ = ∫ _x in (N : ℝ)..2 * (N : ℝ), (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro x hx
            have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
            have hhall : ∀ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), R (d * b) x = 0 := by
              intro b hb
              have hgd : Nat.gcd (d * b) q = d := by
                have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
                rw [hqr, Nat.gcd_mul_left, (unit_res_mem.mp hb).2.gcd_eq_one, Nat.mul_one]
              dsimp [R]
              exact residual_nonsquarefree (d * b) hqr rfl hgd hsf hθeq hθ x H
            exact Finset.sum_eq_zero (fun b hb => by rw [hhall b hb, abs_zero])
          _ = 0 := by simp
      rw [hz]
      positivity
  calc
    (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q, |R a x|) =
        ∫ x in (N : ℝ)..2 * (N : ℝ),
          ∑ d ∈ q.divisors, ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), |R (d * b) x| := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact sum_range_by_gcd q (by omega) (fun a => |R a x|)
    _ = ∑ d ∈ q.divisors, ∫ x in (N : ℝ)..2 * (N : ℝ),
          ∑ b ∈ MobiusHeisenberg.Literature.KMT.reduced_residues (q / d), |R (d * b) x| := by
      apply intervalIntegral.integral_finsetSum
      intro d hd
      simpa only [Finset.sum_fn] using (IntervalIntegrable.sum (MobiusHeisenberg.Literature.KMT.reduced_residues (q / d)) (by
        intro b hb
        have hdb : d * b < q := by
          have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
          have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
          rw [hqr]
          exact Nat.mul_lt_mul_of_pos_left (unit_res_mem.mp hb).1 (Nat.pos_of_dvd_of_pos hdq (by omega))
        exact interval_integrable_residual_abs (d * b) hdb hθ hN hq hqN hH hHN))
    _ ≤ ∑ d ∈ q.divisors,
          (N : ℝ) * Real.sqrt ε * (Nat.totient (q / d) : ℝ) * H / (q : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact hgroup d hd
    _ = ((N : ℝ) * Real.sqrt ε * H / (q : ℝ)) *
          (∑ d ∈ q.divisors, (Nat.totient (q / d) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ((N : ℝ) * Real.sqrt ε * H / (q : ℝ)) * q := by
      rw [show (∑ d ∈ q.divisors, (Nat.totient (q / d) : ℝ)) = (q : ℝ) by
        exact_mod_cast sum_divisors_totient_div q]
    _ = (N : ℝ) * Real.sqrt ε * H := by
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      field_simp

end MobiusHeisenberg.ModelComparison
