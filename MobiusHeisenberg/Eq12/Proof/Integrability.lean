import MobiusHeisenberg.Eq12.Proof.Main
import MobiusHeisenberg.Eq12.Proof.WindowProof

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma win_sum_bound {f : ℕ → ℝ} {k a M : ℕ} {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hxh : x + h < (M : ℝ)) :
    |MobiusHeisenberg.Literature.KMT.window_residue_sum f k a x h| ≤ ∑ n ∈ range M, |f n| := by
  have hU : ⌊x + h⌋₊ < M := by
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (by linarith : 0 ≤ x + h)) hxh)
  have hsub : Ioc ⌊x⌋₊ ⌊x + h⌋₊ ⊆ range M := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    exact Finset.mem_range.mpr (lt_of_le_of_lt hn.2 hU)
  calc
    |MobiusHeisenberg.Literature.KMT.window_residue_sum f k a x h| ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊,
        |if n % k = a then f n else 0| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, if n % k = a then |f n| else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ ≤ ∑ n ∈ range M, |f n| := by
      calc
        _ ≤ ∑ n ∈ range M, if n % k = a then |f n| else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n hn hnot
          split_ifs <;> positivity
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro n hn
          split_ifs
          · exact le_rfl
          · positivity

lemma measurable_win_sum (f : ℕ → ℝ) (k a : ℕ) (h : ℝ) :
    Measurable (fun x : ℝ => MobiusHeisenberg.Literature.KMT.window_residue_sum f k a x h) := by
  let g : ℕ × ℕ → ℝ := fun p =>
    ∑ n ∈ Ioc p.1 p.2, if n % k = a then f n else 0
  have hg : Measurable g := measurable_of_countable g
  change Measurable (fun x : ℝ => g (⌊x⌋₊, ⌊x + h⌋₊))
  exact hg.comp ((measurable_id.nat_floor).prodMk
    ((measurable_id.add_const h).nat_floor))

lemma measurable_residual {q : ℕ} {θ : ℕ → ℝ} (a : ℕ) (H : ℝ) :
    Measurable (fun x : ℝ =>
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))) := by
  have h₁ : Measurable (fun x : ℝ => MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H) :=
    measurable_win_sum _ _ _ _
  have h₂ : Measurable (fun x : ℝ => (window_count q a x H : ℝ)) := by
    simpa only [win_count_eq_win_sum_one] using
      (measurable_win_sum (fun _ => (1 : ℝ)) q a H)
  exact h₁.sub (measurable_const.mul (measurable_const.sub h₂))

lemma residual_ae_bound {N q : ℕ} {θ : ℕ → ℝ} (a : ℕ) (ha : a < q) {H : ℝ}
    (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N)
    (hH : 0 ≤ H) (hHN : H ≤ (N : ℝ)) :
    ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))),
      ‖MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))‖ ≤
      (∑ n ∈ range (3 * N + 1), |((μ n : ℤ) : ℝ) - θ n|) +
        4 * ((3 * N + 1 : ℕ) : ℝ) := by
  let M : ℕ := 3 * N + 1
  let A : ℝ := ∑ n ∈ range M, |((μ n : ℤ) : ℝ) - θ n|
  have hθbound : |θ a| ≤ 2 := MobiusHeisenberg.PeriodicModel.theta_abs_le_two hN hq hqN hθ a
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
  simp only [Set.mem_Ioc] at hx
  have hx0 : 0 ≤ x := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith [hx.1]
  have hHx : x + H < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [hx.2]
  have hA : |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H| ≤ A := by
    simpa only [A] using win_sum_bound (M := M) hx0 hH hHx
  rw [Real.norm_eq_abs]
  calc
    |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))| ≤
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H| +
          |θ a| * |H / (q : ℝ) - (window_count q a x H : ℝ)| := by
      simpa only [abs_mul] using
        (abs_sub (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H)
          (θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))))
    _ ≤ A + 4 * (M : ℝ) := by
      have hcount' : |H / (q : ℝ) - (window_count q a x H : ℝ)| ≤ 2 := by
        have hc2 := abs_win_count_sub_le_aux (k := q) (a := a)
          (by exact_mod_cast hq) ha hx0 hH
        simpa only [abs_sub_comm] using hc2
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hterm : |θ a| * |H / (q : ℝ) - (window_count q a x H : ℝ)| ≤
          4 * (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
        calc
          |θ a| * |H / (q : ℝ) - (window_count q a x H : ℝ)| ≤ 2 * 2 :=
            mul_le_mul hθbound hcount' (abs_nonneg _) (by norm_num)
          _ ≤ 4 * (M : ℝ) := by nlinarith
      linarith

lemma interval_integrable_residual {N q : ℕ} {θ : ℕ → ℝ} (a : ℕ) (ha : a < q) {H : ℝ}
    (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N)
    (hH : 0 ≤ H) (hHN : H ≤ (N : ℝ)) :
    IntervalIntegrable (fun x : ℝ =>
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))) volume (N : ℝ) (2 * (N : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ =>
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ)))
      (volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))) :=
    (measurable_residual a H).aestronglyMeasurable
  have hint : IntegrableOn (fun x : ℝ =>
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ)))
      (Set.Ioc (N : ℝ) (2 * (N : ℝ))) :=
    Integrable.of_bound hmeas _ (residual_ae_bound a ha hθ hN hq hqN hH hHN)
  have hNle : (N : ℝ) ≤ 2 * (N : ℝ) := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hNle).mpr hint

lemma interval_integrable_residual_sq {N q : ℕ} {θ : ℕ → ℝ} (a : ℕ) (ha : a < q) {H : ℝ}
    (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N)
    (hH : 0 ≤ H) (hHN : H ≤ (N : ℝ)) :
    IntervalIntegrable (fun x : ℝ =>
      (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))) ^ 2)
      volume (N : ℝ) (2 * (N : ℝ)) := by
  let f : ℝ → ℝ := fun x =>
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
      θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))
  let C : ℝ := (∑ n ∈ range (3 * N + 1), |((μ n : ℤ) : ℝ) - θ n|) +
    4 * ((3 * N + 1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hb := residual_ae_bound a ha hθ hN hq hqN hH hHN
  have hb' : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))),
      ‖f x‖ ≤ C := hb
  have hb2 : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))),
      ‖f x * f x‖ ≤ C * C := by
    filter_upwards [hb'] with x hx
    rw [norm_mul]
    exact mul_self_le_mul_self (norm_nonneg _) hx
  have hNle : (N : ℝ) ≤ 2 * (N : ℝ) := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have hf : IntegrableOn f (Set.Ioc (N : ℝ) (2 * (N : ℝ))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNle).mp
      (interval_integrable_residual a ha hθ hN hq hqN hH hHN)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))) :=
    (measurable_residual a H).aestronglyMeasurable
  have hint : IntegrableOn (fun x => f x * f x) (Set.Ioc (N : ℝ) (2 * (N : ℝ))) :=
    hf.bdd_mul hmeas hb'
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hNle).mpr
  simpa only [pow_two] using hint

lemma interval_integrable_residual_abs {N q : ℕ} {θ : ℕ → ℝ} (a : ℕ) (ha : a < q) {H : ℝ}
    (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N)
    (hH : 0 ≤ H) (hHN : H ≤ (N : ℝ)) :
    IntervalIntegrable (fun x : ℝ =>
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ))|)
      volume (N : ℝ) (2 * (N : ℝ)) := by
  exact (interval_integrable_residual a ha hθ hN hq hqN hH hHN).abs

lemma interval_integrable_win_count (k a : ℕ) {N : ℕ} {H : ℝ}
    (hN : 1 ≤ N) (hH : 0 ≤ H) (hHN : H ≤ (N : ℝ)) :
    IntervalIntegrable (fun x : ℝ => (window_count k a x H : ℝ)) volume (N : ℝ) (2 * (N : ℝ)) := by
  have hmeas : Measurable (fun x : ℝ => (window_count k a x H : ℝ)) := by
    simpa only [win_count_eq_win_sum_one] using
      (measurable_win_sum (fun _ => (1 : ℝ)) k a H)
  have hb : ∀ᵐ x ∂(volume.restrict (Set.Ioc (N : ℝ) (2 * (N : ℝ)))),
      ‖(window_count k a x H : ℝ)‖ ≤ ((3 * N + 1 : ℕ) : ℝ) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith [hx.1]
    have hxH : x + H < ((3 * N + 1 : ℕ) : ℝ) := by push_cast; linarith [hx.2]
    have hc := win_sum_bound (k := k) (a := a) (f := fun _ => (1 : ℝ)) (M := 3 * N + 1) hx0 hH hxH
    simpa only [win_count_eq_win_sum_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_range, abs_one, Real.norm_eq_abs] using hc
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith)).mpr
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ hb

end MobiusHeisenberg.ModelComparison
