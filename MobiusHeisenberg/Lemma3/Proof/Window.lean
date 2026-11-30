import MobiusHeisenberg.Lemma3.Proof.Periodic

open Finset Filter MeasureTheory

open scoped ArithmeticFunction.Moebius Topology

namespace MobiusHeisenberg.Nilsequence.GrowthComparison

open MobiusHeisenberg.Literature.GreenTao ArithmeticFunction

lemma card_progression_le {q H x a : ℕ} :
    ((Finset.Ioc x (x + H)).filter (fun n => n % q = a)).card ≤ H := by
  classical
  calc
    _ ≤ (Finset.Ioc x (x + H)).card := Finset.card_filter_le _ _
    _ = H := by simp

lemma sum_by_residues {q : ℕ} (hq : 0 < q) {α : Type*} [AddCommMonoid α]
    (s : Finset ℕ) (f : ℕ → α) :
    (∑ n ∈ s, f n) =
      ∑ a ∈ range q, ∑ n ∈ s.filter (fun n => n % q = a), f n := by
  classical
  symm
  simpa using Finset.sum_fiberwise_of_maps_to
    (s := s) (t := range q) (g := fun n => n % q)
    (fun n hn => Finset.mem_range.mpr (Nat.mod_lt _ hq)) f

lemma norm_mobius_cast_le_one (n : ℕ) : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  have h := abs_moebius_le_one (n := n)
  rw [Complex.norm_intCast]
  calc
    |((μ n : ℤ) : ℝ)| = ((|μ n| : ℤ) : ℝ) := (Int.cast_abs).symm
    _ ≤ 1 := by exact_mod_cast h

lemma norm_weight_le_three {N q n : ℕ} {θ : ℕ → ℝ}
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N) (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) :
    ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ))‖ ≤ 3 := by
  calc
    _ ≤ ‖((μ n : ℤ) : ℂ)‖ + ‖(θ n : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + |θ n| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (norm_mobius_cast_le_one n) le_rfl
    _ ≤ 3 := by
      have h := MobiusHeisenberg.PeriodicModel.theta_abs_le_two hN hq (by omega) hθ n
      linarith

lemma win_count_at_nat {q a H x : ℕ} :
    MobiusHeisenberg.ModelComparison.window_count q a (x : ℝ) (H : ℝ) =
      ((Finset.Ioc x (x + H)).filter (fun n => n % q = a)).card := by
  classical
  unfold MobiusHeisenberg.ModelComparison.window_count
  have hx : ⌊(x : ℝ)⌋₊ = x := by simp
  have hxH : ⌊(x : ℝ) + (H : ℝ)⌋₊ = x + H := by
    have he : (x : ℝ) + (H : ℝ) = ((x + H : ℕ) : ℝ) := by push_cast; rfl
    rw [he, Nat.floor_natCast]
  rw [hx, hxH]

lemma win_sum_at_nat {q H x a : ℕ} (θ : ℕ → ℝ) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a (x : ℝ) (H : ℝ) =
      ∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
        (((μ n : ℤ) : ℝ) - θ n) := by
  classical
  unfold MobiusHeisenberg.Literature.KMT.window_residue_sum
  have hx : ⌊(x : ℝ)⌋₊ = x := by simp
  have hxH : ⌊(x : ℝ) + (H : ℝ)⌋₊ = x + H := by
    have he : (x : ℝ) + (H : ℝ) = ((x + H : ℕ) : ℝ) := by push_cast; rfl
    rw [he, Nat.floor_natCast]
  rw [hx, hxH]
  exact (Finset.sum_filter _ _).symm

lemma centered_progression_norm_le (P : Finset ℕ) (V : ℕ → ℂ) (c : ℂ) (θ : ℕ → ℝ)
    (Bμ Bθ : ℝ)
    (hμ : ‖∑ n ∈ P, ((μ n : ℤ) : ℂ) * V n‖ ≤ Bμ)
    (hθ : ‖∑ n ∈ P, (θ n : ℂ) * V n‖ ≤ Bθ)
    (hc : ‖c‖ ≤ 1) :
    ‖∑ n ∈ P, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (V n + c)‖ ≤
      Bμ + Bθ + |∑ n ∈ P, (((μ n : ℤ) : ℝ) - θ n)| := by
  classical
  let E : ℝ := ∑ n ∈ P, (((μ n : ℤ) : ℝ) - θ n)
  have hdecomp : (∑ n ∈ P, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (V n + c)) =
      (∑ n ∈ P, ((μ n : ℤ) : ℂ) * V n) -
        (∑ n ∈ P, (θ n : ℂ) * V n) + (E : ℂ) * c := by
    dsimp [E]
    simp_rw [sub_mul, mul_add, add_sub_add_comm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    push_cast
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hdecomp]
  have hmean : ‖(E : ℂ) * c‖ ≤ |E| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg E]
  calc
    _ ≤ ‖(∑ n ∈ P, ((μ n : ℤ) : ℂ) * V n) -
          (∑ n ∈ P, (θ n : ℂ) * V n)‖ + ‖(E : ℂ) * c‖ :=
      norm_add_le _ _
    _ ≤ (‖(∑ n ∈ P, ((μ n : ℤ) : ℂ) * V n)‖ +
          ‖(∑ n ∈ P, (θ n : ℂ) * V n)‖) + |E| :=
      add_le_add (norm_sub_le _ _) hmean
    _ ≤ Bμ + Bθ + |E| := by linarith

lemma window_norm_le_of_residue_bounds {q H x : ℕ} (hq : 0 < q)
    {F A : ℕ → ℂ} {θ : ℕ → ℝ} {ε B : ℝ}
    (hε : 0 ≤ ε)
    (hweight : ∀ n, ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ))‖ ≤ 3)
    (herr : ∀ n ∈ Finset.Ioc x (x + H), ‖F n - A n‖ ≤ ε)
    (hcenter : ∀ a < q,
      ‖∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
        (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * A n‖ ≤
        B + |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
          (((μ n : ℤ) : ℝ) - θ n)|) :
    ‖∑ n ∈ Finset.Ioc x (x + H), (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * F n‖ ≤
      (q : ℝ) * B + 3 * (H : ℝ) * ε +
        ∑ a ∈ range q,
          |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
            (((μ n : ℤ) : ℝ) - θ n)| := by
  classical
  let W := Finset.Ioc x (x + H)
  have hsplit : (∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * F n) =
      (∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * A n) +
        ∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (F n - A n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hsplit]
  have hcenter' : ‖∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * A n‖ ≤
      (q : ℝ) * B +
        ∑ a ∈ range q,
          |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
            (((μ n : ℤ) : ℝ) - θ n)| := by
    rw [sum_by_residues hq W]
    calc
      _ ≤ ∑ a ∈ range q,
          ‖∑ n ∈ W.filter (fun n => n % q = a),
            (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * A n‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ range q, (B +
          |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
            (((μ n : ℤ) : ℝ) - θ n)|) := by
        apply Finset.sum_le_sum
        intro a ha
        exact hcenter a (Finset.mem_range.mp ha)
      _ = (q : ℝ) * B +
          ∑ a ∈ range q,
            |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
              (((μ n : ℤ) : ℝ) - θ n)| := by
        simp [Finset.sum_add_distrib]
  have herr' : ‖∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (F n - A n)‖ ≤
      3 * (H : ℝ) * ε := by
    have hbound : ∀ n ∈ W,
        ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (F n - A n)‖ ≤ 3 * ε := by
      intro n hn
      have hw := hweight n
      calc
        _ ≤ ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ))‖ * ‖F n - A n‖ := norm_mul_le _ _
        _ ≤ 3 * ε := mul_le_mul hw (herr n hn) (norm_nonneg _) (by norm_num)
    calc
      _ ≤ ∑ n ∈ W, 3 * ε := norm_sum_le _ _ |>.trans (Finset.sum_le_sum hbound)
      _ = 3 * (H : ℝ) * ε := by simp [W]; ring
  calc
    _ ≤ ‖∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * A n‖ +
        ‖∑ n ∈ W, (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * (F n - A n)‖ :=
      norm_add_le _ _
    _ ≤ ((q : ℝ) * B +
        ∑ a ∈ range q,
          |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
            (((μ n : ℤ) : ℝ) - θ n)|) + 3 * (H : ℝ) * ε :=
      add_le_add hcenter' herr'
    _ = (q : ℝ) * B + 3 * (H : ℝ) * ε +
        ∑ a ∈ range q,
          |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
            (((μ n : ℤ) : ℝ) - θ n)| := by ring

lemma win_sum_eq_nat_floor {q a H : ℕ} {θ : ℕ → ℝ} (x : ℝ) (hx0 : 0 ≤ x) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x (H : ℝ) =
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a ⌊x⌋₊ (H : ℝ) := by
  classical
  unfold MobiusHeisenberg.Literature.KMT.window_residue_sum
  have h₁ : ⌊x + (H : ℝ)⌋₊ = ⌊x⌋₊ + H := by
    simpa using Nat.floor_add_natCast hx0 H
  have h₂ : ⌊(⌊x⌋₊ : ℝ) + (H : ℝ)⌋₊ = ⌊x⌋₊ + H := by
    simpa using Nat.floor_add_natCast (show (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) by positivity) H
  rw [Nat.floor_natCast, h₁, h₂]

lemma eq12_integer_sum_bound {N q H : ℕ} {θ : ℕ → ℝ} {ε : ℝ}
    (hNnat : 1 ≤ N)
    (hint : (1 / (N : ℝ)) *
      ∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x (H : ℝ)| ≤
      Real.sqrt ε * H + 4 * q) :
    (∑ x ∈ Finset.Ico N (2 * N), ∑ a ∈ range q,
      |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
        (((μ n : ℤ) : ℝ) - θ n)|) ≤
      (N : ℝ) * (Real.sqrt ε * H + 4 * q) := by
  classical
  have hi := MobiusHeisenberg.Averaging.integral_comp_nat_floor
    (fun x : ℕ => ∑ a ∈ range q,
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a (x : ℝ) (H : ℝ)|)
    (show N ≤ 2 * N by omega)
  have hi' : (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a ⌊x⌋₊ (H : ℝ)|) =
      ∑ M ∈ Finset.Ico N (2 * N), ∑ a ∈ range q,
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a (M : ℝ) (H : ℝ)| := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hi
  have hfloor : (∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x (H : ℝ)|) =
      ∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a ⌊x⌋₊ (H : ℝ)| := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by exact_mod_cast (show N ≤ 2 * N by omega))] at hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    apply Finset.sum_congr rfl
    intro a ha
    rw [win_sum_eq_nat_floor x hx0]
  rw [hfloor, hi'] at hint
  have heq : (∑ x ∈ Finset.Ico N (2 * N), ∑ a ∈ range q,
      |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a (x : ℝ) (H : ℝ)|) =
      ∑ x ∈ Finset.Ico N (2 * N), ∑ a ∈ range q,
        |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
          (((μ n : ℤ) : ℝ) - θ n)| := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro a ha
    rw [win_sum_at_nat θ]
  rw [heq] at hint
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdiv : (∑ x ∈ Finset.Ico N (2 * N), ∑ a ∈ range q,
      |∑ n ∈ (Finset.Ioc x (x + H)).filter (fun n => n % q = a),
        (((μ n : ℤ) : ℝ) - θ n)|) / (N : ℝ) ≤ Real.sqrt ε * H + 4 * q := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using hint
  simpa [mul_comm] using (div_le_iff₀ hN).mp hdiv

lemma normalized_sum_le_windows (b : ℕ → ℂ) {C : ℝ}
    (hb : ∀ m, ‖b m‖ ≤ C) (N H : ℕ) (hH : 0 < H) :
    ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.Ioc N (2 * N), b m‖ ≤
      (1 / ((N : ℝ) * H)) *
        (∑ x ∈ Finset.Ico N (2 * N),
          ‖∑ n ∈ Finset.Ioc x (x + H), b n‖) + 2 * (H : ℝ) * C / N := by
  classical
  let S := ∑ m ∈ Finset.Ioc N (2 * N), b m
  let W := ∑ x ∈ Finset.Ico N (2 * N), ∑ n ∈ Finset.Ioc x (x + H), b n
  have hT : (∑ x ∈ Finset.Ico N (2 * N),
      (1 / (H : ℝ)) • ∑ h ∈ Finset.Icc 1 H, b (x + h)) =
      (1 / (H : ℝ)) • W := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← MobiusHeisenberg.Averaging.sum_ioc_add_eq_sum_icc b x H]
  have ha := MobiusHeisenberg.Averaging.norm_sum_ioc_sub_window_average_le b hb N hH
  rw [hT] at ha
  have hW : ‖W‖ ≤ ∑ x ∈ Finset.Ico N (2 * N),
      ‖∑ n ∈ Finset.Ioc x (x + H), b n‖ := norm_sum_le _ _
  have hS : ‖S‖ ≤ (1 / (H : ℝ)) *
      (∑ x ∈ Finset.Ico N (2 * N), ‖∑ n ∈ Finset.Ioc x (x + H), b n‖) +
      2 * (H : ℝ) * C := by
    calc
      ‖S‖ = ‖(S - (1 / (H : ℝ)) • W) + (1 / (H : ℝ)) • W‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖S - (1 / (H : ℝ)) • W‖ + ‖(1 / (H : ℝ)) • W‖ := norm_add_le _ _
      _ ≤ 2 * (H : ℝ) * C + ‖(1 / (H : ℝ)) • W‖ := add_le_add ha le_rfl
      _ ≤ 2 * (H : ℝ) * C + (1 / (H : ℝ)) * ‖W‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (H : ℝ))]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 1 / (H : ℝ))]
  have hnorm : ‖(1 / (N : ℂ)) * S‖ = (1 / (N : ℝ)) * ‖S‖ := by
    rw [one_div, norm_mul, norm_inv, Complex.norm_natCast]
    simp []
  rw [hnorm]
  have hN : 0 ≤ 1 / (N : ℝ) := by positivity
  calc
    _ ≤ (1 / (N : ℝ)) * ((1 / (H : ℝ)) *
        (∑ x ∈ Finset.Ico N (2 * N), ‖∑ n ∈ Finset.Ioc x (x + H), b n‖) +
        2 * (H : ℝ) * C) := mul_le_mul_of_nonneg_left hS hN
    _ = (1 / ((N : ℝ) * H)) *
        (∑ x ∈ Finset.Ico N (2 * N), ‖∑ n ∈ Finset.Ioc x (x + H), b n‖) +
        2 * (H : ℝ) * C / N := by
      simp only [Nat.add_comm]
      ring

lemma norm_centered_sum_le_card
    (s : Finset ℕ) {F : ℕ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ n ∈ s, ‖F n‖ ≤ ε) :
    ‖∑ n ∈ s, F n‖ ≤ ε * s.card := by
  classical
  calc
    _ ≤ ∑ n ∈ s, ‖F n‖ := norm_sum_le s _
    _ ≤ ∑ _n ∈ s, ε := Finset.sum_le_sum h
    _ = ε * s.card := by simp [mul_comm]

end MobiusHeisenberg.Nilsequence.GrowthComparison
