import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Eq12.Proof.Residual
import MobiusHeisenberg.Eq12.Proof.Reindex

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

noncomputable def kmt_residual (N r d : ℕ) (χ : DirichletCharacter ℝ r) (δ X h : ℝ)
    (y : ℝ) (b : ℕ) : ℝ :=
  MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b y h - δ * (χ ((b : ℕ) : ZMod r) * h / (Nat.totient r : ℝ) *
    (1 / (3 * X)) * ∑ n ∈ Icc 1 ⌊3 * X⌋₊, MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod r))

lemma kappa_mul_window_eq_main {N q d b : ℕ} {H : ℝ} (hd : 0 < d) (hdq : d ∣ q)
    (hN : 0 < N) (hq : 0 < q) (χ : DirichletCharacter ℝ (q / d)) :
    (MobiusHeisenberg.PeriodicModel.coefficient N q d χ * χ ((b : ℕ) : ZMod (q / d))) * (H / (q : ℝ)) =
      χ ((b : ℕ) : ZMod (q / d)) * ((H) / d) / (Nat.totient (q / d) : ℝ) *
        (1 / (3 * ((N : ℝ) / d))) *
          ∑ n ∈ Icc 1 ⌊3 * ((N : ℝ) / d)⌋₊,
            MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χ ((n : ℕ) : ZMod (q / d)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdivR : (((q / d : ℕ) : ℝ) * (d : ℝ)) = (q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdq
  unfold MobiusHeisenberg.PeriodicModel.coefficient
  push_cast
  have hfloor : ⌊3 * ((N : ℝ) / (d : ℝ))⌋₊ = (N * 3) / d := by
    rw [show 3 * ((N : ℝ) / d) = (3 * (N : ℝ)) / d by ring,
      Nat.floor_div_natCast]
    have hc : 3 * (N : ℝ) = (((3 * N : ℕ)) : ℝ) := by norm_cast
    rw [hc, Nat.floor_natCast, Nat.mul_comm 3 N]
  rw [hfloor]
  simp only [MobiusHeisenberg.Literature.KMT.moebius_coprime_weight, ite_mul, zero_mul]
  field_simp [hqR]
  rw [hdivR]
  ring_nf

lemma residual_nonsquarefree {N q d r b : ℕ} {χ : (d : ℕ) → DirichletCharacter ℝ (q / d)}
    {κ : ℕ → ℝ} {θ : ℕ → ℝ} (a : ℕ) (hq : q = d * r) (ha : a = d * b)
    (hgd : Nat.gcd a q = d) (hns : ¬ Squarefree d)
    (hθ : θ = MobiusHeisenberg.PeriodicModel.theta q χ κ) (hθmem : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q)
    (x H : ℝ) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q :ℝ) - (window_count q a x H : ℝ)) = 0 := by
  have hmu : MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ)) q a x H = 0 := by
    calc
      MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ)) q a x H = MobiusHeisenberg.Literature.KMT.window_residue_sum (fun _ => 0) q a x H := by
        apply win_sum_congr_filter
        intro n hn
        have hda : d ∣ a := by rw [← hgd]; exact Nat.gcd_dvd_left a q
        have hdq : d ∣ q := by rw [← hgd]; exact Nat.gcd_dvd_right a q
        have hn' : n = a + q * (n / q) := by
          have hh := Nat.mod_add_div n q
          omega
        have hdvd : d ∣ n := by
          rw [hn']
          exact dvd_add hda (dvd_mul_of_dvd_left hdq _)
        have hnsn : ¬ Squarefree n := fun hs => hns (hs.squarefree_of_dvd hdvd)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsn]
        norm_num
      _ = 0 := by rw [win_sum_const]; ring
  have htheta_sum : MobiusHeisenberg.Literature.KMT.window_residue_sum θ q a x H = 0 := by
    calc
      MobiusHeisenberg.Literature.KMT.window_residue_sum θ q a x H = MobiusHeisenberg.Literature.KMT.window_residue_sum (fun _ => 0) q a x H := by
        apply win_sum_congr_filter
        intro n hn
        rw [theta_residue hθmem hn]
        rw [hθ, MobiusHeisenberg.PeriodicModel.theta, hgd, ite_eq_right hns]
      _ = 0 := by rw [win_sum_const]; ring
  have htheta_a : θ a = 0 := by
    rw [hθ, MobiusHeisenberg.PeriodicModel.theta, hgd, ite_eq_right hns]
  rw [win_sum_sub, hmu, htheta_sum, htheta_a]
  ring

lemma residual_sq_integral {N q d b : ℕ}
    {χfam : (e : ℕ) → DirichletCharacter ℝ (q / e)}
    {κ : ℕ → ℝ} {θ : ℕ → ℝ} {δ H : ℝ} (a : ℕ)
    (hd : 0 < d) (hdq : d ∣ q) (hN : 0 < N) (hq : 0 < q)
    (hb : b < q / d) (ha : a = d * b) (hgd : Nat.gcd a q = d) (hsf : Squarefree d)
    (hκ : κ d = δ * MobiusHeisenberg.PeriodicModel.coefficient N q d (χfam d))
    (hθ : θ = MobiusHeisenberg.PeriodicModel.theta q χfam κ) (hθmem : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (hH : 0 ≤ H) :
    (∫ x in (N : ℝ)..2 * (N : ℝ),
      (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q :ℝ) - (window_count q a x H : ℝ))) ^ 2) =
      (d : ℝ) * ∫ y in (N : ℝ) / d..2 * ((N : ℝ) / d),
        (kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) y b) ^ 2 := by
  have hqr : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  have hpoint : ∀ x : ℝ, 0 ≤ x →
      (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q :ℝ) - (window_count q a x H : ℝ))) ^ 2 =
      (kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) (x / d) b) ^ 2 := by
    intro x hx
    have hs := residual_scale_squarefree (N := N) (r := q / d) a hd hb hqr ha hgd hsf
      hθ hθmem hx hH
    have hm := kappa_mul_window_eq_main hd hdq hN hq (b := b) (H := H) (χfam d)
    have hcoef : (δ * MobiusHeisenberg.PeriodicModel.coefficient N q d (χfam d)) * χfam d b * (H / (q : ℝ)) =
        δ * (χfam d ((b : ℕ) : ZMod (q / d)) * (H / (d : ℝ)) /
          (Nat.totient (q / d) : ℝ) * (1 / (3 * ((N : ℝ) / d))) *
            ∑ n ∈ Icc 1 ⌊3 * ((N : ℝ) / d)⌋₊,
              MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d n * χfam d ((n : ℕ) : ZMod (q / d))) := by
      calc
        (δ * MobiusHeisenberg.PeriodicModel.coefficient N q d (χfam d)) * χfam d b * (H / (q : ℝ)) =
            δ * ((MobiusHeisenberg.PeriodicModel.coefficient N q d (χfam d) * χfam d b) * (H / (q : ℝ))) := by ring
        _ = _ := by rw [hm]
    have hres : MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q :ℝ) - (window_count q a x H : ℝ)) =
        ((μ d : ℤ) : ℝ) *
          kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) (x / d) b := by
      rw [hs, hκ]
      unfold kmt_residual
      rw [hcoef]
    rw [hres, mul_pow]
    have hmu2 : ((μ d : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
    rw [hmu2, one_mul]
  have hNle : (N : ℝ) ≤ 2 * (N : ℝ) := by have : (0:ℝ)≤N := Nat.cast_nonneg N; linarith
  calc
    (∫ x in (N : ℝ)..2 * (N : ℝ),
      (MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q :ℝ) - (window_count q a x H : ℝ))) ^ 2) =
        ∫ x in (N : ℝ)..2 * (N : ℝ),
          (kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) (x / d) b) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.mem_uIcc] at hx
      have hx' : (N : ℝ) ≤ x ∧ x ≤ 2 * (N : ℝ) := by
        rcases hx with hx | hx
        · exact hx
        · exfalso
          have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
          linarith [hx.1, hx.2]
      exact hpoint x (by have := (Nat.cast_nonneg N : (0:ℝ)≤N); linarith [hx'.1])
    _ = (d : ℝ) • ∫ y in (N : ℝ) / d..(2 * (N : ℝ)) / d,
          (kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) y b) ^ 2 := by
      exact intervalIntegral.integral_comp_div (c := (d : ℝ)) (a := (N : ℝ))
        (b := 2 * (N : ℝ))
        (fun y : ℝ => (kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) y b) ^ 2)
        (by exact_mod_cast hd.ne')
    _ = (d : ℝ) * ∫ y in (N : ℝ) / d..2 * ((N : ℝ) / d),
          (kmt_residual N (q / d) d (χfam d) δ ((N : ℝ) / d) (H / d) y b) ^ 2 := by
      rw [show (2 * (N : ℝ)) / d = 2 * ((N : ℝ) / d) by ring]
      rfl

end MobiusHeisenberg.ModelComparison
