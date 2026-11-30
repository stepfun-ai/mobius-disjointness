import MobiusHeisenberg.Theta.Eq5
import MobiusHeisenberg.Eq12.Proof.Scaling

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.ModelComparison

lemma win_sum_sub {f g : ℕ → ℝ} (k a : ℕ) (x h : ℝ) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => f n - g n) k a x h = MobiusHeisenberg.Literature.KMT.window_residue_sum f k a x h - MobiusHeisenberg.Literature.KMT.window_residue_sum g k a x h := by
  unfold MobiusHeisenberg.Literature.KMT.window_residue_sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp

lemma win_sum_const_mul {f : ℕ → ℝ} (c : ℝ) (k a : ℕ) (x h : ℝ) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => c * f n) k a x h = c * MobiusHeisenberg.Literature.KMT.window_residue_sum f k a x h := by
  unfold MobiusHeisenberg.Literature.KMT.window_residue_sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp

lemma win_sum_const (c : ℝ) (k a : ℕ) (x h : ℝ) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun _ => c) k a x h = c * (window_count k a x h : ℝ) := by
  rw [win_count_eq_win_sum_one, ← win_sum_const_mul]
  simp

lemma theta_residue {N q : ℕ} {θ : ℕ → ℝ} (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q)
    {a n : ℕ} (hn : n % q = a) : θ n = θ a := by
  have hp : Function.Periodic θ q := MobiusHeisenberg.PeriodicModel.theta_periodic hθ
  rw [← hn]
  exact (hp.map_mod_nat n).symm

lemma moebius_mul_fd {d m : ℕ} (hd : Squarefree d) :
    ((μ (d * m) : ℤ) : ℝ) = ((μ d : ℤ) : ℝ) * MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d m := by
  classical
  by_cases hc : Nat.Coprime m d
  · simp only [MobiusHeisenberg.Literature.KMT.moebius_coprime_weight, ite_eq_left hc]
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
    rw [Nat.mul_comm d m, h]
    push_cast
    ring
  · have hg : Nat.gcd m d ≠ 1 := fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h)
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpd : p ∣ m := (Nat.dvd_gcd_iff.mp hpg).1
    have hdd : p ∣ d := (Nat.dvd_gcd_iff.mp hpg).2
    have hprod : p * p ∣ d * m := Nat.mul_dvd_mul hdd hpd
    have hns : ¬ Squarefree (d * m) := by
      intro hs
      have hu : IsUnit (p : ℕ) := hs p hprod
      have hp1 : p = 1 := Nat.isUnit_iff.mp hu
      exact hp.ne_one hp1
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    simp [MobiusHeisenberg.Literature.KMT.moebius_coprime_weight, hc]

lemma win_sum_congr_filter {f g : ℕ → ℝ} {k a : ℕ} {x h : ℝ}
    (hh : ∀ n : ℕ, n % k = a → f n = g n) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum f k a x h = MobiusHeisenberg.Literature.KMT.window_residue_sum g k a x h := by
  unfold MobiusHeisenberg.Literature.KMT.window_residue_sum
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs with hn'
  · exact hh n hn'
  · rfl

lemma residual_scale_squarefree {N q d r b : ℕ} {χ : (d : ℕ) → DirichletCharacter ℝ (q / d)}
    {κ : ℕ → ℝ} {θ : ℕ → ℝ} (a : ℕ) (hd : 0 < d) (hb : b < r)
    (hq : q = d * r) (ha : a = d * b) (hgd : Nat.gcd a q = d) (hsf : Squarefree d)
    (hθ : θ = MobiusHeisenberg.PeriodicModel.theta q χ κ) (hθmem : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H -
        θ a * (H / (q : ℝ) - (window_count q a x H : ℝ)) =
      ((μ d : ℤ) : ℝ) *
        (MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b (x / d) (H / d) -
          κ d * χ d b * (H / (q : ℝ))) := by
  have hmu : MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ)) q a x H =
      ((μ d : ℤ) : ℝ) * MobiusHeisenberg.Literature.KMT.window_residue_sum (MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d) r b (x / d) (H / d) := by
    have hs := win_sum_scale hd hb (fun n => ((μ n : ℤ) : ℝ)) (x := x) (H := H) hx hH
    rw [hq, ha, hs]
    trans MobiusHeisenberg.Literature.KMT.window_residue_sum (fun m => ((μ d : ℤ) : ℝ) * MobiusHeisenberg.Literature.KMT.moebius_coprime_weight d m) r b (x / d) (H / d)
    · apply win_sum_congr_filter
      intro m hm
      rw [moebius_mul_fd hsf]
    · exact win_sum_const_mul _ _ _ _ _
  have htheta_sum : MobiusHeisenberg.Literature.KMT.window_residue_sum θ q a x H = θ a * (window_count q a x H : ℝ) := by
    rw [← win_sum_const]
    apply win_sum_congr_filter
    intro n hn
    exact theta_residue hθmem hn
  have hc := win_count_scale hd hb (x := x) (H := H) hx hH
  have hc' : (window_count (d * r) (d * b) x H : ℝ) =
      (window_count r b (x / d) (H / d) : ℝ) := by
    simpa only [hq, ha] using hc
  have hcorig : (window_count q a x H : ℝ) = (window_count r b (x / d) (H / d) : ℝ) := by
    simpa only [hq, ha] using hc'
  have htheta_a : θ a = ((μ d : ℤ) : ℝ) * κ d * χ d b := by
    have hdiv : a / d = b := by rw [ha, Nat.mul_div_right b hd]
    rw [hθ, MobiusHeisenberg.PeriodicModel.theta, hgd, ite_eq_left hsf, hdiv]
  rw [win_sum_sub, hmu, htheta_sum, htheta_a, hcorig]
  ring

end MobiusHeisenberg.ModelComparison
