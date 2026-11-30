import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Theta.Basic
import MobiusHeisenberg.Theta.Eq5.Auxiliary


section

open ArithmeticFunction Finset

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.PeriodicModel

/-- First bound in (5): model coefficients obey `|κ_d| ≤ 1 + q/(3N)`. -/
theorem Coefficient.abs_le {N q d : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hd : d ∣ q)
    (χ : DirichletCharacter ℝ (q / d)) :
    |coefficient N q d χ| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
  exact Coefficient.abs_kappa_le_aux hN hq hd χ

/-- A divisor term can contribute at `n` only when `d=(n,q)`. -/
lemma character_term_eq_zero_of_gcd_ne {q d n : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q) (hdn : d ∣ n)
    (hne : d ≠ Nat.gcd n q) (χ : DirichletCharacter ℝ (q / d)) :
    χ ((n / d : ℕ) : ZMod (q / d)) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  intro hcop
  have hgcd : Nat.gcd n q / d = 1 := by
    rw [← Nat.gcd_div hdn hdq]
    exact hcop.gcd_eq_one
  have hmul : d * (Nat.gcd n q / d) = Nat.gcd n q :=
    Nat.mul_div_cancel' (Nat.dvd_gcd hdn hdq)
  rw [hgcd, mul_one] at hmul
  exact hne hmul

end MobiusHeisenberg.PeriodicModel

end

section

open ArithmeticFunction Finset

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.PeriodicModel

/-- Describe membership in `Θ(N,q)` by characters, coefficients, and the explicit weight `theta`. -/
theorem mem_theta_class_iff {N q : ℕ} {θ : ℕ → ℝ} :
    θ ∈ theta_class N q ↔ ∃ (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ),
      (∀ d : ℕ, d ∣ q → Squarefree d → κ d = coefficient N q d (χ d) ∨ κ d = 0) ∧
        θ = theta q χ κ := by
  constructor
  · rintro ⟨χ, κ, hκ, hθ⟩
    refine ⟨χ, κ, hκ, ?_⟩
    funext n
    exact hθ n
  · rintro ⟨χ, κ, hκ, rfl⟩
    refine ⟨χ, κ, hκ, ?_⟩
    intro n
    rfl

/-- The coefficient bound (5) for members of `Θ(N,q)`. -/
theorem theta_class_coefficient_abs_le {N q d : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hd : d ∣ q)
    (χ : DirichletCharacter ℝ (q / d)) :
    |coefficient N q d χ| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
  exact Coefficient.abs_le hN hq hd χ

/-- The sup-norm bound (5): every model satisfies `|θ(n)| ≤ 1 + q/(3N)`. -/
theorem theta_abs_le {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) {θ : ℕ → ℝ} (hθ : θ ∈ theta_class N q)
    (n : ℕ) : |θ n| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
  obtain ⟨χ, κ, hκ, rfl⟩ := mem_theta_class_iff.mp hθ
  unfold theta
  split_ifs with hsq
  · let d := Nat.gcd n q
    have hd : d ∣ q := Nat.gcd_dvd_right n q
    have hκd : |κ d| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
      rcases hκ d hd hsq with hκd | hκd
      · rw [hκd]
        exact theta_class_coefficient_abs_le hN hq hd (χ d)
      · rw [hκd, abs_zero]
        positivity
    have hμ : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hχ : |χ d ((n / d : ℕ) : ZMod (q / d))| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using (χ d).norm_le_one ((n / d : ℕ) : ZMod (q / d))
    rw [abs_mul, abs_mul]
    calc
      |((μ d : ℤ) : ℝ)| * |κ d| * |χ d ((n / d : ℕ) : ZMod (q / d))| ≤
          1 * (1 + (q : ℝ) / (3 * (N : ℝ))) * 1 := by
        gcongr
      _ = 1 + (q : ℝ) / (3 * (N : ℝ)) := by ring
  · simp only [abs_zero]
    positivity

/-- When `q≤3N`, every model is bounded by two. -/
theorem theta_abs_le_two {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ 3 * N) {θ : ℕ → ℝ}
    (hθ : θ ∈ theta_class N q) (n : ℕ) : |θ n| ≤ 2 := by
  apply (theta_abs_le hN hq hθ n).trans
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hqR : (q : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hqN
  have hdiv : (q : ℝ) / (3 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hqR
  linarith

/-- Every model in `Θ(N,q)` is `q`-periodic. -/
theorem theta_periodic {N q : ℕ} {θ : ℕ → ℝ} (hθ : θ ∈ theta_class N q) (n : ℕ) :
    θ (n + q) = θ n := by
  obtain ⟨χ, κ, hκ, rfl⟩ := mem_theta_class_iff.mp hθ
  unfold theta
  have hgcd : Nat.gcd (n + q) q = Nat.gcd n q := by
    rw [Nat.gcd_comm (n + q), Nat.gcd_add_self_right, Nat.gcd_comm n]
  rw [hgcd]
  by_cases hsq : Squarefree (Nat.gcd n q)
  · simp only [ite_eq_left hsq]
    have hd : Nat.gcd n q ∣ q := Nat.gcd_dvd_right n q
    have hdiv : (n + q) / Nat.gcd n q = n / Nat.gcd n q + q / Nat.gcd n q := by
      rw [Nat.add_div_of_dvd_left hd]
    rw [hdiv]
    have hcast : (((n / Nat.gcd n q + q / Nat.gcd n q : ℕ) : ℕ) : ZMod (q / Nat.gcd n q)) =
        ((n / Nat.gcd n q : ℕ) : ZMod (q / Nat.gcd n q)) := by
      simp
    rw [hcast]
  · simp [hsq]

end MobiusHeisenberg.PeriodicModel

end
