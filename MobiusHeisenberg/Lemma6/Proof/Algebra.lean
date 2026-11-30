import MobiusHeisenberg.Lemma6.Algebra

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

lemma heis_pow_x (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) : (g ^ n).x = (n : ℝ) * g.x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]; ring

lemma heis_pow_y (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) : (g ^ n).y = (n : ℝ) * g.y := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]; ring

lemma heis_pow_z (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    (g ^ n).z = (n : ℝ) * g.z + (n : ℝ) * ((n : ℝ) - 1) / 2 * (g.x * g.y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, MobiusHeisenberg.Heisenberg.Group.mul_z, ih, heis_pow_x]
      push_cast
      ring

lemma heis_pow_injective {n : ℕ} (hn : n ≠ 0) {a b : MobiusHeisenberg.Heisenberg.Group} (h : a ^ n = b ^ n) : a = b := by
  have hx : (n : ℝ) * a.x = (n : ℝ) * b.x := by
    rw [← heis_pow_x, ← heis_pow_x, h]
  have hy : (n : ℝ) * a.y = (n : ℝ) * b.y := by
    rw [← heis_pow_y, ← heis_pow_y, h]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hx' : a.x = b.x := mul_left_cancel₀ hn' hx
  have hy' : a.y = b.y := mul_left_cancel₀ hn' hy
  have hxy : a.x * a.y = b.x * b.y := by rw [hx', hy']
  have hz : (n : ℝ) * a.z = (n : ℝ) * b.z := by
    have hz' := congrArg MobiusHeisenberg.Heisenberg.Group.z h
    rw [heis_pow_z, heis_pow_z, hxy] at hz'
    linarith
  have hz' : a.z = b.z := mul_left_cancel₀ hn' hz
  ext <;> assumption

lemma rpow_one_div_pow_aux (g : MobiusHeisenberg.Heisenberg.Group) {n : ℕ} (hn : n ≠ 0) :
    (rpow g (1 / n)) ^ n = g := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext
  · rw [heis_pow_x, rpow_x]
    field_simp
  · rw [heis_pow_y, rpow_y]
    field_simp
  · rw [heis_pow_z, rpow_x, rpow_y,
      rpow_z]
    field_simp
    ring

lemma eq_rpow_of_pow_eq_aux {b g : MobiusHeisenberg.Heisenberg.Group} {n : ℕ} (hn : n ≠ 0) (h : b ^ n = g) :
    b = rpow g (1 / n) := by
  apply heis_pow_injective hn
  rw [h, rpow_one_div_pow_aux g hn]

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
