import MobiusHeisenberg.Theta.Basic

open ArithmeticFunction Finset

open scoped ArithmeticFunction.Moebius

namespace MobiusHeisenberg.PeriodicModel.Coefficient

/-- In an initial interval, at most one coprime residue occurs per complete block, with one
further block's worth allowed for the final incomplete block. -/
lemma card_coprime_icc_le (a X : ℕ) (ha : 0 < a) :
    ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m a)).card ≤
      (X / a + 1) * a.totient := by
  let s := (Finset.Icc 1 X).filter (fun m => Nat.Coprime m a)
  let t := (Finset.range (X / a + 1)) ×ˢ ((Finset.range a).filter (fun m => a.Coprime m))
  have hmaps : Set.MapsTo (fun m => (m / a, m % a)) (s : Set ℕ) (t : Set (ℕ × ℕ)) := by
    intro m hm
    simp only [s, t, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_range] at hm ⊢
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2), Nat.mod_lt m ha, ?_⟩
    exact ((ZMod.coprime_mod_iff_coprime m a).2 hm.2).symm
  have hinj : Set.InjOn (fun m => (m / a, m % a)) (s : Set ℕ) := by
    intro x hx y hy hxy
    have h₁ : x / a = y / a := congrArg Prod.fst hxy
    have h₂ : x % a = y % a := congrArg Prod.snd hxy
    calc
      x = x / a * a + x % a := (Nat.div_add_mod' x a).symm
      _ = y / a * a + y % a := by rw [h₁, h₂]
      _ = y := Nat.div_add_mod' y a
  calc
    s.card ≤ t.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (X / a + 1) * a.totient := by
      simp [t, Nat.totient_eq_card_coprime]

/-- A gcd-restricted Möbius--character sum is bounded by the number of integers in the
interval which are coprime to the character's modulus. -/
lemma abs_sum_moebius_char_le (a d X : ℕ) (ha : 0 < a)
    (χ : DirichletCharacter ℝ a) :
    |∑ m ∈ Finset.Icc 1 X,
      if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| ≤
      (((X / a + 1 : ℕ) : ℝ) * (a.totient : ℝ)) := by
  classical
  have hterm : ∀ m ∈ Finset.Icc 1 X,
      |if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| ≤
        if Nat.Coprime m a then (1 : ℝ) else 0 := by
    intro m hm
    by_cases hmd : Nat.Coprime m d
    · simp only [ite_eq_left hmd]
      by_cases hma : Nat.Coprime m a
      · simp only [ite_eq_left hma, abs_mul]
        have hμ : |((μ m : ℤ) : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
        have hχ : |χ (m : ZMod a)| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using χ.norm_le_one (m : ZMod a)
        nlinarith [abs_nonneg (((μ m : ℤ) : ℝ)), abs_nonneg (χ (m : ZMod a))]
      · have hnonunit : ¬ IsUnit (m : ZMod a) := by
          simpa only [ZMod.isUnit_iff_coprime] using hma
        simp [hma, MulChar.map_nonunit χ hnonunit]
    · simp only [ite_eq_right hmd, abs_zero]
      split_ifs <;> norm_num
  calc
    |∑ m ∈ Finset.Icc 1 X,
        if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| ≤
        ∑ m ∈ Finset.Icc 1 X,
          |if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 X, if Nat.Coprime m a then (1 : ℝ) else 0 :=
      Finset.sum_le_sum hterm
    _ = (((Finset.Icc 1 X).filter (fun m => Nat.Coprime m a)).card : ℝ) := by
      simp
    _ ≤ (((X / a + 1) * a.totient : ℕ) : ℝ) := by
      exact_mod_cast card_coprime_icc_le a X ha
    _ = ((X / a + 1 : ℕ) : ℝ) * (a.totient : ℝ) := by push_cast; rfl

/-- The elementary coefficient bound in equation (5). -/
lemma abs_kappa_le_aux {N q d : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hd : d ∣ q)
    (χ : DirichletCharacter ℝ (q / d)) :
    |MobiusHeisenberg.PeriodicModel.coefficient N q d χ| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hNpos : 0 < N := by omega
  let a := q / d
  let X := 3 * N / d
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hφ : (Nat.totient a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr ha).ne'
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hcoeff : 0 ≤ ((a : ℝ) / (Nat.totient a : ℝ)) * ((d : ℝ) / (3 * (N : ℝ))) := by
    positivity
  have hS :
      |∑ m ∈ Finset.Icc 1 X,
        if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| ≤
        (((X / a + 1 : ℕ) : ℝ) * (Nat.totient a : ℝ)) :=
    abs_sum_moebius_char_le a d X ha χ
  unfold MobiusHeisenberg.PeriodicModel.coefficient
  change |((a : ℝ) / (Nat.totient a : ℝ)) * ((d : ℝ) / (3 * (N : ℝ))) *
      ∑ m ∈ Finset.Icc 1 X,
        if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| ≤ _
  rw [abs_mul, abs_of_nonneg hcoeff]
  calc
    ((a : ℝ) / (Nat.totient a : ℝ)) * ((d : ℝ) / (3 * (N : ℝ))) *
        |∑ m ∈ Finset.Icc 1 X,
          if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ (m : ZMod a) else 0| ≤
        ((a : ℝ) / (Nat.totient a : ℝ)) * ((d : ℝ) / (3 * (N : ℝ))) *
          ((((X / a + 1 : ℕ) : ℝ) * (Nat.totient a : ℝ))) :=
      mul_le_mul_of_nonneg_left hS hcoeff
    _ = ((d : ℝ) / (3 * (N : ℝ))) *
        ((a : ℝ) + (a : ℝ) * ((X / a : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    _ ≤ ((d : ℝ) / (3 * (N : ℝ))) * ((a : ℝ) + (X : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hXa : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / (a : ℝ) := Nat.cast_div_le
      have haR' : 0 ≤ (a : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hXa haR'
      rw [mul_div_cancel₀ (X : ℝ) haR] at hmul
      linarith
    _ = ((d : ℝ) / (3 * (N : ℝ))) * ((X : ℝ) + (a : ℝ)) := by ring
    _ ≤ ((d : ℝ) / (3 * (N : ℝ))) * (((3 * N / d : ℕ) : ℝ) + (a : ℝ)) := by
      change ((d : ℝ) / (3 * (N : ℝ))) * ((X : ℝ) + (a : ℝ)) ≤
        ((d : ℝ) / (3 * (N : ℝ))) * ((X : ℝ) + (a : ℝ))
      exact le_rfl
    _ ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
      have hfrac : ((d : ℝ) / (3 * (N : ℝ))) * ((3 * N / d : ℕ) : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (3 * N) d)
      have hqeq : (d : ℝ) * (a : ℝ) = (q : ℝ) := by
        dsimp [a]
        exact_mod_cast Nat.mul_div_cancel' hd
      calc
        ((d : ℝ) / (3 * (N : ℝ))) * (((3 * N / d : ℕ) : ℝ) + (a : ℝ)) =
            ((d : ℝ) / (3 * (N : ℝ))) * ((3 * N / d : ℕ) : ℝ) +
              ((d : ℝ) / (3 * (N : ℝ))) * (a : ℝ) := by ring
        _ ≤ 1 + ((d : ℝ) / (3 * (N : ℝ))) * (a : ℝ) := by linarith
        _ = 1 + (q : ℝ) / (3 * (N : ℝ)) := by
          rw [← hqeq]
          ring

end MobiusHeisenberg.PeriodicModel.Coefficient
