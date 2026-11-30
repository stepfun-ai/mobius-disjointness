import Mathlib
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.ZMod.LocalRing

open Polynomial

namespace MobiusHeisenberg.PeriodicModel.CharacterMoment

lemma real_char_sq_value {Q : ℕ} (χ : DirichletCharacter ℝ Q)
    (u : (ZMod Q)ˣ) : χ (u : ZMod Q) ^ 2 = 1 := by
  have hn := χ.unit_norm_eq_one u
  have hh := congrArg (fun y : ℝ => y ^ 2) hn
  calc
    χ (u : ZMod Q) ^ 2 = |χ (u : ZMod Q)| ^ 2 := (sq_abs _).symm
    _ = (1 : ℝ) ^ 2 := hh
    _ = 1 := one_pow 2

lemma real_char_kill_square {Q : ℕ} (χ : DirichletCharacter ℝ Q)
    (v : ZMod Q) (hv : IsUnit v) : χ (v ^ 2) = 1 := by
  rw [map_pow]
  exact real_char_sq_value χ hv.unit

lemma factors_through_of_kernel_sq {Q m : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℝ Q) (hm : m ∣ Q)
    (hsq : ∀ u : (ZMod Q)ˣ, ZMod.unitsMap hm u = 1 →
      ∃ v : ZMod Q, v ^ 2 = (u : ZMod Q)) :
    χ.FactorsThrough m := by
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm).mpr
  intro u hu
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  obtain ⟨v, hv⟩ := hsq u hu
  have huunit : IsUnit (u : ZMod Q) := u.isUnit
  have hvunit : IsUnit v := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    simp [hv]
  change (((χ.toUnitHom u : Units ℝ)) : ℝ) = 1
  have heq : χ (u : ZMod Q) = χ.toUnitHom u := by
    have hunit : huunit.unit = u := Units.ext huunit.unit_spec
    have hh := DirichletCharacter.toUnitHom_eq_char' (χ := χ) huunit
    simpa only [hunit] using hh
  rw [← heq, ← hv]
  exact real_char_kill_square χ v hvunit

lemma cast_units_map_eq_one {Q m : ℕ} [NeZero Q] [NeZero m]
    (hm : m ∣ Q) (u : (ZMod Q)ˣ) (hu : ZMod.unitsMap hm u = 1) :
    ZMod.castHom hm (ZMod m) (u : ZMod Q) = 1 := by
  have hh := congrArg Units.val hu
  simpa [ZMod.unitsMap, ZMod.castHom_apply] using hh

/-- Hensel lifting at an odd prime: a residue which is one modulo `p` has a square root
modulo every power of `p`. -/
lemma exists_square_of_cast_one_odd (p e : ℕ) [Fact p.Prime] [NeZero p] [NeZero e]
    (hp2 : p ≠ 2) (u : ZMod (p ^ e))
    (hu : ZMod.castHom (dvd_pow_self p (NeZero.ne e)) (ZMod p) u = 1) :
    ∃ v : ZMod (p ^ e), v ^ 2 = u := by
  let A := ZMod (p ^ e)
  let φ : A →+* ZMod p := ZMod.castHom (dvd_pow_self p (NeZero.ne e)) (ZMod p)
  have hφ : Function.Surjective φ := ZMod.castHom_surjective _
  let : HenselianRing A (IsLocalRing.maximalIdeal A) := inferInstance
  let f : A[X] := X ^ 2 - Polynomial.C u
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C u (by decide)
  have hu1 : u - 1 ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.ker_eq_maximalIdeal φ hφ, RingHom.mem_ker]
    simp [φ, map_sub, hu]
  have heval : f.eval 1 ∈ IsLocalRing.maximalIdeal A := by
    simpa [f] using (IsLocalRing.maximalIdeal A).neg_mem hu1
  have htwo : IsUnit (f.derivative.eval 1) := by
    have hcop2 : Nat.Coprime 2 p :=
      Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)
    have hcop : Nat.Coprime 2 (p ^ e) := Nat.Coprime.pow_right e hcop2
    have htwo' : IsUnit (2 : A) := (ZMod.isUnit_iff_coprime 2 (p ^ e)).mpr hcop
    simpa [f, one_add_one_eq_two] using htwo'
  obtain ⟨v, hv, hv1⟩ := HenselianRing.is_henselian f hf 1 heval
    ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)).isUnit_map htwo)
  have hv1' : φ (v - 1) = 0 := by
    rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal φ hφ]
    exact hv1
  have hvmod : φ v = 1 := by
    have hh := hv1'
    rw [map_sub, sub_eq_zero] at hh
    simpa using hh
  have hvunit : IsUnit v := by
    apply IsUnit.of_map φ
    rw [hvmod]
    exact isUnit_one
  refine ⟨v, ?_⟩
  have hv' : v ^ 2 - u = 0 := by simpa [f] using hv
  exact sub_eq_zero.mp hv'

lemma real_conductor_prime_pow_odd_exp (p e : ℕ) [Fact p.Prime] [NeZero p]
    (hp2 : p ≠ 2) (χ : DirichletCharacter ℝ (p ^ e)) : χ.conductor.factorization p ≤ 1 := by
  induction e with
  | zero =>
    have hc : χ.conductor ∣ (1 : ℕ) := by
      simpa only [pow_zero] using χ.conductor_dvd_level
    have hc1 : χ.conductor = 1 := Nat.dvd_one.mp hc
    rw [hc1]
    simp
  | succ e ih =>
    by_cases he0 : e = 0
    · subst e
      have hc : χ.conductor ∣ p := by
        simpa using χ.conductor_dvd_level
      rcases (Nat.dvd_prime Fact.out).mp hc with hc | hc
      · simp [hc]
      · simp [hc, Nat.Prime.factorization_self Fact.out]
    ·
      let : NeZero e := ⟨he0⟩
      let m := p ^ e
      have hm : m ∣ p ^ (e + 1) := pow_dvd_pow p (Nat.le_succ e)
      have hsq : ∀ u : (ZMod (p ^ (e + 1)))ˣ, ZMod.unitsMap hm u = 1 →
          ∃ v : ZMod (p ^ (e + 1)), v ^ 2 = (u : ZMod (p ^ (e + 1))) := by
        intro u hu
        have hu_m := cast_units_map_eq_one hm u hu
        have hchain : (ZMod.castHom (dvd_pow_self p he0) (ZMod p)).comp
            (ZMod.castHom hm (ZMod m)) =
            ZMod.castHom (dvd_pow_self p (NeZero.ne (e + 1))) (ZMod p) := by
          apply ZMod.castHom_comp
        have hu_p : ZMod.castHom (dvd_pow_self p (NeZero.ne (e + 1))) (ZMod p)
            (u : ZMod (p ^ (e + 1))) = 1 := by
          have hh := congrArg (fun ψ : ZMod (p ^ (e + 1)) →+* ZMod p =>
            ψ (u : ZMod (p ^ (e + 1)))) hchain
          simp only [RingHom.comp_apply, hu_m, map_one] at hh
          exact hh.symm
        exact exists_square_of_cast_one_odd p (e + 1) hp2 (u : ZMod (p ^ (e + 1))) hu_p
      have hfac := factors_through_of_kernel_sq χ hm hsq
      obtain ⟨hm', χ₀, hχ₀⟩ := hfac
      rw [hχ₀, DirichletCharacter.conductor_changeLevel χ₀ hm']
      exact ih χ₀

lemma kernel_square_two_pow (e : ℕ) (he : 4 ≤ e)
    (u : (ZMod (2 ^ e))ˣ) (hm : ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le e 1)) u = 1) :
    ∃ v : ZMod (2 ^ e), v ^ 2 = (u : ZMod (2 ^ e)) := by
  let m := 2 ^ (e - 1)
  let r := 2 ^ (e - 2)
  have he0 : e ≠ 0 := by omega
  let : NeZero m := ⟨by dsimp [m]; positivity⟩
  have hm0 : m ≠ 0 := NeZero.ne m
  have hval : ZMod.castHom (show m ∣ 2 ^ e from pow_dvd_pow 2 (Nat.sub_le e 1))
      (ZMod m) (u : ZMod (2 ^ e)) = 1 := cast_units_map_eq_one _ u hm
  have huval : (((u : ZMod (2 ^ e)).val : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    simpa only [ZMod.castHom_apply, ← ZMod.natCast_val, Nat.cast_one] using hval
  have hmgt : 1 < m := by
    dsimp [m]
    exact Nat.one_lt_two_pow (by omega)
  have hnmod : (u : ZMod (2 ^ e)).val % m = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (u : ZMod (2 ^ e)).val 1 m).mp huval
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hmgt] using hh
  have hmul : 2 ^ e = 2 * m := by
    dsimp [m]
    rw [← pow_succ']
    congr 1
    omega
  have hnlt : (u : ZMod (2 ^ e)).val < 2 ^ e := ZMod.val_lt (u : ZMod (2 ^ e))
  have hcases : (u : ZMod (2 ^ e)).val = 1 ∨ (u : ZMod (2 ^ e)).val = m + 1 := by
    by_cases hnm : (u : ZMod (2 ^ e)).val < m
    · left
      have hh := Nat.mod_eq_of_lt hnm
      omega
    · right
      have hmn : m ≤ (u : ZMod (2 ^ e)).val := by omega
      have hsub : (u : ZMod (2 ^ e)).val - m < m := by omega
      have hsubmod := Nat.mod_eq_sub_mod hmn
      rw [Nat.mod_eq_of_lt hsub] at hsubmod
      omega
  rcases hcases with hn | hn
  · refine ⟨1, ?_⟩
    have hu : (u : ZMod (2 ^ e)) = 1 := by
      apply ZMod.val_injective
      have hv1 : (1 : ZMod (2 ^ e)).val = 1 := ZMod.val_one'' (by omega)
      simp only [hn, hv1]
    rw [hu]
    norm_num
  · have hmr : m = 2 * r := by
      dsimp [m, r]
      rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
      ring
    have hr2 : r ^ 2 = 2 ^ (2 * e - 4) := by
      dsimp [r]
      rw [← pow_mul]
      congr 1
      omega
    have hpowdvd : 2 ^ e ∣ r ^ 2 := by
      rw [hr2]
      exact pow_dvd_pow 2 (by omega)
    have hr0 : ((r ^ 2 : ℕ) : ZMod (2 ^ e)) = 0 :=
      (ZMod.natCast_eq_zero_iff (r ^ 2) (2 ^ e)).mpr hpowdvd
    have hr0' : (r : ZMod (2 ^ e)) ^ 2 = 0 := by exact_mod_cast hr0
    have hu : (u : ZMod (2 ^ e)) = ((m + 1 : ℕ) : ZMod (2 ^ e)) := by
      rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ e)), hn]
    refine ⟨(1 + r : ℕ), ?_⟩
    push_cast
    rw [hu, hmr]
    push_cast
    ring_nf
    rw [hr0']
    ring

lemma real_conductor_two_pow_exp (e : ℕ) [NeZero (2 ^ e)]
    (χ : DirichletCharacter ℝ (2 ^ e)) : χ.conductor.factorization 2 ≤ 3 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases he : e ≤ 3
    · have hc : χ.conductor ∣ 2 ^ e := χ.conductor_dvd_level
      have hmul : 2 ^ e ≠ 0 := by positivity
      have hfac : χ.conductor.factorization ≤ (2 ^ e).factorization :=
        (Nat.factorization_le_iff_dvd χ.conductor_ne_zero hmul).mpr hc
      have hh := hfac 2
      rw [Nat.factorization_pow_self (Fact.out : (2 : ℕ).Prime)] at hh
      omega
    · have he4 : 4 ≤ e := by omega
      let m := 2 ^ (e - 1)
      have hm : m ∣ 2 ^ e := pow_dvd_pow 2 (Nat.sub_le e 1)
      let : NeZero m := ⟨by dsimp [m]; positivity⟩
      have hsq : ∀ u : (ZMod (2 ^ e))ˣ, ZMod.unitsMap hm u = 1 →
          ∃ v : ZMod (2 ^ e), v ^ 2 = (u : ZMod (2 ^ e)) := by
        intro u hu
        exact kernel_square_two_pow e he4 u hu
      have hfac := factors_through_of_kernel_sq χ hm hsq
      obtain ⟨hm', χ₀, hχ₀⟩ := hfac
      rw [hχ₀, DirichletCharacter.conductor_changeLevel χ₀ hm']
      exact ih (e - 1) (by omega) χ₀

end MobiusHeisenberg.PeriodicModel.CharacterMoment
