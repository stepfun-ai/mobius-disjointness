import Mathlib
import MobiusHeisenberg.Lemma2.CharSum.CRT
import MobiusHeisenberg.Lemma2.Eq8.Support
import MobiusHeisenberg.Lemma2.Eq8.Conductor
import MobiusHeisenberg.External.Weil

open scoped BigOperators

namespace MobiusHeisenberg.PeriodicModel.CharacterMoment

variable {ι : Type*} [Fintype ι]

noncomputable def moment_sum {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : ι → ℕ) : ℝ :=
  ∑ x : ZMod Q, ∏ j, χ (x + (h j : ZMod Q))

lemma crt_char_formula {m n : ℕ} (hmn : m.Coprime n)
    (χ : DirichletCharacter ℝ (m * n)) (u : ZMod (m * n)) :
    χ u = crt_fst hmn χ ((ZMod.chineseRemainder hmn u).1) *
      crt_snd hmn χ ((ZMod.chineseRemainder hmn u).2) := by
  let e := ZMod.chineseRemainder hmn
  have heq : u = e.symm ((e u).1, 1) * e.symm (1, (e u).2) := by
    apply e.injective
    rw [map_mul]
    simp []
  conv_lhs => rw [heq]
  rw [map_mul, crt_fst_apply, crt_snd_apply]

lemma moment_sum_mul_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) (h : ι → ℕ) :
    moment_sum χ h =
      moment_sum (crt_fst hmn χ) h *
        moment_sum (crt_snd hmn χ) h := by
  classical
  let e := ZMod.chineseRemainder hmn
  calc
    moment_sum χ h = ∑ x : ZMod m × ZMod n,
        ∏ j, (crt_fst hmn χ (x.1 + (h j : ZMod m)) *
          crt_snd hmn χ (x.2 + (h j : ZMod n))) := by
      rw [moment_sum, ← e.sum_comp]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.prod_congr rfl
      intro j hj
      have he := crt_char_formula hmn χ (x + (h j : ZMod (m * n)))
      rw [he]
      congr 2 <;> simp [e ]
    _ = moment_sum (crt_fst hmn χ) h *
        moment_sum (crt_snd hmn χ) h := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.prod_mul_distrib]
      rw [← Finset.sum_mul_sum]
      rfl

lemma chinese_fst {m n : ℕ} (hmn : m.Coprime n) (u : ZMod (m * n)) :
    (ZMod.chineseRemainder hmn u).1 =
      ZMod.castHom (dvd_mul_right m n) (ZMod m) u := by
  exact congrArg (fun θ : ZMod (m * n) →+* ZMod m => θ u)
    (RingHom.ext_zmod
      ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hmn).toRingHom)
      (ZMod.castHom (dvd_mul_right m n) (ZMod m)))

lemma chinese_snd {m n : ℕ} (hmn : m.Coprime n) (u : ZMod (m * n)) :
    (ZMod.chineseRemainder hmn u).2 =
      ZMod.castHom (dvd_mul_left n m) (ZMod n) u := by
  exact congrArg (fun θ : ZMod (m * n) →+* ZMod n => θ u)
    (RingHom.ext_zmod
      ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hmn).toRingHom)
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)))

lemma is_primitive_crt_fst {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) (hχ : χ.IsPrimitive) :
    (crt_fst hmn χ).IsPrimitive := by
  by_contra hnot
  let : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let ψ := crt_fst hmn χ
  let d := ψ.conductor
  let : NeZero d := ⟨ψ.conductor_ne_zero⟩
  let : NeZero (d * n) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne n)⟩
  have hdvd : d ∣ m := ψ.conductor_dvd_level
  have hfacψ : ψ.FactorsThrough d := ψ.factorsThrough_conductor
  have hfacχ : χ.FactorsThrough (d * n) := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap
      (Nat.mul_dvd_mul hdvd (dvd_refl n))).mpr
    intro u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    let e := ZMod.chineseRemainder hmn
    have hu_m : ZMod.castHom hdvd (ZMod d) (e (u : ZMod (m * n))).1 = 1 := by
      have hu_dn := cast_units_map_eq_one
        (show d * n ∣ m * n from Nat.mul_dvd_mul hdvd (dvd_refl n)) u hu
      have hchain : (ZMod.castHom (Nat.dvd_mul_right d n) (ZMod d)).comp
          (ZMod.castHom (Nat.mul_dvd_mul hdvd (dvd_refl n)) (ZMod (d * n))) =
          ZMod.castHom (hdvd.trans (dvd_mul_right m n)) (ZMod d) := by
        apply ZMod.castHom_comp
      have hh := congrArg (fun θ : ZMod (m * n) →+* ZMod d =>
        θ (u : ZMod (m * n))) hchain
      simp only [RingHom.comp_apply, hu_dn, map_one] at hh
      rw [chinese_fst hmn]
      have hcomp := congrArg (fun θ : ZMod (m * n) →+* ZMod d => θ (u : ZMod (m * n)))
        (ZMod.castHom_comp hdvd (dvd_mul_right m n))
      change ((ZMod.castHom hdvd (ZMod d)).comp
        (ZMod.castHom (dvd_mul_right m n) (ZMod m))) (u : ZMod (m * n)) = 1
      rw [hcomp]
      exact hh.symm
    have hu_dn := cast_units_map_eq_one
      (show d * n ∣ m * n from Nat.mul_dvd_mul hdvd (dvd_refl n)) u hu
    have hu_n : (e (u : ZMod (m * n))).2 = 1 := by
      have hcast : ZMod.castHom (dvd_mul_left n m) (ZMod n)
          (u : ZMod (m * n)) = 1 := by
        have hchain : (ZMod.castHom (Nat.dvd_mul_left n d) (ZMod n)).comp
            (ZMod.castHom (Nat.mul_dvd_mul hdvd (dvd_refl n)) (ZMod (d * n))) =
            ZMod.castHom (dvd_mul_left n m) (ZMod n) := by
          apply ZMod.castHom_comp
        have hh := congrArg (fun θ : ZMod (m * n) →+* ZMod n =>
          θ (u : ZMod (m * n))) hchain
        simp only [RingHom.comp_apply, hu_dn, map_one] at hh
        exact hh.symm
      rw [chinese_snd hmn]
      exact hcast
    have hf := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).mp hfacψ
    have hk : ψ ((e (u : ZMod (m * n))).1) = 1 := by
      have huunit : IsUnit (e (u : ZMod (m * n))).1 := by
        rw [chinese_fst hmn]
        exact IsUnit.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)) u.isUnit
      have hu_eq : ZMod.unitsMap hdvd huunit.unit = 1 := by
        apply Units.ext
        change ZMod.castHom hdvd (ZMod d) (e (u : ZMod (m * n))).1 = 1
        exact hu_m
      have hh := MonoidHom.mem_ker.mp (hf (MonoidHom.mem_ker.mpr hu_eq))
      have hhR := congrArg (fun z : Units ℝ => (z : ℝ)) hh
      change ((ψ.toUnitHom huunit.unit : Units ℝ) : ℝ) = 1
      simpa only [DirichletCharacter.toUnitHom_eq_char' (χ := ψ) huunit, IsUnit.unit_spec, Units.val_one] using hhR
    have hformula := crt_char_formula hmn χ (u : ZMod (m * n))
    have heq : ((χ.toUnitHom u : Units ℝ) : ℝ) = χ (u : ZMod (m * n)) := by
      have huunit : IsUnit (u : ZMod (m * n)) := u.isUnit
      have hunit : huunit.unit = u := Units.ext huunit.unit_spec
      have hh := DirichletCharacter.toUnitHom_eq_char' (χ := χ) huunit
      rw [hunit] at hh
      exact hh.symm
    change ((χ.toUnitHom u : Units ℝ) : ℝ) = 1
    rw [heq, hformula, hk, hu_n, map_one, one_mul]
  have hc := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfacχ
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hc
  have hmd : m ∣ d := Nat.dvd_of_mul_dvd_mul_right (NeZero.pos n) hc
  have hdeq : d = m := Nat.dvd_antisymm hdvd hmd
  apply hnot
  exact (DirichletCharacter.isPrimitive_def ψ).mpr hdeq

lemma is_primitive_crt_snd {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) (hχ : χ.IsPrimitive) :
    (crt_snd hmn χ).IsPrimitive := by
  by_contra hnot
  let : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let ψ := crt_snd hmn χ
  let d := ψ.conductor
  let : NeZero d := ⟨ψ.conductor_ne_zero⟩
  let : NeZero (m * d) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne d)⟩
  have hdvd : d ∣ n := ψ.conductor_dvd_level
  have hlevel : m * d ∣ m * n := Nat.mul_dvd_mul_left m hdvd
  have hfacψ : ψ.FactorsThrough d := ψ.factorsThrough_conductor
  have hfacχ : χ.FactorsThrough (m * d) := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hlevel).mpr
    intro u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    let e := ZMod.chineseRemainder hmn
    have hu_md := cast_units_map_eq_one hlevel u hu
    have hu_n : ZMod.castHom hdvd (ZMod d) (e (u : ZMod (m * n))).2 = 1 := by
      have hchain : (ZMod.castHom (Nat.dvd_mul_left d m) (ZMod d)).comp
          (ZMod.castHom hlevel (ZMod (m * d))) =
          ZMod.castHom (hdvd.trans (Nat.dvd_mul_left n m)) (ZMod d) := by
        apply ZMod.castHom_comp
      have hh := congrArg (fun θ : ZMod (m * n) →+* ZMod d =>
        θ (u : ZMod (m * n))) hchain
      simp only [RingHom.comp_apply, hu_md, map_one] at hh
      rw [chinese_snd hmn]
      have hcomp := congrArg (fun θ : ZMod (m * n) →+* ZMod d => θ (u : ZMod (m * n)))
        (ZMod.castHom_comp hdvd (Nat.dvd_mul_left n m))
      change ((ZMod.castHom hdvd (ZMod d)).comp
        (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n))) (u : ZMod (m * n)) = 1
      rw [hcomp]
      exact hh.symm
    have hu_m : (e (u : ZMod (m * n))).1 = 1 := by
      have hchain : (ZMod.castHom (Nat.dvd_mul_right m d) (ZMod m)).comp
          (ZMod.castHom hlevel (ZMod (m * d))) =
          ZMod.castHom (dvd_mul_right m n) (ZMod m) := by
        apply ZMod.castHom_comp
      have hh := congrArg (fun θ : ZMod (m * n) →+* ZMod m =>
        θ (u : ZMod (m * n))) hchain
      simp only [RingHom.comp_apply, hu_md, map_one] at hh
      rw [chinese_fst hmn]
      exact hh.symm
    have hf := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).mp hfacψ
    have hk1 : crt_fst hmn χ ((e (u : ZMod (m * n))).1) = 1 := by
      rw [hu_m, map_one]
    have hk2 : ψ ((e (u : ZMod (m * n))).2) = 1 := by
      have huunit : IsUnit (e (u : ZMod (m * n))).2 := by
        rw [chinese_snd hmn]
        exact IsUnit.map (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n)) u.isUnit
      have hu_eq : ZMod.unitsMap hdvd huunit.unit = 1 := by
        apply Units.ext
        change ZMod.castHom hdvd (ZMod d) (e (u : ZMod (m * n))).2 = 1
        exact hu_n
      have hh := MonoidHom.mem_ker.mp (hf (MonoidHom.mem_ker.mpr hu_eq))
      have hhR := congrArg (fun z : Units ℝ => (z : ℝ)) hh
      change ((ψ.toUnitHom huunit.unit : Units ℝ) : ℝ) = 1
      simpa only [DirichletCharacter.toUnitHom_eq_char' (χ := ψ) huunit,
        IsUnit.unit_spec, Units.val_one] using hhR
    have hformula := crt_char_formula hmn χ (u : ZMod (m * n))
    have heq : ((χ.toUnitHom u : Units ℝ) : ℝ) = χ (u : ZMod (m * n)) := by
      have huunit : IsUnit (u : ZMod (m * n)) := u.isUnit
      have hunit : huunit.unit = u := Units.ext huunit.unit_spec
      have hh := DirichletCharacter.toUnitHom_eq_char' (χ := χ) huunit
      rw [hunit] at hh
      exact hh.symm
    change ((χ.toUnitHom u : Units ℝ) : ℝ) = 1
    rw [heq, hformula, hk1, hk2]
    simp
  have hc := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfacχ
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hc
  have hnd : n ∣ d := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos m) hc
  have hdeq : d = n := Nat.dvd_antisymm hdvd hnd
  apply hnot
  exact (DirichletCharacter.isPrimitive_def ψ).mpr hdeq

/-- The real quadratic Dirichlet character modulo an odd prime. -/
noncomputable def quad_char_real (p : ℕ) [Fact p.Prime] : DirichletCharacter ℝ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℝ)

lemma dir_char_zpow_value {Q : ℕ} (χ : DirichletCharacter ℝ Q)
    (u : (ZMod Q)ˣ) (n : ℤ) :
    χ (((u ^ n : (ZMod Q)ˣ) : ZMod Q)) = χ (u : ZMod Q) ^ n := by
  have huunit : IsUnit (u : ZMod Q) := u.isUnit
  have hbuunit : IsUnit (((u ^ n : (ZMod Q)ˣ) : ZMod Q)) := (u ^ n).isUnit
  have hu : (χ.toUnitHom u : ℝ) = χ (u : ZMod Q) := by
    have hh := DirichletCharacter.toUnitHom_eq_char' (χ := χ) huunit
    have hunit : huunit.unit = u := Units.ext huunit.unit_spec
    rw [hunit] at hh
    exact hh.symm
  have hbu : (χ.toUnitHom (u ^ n) : ℝ) = χ (((u ^ n : (ZMod Q)ˣ) : ZMod Q)) := by
    have hh := DirichletCharacter.toUnitHom_eq_char' (χ := χ) hbuunit
    have hunit : hbuunit.unit = u ^ n := Units.ext hbuunit.unit_spec
    rw [hunit] at hh
    exact hh.symm
  have hh := congrArg (fun z : Units ℝ => (z : ℝ))
    (MonoidHom.map_zpow χ.toUnitHom u n)
  rw [Units.val_zpow_eq_zpow_val, hu, hbu] at hh
  exact hh

lemma quad_char_real_eq_of_ne_one_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℝ p) (hχne : χ ≠ 1) : χ = quad_char_real p := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcyc : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have horder : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hpgt : 2 < p := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    omega
  have hχg_sq : χ (g : ZMod p) ^ 2 = 1 := real_char_sq_value χ g
  have hχg : χ (g : ZMod p) = 1 ∨ χ (g : ZMod p) = -1 := sq_eq_one_iff.mp hχg_sq
  have hχg_ne : χ (g : ZMod p) = -1 := by
    rcases hχg with hχg | hχg
    · exfalso
      have hχone : χ = 1 := by
        ext u
        rw [MulChar.one_apply u.isUnit]
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        have hval : (u : ZMod p) = ((g : (ZMod p)ˣ) ^ n : (ZMod p)ˣ) := by
          have hh := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hn
          simpa using hh.symm
        calc
          χ (u : ZMod p) = χ (((g ^ n : (ZMod p)ˣ) : ZMod p)) := congrArg χ hval
          _ = χ (g : ZMod p) ^ n := dir_char_zpow_value χ g n
          _ = 1 := by rw [hχg]; simp []
      exact hχne hχone
    · exact hχg
  have hqg : quad_char_real p (g : ZMod p) = -1 := by
    by_contra hqg
    have hsq : quad_char_real p (g : ZMod p) ^ 2 = 1 := real_char_sq_value (quad_char_real p) g
    have hqg1 : quad_char_real p (g : ZMod p) = 1 := by
      rcases sq_eq_one_iff.mp hsq with hh | hh
      · exact hh
      · exact False.elim (hqg hh)
    have hsquare : IsSquare (g : ZMod p) := by
      apply (quadraticChar_one_iff_isSquare (by exact g.ne_zero)).mp
      simpa [quad_char_real] using hqg1
    obtain ⟨z, hz⟩ := hsquare
    have hz0 : z ≠ 0 := by
      intro hz0
      rw [hz0, mul_zero] at hz
      exact g.ne_zero hz
    have hunit : IsUnit z := isUnit_iff_ne_zero.mpr hz0
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg hunit.unit)
    have hzunit : ((hunit.unit : (ZMod p)ˣ) : ZMod p) = z := IsUnit.unit_spec hunit
    have hgpow : (g : (ZMod p)ˣ) ^ (2 * n) = g := by
      apply Units.ext
      rw [show (2 : ℤ) * n = n + n by ring, zpow_add, hn]
      change z * z = (g : ZMod p)
      rw [← hz]
    have hdiv : (orderOf g : ℤ) ∣ 2 * n - 1 := by
      apply orderOf_dvd_iff_zpow_eq_one.mpr
      rw [zpow_sub, zpow_one, hgpow, mul_inv_cancel]
    have heven : Even (p - 1) := by
      have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
      rw [Nat.odd_iff] at hodd
      exact ⟨(p - 1) / 2, by omega⟩
    obtain ⟨t, ht⟩ := heven
    have htwo : 2 ∣ orderOf g := by
      rw [horder, ht, ← two_mul]
      exact dvd_mul_right 2 t
    have htwZ : (2 : ℤ) ∣ (orderOf g : ℤ) := by exact_mod_cast htwo
    have hodd2 : (2 : ℤ) ∣ 2 * n - 1 := htwZ.trans hdiv
    omega
  ext u
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  have hval : (u : ZMod p) = ((g : (ZMod p)ˣ) ^ n : (ZMod p)ˣ) := by
    have hh := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hn
    simpa using hh.symm
  calc
    χ (u : ZMod p) = χ (((g ^ n : (ZMod p)ˣ) : ZMod p)) := congrArg χ hval
    _ = χ (g : ZMod p) ^ n := dir_char_zpow_value χ g n
    _ = quad_char_real p (g : ZMod p) ^ n := by rw [hχg_ne, hqg]
    _ = quad_char_real p (((g ^ n : (ZMod p)ˣ) : ZMod p)) :=
      (dir_char_zpow_value (quad_char_real p) g n).symm
    _ = quad_char_real p (u : ZMod p) := congrArg (quad_char_real p) hval.symm

lemma moment_sum_eq_quad_char_real (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℝ p) (hχne : χ ≠ 1) (h : ι → ℕ) :
    moment_sum χ h = ∑ x : ZMod p, ∏ j, quad_char_real p (x + (h j : ZMod p)) := by
  rw [quad_char_real_eq_of_ne_one_odd p hp2 χ hχne]
  rfl

noncomputable def pullback_char {A B : ℕ}
    (e : ZMod A ≃+* ZMod B) (χ : DirichletCharacter ℝ B) : DirichletCharacter ℝ A where
  toFun a := χ (e a)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by
    apply χ.map_nonunit
    intro hu
    apply ha
    have hh := IsUnit.map e.symm hu
    simpa using hh

lemma moment_sum_pullback {A B : ℕ} [NeZero A] [NeZero B]
    (e : ZMod A ≃+* ZMod B) (χ : DirichletCharacter ℝ B) (h : ι → ℕ) :
    moment_sum χ h = moment_sum (pullback_char e χ) h := by
  unfold moment_sum
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro j hj
  simp [pullback_char, map_add, map_natCast]

lemma abs_moment_sum_prime_weil [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℝ p) (hχne : χ ≠ 1) (h : Fin n → ℕ)
    (hodd : ∃ v : ZMod p, Odd (Finset.univ.filter (fun j => (h j : ZMod p) = v)).card) :
    |moment_sum χ h| ≤ 11 * (n : ℝ) * Real.sqrt p := by
  rw [moment_sum_eq_quad_char_real p hp2 χ hχne h]
  obtain ⟨v, hv⟩ := hodd
  have hw := MobiusHeisenberg.Literature.Weil.weil_split n (fun j => (h j : ZMod p)) ⟨v, hv⟩
  have hN : 1 ≤ Real.sqrt p := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hterm : (n : ℝ) ≤ (n : ℝ) * Real.sqrt p := by nlinarith
  have hsum : |∑ x : ZMod p, ∏ j, quad_char_real p (x + (h j : ZMod p))| ≤
      10 * (n : ℝ) * Real.sqrt p + (n : ℝ) := by
    simpa [quad_char_real] using hw
  nlinarith

lemma abs_moment_sum_trivial {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : ι → ℕ) : |moment_sum χ h| ≤ (Q : ℝ) := by
  classical
  rw [moment_sum]
  calc
    |∑ x : ZMod Q, ∏ j, χ (x + (h j : ZMod Q))| ≤
        ∑ x : ZMod Q, |∏ j, χ (x + (h j : ZMod Q))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ZMod Q, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => abs_char_term_le_one χ h x
    _ = (Q : ℝ) := by simp

def odd_shift_mod (p n : ℕ) (h : Fin n → ℕ) : Prop :=
  ∃ v : ZMod p, Odd (Finset.univ.filter (fun j => (h j : ZMod p) = v)).card

noncomputable def prime_moment_weight (n p : ℕ) (h : Fin n → ℕ) : ℝ := by
  classical
  exact if p ≠ 2 ∧ odd_shift_mod p n h then
    min 1 ((11 * (n : ℝ)) / Real.sqrt p) else 1

lemma weight_nonneg (n p : ℕ) (h : Fin n → ℕ) : 0 ≤ prime_moment_weight n p h := by
  classical
  unfold prime_moment_weight
  split_ifs
  · exact le_min zero_le_one (div_nonneg (by positivity) (Real.sqrt_nonneg _))
  · exact zero_le_one

lemma weight_le_one (n p : ℕ) (h : Fin n → ℕ) : prime_moment_weight n p h ≤ 1 := by
  classical
  unfold prime_moment_weight
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma abs_moment_sum_prime_pow [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (p e n : ℕ) [Fact p.Prime] [NeZero p] [NeZero e]
    (χ : DirichletCharacter ℝ (p ^ e)) (hχ : χ.IsPrimitive) (h : Fin n → ℕ) :
    |moment_sum χ h| ≤ ((p ^ e : ℕ) : ℝ) * prime_moment_weight n p h := by
  classical
  by_cases hw : p ≠ 2 ∧ odd_shift_mod p n h
  · have hodd := hw.2
    have hfac := real_conductor_prime_pow_odd_exp p e hw.1 χ
    rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hfac
    rw [Nat.factorization_pow_self Fact.out] at hfac
    have he1 : e = 1 := by
      have hepos : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
      omega
    have hpe : p ^ e = p := by rw [he1]; exact pow_one p
    let R : ZMod (p ^ e) ≃+* ZMod p := ZMod.ringEquivCongr hpe
    let χp : DirichletCharacter ℝ p := pullback_char R.symm χ
    have hsum : moment_sum χ h = moment_sum χp h := moment_sum_pullback R.symm χ h
    have hχne : χ ≠ 1 := by
      intro hh
      have hc := congrArg DirichletCharacter.conductor hh
      rw [DirichletCharacter.conductor_one] at hc
      have hpne : p ^ e ≠ 1 := by
        have hpgt : 1 < p ^ e := Nat.one_lt_pow (NeZero.ne e) (Fact.out : p.Prime).one_lt
        omega
      exact hpne (((DirichletCharacter.isPrimitive_def χ).mp hχ).symm.trans hc)
    have hχpne : χp ≠ 1 := by
      intro hh
      apply hχne
      ext u
      rw [MulChar.one_apply u.isUnit]
      calc
        χ (u : ZMod (p ^ e)) = χ (R.symm (R (u : ZMod (p ^ e)))) := by rw [R.symm_apply_apply]
        _ = χp (R (u : ZMod (p ^ e))) := by simp [χp, pullback_char]
        _ = (1 : DirichletCharacter ℝ p) (R (u : ZMod (p ^ e))) := by rw [hh]
        _ = 1 := MulChar.one_apply (IsUnit.map R u.isUnit)
    have hW : prime_moment_weight n p h = min 1 ((11 * (n : ℝ)) / Real.sqrt p) := by
      rw [prime_moment_weight, ite_eq_left hw]
    have hweil := abs_moment_sum_prime_weil p n hw.1 χp hχpne h hodd
    by_cases hmin : (11 * (n : ℝ)) / Real.sqrt p ≤ 1
    · calc
        |moment_sum χ h| = |moment_sum χp h| := congrArg abs hsum
        _ ≤ 11 * (n : ℝ) * Real.sqrt p := hweil
        _ = (p : ℝ) * ((11 * (n : ℝ)) / Real.sqrt p) := by
          have hsqrt : Real.sqrt p ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
          field_simp
          rw [Real.sq_sqrt (Nat.cast_nonneg p)]
        _ = (p : ℝ) * prime_moment_weight n p h := by rw [hW, min_eq_right hmin]
        _ = ((p ^ e : ℕ) : ℝ) * prime_moment_weight n p h := by rw [hpe]
    · calc
        |moment_sum χ h| = |moment_sum χp h| := congrArg abs hsum
        _ ≤ (p : ℝ) := abs_moment_sum_trivial χp h
        _ = (p : ℝ) * prime_moment_weight n p h := by rw [hW, min_eq_left (le_of_not_ge hmin)]; ring
        _ = ((p ^ e : ℕ) : ℝ) * prime_moment_weight n p h := by rw [hpe]
  · rw [prime_moment_weight, ite_eq_right hw, mul_one]
    exact abs_moment_sum_trivial χ h

def eq_char {A B : ℕ} (h : A = B) (χ : DirichletCharacter ℝ A) : DirichletCharacter ℝ B :=
  h ▸ χ

lemma is_primitive_eq_char {A B : ℕ} (h : A = B) (χ : DirichletCharacter ℝ A)
    (hχ : χ.IsPrimitive) : (eq_char h χ).IsPrimitive := by
  subst B
  exact hχ

lemma moment_sum_eq_char {A B n : ℕ} [NeZero A] [NeZero B] (h : A = B)
    (χ : DirichletCharacter ℝ A) (hsh : Fin n → ℕ) :
    moment_sum χ hsh = moment_sum (eq_char h χ) hsh := by
  subst B
  rfl

lemma abs_moment_sum_primitive_aux [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (t Q n : ℕ) [NeZero Q]
    (χ : DirichletCharacter ℝ Q) (hχ : χ.IsPrimitive) (h : Fin n → ℕ)
    (ht : Q.primeFactors.card = t) :
    |moment_sum χ h| ≤ (Q : ℝ) * ∏ p ∈ Q.primeFactors, prime_moment_weight n p h := by
  classical
  induction t using Nat.strong_induction_on generalizing Q with
  | h t ih =>
    by_cases ht0 : t = 0
    · have hz : Q.primeFactors.card = 0 := ht.trans ht0
      have hQ1 : Q = 1 := by
        have hempty : Q.primeFactors = ∅ := Finset.card_eq_zero.mp hz
        exact (Nat.primeFactors_eq_empty.mp hempty).resolve_left (NeZero.ne Q)
      subst Q
      let : NeZero (1 : ℕ) := ⟨by decide⟩
      simp [moment_sum, prime_moment_weight]
    · have hQne : Q ≠ 0 := NeZero.ne Q
      have hQgt : 1 < Q := by
        rw [Nat.one_lt_iff_ne_zero_and_ne_one]
        refine ⟨hQne, ?_⟩
        intro hQ1
        apply ht0
        rw [hQ1] at ht
        simpa using ht.symm
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hQgt
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      let : Fact p.Prime := ⟨hpP⟩
      let m := (p ^ Q.factorization p)
      let q := ordCompl[p] Q
      have hmQ : m * q = Q := Nat.ordProj_mul_ordCompl_eq_self Q p
      have hmpos : 0 < m := by
        dsimp [m]
        exact pow_pos hpP.pos _
      have hqpos : 0 < q := Nat.ordCompl_pos p hQne
      have hm1 : 1 < m := by
        dsimp [m]
        exact Nat.one_lt_pow (hpP.factorization_pos_of_dvd hQne
          (Nat.dvd_of_mem_primeFactors hp)).ne' hpP.one_lt
      have hcop : m.Coprime q := by
        dsimp [m]
        exact (Nat.coprime_ordCompl hpP hQne).pow_left _
      let : NeZero m := ⟨ne_of_gt hmpos⟩
      let : NeZero q := ⟨ne_of_gt hqpos⟩
      let χm : DirichletCharacter ℝ (m * q) := eq_char hmQ.symm χ
      have hχm : χm.IsPrimitive := is_primitive_eq_char hmQ.symm χ hχ
      have hsum : moment_sum χ h = moment_sum χm h := moment_sum_eq_char hmQ.symm χ h
      have hpf : (m * q).primeFactors = {p} ∪ q.primeFactors := by
        rw [Nat.primeFactors_mul hmpos.ne' hqpos.ne']
        congr 1
        dsimp [m]
        exact Nat.primeFactors_prime_pow
          (hpP.factorization_pos_of_dvd hQne (Nat.dvd_of_mem_primeFactors hp)).ne' hpP
      have hQpf : Q.primeFactors = {p} ∪ q.primeFactors := by rw [← hmQ, hpf]
      have hdisj : Disjoint ({p} : Finset ℕ) q.primeFactors := by
        rw [Finset.disjoint_singleton_left]
        intro hpq
        have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
        exact (Nat.not_dvd_ordCompl hpP hQne) hpd
      have hcard : Q.primeFactors.card = q.primeFactors.card + 1 := by
        rw [hQpf, Finset.card_union_of_disjoint hdisj]
        simp only [Finset.card_singleton]
        omega
      have hqcard : q.primeFactors.card < t := by omega
      have hprod : ∏ r ∈ Q.primeFactors, prime_moment_weight n r h =
          prime_moment_weight n p h * ∏ r ∈ q.primeFactors, prime_moment_weight n r h := by
        rw [hQpf, Finset.prod_union hdisj]
        simp
      have hfacpos : 0 < Q.factorization p :=
        hpP.factorization_pos_of_dvd hQne (Nat.dvd_of_mem_primeFactors hp)
      let : NeZero (Q.factorization p) := ⟨ne_of_gt hfacpos⟩
      have hlocal := abs_moment_sum_prime_pow p (Q.factorization p) n
        (crt_fst hcop χm)
        (is_primitive_crt_fst hcop χm hχm) h
      have hrest := ih (q.primeFactors.card) hqcard q (crt_snd hcop χm)
        (is_primitive_crt_snd hcop χm hχm) rfl
      rw [hsum, hprod]
      calc
        |moment_sum χm h| =
            |moment_sum (crt_fst hcop χm) h *
              moment_sum (crt_snd hcop χm) h| := by
          rw [moment_sum_mul_coprime hcop]
        _ = |moment_sum (crt_fst hcop χm) h| *
            |moment_sum (crt_snd hcop χm) h| := abs_mul _ _
        _ ≤ ((m : ℝ) * prime_moment_weight n p h) *
            ((q : ℝ) * ∏ r ∈ q.primeFactors, prime_moment_weight n r h) :=
          mul_le_mul hlocal hrest (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg m) (weight_nonneg n p h))
        _ = (Q : ℝ) * (prime_moment_weight n p h *
            ∏ r ∈ q.primeFactors, prime_moment_weight n r h) := by
          have hmq : (m : ℝ) * (q : ℝ) = (Q : ℝ) := by exact_mod_cast hmQ
          rw [← hmq]
          ring

lemma abs_moment_sum_primitive [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (Q n : ℕ) [NeZero Q]
    (χ : DirichletCharacter ℝ Q) (hχ : χ.IsPrimitive) (h : Fin n → ℕ) :
    |moment_sum χ h| ≤ (Q : ℝ) * ∏ p ∈ Q.primeFactors, prime_moment_weight n p h :=
  abs_moment_sum_primitive_aux Q.primeFactors.card Q n χ hχ h rfl

lemma conductor_crt_fst_dvd {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) :
    (crt_fst hmn χ).conductor ∣ χ.conductor := by
  let : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let d := χ.conductor
  let : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hd : d ∣ m * n := χ.conductor_dvd_level
  let χ₀ := χ.primitiveCharacter
  let g := Nat.gcd m d
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  have hgn : g.Coprime n := hmn.of_dvd_left hgm
  have hdn : d ∣ g * n := by
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d (NeZero.pos m)
    let a := m / g
    let k := d / g
    have hkm : g * a = m := Nat.mul_div_cancel' hgm
    have hkd : g * k = d := Nat.mul_div_cancel' hgd
    have hka : k.Coprime a := by
      dsimp [a, k, g]
      exact (Nat.coprime_div_gcd_div_gcd hgpos).symm
    have hk_an : g * k ∣ g * (a * n) := by
      rw [hkd]
      calc
        d ∣ m * n := hd
        _ = (g * a) * n := by rw [← hkm]
        _ = g * (a * n) := by ring
    have hkn : k ∣ a * n := Nat.dvd_of_mul_dvd_mul_left hgpos hk_an
    have hkn' : k ∣ n := hka.dvd_of_dvd_mul_left hkn
    rw [← hkd]
    exact Nat.mul_dvd_mul_left g hkn'
  let E := ZMod.chineseRemainder hmn
  have hψ (u : (ZMod m)ˣ) (hu : ZMod.unitsMap hgm u = 1) :
      crt_fst hmn χ (u : ZMod m) = 1 := by
    let z := E.symm ((u : ZMod m), 1)
    have hEz : E z = ((u : ZMod m), 1) := by simp [z]
    have hz_m : ZMod.castHom (dvd_mul_right m n) (ZMod m) z = (u : ZMod m) := by
      have hh := chinese_fst hmn z
      rw [hEz] at hh
      exact hh.symm
    have hz_n : ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n) z = 1 := by
      have hh := chinese_snd hmn z
      rw [hEz] at hh
      exact hh.symm
    have hu_g : ZMod.castHom hgm (ZMod g) (u : ZMod m) = 1 := by
      have hh := congrArg Units.val hu
      simpa [ZMod.unitsMap, ZMod.castHom_apply] using hh
    have hzG0 : (z.val : ZMod g) = (1 : ZMod g) := by
      have hchain := ZMod.castHom_comp hgm (dvd_mul_right m n)
      have hzG : ZMod.castHom (hgm.trans (dvd_mul_right m n)) (ZMod g) z = 1 := by
        rw [← hchain, RingHom.comp_apply, hz_m, hu_g]
      simpa only [ZMod.castHom_apply, ← ZMod.natCast_val] using hzG
    have hzD : (z.val : ZMod d) = (1 : ℕ) := by
      have hgmod : z.val ≡ 1 [MOD g] :=
        (ZMod.natCast_eq_natCast_iff z.val 1 g).mp (by simpa using hzG0)
      have hnmod : z.val ≡ 1 [MOD n] :=
        (ZMod.natCast_eq_natCast_iff z.val 1 n).mp (by
          simpa [ZMod.castHom_apply] using hz_n)
      have hprodmod : z.val ≡ (1 : ℕ) [MOD g * n] := by
        apply (Nat.modEq_and_modEq_iff_modEq_mul hgn).mp
        exact ⟨hgmod, hnmod⟩
      exact (ZMod.natCast_eq_natCast_iff z.val 1 d).mpr (hprodmod.of_dvd hdn)
    have hzunit : IsUnit z := IsUnit.map E.symm (by
      exact Prod.isUnit_iff.mpr ⟨u.isUnit, isUnit_one⟩)
    have hχz : χ z = χ₀ (ZMod.castHom hd (ZMod d) z) := by
      have heq := congrArg (fun ψ : DirichletCharacter ℝ (m * n) => ψ z)
        (DirichletCharacter.changeLevel_primitiveCharacter χ)
      have hev := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hd hzunit.unit
      rw [IsUnit.unit_spec] at hev
      exact heq.symm.trans hev
    change crt_fst hmn χ (u : ZMod m) = 1
    rw [crt_fst_apply]
    change χ z = 1
    rw [hχz, ZMod.castHom_apply, ← ZMod.natCast_val z, hzD]
    simpa only [Nat.cast_one] using (map_one χ₀)
  have hfac : (crt_fst hmn χ).FactorsThrough g := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hgm).mpr
    intro u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    have hh := hψ u hu
    have huunit : IsUnit (u : ZMod m) := u.isUnit
    have hunit : huunit.unit = u := Units.ext huunit.unit_spec
    have heq := DirichletCharacter.toUnitHom_eq_char'
      (χ := crt_fst hmn χ) huunit
    rw [hunit] at heq
    change ((crt_fst hmn χ).toUnitHom u : ℝ) = 1
    rw [← heq, hh]
  have hc : (crt_fst hmn χ).conductor ∣ g :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet _ hfac
  exact hc.trans hgd

lemma conductor_crt_snd_dvd {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) :
    (crt_snd hmn χ).conductor ∣ χ.conductor := by
  let : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let d := χ.conductor
  let : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hd : d ∣ m * n := χ.conductor_dvd_level
  let χ₀ := χ.primitiveCharacter
  let g := Nat.gcd n d
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hgm : g.Coprime m := hmn.symm.of_dvd_left hgn
  have hdn : d ∣ g * m := by
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d (NeZero.pos n)
    let a := n / g
    let k := d / g
    have hkm : g * a = n := Nat.mul_div_cancel' hgn
    have hkd : g * k = d := Nat.mul_div_cancel' hgd
    have hka : k.Coprime a := by
      dsimp [a, k, g]
      exact (Nat.coprime_div_gcd_div_gcd hgpos).symm
    have hk_am : g * k ∣ g * (a * m) := by
      rw [hkd]
      calc
        d ∣ m * n := hd
        _ = m * (g * a) := by rw [← hkm]
        _ = g * (a * m) := by ring
    have hkam : k ∣ a * m := Nat.dvd_of_mul_dvd_mul_left hgpos hk_am
    have hkm' : k ∣ m := hka.dvd_of_dvd_mul_left hkam
    rw [← hkd]
    exact Nat.mul_dvd_mul_left g hkm'
  let E := ZMod.chineseRemainder hmn
  have hψ (u : (ZMod n)ˣ) (hu : ZMod.unitsMap hgn u = 1) :
      crt_snd hmn χ (u : ZMod n) = 1 := by
    let z := E.symm ((1 : ZMod m), (u : ZMod n))
    have hEz : E z = ((1 : ZMod m), (u : ZMod n)) := by simp [z]
    have hz_m : ZMod.castHom (dvd_mul_right m n) (ZMod m) z = 1 := by
      have hh := chinese_fst hmn z
      rw [hEz] at hh
      exact hh.symm
    have hz_n : ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n) z = (u : ZMod n) := by
      have hh := chinese_snd hmn z
      rw [hEz] at hh
      exact hh.symm
    have hu_g : ZMod.castHom hgn (ZMod g) (u : ZMod n) = 1 := by
      have hh := congrArg Units.val hu
      simpa [ZMod.unitsMap, ZMod.castHom_apply] using hh
    have hzG0 : (z.val : ZMod g) = (1 : ZMod g) := by
      have hchain := ZMod.castHom_comp hgn (Nat.dvd_mul_left n m)
      have hzG : ZMod.castHom (hgn.trans (Nat.dvd_mul_left n m)) (ZMod g) z = 1 := by
        rw [← hchain, RingHom.comp_apply, hz_n, hu_g]
      simpa only [ZMod.castHom_apply, ← ZMod.natCast_val] using hzG
    have hzD : (z.val : ZMod d) = (1 : ℕ) := by
      have hgmod : z.val ≡ 1 [MOD g] :=
        (ZMod.natCast_eq_natCast_iff z.val 1 g).mp (by simpa using hzG0)
      have hmmod : z.val ≡ 1 [MOD m] :=
        (ZMod.natCast_eq_natCast_iff z.val 1 m).mp (by
          simpa [ZMod.castHom_apply] using hz_m)
      have hprodmod : z.val ≡ (1 : ℕ) [MOD g * m] := by
        apply (Nat.modEq_and_modEq_iff_modEq_mul hgm).mp
        exact ⟨hgmod, hmmod⟩
      exact (ZMod.natCast_eq_natCast_iff z.val 1 d).mpr (hprodmod.of_dvd hdn)
    have hzunit : IsUnit z := IsUnit.map E.symm (by
      exact Prod.isUnit_iff.mpr ⟨isUnit_one, u.isUnit⟩)
    have hχz : χ z = χ₀ (ZMod.castHom hd (ZMod d) z) := by
      have heq := congrArg (fun ψ : DirichletCharacter ℝ (m * n) => ψ z)
        (DirichletCharacter.changeLevel_primitiveCharacter χ)
      have hev := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hd hzunit.unit
      rw [IsUnit.unit_spec] at hev
      exact heq.symm.trans hev
    change crt_snd hmn χ (u : ZMod n) = 1
    rw [crt_snd_apply]
    change χ z = 1
    rw [hχz, ZMod.castHom_apply, ← ZMod.natCast_val z, hzD]
    simpa only [Nat.cast_one] using (map_one χ₀)
  have hfac : (crt_snd hmn χ).FactorsThrough g := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hgn).mpr
    intro u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    have hh := hψ u hu
    have huunit : IsUnit (u : ZMod n) := u.isUnit
    have hunit : huunit.unit = u := Units.ext huunit.unit_spec
    have heq := DirichletCharacter.toUnitHom_eq_char'
      (χ := crt_snd hmn χ) huunit
    rw [hunit] at heq
    change ((crt_snd hmn χ).toUnitHom u : ℝ) = 1
    rw [← heq, hh]
  have hc : (crt_snd hmn χ).conductor ∣ g :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet _ hfac
  exact hc.trans hgd

noncomputable def cond_moment_weight {Q n : ℕ} (p : ℕ) (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) : ℝ := by
  classical
  exact if p ∣ χ.conductor then prime_moment_weight n p h else 1

lemma cond_moment_weight_nonneg {Q n : ℕ} (p : ℕ) (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) : 0 ≤ cond_moment_weight p χ h := by
  classical
  unfold cond_moment_weight
  split_ifs
  · exact weight_nonneg n p h
  · exact zero_le_one

lemma cond_moment_weight_le_one {Q n : ℕ} (p : ℕ) (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) : cond_moment_weight p χ h ≤ 1 := by
  classical
  unfold cond_moment_weight
  split_ifs
  · exact weight_le_one n p h
  · exact le_rfl

lemma moment_sum_lift_prime_pow (p e n : ℕ) [Fact p.Prime] [NeZero p] [NeZero e]
    (χ₀ : DirichletCharacter ℝ p) (h : Fin n → ℕ) :
    moment_sum (DirichletCharacter.changeLevel (dvd_pow_self p (NeZero.ne e)) χ₀) h =
      ((p ^ (e - 1) : ℕ) : ℝ) * moment_sum χ₀ h := by
  classical
  let hr := dvd_pow_self p (NeZero.ne e)
  let φ := ZMod.castHom hr (ZMod p)
  have hφ : Function.Surjective φ := ZMod.castHom_surjective hr
  have hform (z : ZMod (p ^ e)) :
      DirichletCharacter.changeLevel hr χ₀ z = χ₀ (φ z) := by
    by_cases hz : IsUnit z
    · have heq := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hr hz.unit
      rw [IsUnit.unit_spec] at heq
      simpa only [φ, ZMod.castHom_apply] using heq
    · have hz0 : ¬ IsUnit (z.val : ZMod (p ^ e)) := by
        simpa only [ZMod.natCast_zmod_val] using hz
      have hcop : ¬ Nat.Coprime z.val (p ^ e) := by
        intro hc
        exact hz0 ((ZMod.isUnit_iff_coprime z.val (p ^ e)).mpr hc)
      have hcop' : ¬ Nat.Coprime z.val p := by
        intro hh
        exact hcop ((Nat.coprime_pow_right_iff (NeZero.pos e) z.val p).mpr hh)
      have hpd : p ∣ z.val := by
        by_contra hnd
        exact hcop' ((((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hnd).symm)
      have hcast : φ z = 0 := by
        have hh : (z.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hpd
        simpa only [φ, ZMod.castHom_apply, ← ZMod.natCast_val] using hh
      rw [hcast, (DirichletCharacter.changeLevel hr χ₀).map_nonunit hz,
        χ₀.map_nonunit (by simp : ¬ IsUnit (0 : ZMod p))]
  unfold moment_sum
  simp_rw [show ∀ x : ZMod (p ^ e),
      (∏ j, DirichletCharacter.changeLevel hr χ₀ (x + (h j : ZMod (p ^ e)))) =
        ∏ j, χ₀ (φ (x + (h j : ZMod (p ^ e)))) from fun x => by
          apply Finset.prod_congr rfl
          intro j hj
          exact hform _]
  calc
    (∑ x : ZMod (p ^ e), ∏ j, χ₀ (φ (x + (h j : ZMod (p ^ e))))) =
        ∑ y : ZMod p, ∑ x ∈ Finset.univ.filter (fun x => φ x = y),
          ∏ j, χ₀ (φ (x + (h j : ZMod (p ^ e)))) :=
      (Finset.sum_fiberwise Finset.univ φ (fun x => ∏ j,
        χ₀ (φ (x + (h j : ZMod (p ^ e)))))).symm
    _ = ∑ y : ZMod p, ((p ^ (e - 1) : ℕ) : ℝ) * ∏ j, χ₀ (y + (h j : ZMod p)) := by
      apply Finset.sum_congr rfl
      intro y hy
      calc
        (∑ x ∈ Finset.univ.filter (fun x => φ x = y),
            ∏ j, χ₀ (φ (x + (h j : ZMod (p ^ e))))) =
            ∑ _x ∈ Finset.univ.filter (fun x => φ x = y),
              ∏ j, χ₀ (y + (h j : ZMod p)) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxy : φ x = y := (Finset.mem_filter.mp hx).2
          simp only [hxy, map_add, map_natCast]
        _ = ((p ^ (e - 1) : ℕ) : ℝ) * ∏ j, χ₀ (y + (h j : ZMod p)) := by
          rw [Finset.sum_const, card_cast_fiber p e (NeZero.pos e) y, nsmul_eq_mul]
    _ = ((p ^ (e - 1) : ℕ) : ℝ) * ∑ y : ZMod p, ∏ j, χ₀ (y + (h j : ZMod p)) := by
      rw [Finset.mul_sum]

lemma change_level_eq_char {d p Q : ℕ} (hd : d = p)
    (hdQ : d ∣ Q) (hpQ : p ∣ Q) (χ₀ : DirichletCharacter ℝ d) :
    DirichletCharacter.changeLevel hpQ (eq_char hd χ₀) =
      DirichletCharacter.changeLevel hdQ χ₀ := by
  subst p
  rfl

lemma abs_moment_sum_prime_pow_of_cond [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (p e n : ℕ) [Fact p.Prime] [NeZero p] [NeZero e]
    (χ : DirichletCharacter ℝ (p ^ e)) (h : Fin n → ℕ) :
    |moment_sum χ h| ≤ ((p ^ e : ℕ) : ℝ) * cond_moment_weight p χ h := by
  classical
  by_cases hw : p ≠ 2 ∧ odd_shift_mod p n h
  · have hodd := hw.2
    by_cases hcond : p ∣ χ.conductor
    · have hfac := real_conductor_prime_pow_odd_exp p e hw.1 χ
      have hdvd : χ.conductor ∣ p ^ e := χ.conductor_dvd_level
      obtain ⟨k, hk, hdk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
      have hkpos : 0 < k := by
        by_contra hk0
        have hk1 : k = 0 := by omega
        have hc1 : χ.conductor = 1 := by rw [hdk, hk1, pow_zero]
        rw [hc1] at hcond
        exact (Fact.out : p.Prime).not_dvd_one hcond
      have hd_eq : χ.conductor = p := by
        rw [hdk]
        have hkfac : k ≤ 1 := by
          have hh : χ.conductor.factorization p = k := by
            rw [hdk, Nat.factorization_pow_self Fact.out]
          omega
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one]
      let χ₀ := χ.primitiveCharacter
      let χp : DirichletCharacter ℝ p := eq_char hd_eq χ₀
      have hχpprim : χp.IsPrimitive := is_primitive_eq_char hd_eq χ₀ χ.primitiveCharacter_isPrimitive
      have hchange : DirichletCharacter.changeLevel (dvd_pow_self p (NeZero.ne e)) χp = χ := by
        rw [change_level_eq_char hd_eq χ.conductor_dvd_level
          (dvd_pow_self p (NeZero.ne e)) χ₀]
        exact DirichletCharacter.changeLevel_primitiveCharacter χ
      have hsum : moment_sum χ h = ((p ^ (e - 1) : ℕ) : ℝ) * moment_sum χp h := by
        rw [← hchange]
        exact moment_sum_lift_prime_pow p e n χp h
      have hχpne : χp ≠ 1 := by
        intro hh
        apply (show χ ≠ 1 from ?_)
        · rw [← hchange, hh, DirichletCharacter.changeLevel_one]
        · intro hc
          rw [hc, DirichletCharacter.conductor_one] at hcond
          exact (Fact.out : p.Prime).not_dvd_one hcond
      have hW : cond_moment_weight p χ h =
          min 1 ((11 * (n : ℝ)) / Real.sqrt p) := by
        rw [cond_moment_weight, ite_eq_left hcond, prime_moment_weight, ite_eq_left hw]
      have hweil := abs_moment_sum_prime_weil p n hw.1 χp hχpne h hodd
      by_cases hmin : (11 * (n : ℝ)) / Real.sqrt p ≤ 1
      · calc
          |moment_sum χ h| = |((p ^ (e - 1) : ℕ) : ℝ) * moment_sum χp h| := by rw [hsum]
          _ = ((p ^ (e - 1) : ℕ) : ℝ) * |moment_sum χp h| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ((p ^ (e - 1) : ℕ) : ℝ) * (11 * (n : ℝ) * Real.sqrt p) :=
            mul_le_mul_of_nonneg_left hweil (Nat.cast_nonneg _)
          _ = ((p ^ e : ℕ) : ℝ) * ((11 * (n : ℝ)) / Real.sqrt p) := by
            have hpe : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * p := by
              calc
                (p : ℝ) ^ e = (p : ℝ) ^ ((e - 1) + 1) := by congr 1; omega
                _ = (p : ℝ) ^ (e - 1) * p := by exact pow_succ (p : ℝ) (e - 1)
                _ = (p : ℝ) ^ (e - 1) * p := by ring
            rw [Nat.cast_pow, Nat.cast_pow, hpe]
            have hsqrt : Real.sqrt p ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
            field_simp
            rw [Real.sq_sqrt (Nat.cast_nonneg p)]
          _ = ((p ^ e : ℕ) : ℝ) * cond_moment_weight p χ h := by
            rw [hW, min_eq_right hmin]
      · rw [hW, min_eq_left (le_of_not_ge hmin), mul_one]
        exact abs_moment_sum_trivial χ h
    · rw [cond_moment_weight, ite_eq_right hcond, mul_one]
      exact abs_moment_sum_trivial χ h
  · have hW : cond_moment_weight p χ h = 1 := by
      by_cases hc : p ∣ χ.conductor
      · rw [cond_moment_weight, ite_eq_left hc, prime_moment_weight, ite_eq_right hw]
      · rw [cond_moment_weight, ite_eq_right hc]
    rw [hW, mul_one]
    exact abs_moment_sum_trivial χ h

lemma conductor_dvd_mul_crt {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) :
    χ.conductor ∣ (crt_fst hmn χ).conductor *
      (crt_snd hmn χ).conductor := by
  let : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let d₁ := (crt_fst hmn χ).conductor
  let d₂ := (crt_snd hmn χ).conductor
  let : NeZero d₁ := ⟨(crt_fst hmn χ).conductor_ne_zero⟩
  let : NeZero d₂ := ⟨(crt_snd hmn χ).conductor_ne_zero⟩
  have hd₁ : d₁ ∣ m := (crt_fst hmn χ).conductor_dvd_level
  have hd₂ : d₂ ∣ n := (crt_snd hmn χ).conductor_dvd_level
  have hlevel : d₁ * d₂ ∣ m * n := Nat.mul_dvd_mul hd₁ hd₂
  have hfac : χ.FactorsThrough (d₁ * d₂) := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hlevel).mpr
    intro u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    let E := ZMod.chineseRemainder hmn
    let z : ZMod (m * n) := u
    let u₁ : ZMod m := ZMod.castHom (dvd_mul_right m n) (ZMod m) z
    let u₂ : ZMod n := ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n) z
    have hu₁unit : IsUnit u₁ := IsUnit.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)) u.isUnit
    have hu₂unit : IsUnit u₂ := IsUnit.map (ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n)) u.isUnit
    have hu₁val : (hu₁unit.unit : ZMod m) = u₁ := IsUnit.unit_spec hu₁unit
    have hu₂val : (hu₂unit.unit : ZMod n) = u₂ := IsUnit.unit_spec hu₂unit
    have hulevel := cast_units_map_eq_one hlevel u hu
    have hmod12 : z.val ≡ 1 [MOD d₁ * d₂] := by
      apply (ZMod.natCast_eq_natCast_iff' z.val 1 (d₁ * d₂)).mp
      simpa only [z, ZMod.castHom_apply, ← ZMod.natCast_val, Nat.cast_one] using hulevel
    have hzm : (z.val : ZMod m) = u₁ := by
      simp only [u₁, ZMod.castHom_apply, ← ZMod.natCast_val]
    have hzn : (z.val : ZMod n) = u₂ := by
      simp only [u₂, ZMod.castHom_apply, ← ZMod.natCast_val]
    have hmodm : z.val ≡ u₁.val [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff' z.val u₁.val m).mp
      rw [hzm]
      exact (ZMod.natCast_zmod_val u₁).symm
    have hmodn : z.val ≡ u₂.val [MOD n] := by
      apply (ZMod.natCast_eq_natCast_iff' z.val u₂.val n).mp
      rw [hzn]
      exact (ZMod.natCast_zmod_val u₂).symm
    have hmod1 : u₁.val ≡ 1 [MOD d₁] :=
      (hmodm.of_dvd hd₁).symm.trans (hmod12.of_dvd (Nat.dvd_mul_right d₁ d₂))
    have hmod2 : u₂.val ≡ 1 [MOD d₂] :=
      (hmodn.of_dvd hd₂).symm.trans (hmod12.of_dvd (Nat.dvd_mul_left d₂ d₁))
    have hu₁eq : ZMod.unitsMap hd₁ hu₁unit.unit = 1 := by
      apply Units.ext
      have hh : (u₁.val : ZMod d₁) = ((1 : ℕ) : ZMod d₁) :=
        (ZMod.natCast_eq_natCast_iff u₁.val 1 d₁).mpr hmod1
      have hh' : ZMod.castHom hd₁ (ZMod d₁) u₁ = 1 := by
        simpa only [ZMod.castHom_apply, ← ZMod.natCast_val, Nat.cast_one] using hh
      simpa only [ZMod.unitsMap_val, hu₁val, ZMod.castHom_apply,
        ← ZMod.natCast_val, Nat.cast_one, Units.val_one] using hh'
    have hu₂eq : ZMod.unitsMap hd₂ hu₂unit.unit = 1 := by
      apply Units.ext
      have hh : (u₂.val : ZMod d₂) = ((1 : ℕ) : ZMod d₂) :=
        (ZMod.natCast_eq_natCast_iff u₂.val 1 d₂).mpr hmod2
      have hh' : ZMod.castHom hd₂ (ZMod d₂) u₂ = 1 := by
        simpa only [ZMod.castHom_apply, ← ZMod.natCast_val, Nat.cast_one] using hh
      simpa only [ZMod.unitsMap_val, hu₂val, ZMod.castHom_apply,
        ← ZMod.natCast_val, Nat.cast_one, Units.val_one] using hh'
    have hk₁ : crt_fst hmn χ u₁ = 1 := by
      have hh := MonoidHom.mem_ker.mp
        (((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd₁).mp
          (crt_fst hmn χ).factorsThrough_conductor)
            (MonoidHom.mem_ker.mpr hu₁eq))
      have hhR := congrArg (fun z : Units ℝ => (z : ℝ)) hh
      simpa only [DirichletCharacter.toUnitHom_eq_char'
        (χ := crt_fst hmn χ) hu₁unit,
        IsUnit.unit_spec, Units.val_one] using hhR
    have hk₂ : crt_snd hmn χ u₂ = 1 := by
      have hh := MonoidHom.mem_ker.mp
        (((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd₂).mp
          (crt_snd hmn χ).factorsThrough_conductor)
            (MonoidHom.mem_ker.mpr hu₂eq))
      have hhR := congrArg (fun z : Units ℝ => (z : ℝ)) hh
      simpa only [DirichletCharacter.toUnitHom_eq_char'
        (χ := crt_snd hmn χ) hu₂unit,
        IsUnit.unit_spec, Units.val_one] using hhR
    have hformula := crt_char_formula hmn χ z
    change ((χ.toUnitHom u : Units ℝ) : ℝ) = 1
    have heq : ((χ.toUnitHom u : Units ℝ) : ℝ) = χ z := by
      have hunit : IsUnit z := u.isUnit
      have hunit' : hunit.unit = u := Units.ext hunit.unit_spec
      have hh := DirichletCharacter.toUnitHom_eq_char' (χ := χ) hunit
      rw [hunit'] at hh
      exact hh.symm
    rw [heq, hformula, chinese_fst, chinese_snd]
    change crt_fst hmn χ u₁ * crt_snd hmn χ u₂ = 1
    rw [hk₁, hk₂, mul_one]
  exact DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfac

lemma conductor_crt_fst_dvd_m {m n p : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) (hp : p.Prime)
    (hpm : p ∣ m) (hpd : p ∣ χ.conductor) :
    p ∣ (crt_fst hmn χ).conductor := by
  have hprod := conductor_dvd_mul_crt hmn χ
  have hpprod : p ∣ (crt_fst hmn χ).conductor *
      (crt_snd hmn χ).conductor := hpd.trans hprod
  rcases hp.dvd_mul.mp hpprod with hp₁ | hp₂
  · exact hp₁
  · have hpn : p ∣ n := hp₂.trans (crt_snd hmn χ).conductor_dvd_level
    exact False.elim ((hp.coprime_iff_not_dvd.mp (hmn.of_dvd_left hpm)) hpn)

lemma conductor_crt_snd_dvd_n {m n p : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ : DirichletCharacter ℝ (m * n)) (hp : p.Prime)
    (hpn : p ∣ n) (hpd : p ∣ χ.conductor) :
    p ∣ (crt_snd hmn χ).conductor := by
  have hprod := conductor_dvd_mul_crt hmn χ
  have hpprod : p ∣ (crt_fst hmn χ).conductor *
      (crt_snd hmn χ).conductor := hpd.trans hprod
  rcases hp.dvd_mul.mp hpprod with hp₁ | hp₂
  · have hpm : p ∣ m := hp₁.trans (crt_fst hmn χ).conductor_dvd_level
    exact False.elim ((hp.coprime_iff_not_dvd.mp (hmn.of_dvd_right hpn).symm) hpm)
  · exact hp₂

lemma cond_moment_weight_crt_fst_eq {m r N : ℕ} [NeZero m] [NeZero r]
    (hmn : m.Coprime r) (χ : DirichletCharacter ℝ (m * r)) (p : ℕ) (hpP : p.Prime)
    (hpm : p ∣ m) (h : Fin N → ℕ) :
    cond_moment_weight p (crt_fst hmn χ) h = cond_moment_weight p χ h := by
  classical
  have hdiv := conductor_crt_fst_dvd hmn χ
  by_cases hp : p ∣ χ.conductor
  · have hl : p ∣ (crt_fst hmn χ).conductor :=
      conductor_crt_fst_dvd_m hmn χ hpP hpm hp
    simp only [cond_moment_weight, ite_eq_left hl, ite_eq_left hp]
  · have hl : ¬ p ∣ (crt_fst hmn χ).conductor := by
      intro hh
      exact hp (hh.trans hdiv)
    simp only [cond_moment_weight, ite_eq_right hl, ite_eq_right hp]

lemma cond_moment_weight_crt_snd_eq {m r N : ℕ} [NeZero m] [NeZero r]
    (hmn : m.Coprime r) (χ : DirichletCharacter ℝ (m * r)) (p : ℕ) (hpP : p.Prime)
    (hpr : p ∣ r) (h : Fin N → ℕ) :
    cond_moment_weight p (crt_snd hmn χ) h = cond_moment_weight p χ h := by
  classical
  have hdiv := conductor_crt_snd_dvd hmn χ
  by_cases hp : p ∣ χ.conductor
  · have hl : p ∣ (crt_snd hmn χ).conductor :=
      conductor_crt_snd_dvd_n hmn χ hpP hpr hp
    simp only [cond_moment_weight, ite_eq_left hl, ite_eq_left hp]
  · have hl : ¬ p ∣ (crt_snd hmn χ).conductor := by
      intro hh
      exact hp (hh.trans hdiv)
    simp only [cond_moment_weight, ite_eq_right hl, ite_eq_right hp]

lemma cond_moment_weight_eq_char {A B n : ℕ} (hAB : A = B)
    (χ : DirichletCharacter ℝ A) (p : ℕ) (h : Fin n → ℕ) :
    cond_moment_weight p (eq_char hAB χ) h = cond_moment_weight p χ h := by
  subst B
  rfl

lemma prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ ∏ a ∈ s, f a := Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (fun b hb => hfg b (Finset.mem_insert_of_mem hb))) hga
      (le_trans hfa (hfg a (Finset.mem_insert_self a s)))

lemma abs_moment_sum [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] (Q n : ℕ) [NeZero Q]
    (χ : DirichletCharacter ℝ Q) (h : Fin n → ℕ) :
    |moment_sum χ h| ≤ (Q : ℝ) * ∏ p ∈ Q.primeFactors, cond_moment_weight p χ h := by
  classical
  let t := Q.primeFactors.card
  have aux : ∀ t Q : ℕ, [NeZero Q] → t = Q.primeFactors.card →
      ∀ (χ : DirichletCharacter ℝ Q) (h : Fin n → ℕ),
      |moment_sum χ h| ≤ (Q : ℝ) * ∏ p ∈ Q.primeFactors, cond_moment_weight p χ h := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro Q instQ ht χ h
      by_cases ht0 : t = 0
      · have hQ1 : Q = 1 := by
          have hempty : Q.primeFactors = ∅ := Finset.card_eq_zero.mp (ht.symm.trans ht0)
          exact (Nat.primeFactors_eq_empty.mp hempty).resolve_left (NeZero.ne Q)
        subst Q
        let : NeZero (1 : ℕ) := ⟨by decide⟩
        simp [moment_sum, cond_moment_weight]
      · have hQne : Q ≠ 0 := NeZero.ne Q
        have hQgt : 1 < Q := by
          rw [Nat.one_lt_iff_ne_zero_and_ne_one]
          refine ⟨hQne, ?_⟩
          intro hQ1
          apply ht0
          rw [hQ1] at ht
          simpa using ht
        obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hQgt
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        let : Fact p.Prime := ⟨hpP⟩
        let m := (p ^ Q.factorization p)
        let q := ordCompl[p] Q
        have hmQ : m * q = Q := Nat.ordProj_mul_ordCompl_eq_self Q p
        have hmpos : 0 < m := by dsimp [m]; exact pow_pos hpP.pos _
        have hqpos : 0 < q := Nat.ordCompl_pos p hQne
        have hm1 : 1 < m := by
          dsimp [m]
          exact Nat.one_lt_pow (hpP.factorization_pos_of_dvd hQne
            (Nat.dvd_of_mem_primeFactors hp)).ne' hpP.one_lt
        have hcop : m.Coprime q := by
          dsimp [m]
          exact (Nat.coprime_ordCompl hpP hQne).pow_left _
        let : NeZero m := ⟨ne_of_gt hmpos⟩
        let : NeZero q := ⟨ne_of_gt hqpos⟩
        let χm : DirichletCharacter ℝ (m * q) := eq_char hmQ.symm χ
        have hsum : moment_sum χ h = moment_sum χm h := moment_sum_eq_char hmQ.symm χ h
        have hpf : (m * q).primeFactors = {p} ∪ q.primeFactors := by
          rw [Nat.primeFactors_mul hmpos.ne' hqpos.ne']
          congr 1
          dsimp [m]
          exact Nat.primeFactors_prime_pow
            (hpP.factorization_pos_of_dvd hQne (Nat.dvd_of_mem_primeFactors hp)).ne' hpP
        have hQpf : Q.primeFactors = {p} ∪ q.primeFactors := by rw [← hmQ, hpf]
        have hdisj : Disjoint ({p} : Finset ℕ) q.primeFactors := by
          rw [Finset.disjoint_singleton_left]
          intro hpq
          exact (Nat.not_dvd_ordCompl hpP hQne) (Nat.dvd_of_mem_primeFactors hpq)
        have hcard : Q.primeFactors.card = q.primeFactors.card + 1 := by
          rw [hQpf, Finset.card_union_of_disjoint hdisj]
          simp only [Finset.card_singleton]
          omega
        have hqcard : q.primeFactors.card < t := by omega
        have hfacpos : 0 < Q.factorization p :=
          hpP.factorization_pos_of_dvd hQne (Nat.dvd_of_mem_primeFactors hp)
        let : NeZero (Q.factorization p) := ⟨ne_of_gt hfacpos⟩
        have hlocal := abs_moment_sum_prime_pow_of_cond p (Q.factorization p) n
          (crt_fst hcop χm) h
        have hrest := ih (q.primeFactors.card) hqcard q rfl
          (crt_snd hcop χm) h
        have hmono1 : ∏ r ∈ ({p} : Finset ℕ),
            cond_moment_weight r (crt_fst hcop χm) h =
            ∏ r ∈ ({p} : Finset ℕ), cond_moment_weight r χm h := by
          simp only [Finset.prod_singleton]
          exact cond_moment_weight_crt_fst_eq hcop χm p hpP (dvd_pow_self p hfacpos.ne') h
        have hmono2 : ∏ r ∈ q.primeFactors,
            cond_moment_weight r (crt_snd hcop χm) h =
            ∏ r ∈ q.primeFactors, cond_moment_weight r χm h := by
          apply Finset.prod_congr rfl
          intro r hr
          exact cond_moment_weight_crt_snd_eq hcop χm r
            (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr) h
        have hweight : (cond_moment_weight p (crt_fst hcop χm) h *
              ∏ r ∈ q.primeFactors,
                cond_moment_weight r (crt_snd hcop χm) h) =
            ∏ r ∈ Q.primeFactors, cond_moment_weight r χm h := by
          calc
            _ = (∏ r ∈ ({p} : Finset ℕ),
                  cond_moment_weight r (crt_fst hcop χm) h) *
                (∏ r ∈ q.primeFactors,
                  cond_moment_weight r (crt_snd hcop χm) h) := by simp
            _ = (∏ r ∈ ({p} : Finset ℕ), cond_moment_weight r χm h) *
                (∏ r ∈ q.primeFactors, cond_moment_weight r χm h) := by rw [hmono1, hmono2]
            _ = ∏ r ∈ ({p} ∪ q.primeFactors : Finset ℕ), cond_moment_weight r χm h := by
              rw [Finset.prod_union hdisj]
            _ = ∏ r ∈ Q.primeFactors, cond_moment_weight r χm h := by rw [← hQpf]
        rw [hsum]
        calc
          |moment_sum χm h| =
              |moment_sum (crt_fst hcop χm) h *
                moment_sum (crt_snd hcop χm) h| := by
            rw [moment_sum_mul_coprime hcop]
          _ = |moment_sum (crt_fst hcop χm) h| *
              |moment_sum (crt_snd hcop χm) h| := abs_mul _ _
          _ ≤ ((m : ℝ) * cond_moment_weight p (crt_fst hcop χm) h) *
              ((q : ℝ) * ∏ r ∈ q.primeFactors,
                cond_moment_weight r (crt_snd hcop χm) h) :=
            mul_le_mul hlocal hrest (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg m)
                (cond_moment_weight_nonneg p _ h))
          _ = ((m * q : ℕ) : ℝ) *
              (cond_moment_weight p (crt_fst hcop χm) h *
                ∏ r ∈ q.primeFactors,
                  cond_moment_weight r (crt_snd hcop χm) h) := by
            push_cast
            ring
          _ = (Q : ℝ) * ∏ r ∈ Q.primeFactors, cond_moment_weight r χm h := by
            rw [← hmQ, hpf, ← hQpf, hweight]
          _ = (Q : ℝ) * ∏ r ∈ Q.primeFactors, cond_moment_weight r χ h := by
            congr 1
            apply Finset.prod_congr rfl
            intro r hr
            exact cond_moment_weight_eq_char hmQ.symm χ r h
  exact aux Q.primeFactors.card Q rfl χ h

end MobiusHeisenberg.PeriodicModel.CharacterMoment
