import Mathlib
import MobiusHeisenberg.Lemma2.CharSum.CRT

open Finset
open scoped Classical

namespace MobiusHeisenberg.PeriodicModel.CharacterMoment

variable {ι : Type*} [Fintype ι]

/-- The set of shifts, viewed modulo `p`. -/
noncomputable def shifts_mod (p : ℕ) (h : ι → ℕ) : Finset (ZMod p) :=
  Finset.univ.image (fun j => (h j : ZMod p))

/-- The local avoidance condition at the prime `p`. -/
def good_local (p : ℕ) (h : ι → ℕ) (x : ZMod p) : Prop :=
  ∀ j, x + (h j : ZMod p) ≠ 0

/-- The full avoidance condition modulo `Q`. -/
def good_mod (Q : ℕ) (h : ι → ℕ) (x : ZMod Q) : Prop :=
  ∀ j, IsUnit (x + (h j : ZMod Q))

lemma mem_shifts_mod {p : ℕ} {h : ι → ℕ} {v : ZMod p} :
    v ∈ shifts_mod p h ↔ ∃ j, (h j : ZMod p) = v := by
  simp [shifts_mod]

lemma mem_bad_iff {p : ℕ} {h : ι → ℕ} {x : ZMod p} :
    x ∈ (shifts_mod p h).image Neg.neg ↔ ∃ j : ι, (h j : ZMod p) = -x := by
  constructor
  · intro hx
    obtain ⟨v, hv, hneg⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := mem_shifts_mod.mp hv
    refine ⟨j, ?_⟩
    rw [hj, ← hneg]
    simp
  · rintro ⟨j, hj⟩
    apply Finset.mem_image.mpr
    refine ⟨(h j : ZMod p), mem_shifts_mod.mpr ⟨j, rfl⟩, ?_⟩
    rw [hj]
    simp

lemma good_local_iff {p : ℕ} {h : ι → ℕ} {x : ZMod p} :
    good_local p h x ↔ x ∉ (shifts_mod p h).image Neg.neg := by
  rw [mem_bad_iff]
  constructor
  · intro hx hximg
    obtain ⟨j, hj⟩ := hximg
    apply hx j
    rw [hj]
    exact add_neg_cancel x
  · intro hx j hj
    apply hx
    exact ⟨j, eq_neg_of_add_eq_zero_right hj⟩

lemma card_local_good (p : ℕ) [NeZero p] (h : ι → ℕ) :
    (Finset.univ.filter (good_local p h)).card = p - (shifts_mod p h).card := by
  classical
  have hsub : shifts_mod p h ⊆ (Finset.univ : Finset (ZMod p)) := Finset.subset_univ _
  have heq : (Finset.univ.filter (good_local p h)) =
      (Finset.univ : Finset (ZMod p)) \ (shifts_mod p h).image Neg.neg := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact good_local_iff
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (fun _ _ hh => neg_injective hh),
    Finset.card_univ, ZMod.card p]

lemma card_cast_fiber (p e : ℕ) [NeZero p] (he : 0 < e) (y : ZMod p) :
    (Finset.univ.filter (fun x : ZMod (p ^ e) =>
      (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) x = y)).card = p ^ (e - 1) := by
  classical
  let φ : ZMod (p ^ e) →+ ZMod p := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have hφ : Function.Surjective φ := ZMod.castHom_surjective (dvd_pow_self p he.ne')
  have hfiber (z : ZMod p) :
      (Finset.univ.filter (fun x : ZMod (p ^ e) => φ x = z)).card =
        (Finset.univ.filter (fun x : ZMod (p ^ e) => φ x = y)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ z) (hφ y)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (ZMod (p ^ e))))
    (t := (Finset.univ : Finset (ZMod p))) (f := φ) (by simp)
  simp only [Finset.card_univ, ZMod.card] at hsum
  simp_rw [hfiber] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul] at hsum
  have hpe : p ^ e = p * p ^ (e - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel he]
  change (Finset.univ.filter (fun x : ZMod (p ^ e) => φ x = y)).card = p ^ (e - 1)
  exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (hpe.symm.trans hsum)).symm

lemma card_cast_preimage (p e : ℕ) [NeZero p] (he : 0 < e) (s : Finset (ZMod p)) :
    (Finset.univ.filter (fun x : ZMod (p ^ e) =>
      ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x ∈ s)).card =
      p ^ (e - 1) * s.card := by
  classical
  let φ : ZMod (p ^ e) →+ ZMod p := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have hφ : Function.Surjective φ := ZMod.castHom_surjective (dvd_pow_self p he.ne')
  let source := (Finset.univ : Finset (ZMod (p ^ e))).filter (fun x => φ x ∈ s)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := source) (t := s) (f := φ) (by
      intro x hx
      exact (Finset.mem_filter.mp hx).2)
  calc
    (Finset.univ.filter (fun x : ZMod (p ^ e) => φ x ∈ s)).card =
        ∑ z ∈ s, (Finset.univ.filter (fun x : ZMod (p ^ e) => φ x = z)).card := by
      change source.card = _
      rw [hsum]
      apply Finset.sum_congr rfl
      intro z hz
      congr 1
      ext x
      simp only [Finset.mem_filter, source]
      constructor
      · rintro ⟨hx, hxz⟩
        exact ⟨Finset.mem_univ _, hxz⟩
      · rintro ⟨_hx, hxz⟩
        exact ⟨by simpa [hxz] using hz, hxz⟩
    _ = ∑ _z ∈ s, p ^ (e - 1) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact card_cast_fiber p e he z
    _ = p ^ (e - 1) * s.card := by simp [Nat.mul_comm]

lemma card_good_mod_pow (p e : ℕ) [NeZero p] [Fact p.Prime] (he : 0 < e) (h : ι → ℕ) :
    (Finset.univ.filter (good_mod (p ^ e) h)).card =
      p ^ (e - 1) * (p - (shifts_mod p h).card) := by
  classical
  let φ : ZMod (p ^ e) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have hφ : Function.Surjective φ := ZMod.castHom_surjective (dvd_pow_self p he.ne')
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  let : IsLocalHom φ := hφ.isLocalHom
  have hunit (x : ZMod (p ^ e)) :
      good_mod (p ^ e) h x ↔ good_local p h (φ x) := by
    constructor
    · intro hx j
      have hu := φ.isUnit_map (hx j)
      have hu0 : φ (x + (h j : ZMod (p ^ e))) ≠ 0 := isUnit_iff_ne_zero.mp hu
      change ¬ φ x + (h j : ZMod p) = 0
      simpa only [map_add, map_natCast] using hu0
    · intro hx j
      refine IsUnit.of_map φ (x + (h j : ZMod (p ^ e))) ?_
      apply isUnit_iff_ne_zero.mpr
      simpa only [map_add, map_natCast] using hx j
  have heq : (Finset.univ.filter (good_mod (p ^ e) h)) =
      (Finset.univ.filter (fun x : ZMod (p ^ e) =>
        φ x ∈ (Finset.univ : Finset (ZMod p)) \ (shifts_mod p h).image Neg.neg)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [hunit, good_local_iff]
  rw [heq, card_cast_preimage p e he, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (fun _ _ hh => neg_injective hh),
    Finset.card_univ, ZMod.card p]

lemma good_mod_pi {Q : ℕ} [NeZero Q] (hQ : Q ≠ 0) (h : ι → ℕ)
    (x : ZMod Q) :
    good_mod Q h x ↔
      ∀ p : Q.primeFactors,
        good_mod ((p : ℕ) ^ Q.factorization (p : ℕ)) h
          ((ZMod.equivPi Q hQ) x p) := by
  let e := ZMod.equivPi Q hQ
  have hunit (a : ZMod Q) : IsUnit a ↔ IsUnit (e a) := by
    constructor
    · exact e.toRingHom.isUnit_map
    · intro ha
      have hh := e.symm.toRingHom.isUnit_map ha
      simpa using hh
  constructor
  · intro hx p j
    have hu := (hunit (x + (h j : ZMod Q))).mp (hx j)
    rw [Pi.isUnit_iff] at hu
    simpa only [map_add, map_natCast, Pi.add_apply, Pi.natCast_apply] using hu p
  · intro hx j
    apply (hunit _).mpr
    rw [Pi.isUnit_iff]
    intro p
    rw [map_add, map_natCast]
    exact hx p j

lemma card_good_mod (Q : ℕ) [NeZero Q] (hQ : Q ≠ 0) (h : ι → ℕ) :
    (Finset.univ.filter (good_mod Q h)).card =
      ∏ p ∈ Q.primeFactors,
        (p : ℕ) ^ (Q.factorization (p : ℕ) - 1) *
          ((p : ℕ) - (shifts_mod (p : ℕ) h).card) := by
  classical
  let e := ZMod.equivPi Q hQ
  let F : {x : ZMod Q // good_mod Q h x} →
      ((p : Q.primeFactors) →
        {x : ZMod ((p : ℕ) ^ Q.factorization (p : ℕ)) //
          good_mod ((p : ℕ) ^ Q.factorization (p : ℕ)) h x}) :=
    fun x p => ⟨e x.val p, (good_mod_pi hQ h x.val).mp x.prop p⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply e.injective
      funext p
      exact congrArg (fun z => (z p).val) hxy
    · intro f
      refine ⟨⟨e.symm (fun p => (f p).val), ?_⟩, ?_⟩
      · rw [good_mod_pi hQ h]
        intro p j
        have hh := (f p).prop j
        convert hh using 1
        · simp
          exact congrFun (RingEquiv.apply_symm_apply e (fun p => (f p).val)) p
      · funext p
        apply Subtype.ext
        exact congrFun (RingEquiv.apply_symm_apply e (fun p => (f p).val)) p
  rw [← Fintype.card_subtype]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective F hF), Nat.card_pi]
  rw [Finset.prod_coe_sort Q.primeFactors
    (fun p : ℕ => Nat.card {x : ZMod (p ^ Q.factorization p) // good_mod (p ^ Q.factorization p) h x})]
  apply Finset.prod_congr rfl
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfac : 0 < Q.factorization p :=
    hp'.factorization_pos_of_dvd hQ (Nat.dvd_of_mem_primeFactors hp)
  let : NeZero (Q.factorization p) := ⟨hfac.ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_good_mod_pow p (Q.factorization p) hfac h

lemma card_good_mod_cast (Q : ℕ) [NeZero Q] (hQ : Q ≠ 0) (h : ι → ℕ) :
    ((Finset.univ.filter (good_mod Q h)).card : ℝ) =
      ∏ p ∈ Q.primeFactors,
        ((p : ℝ) ^ (Q.factorization p - 1) * ((p : ℝ) - (shifts_mod p h).card)) := by
  rw [card_good_mod Q hQ h, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hs : (shifts_mod p h).card ≤ p := by
    let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    calc
      (shifts_mod p h).card ≤ (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = p := ZMod.card p
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hs]

lemma card_good_mod_ratio (Q : ℕ) [NeZero Q] (hQ : Q ≠ 0) (h : ι → ℕ) :
    ((Finset.univ.filter (good_mod Q h)).card : ℝ) =
      (Q : ℝ) * ∏ p ∈ Q.primeFactors,
        (1 - ((shifts_mod p h).card : ℝ) / (p : ℝ)) := by
  rw [card_good_mod_cast Q hQ h]
  have hQprod : (Q : ℝ) = ∏ p ∈ Q.primeFactors, (p : ℝ) ^ Q.factorization p := by
    norm_cast
    exact Nat.prod_primeFactors_pow_factorization hQ
  rw [hQprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfac : 0 < Q.factorization p :=
    hp'.factorization_pos_of_dvd hQ (Nat.dvd_of_mem_primeFactors hp)
  have hpe : (p : ℝ) ^ Q.factorization p =
      (p : ℝ) ^ (Q.factorization p - 1) * (p : ℝ) := by
    have he : Q.factorization p = (Q.factorization p - 1) + 1 := by omega
    conv_lhs => rw [he]
    rw [pow_succ]
  rw [hpe]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  field_simp

/-- The character product appearing in a moment. -/
noncomputable def char_term {Q : ℕ} (χ : DirichletCharacter ℝ Q) (h : ι → ℕ)
    (x : ZMod Q) : ℝ :=
  ∏ j, χ (x + (h j : ZMod Q))

lemma abs_char_term_le_one {Q : ℕ} (χ : DirichletCharacter ℝ Q) (h : ι → ℕ)
    (x : ZMod Q) : |char_term χ h x| ≤ 1 := by
  classical
  rw [char_term, Finset.abs_prod]
  have hprod : ∀ s : Finset ι,
      (∏ j ∈ s, |χ (x + (h j : ZMod Q))|) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have h1 : |χ (x + (h j : ZMod Q))| ≤ 1 := by
        simpa [Real.norm_eq_abs] using χ.norm_le_one (x + (h j : ZMod Q))
      have hs : 0 ≤ ∏ i ∈ s, |χ (x + (h i : ZMod Q))| :=
        Finset.prod_nonneg fun i hi => abs_nonneg _
      simpa using mul_le_mul h1 ih hs zero_le_one
  simpa using hprod Finset.univ

lemma char_term_eq_zero_of_not_good {Q : ℕ} (χ : DirichletCharacter ℝ Q)
    (h : ι → ℕ) (x : ZMod Q) (hx : ¬ good_mod Q h x) :
    char_term χ h x = 0 := by
  classical
  simp only [good_mod, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  rw [char_term]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (χ.map_nonunit hj)

lemma abs_sum_char_term_le_sqrt {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : ι → ℕ) :
    |∑ x : ZMod Q, char_term χ h x| ≤
      Real.sqrt ((Q : ℝ) * (Finset.univ.filter (good_mod Q h)).card) := by
  classical
  let f := char_term χ h
  have hsq (x : ZMod Q) : f x ^ 2 ≤ if good_mod Q h x then 1 else 0 := by
    split_ifs with hx
    · have hh := abs_char_term_le_one χ h x
      change |f x| ≤ 1 at hh
      have hb := abs_le.mp hh
      nlinarith
    · have hz : f x = 0 := char_term_eq_zero_of_not_good χ h x hx
      rw [hz]
      norm_num
  have hmain : (∑ x : ZMod Q, f x) ^ 2 ≤
      (Q : ℝ) * (Finset.univ.filter (good_mod Q h)).card := by
    calc
      (∑ x : ZMod Q, f x) ^ 2 ≤
          (Finset.univ : Finset (ZMod Q)).card * ∑ x : ZMod Q, f x ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = (Q : ℝ) * ∑ x : ZMod Q, f x ^ 2 := by simp
      _ ≤ (Q : ℝ) * ∑ x : ZMod Q, if good_mod Q h x then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsq x) (Nat.cast_nonneg Q)
      _ = (Q : ℝ) * (Finset.univ.filter (good_mod Q h)).card := by
        rw [Finset.sum_boole]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hmain

lemma abs_sum_char_term_le_density {Q : ℕ} [NeZero Q] (hQ : Q ≠ 0)
    (χ : DirichletCharacter ℝ Q) (h : ι → ℕ) :
    |∑ x : ZMod Q, char_term χ h x| ≤
      (Q : ℝ) * ∏ p ∈ Q.primeFactors,
        Real.sqrt (1 - ((shifts_mod p h).card : ℝ) / (p : ℝ)) := by
  have hlim := abs_sum_char_term_le_sqrt χ h
  rw [card_good_mod_ratio Q hQ h] at hlim
  have hnonneg (p : ℕ) (hp : p ∈ Q.primeFactors) :
      0 ≤ 1 - ((shifts_mod p h).card : ℝ) / (p : ℝ) := by
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hs : (shifts_mod p h).card ≤ p := by
      let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      calc
        (shifts_mod p h).card ≤ (Finset.univ : Finset (ZMod p)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = p := ZMod.card p
    have hsR : ((shifts_mod p h).card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    rw [sub_nonneg, div_le_one hpR]
    exact hsR
  refine hlim.trans_eq ?_
  calc
    Real.sqrt ((Q : ℝ) * ((Q : ℝ) * ∏ p ∈ Q.primeFactors,
        (1 - ((shifts_mod p h).card : ℝ) / (p : ℝ)))) =
        Real.sqrt ((Q : ℝ) ^ 2 * ∏ p ∈ Q.primeFactors,
        (1 - ((shifts_mod p h).card : ℝ) / (p : ℝ))) := by
      congr 1
      ring
    _ = (Q : ℝ) * Real.sqrt (∏ p ∈ Q.primeFactors,
        (1 - ((shifts_mod p h).card : ℝ) / (p : ℝ))) := by
      rw [Real.sqrt_mul (sq_nonneg (Q : ℝ)), Real.sqrt_sq (Nat.cast_nonneg Q)]
    _ = (Q : ℝ) * ∏ p ∈ Q.primeFactors,
        Real.sqrt (1 - ((shifts_mod p h).card : ℝ) / (p : ℝ)) := by
      rw [Real.sqrt_prod _ hnonneg]

end MobiusHeisenberg.PeriodicModel.CharacterMoment
