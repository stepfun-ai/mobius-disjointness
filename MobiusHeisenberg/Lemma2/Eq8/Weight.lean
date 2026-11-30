import Mathlib
import MobiusHeisenberg.Lemma2.Eq8.CompleteSum

open Finset

namespace MobiusHeisenberg.PeriodicModel.CharacterMoment

variable {n : ℕ}

def upper_pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

lemma card_upper_pairs (n : ℕ) : (upper_pairs n).card = n * (n - 1) / 2 := by
  classical
  have hfiber (i : Fin n) :
      ((upper_pairs n).filter (fun p => p.1 = i)).card = n - 1 - i := by
    have hb : ((upper_pairs n).filter (fun p => p.1 = i)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)).card := by
      apply Finset.card_bij (fun p _ => p.2)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp'' := Finset.mem_filter.mp hp'.1
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [hp'] using hp''.2
      · intro p hp q hq hpq
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hp'.trans hq'.symm) hpq
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        refine ⟨(i, j), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj'.2⟩, rfl⟩
    rw [hb]
    have hi : ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)) = Finset.Ioi i := by
      ext j
      simp [Finset.mem_Ioi]
    rw [hi]
    exact Fin.card_Ioi i
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := upper_pairs n) (t := (Finset.univ : Finset (Fin n))) (f := Prod.fst)
    (by intro p hp; exact Finset.mem_univ _)
  rw [hsum]
  simp_rw [hfiber]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
  have hs : ∀ m : ℕ, (∑ i ∈ Finset.range m, (m - 1 - i)) = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have heq : (∑ i ∈ Finset.range m, (m + 1 - 1 - i)) =
          (∑ i ∈ Finset.range m, (m - 1 - i)) + m := by
        calc
          (∑ i ∈ Finset.range m, (m + 1 - 1 - i)) =
              ∑ i ∈ Finset.range m, ((m - 1 - i) + 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' := Finset.mem_range.mp hi
            have : m - 1 - i + 1 = m - i := by omega
            simp only [Nat.add_sub_cancel]
            omega
          _ = (∑ i ∈ Finset.range m, (m - 1 - i)) + m := by
            rw [Finset.sum_add_distrib]
            simp
      rw [heq, ih]
      have hz : m + 1 - 1 - m = 0 := by omega
      rw [hz, Nat.add_zero]
      calc
        m * (m - 1) / 2 + m = (m * (m - 1) + 2 * m) / 2 :=
          (Nat.add_mul_div_left (m * (m - 1)) m (by decide : 0 < 2)).symm
        _ = (m + 1) * (m + 1 - 1) / 2 := by
          congr 1
          cases m with
          | zero => simp
          | succ m => simp only [Nat.succ_sub_one]; ring
  exact hs n

noncomputable def pair_disc (n : ℕ) (h : Fin n → ℕ) : ℕ :=
  ∏ p ∈ upper_pairs n, if h p.1 = h p.2 then 1 else Nat.dist (h p.1) (h p.2)

lemma pair_disc_pos (n : ℕ) (h : Fin n → ℕ) : 0 < pair_disc n h := by
  classical
  unfold pair_disc
  apply Finset.prod_pos
  intro p hp
  split_ifs with hh
  · exact Nat.zero_lt_one
  · rcases le_total (h p.1) (h p.2) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hle]
      omega

lemma pair_disc_le_pow (n L : ℕ) (h : Fin n → ℕ) (hh : ∀ j, h j ∈ Icc 1 L) :
    pair_disc n h ≤ L ^ (n * (n - 1) / 2) := by
  classical
  unfold pair_disc
  calc
    (∏ p ∈ upper_pairs n, if h p.1 = h p.2 then 1 else Nat.dist (h p.1) (h p.2)) ≤
        ∏ _p ∈ upper_pairs n, (L : ℕ) := by
      apply Finset.prod_le_prod
      intro p hp
      split_ifs with hpq
      · have h₁ := Finset.mem_Icc.mp (hh p.1)
        have h₂ := Finset.mem_Icc.mp (hh p.2)
        omega
      · have h₁ := Finset.mem_Icc.mp (hh p.1)
        have h₂ := Finset.mem_Icc.mp (hh p.2)
        rcases le_total (h p.1) (h p.2) with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle]
          omega
        · rw [Nat.dist_eq_sub_of_le_right hle]
          omega
    _ = L ^ (n * (n - 1) / 2) := by simp only [Finset.prod_const, card_upper_pairs]

lemma dvd_dist_iff_mod_eq (p a b : ℕ) [Fact p.Prime] :
    p ∣ Nat.dist a b ↔ (a : ZMod p) = (b : ZMod p) := by
  constructor
  · intro hd
    apply (ZMod.natCast_eq_natCast_iff a b p).mpr
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab] at hd
      exact (Nat.modEq_iff_dvd' hab).mpr hd
    · rw [Nat.dist_eq_sub_of_le_right hba] at hd
      exact ((Nat.modEq_iff_dvd' hba).mpr hd).symm
  · intro he
    have hm := (ZMod.natCast_eq_natCast_iff a b p).mp he
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab]
      exact (Nat.modEq_iff_dvd' hab).mp hm
    · rw [Nat.dist_eq_sub_of_le_right hba]
      exact (Nat.modEq_iff_dvd' hba).mp hm.symm

lemma exists_odd_global_ne (n : ℕ) (h : Fin n → ℕ) (hn : Even n)
    (hodd : ∃ v : ℕ, Odd (Finset.univ.filter (fun j => h j = v)).card) :
    ∃ i j : Fin n, i ≠ j ∧ h i ≠ h j := by
  obtain ⟨v, hv⟩ := hodd
  by_contra hh
  push Not at hh
  have hall : ∀ i j : Fin n, h i = h j := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    · exact hh i j hij
  have heq : (Finset.univ.filter (fun j => h j = v)) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Odd.pos hv)
    constructor
    · intro _hj
      trivial
    · intro _hj
      exact (hall j w).trans (Finset.mem_filter.mp hw).2
  rw [heq, Finset.card_univ, Fintype.card_fin] at hv
  obtain ⟨t, ht⟩ := hn
  obtain ⟨u, hu⟩ := hv
  omega

lemma exists_distinct_pair_of_not_odd_shift_mod (n p : ℕ) [Fact p.Prime] (h : Fin n → ℕ)
    (hn : Even n) (hodd : ∃ v : ℕ, Odd (Finset.univ.filter (fun j => h j = v)).card)
    (hnot : ¬ odd_shift_mod p n h) :
    ∃ i j : Fin n, h i ≠ h j ∧ p ∣ Nat.dist (h i) (h j) := by
  by_contra hno
  push Not at hno
  obtain ⟨v, hv⟩ := hodd
  apply hnot
  refine ⟨(v : ZMod p), ?_⟩
  have heq : (Finset.univ.filter (fun j => (h j : ZMod p) = (v : ZMod p))) =
      (Finset.univ.filter (fun j => h j = v)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Odd.pos hv)
      have hwv : h w = v := (Finset.mem_filter.mp hw).2
      exact hno j w (by simpa [hwv] using hne)
        ((dvd_dist_iff_mod_eq p (h j) (h w)).mpr (by simpa [hwv] using hj))
    · intro hj
      exact congrArg (fun x : ℕ => (x : ZMod p)) hj
  rw [heq]
  exact hv

noncomputable def bad_primes (r n : ℕ) (h : Fin n → ℕ) : Finset ℕ := by
  classical
  exact r.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ odd_shift_mod p n h)

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {α : Type*} (s : Finset α)
    (f : α → ℕ) (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp1 : p = 1 := by simpa using h
    exact False.elim (hp.ne_one hp1)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self _ _, hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hps
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

lemma prod_bad_primes_dvd_pair_disc (r n : ℕ) (h : Fin n → ℕ) (hn : Even n)
    (hodd : ∃ v : ℕ, Odd (Finset.univ.filter (fun j => h j = v)).card) :
    (∏ p ∈ bad_primes r n h, p) ∣ pair_disc n h := by
  classical
  have hsub : bad_primes r n h ⊆ (pair_disc n h).primeFactors := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
    let : Fact p.Prime := ⟨hpP⟩
    have hp2 := hp'.2.1
    have hnot := hp'.2.2
    obtain ⟨i, j, hij, hpd⟩ := exists_distinct_pair_of_not_odd_shift_mod n p h
      hn hodd hnot
    have hijidx : i ≠ j := by
      intro heq
      exact hij (congrArg h heq)
    have hpair : ((if i < j then (i, j) else (j, i)) ∈ upper_pairs n) := by
      unfold upper_pairs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hijidx)
    apply Nat.mem_primeFactors.mpr
    refine ⟨hpP, ?_, (pair_disc_pos n h).ne'⟩
    unfold pair_disc
    have hprod := Finset.dvd_prod_of_mem
      (fun q : Fin n × Fin n => if h q.1 = h q.2 then 1 else Nat.dist (h q.1) (h q.2)) hpair
    apply dvd_trans _ hprod
    rcases lt_or_gt_of_ne hijidx with hlt | hgt
    · simp only [ite_eq_left hlt]
      rw [ite_eq_right hij]
      exact hpd
    · simp only [ite_eq_right (not_lt_of_ge hgt.le)]
      rw [ite_eq_right (Ne.symm hij)]
      simpa [Nat.dist_comm] using hpd
  have hproddvd := Finset.prod_dvd_prod_of_subset (bad_primes r n h)
    (pair_disc n h).primeFactors (fun p => p) hsub
  exact hproddvd.trans (Nat.prod_primeFactors_dvd (pair_disc n h))

lemma conductor_eq_char {A B : ℕ} (h : A = B) (χ : DirichletCharacter ℝ A) :
    (eq_char h χ).conductor = χ.conductor := by
  subst B
  rfl

lemma conductor_factorization_eq_local {Q p : ℕ} [NeZero Q] (hp : p.Prime)
    (χ : DirichletCharacter ℝ Q) [NeZero ((p ^ Q.factorization p) * ordCompl[p] Q)] :
    χ.conductor.factorization p =
      (crt_fst
        ((Nat.coprime_ordCompl hp (NeZero.ne Q)).pow_left (Q.factorization p))
        (eq_char (Nat.ordProj_mul_ordCompl_eq_self Q p).symm χ)).conductor.factorization p := by
  let m := p ^ Q.factorization p
  let q := ordCompl[p] Q
  let : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero q := ⟨(Nat.ordCompl_pos p (NeZero.ne Q)).ne'⟩
  have hmn : m.Coprime q := (Nat.coprime_ordCompl hp (NeZero.ne Q)).pow_left _
  let χm : DirichletCharacter ℝ (m * q) := eq_char (Nat.ordProj_mul_ordCompl_eq_self Q p).symm χ
  let d₁ := (crt_fst hmn χm).conductor
  let d₂ := (crt_snd hmn χm).conductor
  let : NeZero d₁ := ⟨(crt_fst hmn χm).conductor_ne_zero⟩
  let : NeZero d₂ := ⟨(crt_snd hmn χm).conductor_ne_zero⟩
  have hd₁ : d₁ ∣ m := (crt_fst hmn χm).conductor_dvd_level
  have hd₂ : d₂ ∣ q := (crt_snd hmn χm).conductor_dvd_level
  have hprod : χm.conductor ∣ d₁ * d₂ := conductor_dvd_mul_crt hmn χm
  have hc₁ : d₁ ∣ χm.conductor := conductor_crt_fst_dvd hmn χm
  have hc₂ : d₂ ∣ χm.conductor := conductor_crt_snd_dvd hmn χm
  have hpnot : ¬ p ∣ q := Nat.not_dvd_ordCompl hp (NeZero.ne Q)
  have hn₂ : ¬ p ∣ d₂ := fun h => hpnot (h.trans hd₂)
  have hz : d₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hn₂
  have hle : χm.conductor.factorization p ≤ d₁.factorization p := by
    have hh := (Nat.factorization_le_iff_dvd χm.conductor_ne_zero
      (Nat.mul_ne_zero (NeZero.ne d₁) (NeZero.ne d₂))).mpr hprod
    rw [Nat.factorization_mul (NeZero.ne d₁) (NeZero.ne d₂)] at hh
    have hh' := hh p
    rw [Finsupp.add_apply, hz, Nat.add_zero] at hh'
    exact hh'
  have hge : d₁.factorization p ≤ χm.conductor.factorization p :=
    (Nat.factorization_le_iff_dvd (NeZero.ne d₁) χm.conductor_ne_zero).mpr hc₁ p
  have hcm : χm.conductor = χ.conductor := conductor_eq_char _ χ
  rw [← hcm]
  exact le_antisymm hle hge

lemma conductor_odd_exp_le_one {Q p : ℕ} [NeZero Q] (hp : p.Prime) (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℝ Q) : χ.conductor.factorization p ≤ 1 := by
  by_cases hQp : p ∣ Q
  · let : Fact p.Prime := ⟨hp⟩
    let m := p ^ Q.factorization p
    let q := ordCompl[p] Q
    let : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
    let : NeZero q := ⟨(Nat.ordCompl_pos p (NeZero.ne Q)).ne'⟩
    let : NeZero (Q.factorization p) :=
      ⟨(hp.factorization_pos_of_dvd (NeZero.ne Q) hQp).ne'⟩
    have hmn : m.Coprime q := (Nat.coprime_ordCompl hp (NeZero.ne Q)).pow_left _
    let χm : DirichletCharacter ℝ (m * q) :=
      eq_char (Nat.ordProj_mul_ordCompl_eq_self Q p).symm χ
    let ψ := crt_fst hmn χm
    have hlocal : ψ.conductor.factorization p ≤ 1 :=
      real_conductor_prime_pow_odd_exp p (Q.factorization p) hp2 ψ
    have heq : χ.conductor.factorization p = ψ.conductor.factorization p :=
      conductor_factorization_eq_local hp χ
    rwa [heq]
  · have hrnot : ¬ p ∣ χ.conductor := fun h => hQp (h.trans χ.conductor_dvd_level)
    rw [Nat.factorization_eq_zero_of_not_dvd hrnot]
    exact Nat.zero_le _

lemma conductor_two_exp_le_three {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℝ Q) : χ.conductor.factorization 2 ≤ 3 := by
  by_cases hQ2 : 2 ∣ Q
  · let p := 2
    let : Fact p.Prime := ⟨Nat.prime_two⟩
    let m := p ^ Q.factorization p
    let q := ordCompl[p] Q
    let : NeZero m := ⟨pow_ne_zero _ (NeZero.ne p)⟩
    let : NeZero q := ⟨(Nat.ordCompl_pos p (NeZero.ne Q)).ne'⟩
    let : NeZero (Q.factorization p) :=
      ⟨(Nat.prime_two.factorization_pos_of_dvd (NeZero.ne Q) hQ2).ne'⟩
    have hmn : m.Coprime q :=
      (Nat.coprime_ordCompl Nat.prime_two (NeZero.ne Q)).pow_left _
    let χm : DirichletCharacter ℝ (m * q) :=
      eq_char (Nat.ordProj_mul_ordCompl_eq_self Q p).symm χ
    let ψ := crt_fst hmn χm
    have hlocal : ψ.conductor.factorization 2 ≤ 3 :=
      real_conductor_two_pow_exp (Q.factorization p) ψ
    have heq : χ.conductor.factorization 2 = ψ.conductor.factorization 2 :=
      conductor_factorization_eq_local Nat.prime_two χ
    rwa [heq]
  · have hrnot : ¬ 2 ∣ χ.conductor := fun h => hQ2 (h.trans χ.conductor_dvd_level)
    rw [Nat.factorization_eq_zero_of_not_dvd hrnot]
    exact Nat.zero_le _

noncomputable def good_factor (c p : ℝ) : ℝ :=
  max 1 (c / p ^ (1 / 4 : ℝ))

lemma good_factor_nonneg (c p : ℝ) : 0 ≤ good_factor c p := by
  unfold good_factor
  positivity

lemma good_factor_ge_one (c p : ℝ) : 1 ≤ good_factor c p := le_max_left _ _

lemma quarter_le_of_fourth_le {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (h : c ^ 4 ≤ p) : c ≤ p ^ (1 / 4 : ℝ) := by
  have hcp : (c ^ 4) ^ (1 / 4 : ℝ) = c := by
    rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc]
    norm_num
  have hh := (Real.rpow_le_rpow_iff (pow_nonneg hc 4) hp.le
    (by norm_num : (0 : ℝ) < 1 / 4)).mpr h
  simpa only [hcp] using hh

lemma good_factor_eq_one {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (h : c ^ 4 ≤ p) :
    good_factor c p = 1 := by
  have hcp := quarter_le_of_fourth_le hc hp h
  unfold good_factor
  rw [max_eq_left]
  rw [div_le_one (Real.rpow_pos_of_pos hp _)]
  exact hcp

lemma good_factor_le_base {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p) :
    good_factor c p ≤ max 1 c := by
  unfold good_factor
  apply max_le (le_max_left _ _)
  apply le_trans ?_ (le_max_right 1 c)
  have hroot : 1 ≤ p ^ (1 / 4 : ℝ) := Real.one_le_rpow hp (by norm_num)
  exact div_le_self hc hroot

lemma prod_good_factor_le {c : ℝ} (hc : 0 ≤ c) (s : Finset ℕ) :
    (∏ p ∈ s, good_factor c (p : ℝ)) ≤
      (max 1 c) ^ (Nat.ceil (c ^ 4) + 1) := by
  classical
  let N := Nat.ceil (c ^ 4) + 1
  have houtside : ∀ p ∈ s, p ∉ Finset.range N → good_factor c (p : ℝ) = 1 := by
    intro p hp hN
    have hpN : N ≤ p := by
      by_contra h
      exact hN (Finset.mem_range.mpr (by omega))
    have hcp : c ^ 4 ≤ (p : ℝ) := by
      have hceil : c ^ 4 ≤ (Nat.ceil (c ^ 4) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (c ^ 4) : ℝ) ≤ (p : ℝ) := by
        have hN' : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpN
        have : (Nat.ceil (c ^ 4) : ℝ) ≤ (N : ℝ) := by
          dsimp [N]
          norm_num
        linarith
      exact hceil.trans hcast
    have hp0 : (0 : ℝ) < p := by
      have hp1 : 1 ≤ p := by omega
      exact_mod_cast (show 0 < p by omega)
    exact good_factor_eq_one hc hp0 hcp
  have heq : (∏ p ∈ s, good_factor c (p : ℝ)) =
      ∏ p ∈ s.filter (fun p => p ∈ Finset.range N), good_factor c (p : ℝ) := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hN : p ∉ Finset.range N := by
      intro hpN
      exact hnot (Finset.mem_filter.mpr ⟨hp, hpN⟩)
    exact houtside p hp hN
  rw [heq]
  calc
    (∏ p ∈ s.filter (fun p => p ∈ Finset.range N), good_factor c (p : ℝ)) ≤
        (max 1 c) ^ (s.filter (fun p => p ∈ Finset.range N)).card := by
      calc
        (∏ p ∈ s.filter (fun p => p ∈ Finset.range N), good_factor c (p : ℝ)) ≤
            ∏ _p ∈ s.filter (fun p => p ∈ Finset.range N), max 1 c := by
          apply prod_le_prod_real
          · intro p hp
            exact good_factor_nonneg _ _
          · intro p hp
            by_cases hp0 : p = 0
            · subst p
              simp [good_factor]
            · have hp1 : 1 ≤ p := by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hp).2
                omega
              exact good_factor_le_base hc (by exact_mod_cast hp1)
        _ = (max 1 c) ^ (s.filter (fun p => p ∈ Finset.range N)).card := by simp
    _ ≤ (max 1 c) ^ N :=
      pow_le_pow_right₀ (le_max_left 1 c) (by
        calc
          (s.filter (fun p => p ∈ Finset.range N)).card ≤ (Finset.range N).card :=
            Finset.card_le_card (by
              intro p hp
              exact (Finset.mem_filter.mp hp).2)
          _ = N := Finset.card_range N)
    _ = (max 1 c) ^ (Nat.ceil (c ^ 4) + 1) := rfl

lemma rpow_prod_pos {α : Type*} (s : Finset α) (f : α → ℝ) (a : ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (by simp)).le
        (Finset.prod_pos fun j hj => hf j (Finset.mem_insert_of_mem hj)).le,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma rpow_factorization (r : ℕ) (hr : r ≠ 0) :
    (r : ℝ) ^ (1 / 4 : ℝ) =
      ∏ p ∈ r.primeFactors, (p : ℝ) ^ ((r.factorization p : ℝ) / 4) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hprod : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ r.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hr
  rw [hprod, rpow_prod_pos _ _ _ (by
    intro p hp
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← Real.rpow_natCast_mul (by positivity) (r.factorization p) (1 / 4 : ℝ)]
  congr 1
  ring

lemma quarter_div_sqrt {p : ℝ} (hp : 0 < p) :
    p ^ (1 / 4 : ℝ) / Real.sqrt p = 1 / p ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  calc
    p ^ (1 / 4 : ℝ) / p ^ (1 / 2 : ℝ) =
        p ^ ((1 / 4 : ℝ) - 1 / 2) := (Real.rpow_sub hp _ _).symm
    _ = p ^ (-(1 / 4 : ℝ)) := by norm_num
    _ = 1 / p ^ (1 / 4 : ℝ) := by
      simpa only [one_div] using Real.rpow_neg hp.le (1 / 4 : ℝ)

lemma factor_weight_le {Q n : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) (p : ℕ) (hp : p ∈ χ.conductor.primeFactors)
    (hc : (2 : ℝ) ≤ 11 * (n : ℝ)) :
    (p : ℝ) ^ ((χ.conductor.factorization p : ℝ) / 4) * prime_moment_weight n p h ≤
      good_factor (11 * (n : ℝ)) p *
        (if p ∈ bad_primes χ.conductor n h then (p : ℝ) ^ (1 / 4 : ℝ) else 1) := by
  classical
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  by_cases hp2 : p = 2
  · subst p
    have hfac := conductor_two_exp_le_three χ
    have hw : prime_moment_weight n 2 h = 1 := by
      rw [prime_moment_weight, ite_eq_right (by simp)]
    rw [hw, mul_one, ite_eq_right (by simp [bad_primes])]
    have hpow : (2 : ℝ) ^ ((χ.conductor.factorization 2 : ℝ) / 4) ≤
        (2 : ℝ) ^ (3 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (χ.conductor.factorization 2 : ℝ) ≤ 3 := by exact_mod_cast hfac
      linarith
    have heq : (2 : ℝ) ^ (3 / 4 : ℝ) = 2 / 2 ^ (1 / 4 : ℝ) := by
      calc
        (2 : ℝ) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ ((1 : ℝ) - 1 / 4) := by norm_num
        _ = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_sub (by norm_num) _ _
        _ = 2 / 2 ^ (1 / 4 : ℝ) := by norm_num
    have hle : (2 : ℝ) ^ (3 / 4 : ℝ) ≤
        (11 * (n : ℝ)) / 2 ^ (1 / 4 : ℝ) := by
      rw [heq]
      exact div_le_div_of_nonneg_right hc (Real.rpow_nonneg (by norm_num) _)
    have hgf : (11 * (n : ℝ)) / 2 ^ (1 / 4 : ℝ) ≤
        good_factor (11 * (n : ℝ)) 2 := le_max_right _ _
    simpa only [Nat.cast_ofNat, mul_one] using hpow.trans (hle.trans hgf)
  · have hfac := conductor_odd_exp_le_one hpP hp2 χ
    have hexp : 1 ≤ χ.conductor.factorization p :=
      (hpP.dvd_iff_one_le_factorization χ.conductor_ne_zero).mp
        (Nat.dvd_of_mem_primeFactors hp)
    have he1 : χ.conductor.factorization p = 1 := by omega
    rw [he1]
    norm_num only [Nat.cast_one, one_div]
    by_cases hb : p ∈ bad_primes χ.conductor n h
    · have hh := Finset.mem_filter.mp hb
      have hnot := hh.2.2
      rw [prime_moment_weight, ite_eq_right (fun hw => hnot hw.2), mul_one, ite_eq_left hb]
      have hroot : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hpR.le _
      nlinarith [good_factor_ge_one (11 * (n : ℝ)) p]
    · have hodd : odd_shift_mod p n h := by
        by_contra hnot
        exact hb (Finset.mem_filter.mpr ⟨hp, hp2, hnot⟩)
      rw [ite_eq_right hb, prime_moment_weight, ite_eq_left ⟨hp2, hodd⟩, mul_one]
      by_cases hmin : (11 * (n : ℝ)) / Real.sqrt p ≤ 1
      · rw [min_eq_right hmin]
        calc
          (p : ℝ) ^ (1 / 4 : ℝ) * ((11 * (n : ℝ)) / Real.sqrt p) =
              (11 * (n : ℝ)) * ((p : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt p) := by ring
          _ = (11 * (n : ℝ)) / (p : ℝ) ^ (1 / 4 : ℝ) := by rw [quarter_div_sqrt hpR]; ring
          _ ≤ good_factor (11 * (n : ℝ)) p := le_max_right _ _
      · rw [min_eq_left (le_of_not_ge hmin)]
        simp only [mul_one]
        have hspos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpR
        have hsqrt : Real.sqrt p ≤ 11 * (n : ℝ) := by
          have hh : 1 < (11 * (n : ℝ)) / Real.sqrt p := lt_of_not_ge hmin
          simpa only [one_mul] using ((lt_div_iff₀ hspos).mp hh).le
        have hmul : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt p := by
          rw [pow_two, ← Real.rpow_add hpR]
          norm_num
          exact (Real.sqrt_eq_rpow p).symm
        have hrootpos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_pos_of_pos hpR _
        have hrootle : (p : ℝ) ^ (1 / 4 : ℝ) ≤
            (11 * (n : ℝ)) / (p : ℝ) ^ (1 / 4 : ℝ) := by
          apply (le_div_iff₀ hrootpos).mpr
          rw [← pow_two, hmul]
          exact hsqrt
        exact hrootle.trans (le_max_right _ _)

lemma prod_bad_rpow (r n : ℕ) (h : Fin n → ℕ) :
    (∏ p ∈ r.primeFactors,
      if p ∈ bad_primes r n h then (p : ℝ) ^ (1 / 4 : ℝ) else 1) =
      ((∏ p ∈ bad_primes r n h, (p : ℝ)) ^ (1 / 4 : ℝ)) := by
  classical
  rw [← Finset.prod_filter]
  have heq : r.primeFactors.filter (fun p => p ∈ bad_primes r n h) = bad_primes r n h := by
    ext p
    simp only [Finset.mem_filter, bad_primes]
    tauto
  rw [heq]
  rw [rpow_prod_pos _ _ _ (by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact_mod_cast hpP.pos)]

lemma weight_product_le {Q n L : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) (hn : Even n) (hL : 1 ≤ L)
    (hh : ∀ j, h j ∈ Icc 1 L)
    (hodd : ∃ v : ℕ, Odd (Finset.univ.filter (fun j => h j = v)).card) :
    (χ.conductor : ℝ) ^ (1 / 4 : ℝ) *
      (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) ≤
      (max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1) *
        (L : ℝ) ^ (n * (n - 1) / 2) := by
  classical
  let c : ℝ := 11 * (n : ℝ)
  have hn2 : 2 ≤ n := by
    by_contra hh
    have hn1 : n ≤ 1 := by omega
    interval_cases n
    · simp at hodd
    · obtain ⟨t, ht⟩ := hn
      omega
  have hc : (2 : ℝ) ≤ c := by dsimp [c]; exact_mod_cast (show 2 ≤ 11 * n by omega)
  have hP : 0 < n * (n - 1) / 2 := by
    have hhpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    refine Nat.div_pos_iff.mpr ⟨by decide, ?_⟩
    nlinarith [Nat.mul_le_mul hn2 (show 1 ≤ n - 1 by omega)]
  have hfactor {p : ℕ} (hp : p ∈ χ.conductor.primeFactors) :
      (p : ℝ) ^ ((χ.conductor.factorization p : ℝ) / 4) * prime_moment_weight n p h ≤
        good_factor c p * (if p ∈ bad_primes χ.conductor n h then (p : ℝ) ^ (1 / 4 : ℝ) else 1) :=
    factor_weight_le χ h p hp (by simpa [c] using hc)
  calc
    (χ.conductor : ℝ) ^ (1 / 4 : ℝ) *
        (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) =
        ∏ p ∈ χ.conductor.primeFactors,
          ((p : ℝ) ^ ((χ.conductor.factorization p : ℝ) / 4) * prime_moment_weight n p h) := by
      rw [rpow_factorization χ.conductor χ.conductor_ne_zero, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ χ.conductor.primeFactors,
        (good_factor c p * (if p ∈ bad_primes χ.conductor n h then
          (p : ℝ) ^ (1 / 4 : ℝ) else 1)) := by
      apply prod_le_prod_real
      · intro p hp
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (weight_nonneg _ _ _)
      · intro p hp
        exact hfactor hp
    _ = (∏ p ∈ χ.conductor.primeFactors, good_factor c p) *
        (∏ p ∈ χ.conductor.primeFactors,
          if p ∈ bad_primes χ.conductor n h then (p : ℝ) ^ (1 / 4 : ℝ) else 1) :=
      Finset.prod_mul_distrib
    _ = (∏ p ∈ χ.conductor.primeFactors, good_factor c p) *
        ((∏ p ∈ bad_primes χ.conductor n h, (p : ℝ)) ^ (1 / 4 : ℝ)) := by
      rw [prod_bad_rpow]
    _ ≤ (max 1 c) ^ (Nat.ceil (c ^ 4) + 1) *
        ((∏ p ∈ bad_primes χ.conductor n h, (p : ℝ)) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · exact prod_good_factor_le (by dsimp [c]; positivity) _
      · exact Real.rpow_nonneg (Finset.prod_nonneg fun p hp => Nat.cast_nonneg _) _
    _ ≤ (max 1 c) ^ (Nat.ceil (c ^ 4) + 1) *
        (((pair_disc n h : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · apply Real.rpow_le_rpow (Finset.prod_nonneg fun p hp => Nat.cast_nonneg _)
        · have hhcast : ((∏ p ∈ bad_primes χ.conductor n h, p : ℕ) : ℝ) ≤
              ((pair_disc n h : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.le_of_dvd (pair_disc_pos n h)
              (prod_bad_primes_dvd_pair_disc χ.conductor n h hn hodd))
          simpa only [Nat.cast_prod] using hhcast
        · norm_num
      · positivity
    _ ≤ (max 1 c) ^ (Nat.ceil (c ^ 4) + 1) *
        (((L ^ (n * (n - 1) / 2) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · apply Real.rpow_le_rpow (Nat.cast_nonneg _)
        · exact_mod_cast pair_disc_le_pow n L h hh
        · norm_num
      · positivity
    _ ≤ (max 1 c) ^ (Nat.ceil (c ^ 4) + 1) * (L : ℝ) ^ (n * (n - 1) / 2) := by
      have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hle : ((n * (n - 1) / 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤
          (n * (n - 1) / 2 : ℕ) := by
        have hPR : (0 : ℝ) < (n * (n - 1) / 2 : ℕ) := by exact_mod_cast hP
        nlinarith
      have hpow : (L : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) ≤
          (L : ℝ) ^ ((n * (n - 1) / 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hLR hle
      rw [Nat.cast_pow, ← Real.rpow_natCast (L : ℝ) (n * (n - 1) / 2),
        ← Real.rpow_mul (Nat.cast_nonneg L)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

lemma prod_cond_moment_weight {Q n : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) :
    (∏ p ∈ Q.primeFactors, cond_moment_weight p χ h) =
      ∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h := by
  classical
  symm
  calc
    (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) =
        ∏ p ∈ χ.conductor.primeFactors, cond_moment_weight p χ h := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [cond_moment_weight, ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
    _ = ∏ p ∈ Q.primeFactors, cond_moment_weight p χ h := by
      apply Finset.prod_subset
        (Nat.primeFactors_mono χ.conductor_dvd_level (NeZero.ne Q))
      intro p hpQ hpr
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpQ
      have hnp : ¬ p ∣ χ.conductor := by
        intro hd
        exact hpr (Nat.mem_primeFactors.mpr ⟨hpP, hd, χ.conductor_ne_zero⟩)
      rw [cond_moment_weight, ite_eq_right hnp]

lemma abs_moment_sum_final [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] {Q n L : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) (hn : Even n) (hL : 1 ≤ L)
    (hh : ∀ j, h j ∈ Icc 1 L)
    (hodd : ∃ v : ℕ, Odd (Finset.univ.filter (fun j => h j = v)).card) :
    |moment_sum χ h| ≤
      ((max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1)) *
        ((L : ℝ) ^ (n * (n - 1) / 2) *
          (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Q : ℝ)) := by
  have hr : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hprod := weight_product_le χ h hn hL hh hodd
  have hW : (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) ≤
      ((max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1) *
        (L : ℝ) ^ (n * (n - 1) / 2)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hh' := mul_le_mul_of_nonneg_right hprod
      (Real.rpow_nonneg (x := (χ.conductor : ℝ)) (by positivity) (-(1 / 4 : ℝ)))
    calc
      (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) =
          ((χ.conductor : ℝ) ^ (1 / 4 : ℝ) *
            (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h)) *
            (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hcancel : (χ.conductor : ℝ) ^ (1 / 4 : ℝ) *
            (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
          rw [← Real.rpow_add (x := (χ.conductor : ℝ)) (by exact_mod_cast hr),
            show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring, Real.rpow_zero]
        calc
          (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) =
              (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) * 1 := (mul_one _).symm
          _ = (∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h) *
              ((χ.conductor : ℝ) ^ (1 / 4 : ℝ) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [hcancel]
          _ = _ := by ring
      _ ≤ (((max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1) *
          (L : ℝ) ^ (n * (n - 1) / 2)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ))) := hh'
  have hmain := abs_moment_sum Q n χ h
  rw [prod_cond_moment_weight χ h] at hmain
  calc
    |moment_sum χ h| ≤ (Q : ℝ) * ∏ p ∈ χ.conductor.primeFactors, prime_moment_weight n p h := hmain
    _ ≤ (Q : ℝ) * (((max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1) *
        (L : ℝ) ^ (n * (n - 1) / 2)) * (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg Q)
    _ = ((max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1)) *
        ((L : ℝ) ^ (n * (n - 1) / 2) *
          (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Q : ℝ)) := by ring

lemma periodic_interval_bound (Q : ℕ) [NeZero Q] (f : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hle : ∀ M, |f M| ≤ 1)
    (hblock : ∀ a : ℕ, |∑ M ∈ Finset.Ioc a (a + Q), f M| ≤ B)
    (a Y : ℕ) :
    |∑ M ∈ Finset.Ioc a (a + Y), f M| ≤ (Y : ℝ) / (Q : ℝ) * B + Q := by
  classical
  induction Y using Nat.strong_induction_on generalizing a with
  | h Y ih =>
    by_cases hY : Y < Q
    · calc
        |∑ M ∈ Finset.Ioc a (a + Y), f M| ≤ ∑ M ∈ Finset.Ioc a (a + Y), |f M| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _M ∈ Finset.Ioc a (a + Y), (1 : ℝ) :=
          Finset.sum_le_sum fun M _ => hle M
        _ = (Y : ℝ) := by simp
        _ ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_lt hY
        _ ≤ (Y : ℝ) / (Q : ℝ) * B + Q := by
          have hnon : 0 ≤ (Y : ℝ) / (Q : ℝ) * B :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg Y) (Nat.cast_nonneg Q)) hB
          linarith
    · have hQY : Q ≤ Y := Nat.le_of_not_gt hY
      have hdisj : Disjoint (Finset.Ioc a (a + Q)) (Finset.Ioc (a + Q) (a + Y)) := by
        apply Finset.disjoint_left.mpr
        intro M hM₁ hM₂
        simp only [Finset.mem_Ioc] at hM₁ hM₂
        omega
      have hsplit : Finset.Ioc a (a + Y) =
          Finset.Ioc a (a + Q) ∪ Finset.Ioc (a + Q) (a + Y) := by
        ext M
        simp only [Finset.mem_union, Finset.mem_Ioc]
        omega
      rw [hsplit, Finset.sum_union hdisj]
      calc
        |(∑ M ∈ Finset.Ioc a (a + Q), f M) +
            ∑ M ∈ Finset.Ioc (a + Q) (a + Y), f M| ≤
            |∑ M ∈ Finset.Ioc a (a + Q), f M| +
              |∑ M ∈ Finset.Ioc (a + Q) (a + Y), f M| := abs_add_le _ _
        _ ≤ B + ((Y - Q : ℕ) : ℝ) / (Q : ℝ) * B + Q := by
          have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
          have h₁ := hblock a
          have h₂ := ih (Y - Q) (by omega) (a + Q)
          have he : a + Q + (Y - Q) = a + Y := by omega
          rw [he] at h₂
          linarith
        _ = (Y : ℝ) / (Q : ℝ) * B + Q := by
          have hYcast : (Y : ℝ) = ((Y - Q : ℕ) : ℝ) + Q := by
            exact_mod_cast (Nat.sub_add_cancel hQY).symm
          rw [hYcast]
          have hQreal : (Q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne Q)
          field_simp [hQreal]
          ring

lemma block_complete_sum {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) (a : ℕ) :
    |∑ M ∈ Finset.Ioc a (a + Q),
      ∏ j, χ ((M + h j : ℕ) : ZMod Q)| ≤ |moment_sum χ h| := by
  classical
  have heq : (∑ M ∈ Finset.Ioc a (a + Q),
      ∏ j, χ ((M + h j : ℕ) : ZMod Q)) = moment_sum χ h := by
    rw [moment_sum]
    have hico : Finset.Ioc a (a + Q) = Finset.Ico (a + 1) (a + Q + 1) := by
      ext M
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hico, Finset.sum_Ico_eq_sum_range]
    have hlen : a + Q + 1 - (a + 1) = Q := by omega
    rw [hlen]
    apply Finset.sum_bij (fun k _ => (((a + 1 + k : ℕ)) : ZMod Q))
    · intro k hk
      exact Finset.mem_univ _
    · intro k hk l hl hkl
      have hk' := Finset.mem_range.mp hk
      have hl' := Finset.mem_range.mp hl
      have hm := (ZMod.natCast_eq_natCast_iff' (a + 1 + k) (a + 1 + l) Q).mp hkl
      have hmk : k ≡ l [MOD Q] := Nat.ModEq.add_left_cancel rfl hm
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hl'] at hmk
      exact hmk
    · intro x hx
      let k : ℕ := (x - ((a + 1 : ℕ) : ZMod Q)).val
      refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      dsimp [k]
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      abel
    · intro k hk
      apply Finset.prod_congr rfl
      intro j hj
      simp only [Nat.cast_add]
  rw [heq]

lemma interval_moment_final [Fact MobiusHeisenberg.Literature.Weil.quadratic_character_bound] {Q n L : ℕ} [NeZero Q] (χ : DirichletCharacter ℝ Q)
    (h : Fin n → ℕ) (hn : Even n) (hL : 1 ≤ L)
    (hh : ∀ j, h j ∈ Icc 1 L)
    (hodd : ∃ v : ℕ, Odd (Finset.univ.filter (fun j => h j = v)).card)
    (a Y : ℕ) :
    |∑ M ∈ Finset.Ioc a (a + Y), ∏ j, χ ((M + h j : ℕ) : ZMod Q)| ≤
      ((max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1) + 1) *
        ((L : ℝ) ^ (n * (n - 1) / 2) *
          (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := by
  let C : ℝ := (max 1 (11 * (n : ℝ))) ^ (Nat.ceil ((11 * (n : ℝ)) ^ 4) + 1)
  let A : ℝ := (L : ℝ) ^ (n * (n - 1) / 2) *
    (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ))
  let f : ℕ → ℝ := fun M => ∏ j, χ ((M + h j : ℕ) : ZMod Q)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg L) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcomplete : |∏ j, χ ((0 + h j : ℕ) : ZMod Q)| ≤ 1 := by
    have hh := abs_char_term_le_one χ h (0 : ZMod Q)
    simpa [char_term, Nat.cast_add] using hh
  have hle : ∀ M, |f M| ≤ 1 := by
    intro M
    have hh' := abs_char_term_le_one χ h ((M : ℕ) : ZMod Q)
    simpa [f, char_term, Nat.cast_add] using hh'
  have hblock : ∀ b : ℕ, |∑ M ∈ Finset.Ioc b (b + Q), f M| ≤ C * (A * Q) := by
    intro b
    have hb := block_complete_sum χ h b
    have hc := abs_moment_sum_final (L := L) χ h hn hL hh hodd
    exact hb.trans hc
  have hp := periodic_interval_bound Q f (C * (A * Q)) (mul_nonneg hC (mul_nonneg hA (Nat.cast_nonneg Q)))
    hle hblock a Y
  calc
    |∑ M ∈ Finset.Ioc a (a + Y), ∏ j, χ ((M + h j : ℕ) : ZMod Q)| =
        |∑ M ∈ Finset.Ioc a (a + Y), f M| := rfl
    _ ≤ (Y : ℝ) / (Q : ℝ) * (C * (A * Q)) + Q := hp
    _ = C * (A * (Y : ℝ)) + Q := by
      have hQreal : (Q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne Q)
      field_simp [hQreal]
    _ ≤ C * (A * (Y : ℝ)) + (C + 1) * (Q : ℝ) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ C + 1) (Nat.cast_nonneg Q)]
    _ ≤ (C + 1) * (A * (Y : ℝ) + (Q : ℝ)) := by
      have hAY : 0 ≤ A * (Y : ℝ) := mul_nonneg hA (Nat.cast_nonneg Y)
      nlinarith [mul_nonneg (by positivity : 0 ≤ C + 1) hAY]
    _ = (C + 1) * ((L : ℝ) ^ (n * (n - 1) / 2) *
          (χ.conductor : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) + (Q : ℝ)) := rfl

end MobiusHeisenberg.PeriodicModel.CharacterMoment
