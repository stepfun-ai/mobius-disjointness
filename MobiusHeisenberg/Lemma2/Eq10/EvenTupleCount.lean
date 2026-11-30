import MobiusHeisenberg.Lemma2.Eq10.LargeConductorAux

open Finset

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

section EvenCount

variable {k L : ℕ}

/-- Split a tuple of length `2k` into its first `2k-2` entries and its last two entries. -/
def tail_split (hk : 1 ≤ k) : Fin (k + k - 2) ⊕ Fin 2 ≃ Fin (k + k) :=
  finSumFinEquiv.trans (finCongr (show k + k - 2 + 2 = k + k by omega))

def tuple_prefix (hk : 1 ≤ k) (t : Fin (k + k) → Fin L) : Fin (k + k - 2) → Fin L :=
  fun i => t (tail_split hk (Sum.inl i))

def tuple_x (hk : 1 ≤ k) (t : Fin (k + k) → Fin L) : Fin L :=
  t (tail_split hk (Sum.inr 0))

def tuple_y (hk : 1 ≤ k) (t : Fin (k + k) → Fin L) : Fin L :=
  t (tail_split hk (Sum.inr 1))

def extend_tuple (hk : 1 ≤ k) (p : Fin (k + k - 2) → Fin L) (xy : Fin L × Fin L) :
    Fin (k + k) → Fin L :=
  fun i => Sum.elim p ![xy.1, xy.2] ((tail_split hk).symm i)

lemma tuple_eq_extend (hk : 1 ≤ k) (t : Fin (k + k) → Fin L) :
    extend_tuple hk (tuple_prefix hk t) (tuple_x hk t, tuple_y hk t) = t := by
  funext j
  rw [← (tail_split hk).apply_symm_apply j]
  rcases (tail_split hk).symm j with i | i
  · simp [extend_tuple, tuple_prefix]
  · fin_cases i <;> simp [extend_tuple, tuple_x, tuple_y]

lemma tuple_ext (hk : 1 ≤ k) {t u : Fin (k + k) → Fin L}
    (hp : tuple_prefix hk t = tuple_prefix hk u)
    (hx : tuple_x hk t = tuple_x hk u) (hy : tuple_y hk t = tuple_y hk u) : t = u := by
  rw [← tuple_eq_extend hk t, ← tuple_eq_extend hk u, hp, hx, hy]

lemma count_extend (hk : 1 ≤ k) (p : Fin (k + k - 2) → Fin L) (xy : Fin L × Fin L) (v : Fin L) :
    (univ.filter (fun i => extend_tuple hk p xy i = v)).card =
      (univ.filter (fun i => p i = v)).card +
        ((if xy.1 = v then 1 else 0) + (if xy.2 = v then 1 else 0)) := by
  classical
  calc
    _ = ∑ j : Fin (k + k - 2) ⊕ Fin 2,
        if Sum.elim p ![xy.1, xy.2] j = v then 1 else 0 := by
      rw [Finset.card_filter]
      rw [← (tail_split hk).sum_comp]
      simp only [extend_tuple, Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [Fin.sum_univ_two]
      congr 1
      exact (Finset.card_filter (s := univ) (fun i : Fin (k + k - 2) => p i = v)).symm

/-- The even tuples of length `2k` inject into a prefix and one element of `Fin L` plus a bit. -/
lemma even_tuple_card_le (hk : 1 ≤ k) :
    ((univ.filter (even_tuple (n := k + k) (L := L))).card : ℝ) ≤
      2 * (L : ℝ) ^ (k + k - 1) := by
  classical
  let pairCode : Fin L × Fin L → Fin L × Bool := fun xy =>
    if xy.1 ≤ xy.2 then (xy.1, false) else (xy.2, true)
  let code : {t : Fin (k + k) → Fin L // even_tuple t} →
      (Fin (k + k - 2) → Fin L) × (Fin L × Bool) :=
    fun t => (tuple_prefix hk t.1, pairCode (tuple_x hk t.1, tuple_y hk t.1))
  have hprefix_count (t : Fin (k + k) → Fin L) (v : Fin L) :
      even_tuple t →
        ((univ.filter (fun i : Fin (k + k - 2) => tuple_prefix hk t i = v)).card +
          ((if tuple_x hk t = v then 1 else 0) + (if tuple_y hk t = v then 1 else 0))) % 2 = 0 := by
    intro ht
    have hv := ht v
    rw [← tuple_eq_extend hk t, count_extend hk] at hv
    exact Nat.even_iff.mp hv
  have hsuffix_eq {t u : Fin (k + k) → Fin L}
      (ht : even_tuple t) (hu : even_tuple u)
      (hp : tuple_prefix hk t = tuple_prefix hk u)
      (hxt : tuple_x hk t ≠ tuple_y hk t) (hxu : tuple_x hk u ≠ tuple_y hk u)
      (v : Fin L) :
      ((if tuple_x hk t = v then 1 else 0) + (if tuple_y hk t = v then 1 else 0)) =
        ((if tuple_x hk u = v then 1 else 0) + (if tuple_y hk u = v then 1 else 0)) := by
    have h1 := hprefix_count t v ht
    have h2 := hprefix_count u v hu
    rw [← hp] at h2
    have hle1 : (if tuple_x hk t = v then 1 else 0) + (if tuple_y hk t = v then 1 else 0) ≤ 1 := by
      split_ifs <;> simp_all
    have hle2 : (if tuple_x hk u = v then 1 else 0) + (if tuple_y hk u = v then 1 else 0) ≤ 1 := by
      split_ifs <;> simp_all
    omega
  have hcode_inj : Function.Injective code := by
    intro t u h
    apply Subtype.ext
    have hp : tuple_prefix hk t.1 = tuple_prefix hk u.1 := congrArg Prod.fst h
    have hc : pairCode (tuple_x hk t.1, tuple_y hk t.1) =
        pairCode (tuple_x hk u.1, tuple_y hk u.1) := congrArg Prod.snd h
    dsimp [pairCode] at hc
    have hb : (if tuple_x hk t.1 ≤ tuple_y hk t.1 then false else true) =
        (if tuple_x hk u.1 ≤ tuple_y hk u.1 then false else true) := by
      have h := congrArg Prod.snd hc
      by_cases ht : tuple_x hk t.1 ≤ tuple_y hk t.1 <;>
        by_cases hu : tuple_x hk u.1 ≤ tuple_y hk u.1 <;> simpa [ht, hu] using h
    have hmin : (if tuple_x hk t.1 ≤ tuple_y hk t.1 then tuple_x hk t.1 else tuple_y hk t.1) =
        (if tuple_x hk u.1 ≤ tuple_y hk u.1 then tuple_x hk u.1 else tuple_y hk u.1) := by
      have h := congrArg Prod.fst hc
      by_cases ht : tuple_x hk t.1 ≤ tuple_y hk t.1 <;>
        by_cases hu : tuple_x hk u.1 ≤ tuple_y hk u.1 <;> simpa [ht, hu] using h
    by_cases ht_eq : tuple_x hk t.1 = tuple_y hk t.1
    · have hu_eq : tuple_x hk u.1 = tuple_y hk u.1 := by
        by_contra hu_ne
        have ht_le : tuple_x hk t.1 ≤ tuple_y hk t.1 := by rw [ht_eq]
        have hpar1 := hprefix_count t.1 (tuple_x hk t.1) t.2
        have hpar2 := hprefix_count u.1 (tuple_x hk t.1) u.2
        rw [← hp] at hpar2
        have hu_le : tuple_x hk u.1 ≤ tuple_y hk u.1 := by
          by_contra hn
          simp [hn, ht_le] at hb
        have hux : tuple_x hk u.1 = tuple_x hk t.1 := by
          have h := hmin
          rw [ite_eq_left ht_le, ite_eq_left hu_le] at h
          exact h.symm
        have huy_ne : tuple_y hk u.1 ≠ tuple_x hk t.1 := by
          intro h
          exact hu_ne (hux.trans h.symm)
        rw [ite_eq_left rfl, ite_eq_left ht_eq.symm] at hpar1
        rw [hux, ite_eq_left rfl, ite_eq_right huy_ne] at hpar2
        omega
      have hx : tuple_x hk t.1 = tuple_x hk u.1 := by
        have h := hmin
        rw [ite_eq_left (le_of_eq ht_eq), ite_eq_left (le_of_eq hu_eq)] at h
        exact h
      exact tuple_ext hk hp hx (ht_eq.symm.trans (hx.trans hu_eq))
    · have hu_ne : tuple_x hk u.1 ≠ tuple_y hk u.1 := by
        intro hu_eq
        have hu_le : tuple_x hk u.1 ≤ tuple_y hk u.1 := by rw [hu_eq]
        have ht_le : tuple_x hk t.1 ≤ tuple_y hk t.1 := by
          by_contra hn
          simp [hn, hu_le] at hb
        have hux : tuple_x hk u.1 = tuple_x hk t.1 := by
          have h := hmin
          rw [ite_eq_left ht_le, ite_eq_left hu_le] at h
          exact h.symm
        have hpar1 := hprefix_count t.1 (tuple_x hk u.1) t.2
        have hpar2 := hprefix_count u.1 (tuple_x hk u.1) u.2
        rw [← hp] at hpar2
        have hty_ne : tuple_y hk t.1 ≠ tuple_x hk u.1 := by
          intro h
          apply ht_eq
          exact hux.symm.trans h.symm
        rw [ite_eq_left hux.symm, ite_eq_right hty_ne] at hpar1
        rw [ite_eq_left rfl, ite_eq_left hu_eq.symm] at hpar2
        omega
      have hs := hsuffix_eq t.2 u.2 hp ht_eq hu_ne
      by_cases ht_le : tuple_x hk t.1 ≤ tuple_y hk t.1
      · have hu_le : tuple_x hk u.1 ≤ tuple_y hk u.1 := by
          by_contra hn
          simp [ht_le, hn] at hb
        have hx : tuple_x hk t.1 = tuple_x hk u.1 := by
          simpa [ht_le, hu_le] using hmin
        have hlt_t : tuple_x hk t.1 < tuple_y hk t.1 := lt_of_le_of_ne ht_le ht_eq
        have hlt_u : tuple_x hk u.1 < tuple_y hk u.1 := lt_of_le_of_ne hu_le hu_ne
        have hmem := hs (tuple_y hk t.1)
        have hy : tuple_y hk t.1 = tuple_y hk u.1 := by
          have hy_ne_x : tuple_y hk t.1 ≠ tuple_x hk t.1 := ne_of_gt hlt_t
          simp [ hx  ] at hmem
          exact hmem.symm
        exact tuple_ext hk hp hx hy
      · have hu_le : ¬ tuple_x hk u.1 ≤ tuple_y hk u.1 := by
          intro hu_le
          simp [ht_le, hu_le] at hb
        have hy : tuple_y hk t.1 = tuple_y hk u.1 := by
          simpa [ht_le, hu_le] using hmin
        have hlt_t : tuple_y hk t.1 < tuple_x hk t.1 := lt_of_not_ge ht_le
        have hlt_u : tuple_y hk u.1 < tuple_x hk u.1 := lt_of_not_ge hu_le
        have hmem := hs (tuple_x hk t.1)
        have hx : tuple_x hk t.1 = tuple_x hk u.1 := by
          have hx_ne_y : tuple_x hk t.1 ≠ tuple_y hk t.1 := ne_of_gt hlt_t
          simp [ hy  ] at hmem
          exact hmem.symm
        exact tuple_ext hk hp hx hy
  have hc := Fintype.card_le_of_injective code hcode_inj
  rw [Fintype.card_subtype] at hc
  have hcR : ((univ.filter (even_tuple (n := k + k) (L := L))).card : ℝ) ≤
      (((Fintype.card ((Fin (k + k - 2) → Fin L) × (Fin L × Bool)) : ℕ) : ℝ)) := by
    exact_mod_cast hc
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, show k + k - 1 = (k + k - 2) + 1 by omega,
    pow_succ, mul_comm, mul_left_comm, mul_assoc] using hcR

end EvenCount

end MobiusHeisenberg.PeriodicModel.LargeConductor

namespace MobiusHeisenberg.PeriodicModel.LargeConductor

section SharpEvenCount

variable {L : ℕ}

lemma pi_antidiag_card_le_pow (k : ℕ) : (Finset.piAntidiag (Finset.univ : Finset (Fin L)) k).card ≤ L ^ k := by
  classical
  have h := Finset.sum_pow_eq_sum_piAntidiag_of_commute (R := ℕ) (Finset.univ : Finset (Fin L))
    (fun _ => 1) (by intro a ha b hb hab; exact Commute.refl 1) k
  have hsum : (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin L)) k, Nat.multinomial Finset.univ a) = L ^ k := by
    simpa only [Finset.noncommProd_eq_prod, one_pow, Finset.prod_const_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one, Nat.cast_id] using h.symm
  have hc := Finset.card_nsmul_le_sum (Finset.piAntidiag (Finset.univ : Finset (Fin L)) k)
    (fun a => Nat.multinomial Finset.univ a) 1
    (fun a ha => Nat.multinomial_pos Finset.univ a)
  have hc' : (Finset.piAntidiag (Finset.univ : Finset (Fin L)) k).card • (1 : ℕ) ≤ L ^ k := by
    rwa [hsum] at hc
  simpa only [Nat.nsmul_eq_mul, mul_one] using hc' 

lemma fiber_card_eq_count {n : ℕ} (t : Fin n → Fin L) (v : Fin L) :
    Fintype.card {j // t j = v} = (univ.filter (fun j => t j = v)).card := by
  classical
  rw [Fintype.card_subtype]

lemma exists_perm_of_count_eq {n : ℕ} {t u : Fin n → Fin L}
    (h : ∀ v, (univ.filter (fun j => t j = v)).card = (univ.filter (fun j => u j = v)).card) :
    ∃ e : Equiv.Perm (Fin n), t = u ∘ e := by
  classical
  have he : ∀ v, {j // t j = v} ≃ {j // u j = v} := by
    intro v
    apply Fintype.equivOfCardEq
    rw [fiber_card_eq_count, fiber_card_eq_count]
    exact h v
  let e := Equiv.ofFiberEquiv he
  refine ⟨e, ?_⟩
  funext j
  exact (Equiv.ofFiberEquiv_map he j).symm

/-- A sharper (but still deliberately weak) diagonal count: `O_k(L^k)`. -/
lemma even_tuple_card_le_pow (k : ℕ) :
    ((univ.filter (even_tuple (n := k + k) (L := L))).card : ℝ) ≤
      (((k + k).factorial : ℕ) : ℝ) * (L : ℝ) ^ k := by
  classical
  let S := {t : Fin (k + k) → Fin L // even_tuple t}
  let cnt : S → Fin L → ℕ := fun t v => (univ.filter (fun j => t.1 j = v)).card
  let half : S → Fin L → ℕ := fun t v => cnt t v / 2
  have hcnt_even (t : S) (v : Fin L) : Even (cnt t v) := t.2 v
  have hcnt_twice (t : S) (v : Fin L) : cnt t v = 2 * half t v :=
    (Nat.two_mul_div_two_of_even (hcnt_even t v)).symm
  have hsum_cnt (t : S) : ∑ v, cnt t v = k + k := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (k + k))))
      (t := (univ : Finset (Fin L))) (f := t.1) (by simp)
    simpa [cnt] using h.symm
  have hsum_half (t : S) : ∑ v, half t v = k := by
    have h := hsum_cnt t
    simp_rw [hcnt_twice] at h
    rw [← Finset.mul_sum] at h
    omega
  have hhalf_mem (t : S) : half t ∈ Finset.piAntidiag Finset.univ k := by
    rw [Finset.mem_piAntidiag]
    exact ⟨hsum_half t, by simp⟩
  let Rep := {a : Fin L → ℕ // ∃ t : S, half t = a}
  let rep : Rep → S := fun a => Classical.choose a.property
  have hrep_half (a : Rep) : half (rep a) = a.1 := Classical.choose_spec a.property
  have hrep_mem (a : Rep) : a.1 ∈ Finset.piAntidiag Finset.univ k := by
    rw [← hrep_half a]
    exact hhalf_mem (rep a)
  let permFor (t : S) : Equiv.Perm (Fin (k + k)) :=
    Classical.choose (exists_perm_of_count_eq (n := k + k) (t := t.1)
      (u := (rep ⟨half t, t, rfl⟩).1) (by
        intro v
        change cnt t v = cnt (rep ⟨half t, t, rfl⟩ : S) v
        rw [hcnt_twice t, hcnt_twice (rep ⟨half t, t, rfl⟩ : S),
          hrep_half ⟨half t, t, rfl⟩]))
  have hpermFor_spec (t : S) : t.1 = (rep ⟨half t, t, rfl⟩).1 ∘ permFor t :=
    Classical.choose_spec (exists_perm_of_count_eq (n := k + k) (t := t.1)
      (u := (rep ⟨half t, t, rfl⟩).1) (by
        intro v
        change cnt t v = cnt (rep ⟨half t, t, rfl⟩ : S) v
        rw [hcnt_twice t, hcnt_twice (rep ⟨half t, t, rfl⟩ : S),
          hrep_half ⟨half t, t, rfl⟩]))
  let code : S → Rep × Equiv.Perm (Fin (k + k)) := fun t =>
    (⟨half t, t, rfl⟩, permFor t)
  have hcode_inj : Function.Injective code := by
    intro t u h
    have ha : half t = half u := congrArg (fun z => z.1.1) h
    have hp : permFor t = permFor u := congrArg Prod.snd h
    have hrep : rep ⟨half t, t, rfl⟩ = rep ⟨half u, u, rfl⟩ := by
      have ha' : (⟨half t, t, rfl⟩ : Rep) = ⟨half u, u, rfl⟩ := Subtype.ext ha
      rw [ha']
    apply Subtype.ext
    calc
      t.1 = (rep ⟨half t, t, rfl⟩).1 ∘ permFor t := hpermFor_spec t
      _ = (rep ⟨half t, t, rfl⟩).1 ∘ permFor u := by rw [hp]
      _ = (rep ⟨half u, u, rfl⟩).1 ∘ permFor u := by rw [hrep]
      _ = u.1 := (hpermFor_spec u).symm
  let toP : Rep → ↥(Finset.piAntidiag Finset.univ k) := fun a => ⟨a.1, hrep_mem a⟩
  have htoP_inj : Function.Injective toP := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : ↥(Finset.piAntidiag Finset.univ k) => z.1) h
  let : Fintype Rep := Fintype.ofInjective toP htoP_inj
  have hrepCard : Fintype.card Rep ≤ L ^ k := by
    calc
      _ ≤ Fintype.card ↥(Finset.piAntidiag Finset.univ k) :=
        Fintype.card_le_of_injective toP htoP_inj
      _ = (Finset.piAntidiag Finset.univ k).card := Fintype.card_coe _
      _ ≤ L ^ k := pi_antidiag_card_le_pow k
  have hc' : Fintype.card S ≤ Fintype.card Rep * Fintype.card (Equiv.Perm (Fin (k + k))) := by
    simpa using Fintype.card_le_of_injective code hcode_inj
  have hperm : Fintype.card (Equiv.Perm (Fin (k + k))) = (k + k).factorial := by
    simpa using (Fintype.card_perm (α := Fin (k + k)))
  have hreal : (Fintype.card S : ℝ) ≤ (Fintype.card Rep : ℝ) *
      (Fintype.card (Equiv.Perm (Fin (k + k))) : ℝ) := by exact_mod_cast hc'
  have hR : (Fintype.card Rep : ℝ) ≤ (L : ℝ) ^ k := by exact_mod_cast hrepCard
  rw [Fintype.card_subtype] at hreal
  rw [hperm] at hreal
  calc
    _ ≤ (Fintype.card Rep : ℝ) * (((k + k).factorial : ℕ) : ℝ) := hreal
    _ ≤ (L : ℝ) ^ k * (((k + k).factorial : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = (((k + k).factorial : ℕ) : ℝ) * (L : ℝ) ^ k := mul_comm _ _

end SharpEvenCount

end MobiusHeisenberg.PeriodicModel.LargeConductor
