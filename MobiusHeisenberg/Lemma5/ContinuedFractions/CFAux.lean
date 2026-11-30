import MobiusHeisenberg.Lemma5.ContFrac

open GenContFract Int
open GenContFract (of)

namespace MobiusHeisenberg.Heisenberg.ContinuedFraction.Convergents

/-- The chosen integer numerators really are the Mathlib numerator sequence. -/
theorem conts_aux_succ_eq_num_den_z (v : ℝ) (n : ℕ) :
    (of v).contsAux (n + 1) = ⟨(MobiusHeisenberg.Heisenberg.ContinuedFraction.num v n : ℝ),
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n : ℝ)⟩ := by
  exact (MobiusHeisenberg.Heisenberg.ContinuedFraction.exists_int_conts_aux v (n + 1)).choose_spec.choose_spec

theorem nums_eq_num (v : ℝ) (n : ℕ) :
    (of v).nums n = (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v n : ℝ) := by
  rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
  exact congrArg GenContFract.Pair.a (conts_aux_succ_eq_num_den_z v n)

theorem dens_eq_den_z (v : ℝ) (n : ℕ) :
    (of v).dens n = (MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n : ℝ) := by
  rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  exact congrArg GenContFract.Pair.b (conts_aux_succ_eq_num_den_z v n)

theorem den_eq_aux (v : ℝ) (n : ℕ) :
    (of v).dens n = (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) := by
  have hn : 0 ≤ MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n := by
    have h : (0 : ℝ) ≤ (MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n : ℝ) := by
      rw [← dens_eq_den_z v n]
      exact GenContFract.zero_le_of_den
    exact_mod_cast h
  calc
    (of v).dens n = (MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n : ℝ) := dens_eq_den_z v n
    _ = (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) := by
      unfold MobiusHeisenberg.Heisenberg.ContinuedFraction.den
      norm_cast
      exact (Int.toNat_of_nonneg hn).symm

theorem dens_pos_aux (v : ℝ) (n : ℕ) : 0 < (of v).dens n := by
  have h0 : (of v).dens 0 = 1 := rfl
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = (of v).dens 0 := h0.symm
    _ ≤ (of v).dens n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact ih.trans (GenContFract.of_den_mono)

theorem den_pos_aux (v : ℝ) (n : ℕ) : 0 < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n := by
  exact_mod_cast (show (0 : ℝ) < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) by
    rw [← den_eq_aux v n]
    exact dens_pos_aux v n)

theorem not_terminated_of_den_lt {v : ℝ} {n : ℕ}
    (h : MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1)) :
    ¬(of v).TerminatedAt n := by
  intro ht
  have he := GenContFract.dens_stable_of_terminated n.le_succ ht
  have h' : (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) <
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ) := by exact_mod_cast h
  rw [← den_eq_aux v n, ← den_eq_aux v (n + 1)] at h'
  rw [he] at h'
  exact (lt_irrefl _ h')

theorem conv_eq_num_div_den (v : ℝ) (n : ℕ) :
    (of v).convs n =
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v n : ℝ) / (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) := by
  rw [GenContFract.convs, nums_eq_num, den_eq_aux]

theorem abs_sub_le_aux {v : ℝ} {n : ℕ}
    (h : MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1)) :
    |v - (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v n : ℝ) / (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ)| ≤
      1 / ((MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ)) := by
  rw [← conv_eq_num_div_den v n, ← den_eq_aux v n, ← den_eq_aux v (n + 1)]
  exact GenContFract.abs_sub_convs_le (not_terminated_of_den_lt h)

/-- Exact tail coordinates at a nonterminated convergent. -/
structure TailData (v : ℝ) (n : ℕ) where
  u : ℝ
  A0 : ℤ
  B0 : ℤ
  A1 : ℤ
  B1 : ℤ
  b : ℤ
  hA1 : A1 = MobiusHeisenberg.Heisenberg.ContinuedFraction.num v n
  hB1 : B1 = MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n
  hval : v = ((A0 : ℝ) + u * (A1 : ℝ)) / ((B0 : ℝ) + u * (B1 : ℝ))
  hB0 : 0 ≤ B0
  hB1pos : 0 < B1
  hu : 1 < u
  hbu : (b : ℝ) ≤ u
  hub : u < (b : ℝ) + 1
  hb : 1 ≤ b
  hdet : (A0 : ℝ) * (B1 : ℝ) - (B0 : ℝ) * (A1 : ℝ) = (-1 : ℝ) ^ n
  hden : MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) = b * B1 + B0

theorem exists_tail_data {v : ℝ} {n : ℕ} (hnot : ¬(of v).TerminatedAt n) :
    Nonempty (TailData v n) := by
  have hs : (of v).s.get? n ≠ none := by
    intro hn
    exact hnot (GenContFract.terminatedAt_iff_s_none.mpr hn)
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hs
  obtain ⟨A0, B0, hprev⟩ := MobiusHeisenberg.Heisenberg.ContinuedFraction.exists_int_conts_aux v n
  have hcurr := conts_aux_succ_eq_num_den_z v n
  have hprevB : 0 ≤ ((of v).contsAux n).b :=
    GenContFract.zero_le_of_contsAux_b
  obtain ⟨ifp_succ, hstream_succ, hbcast⟩ :=
    GenContFract.IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hgp
  obtain ⟨ifp, hstream, hfrne, hifp⟩ :=
    GenContFract.IntFractPair.succ_nth_stream_eq_some_iff.mp hstream_succ
  let u : ℝ := (ifp.fr)⁻¹
  have hfr0 : 0 ≤ ifp.fr :=
    GenContFract.IntFractPair.nth_stream_fr_nonneg hstream
  have hfr1 : ifp.fr < 1 :=
    GenContFract.IntFractPair.nth_stream_fr_lt_one hstream
  have hfru : (ifp.fr) * u = 1 := by
    simpa [u] using mul_inv_cancel₀ hfrne
  have hupos : 0 < u := by nlinarith
  have hu : 1 < u := by nlinarith
  have hbu : ((⌊u⌋ : ℤ) : ℝ) ≤ u := Int.floor_le u
  have hub : u < ((⌊u⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one u
  have hb : (1 : ℤ) ≤ ⌊u⌋ := by
    exact Int.le_floor.mpr (by exact_mod_cast hu.le)
  have hgpB : ((⌊u⌋ : ℤ) : ℝ) = gp.b := by
    have hb := congrArg GenContFract.IntFractPair.b hifp
    have hb' : (((GenContFract.IntFractPair.of (ifp.fr)⁻¹).b : ℤ) : ℝ) =
        (ifp_succ.b : ℝ) := by exact_mod_cast hb
    simpa [GenContFract.IntFractPair.of, u] using hb'.trans hbcast
  have hvalue : v = (((of v).contsAux n).a + u * ((of v).contsAux (n + 1)).a) /
      (((of v).contsAux n).b + u * ((of v).contsAux (n + 1)).b) := by
    have hc := GenContFract.compExactValue_correctness_of_stream_eq_some hstream
    simpa [GenContFract.compExactValue, hfrne, GenContFract.nextConts,
      GenContFract.nextNum, GenContFract.nextDen, u, add_comm] using hc
  refine ⟨u, A0, B0, MobiusHeisenberg.Heisenberg.ContinuedFraction.num v n, MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n, ⌊u⌋,
    rfl, rfl, ?_, ?_, ?_, hu, hbu, hub, hb, ?_, ?_⟩
  · simpa [hprev, hcurr] using hvalue
  · have h : (0 : ℝ) ≤ (B0 : ℝ) := by
      simpa [hprev] using hprevB
    exact_mod_cast h
  · have h := dens_pos_aux v n
    rw [dens_eq_den_z v n] at h
    exact_mod_cast h
  · cases n with
    | zero =>
      have ha : A0 = 1 := by
        have h := congrArg GenContFract.Pair.a hprev
        simpa [contsAux] using h.symm
      have hb0 : B0 = 0 := by
        have h := congrArg GenContFract.Pair.b hprev
        simpa [contsAux] using h.symm
      have hB10 : MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v 0 = 1 := by
        have h := congrArg GenContFract.Pair.b hcurr
        simpa [contsAux] using h.symm
      rw [ha, hb0, hB10]
      simp
    | succ n =>
      have hnnot : ¬(of v).TerminatedAt n :=
        mt (GenContFract.terminated_stable n.le_succ) hnot
      have hd := (SimpContFract.of v).determinant hnnot
      change (of v).nums n * (of v).dens (n + 1) -
        (of v).dens n * (of v).nums (n + 1) = (-1 : ℝ) ^ (n + 1) at hd
      have hprevcorr := conts_aux_succ_eq_num_den_z v n
      have hnumn : (of v).nums n = (A0 : ℝ) := by
        rw [nums_eq_num v n]
        have h := congrArg GenContFract.Pair.a (hprev.symm.trans hprevcorr)
        simpa using h.symm
      have hdenn : (of v).dens n = (B0 : ℝ) := by
        rw [dens_eq_den_z v n]
        have h := congrArg GenContFract.Pair.b (hprev.symm.trans hprevcorr)
        simpa using h.symm
      have hnumn' : (of v).nums (n + 1) =
          (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v (n + 1) : ℝ) := nums_eq_num v (n + 1)
      have hdenn' : (of v).dens (n + 1) =
          (MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v (n + 1) : ℝ) := dens_eq_den_z v (n + 1)
      rw [← hnumn, ← hdenn, ← hdenn', ← hnumn']
      exact hd
  · have ha : gp.a = 1 := GenContFract.of_partNum_eq_one
      (GenContFract.partNum_eq_s_a hgp)
    have hrec := GenContFract.contsAux_recurrence hgp rfl rfl
    rw [hcurr] at hrec
    simp only [ha, one_mul] at hrec
    have hdenreal : (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ) =
        (((⌊u⌋ * MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v n + B0 : ℤ) : ℝ)) := by
      rw [← den_eq_aux v (n + 1), GenContFract.den_eq_conts_b]
      change ((of v).contsAux (n + 1 + 1)).b = _
      have hrecb := congrArg GenContFract.Pair.b hrec
      simp only at hrecb
      rw [hrecb]
      simp only [hprev]
      rw [← hgpB]
      push_cast
      ring
    exact_mod_cast hdenreal

theorem neg_one_pow_mul_self (n : ℕ) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add]
  norm_num

/-- A one-dimensional Diophantine estimate used for best approximation. -/
theorem abs_tail_lattice_bound (r s b : ℤ) (u B0 B1 Q : ℝ)
    (hB0 : 0 ≤ B0) (hB1 : 0 < B1) (hb : 1 ≤ b) (hbu : (b : ℝ) ≤ u)
    (hQ : 0 < Q) (hQLt : Q < (b : ℝ) * B1 + B0)
    (hrec : Q = (r : ℝ) * B1 + (s : ℝ) * B0) :
    1 ≤ |(r : ℝ) - (s : ℝ) * u| := by
  by_contra h
  have hlt : |(r : ℝ) - (s : ℝ) * u| < 1 := lt_of_not_ge h
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (show (0 : ℤ) ≤ b by omega)
  have hub0 : 0 ≤ u := hb0.trans hbu
  by_cases hs : 1 ≤ s
  · have hsreal : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hsu : (b : ℝ) ≤ (s : ℝ) * u := by
      calc
        (b : ℝ) ≤ u := hbu
        _ = 1 * u := (one_mul _).symm
        _ ≤ (s : ℝ) * u := mul_le_mul_of_nonneg_right hsreal hub0
    have hpos : 0 < ((b : ℝ) - (r : ℝ)) * B1 := by
      have hnonneg : 0 ≤ ((s : ℝ) - 1) * B0 :=
        mul_nonneg (by linarith) hB0
      nlinarith [hQLt, hrec]
    have hbr : (r : ℝ) < (b : ℝ) := by nlinarith [hpos, hB1]
    have hrb : r < b := by exact_mod_cast hbr
    have hri : r ≤ b - 1 := by omega
    have hrle : (r : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast hri
    have hlower := (abs_lt.mp hlt).1
    linarith
  · have hs0 : s ≤ 0 := by omega
    have hsreal : (s : ℝ) ≤ 0 := by exact_mod_cast hs0
    have hsu : (s : ℝ) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsreal hub0
    have hrlt : (r : ℝ) < 1 := by linarith [(abs_lt.mp hlt).2]
    have hr1 : r < 1 := by exact_mod_cast hrlt
    have hr0 : r ≤ 0 := by omega
    have hrreal : (r : ℝ) ≤ 0 := by exact_mod_cast hr0
    have hnonpos : Q ≤ 0 := by
      rw [hrec]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hrreal hB1.le,
        mul_nonpos_of_nonpos_of_nonneg hsreal hB0]
    linarith

def TailData.d {v : ℝ} {n : ℕ} (T : TailData v n) : ℝ :=
  (T.B0 : ℝ) + T.u * (T.B1 : ℝ)

theorem TailData.d_pos {v : ℝ} {n : ℕ} (T : TailData v n) : 0 < T.d := by
  have hB0 : (0 : ℝ) ≤ (T.B0 : ℝ) := by exact_mod_cast T.hB0
  have hB1 : (0 : ℝ) < (T.B1 : ℝ) := by exact_mod_cast T.hB1pos
  have hu : 0 < T.u := lt_trans zero_lt_one T.hu
  exact add_pos_of_nonneg_of_pos hB0 (mul_pos hu hB1)

theorem TailData.den_next_real {v : ℝ} {n : ℕ} (T : TailData v n) :
    (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ) =
      (T.b : ℝ) * (T.B1 : ℝ) + (T.B0 : ℝ) := by
  exact_mod_cast T.hden

theorem TailData.den_real {v : ℝ} {n : ℕ} (T : TailData v n) :
    (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) = (T.B1 : ℝ) := by
  rw [← den_eq_aux v n, dens_eq_den_z v n, T.hB1]

theorem TailData.curr_error {v : ℝ} {n : ℕ} (T : TailData v n) :
    |(T.B1 : ℝ) * v - (T.A1 : ℝ)| = 1 / T.d := by
  change |(T.B1 : ℝ) * v - (T.A1 : ℝ)| = 1 / ((T.B0 : ℝ) + T.u * (T.B1 : ℝ))
  have hD : 0 < (T.B0 : ℝ) + T.u * (T.B1 : ℝ) := T.d_pos
  have he : (T.B1 : ℝ) * v - (T.A1 : ℝ) =
      (-1 : ℝ) ^ n / ((T.B0 : ℝ) + T.u * (T.B1 : ℝ)) := by
    have h := congrArg (fun x : ℝ => (T.B1 : ℝ) * x - (T.A1 : ℝ)) T.hval
    rw [h]
    calc
      (T.B1 : ℝ) * (((T.A0 : ℝ) + T.u * (T.A1 : ℝ)) /
        ((T.B0 : ℝ) + T.u * (T.B1 : ℝ))) - (T.A1 : ℝ) =
          ((T.B1 : ℝ) * ((T.A0 : ℝ) + T.u * (T.A1 : ℝ)) -
            (T.A1 : ℝ) * ((T.B0 : ℝ) + T.u * (T.B1 : ℝ))) /
              ((T.B0 : ℝ) + T.u * (T.B1 : ℝ)) := by
        rw [sub_div, mul_div_cancel_right₀ _ hD.ne', mul_div_assoc]
      _ = _ := by
        congr 1
        nlinarith [T.hdet]
  rw [he, abs_div, abs_neg_one_pow, abs_of_pos hD]

theorem TailData.curr_error_lower {v : ℝ} {n : ℕ} (T : TailData v n) :
    1 / ((MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n : ℝ) +
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ)) <
        |(T.B1 : ℝ) * v - (T.A1 : ℝ)| := by
  have hD := T.d_pos
  have hB1 : (0 : ℝ) < (T.B1 : ℝ) := by exact_mod_cast T.hB1pos
  have hB0 : (0 : ℝ) ≤ (T.B0 : ℝ) := by exact_mod_cast T.hB0
  have hDB : T.d < (T.B1 : ℝ) + (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ) := by
    rw [T.den_next_real]
    unfold TailData.d
    nlinarith [T.hub, hB1]
  have hsum : 0 < (T.B1 : ℝ) + (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ) :=
    add_pos_of_pos_of_nonneg hB1 (Nat.cast_nonneg _)
  rw [T.curr_error, T.den_real]
  exact one_div_lt_one_div_of_lt hD hDB

theorem TailData.error_formula {v : ℝ} {n : ℕ} (T : TailData v n)
    (Q P : ℤ) :
    (Q : ℝ) * v - (P : ℝ) =
      ((-1 : ℝ) ^ n * ((((-1 : ℤ) ^ n * (T.A0 * Q - T.B0 * P)) : ℝ) -
        (((-1 : ℤ) ^ n * (T.B1 * P - T.A1 * Q)) : ℝ) * T.u)) / T.d := by
  let r : ℤ := (-1 : ℤ) ^ n * (T.A0 * Q - T.B0 * P)
  let s : ℤ := (-1 : ℤ) ^ n * (T.B1 * P - T.A1 * Q)
  let d : ℝ := (-1 : ℝ) ^ n
  have hd2 : d * d = 1 := neg_one_pow_mul_self n
  have hr : d * (r : ℝ) = (T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ) := by
    dsimp [r, d]
    push_cast
    calc
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
        ((T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ))) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ((T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ)) := by ring
      _ = _ := by rw [neg_one_pow_mul_self, one_mul]
  have hs : d * (s : ℝ) = (T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ) := by
    dsimp [s, d]
    push_cast
    calc
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
        ((T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ))) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ((T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ)) := by ring
      _ = _ := by rw [neg_one_pow_mul_self, one_mul]
  have hrec : (Q : ℝ) = (r : ℝ) * (T.B1 : ℝ) + (s : ℝ) * (T.B0 : ℝ) := by
    have hE : (r : ℝ) * (T.B1 : ℝ) + (s : ℝ) * (T.B0 : ℝ) = (Q : ℝ) := by
      have hdne : d ≠ 0 := by
        intro hd
        rw [hd, zero_mul] at hd2
        norm_num at hd2
      apply mul_left_cancel₀ hdne
      calc
        d * ((r : ℝ) * (T.B1 : ℝ) + (s : ℝ) * (T.B0 : ℝ)) =
            (d * (r : ℝ)) * (T.B1 : ℝ) + (d * (s : ℝ)) * (T.B0 : ℝ) := by ring
        _ = ((T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ)) * (T.B1 : ℝ) +
            ((T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ)) * (T.B0 : ℝ) := by rw [hr, hs]
        _ = d * (Q : ℝ) := by linear_combination (Q : ℝ) * T.hdet
    exact hE.symm
  have hvD : v * T.d = (T.A0 : ℝ) + T.u * (T.A1 : ℝ) := by
    have h := congrArg (fun x : ℝ => x * T.d) T.hval
    have hDne : (T.B0 : ℝ) + T.u * (T.B1 : ℝ) ≠ 0 := by
      simpa [TailData.d] using T.d_pos.ne'
    unfold TailData.d at h ⊢
    rw [div_mul_cancel₀ _ hDne] at h
    exact h
  apply (eq_div_iff T.d_pos.ne').2
  calc
    ((Q : ℝ) * v - (P : ℝ)) * T.d =
        (Q : ℝ) * (v * T.d) - (P : ℝ) * T.d := by ring
    _ = (Q : ℝ) * ((T.A0 : ℝ) + T.u * (T.A1 : ℝ)) -
        (P : ℝ) * ((T.B0 : ℝ) + T.u * (T.B1 : ℝ)) := by rw [hvD]; rfl
    _ = d * ((r : ℝ) - (s : ℝ) * T.u) := by
      linear_combination -hr + T.u * hs
    _ = _ := by
      simp only [d, r, s]
      push_cast
      ring

theorem TailData.error_abs {v : ℝ} {n : ℕ} (T : TailData v n) (Q P : ℤ) :
    |(Q : ℝ) * v - (P : ℝ)| =
      |(((-1 : ℤ) ^ n * (T.A0 * Q - T.B0 * P)) : ℝ) -
        (((-1 : ℤ) ^ n * (T.B1 * P - T.A1 * Q)) : ℝ) * T.u| / T.d := by
  rw [T.error_formula]
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos T.d_pos]

theorem TailData.convergent_best_approx {v : ℝ} {n : ℕ} (T : TailData v n)
    {Q P : ℤ} (hQ : 0 < Q)
    (hQLt : (Q : ℝ) < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) : ℝ)) :
    |(T.B1 : ℝ) * v - (T.A1 : ℝ)| ≤ |(Q : ℝ) * v - (P : ℝ)| := by
  let r : ℤ := (-1 : ℤ) ^ n * (T.A0 * Q - T.B0 * P)
  let s : ℤ := (-1 : ℤ) ^ n * (T.B1 * P - T.A1 * Q)
  have hrec : (Q : ℝ) = (r : ℝ) * (T.B1 : ℝ) + (s : ℝ) * (T.B0 : ℝ) := by
    have hd2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := neg_one_pow_mul_self n
    have hdne : (-1 : ℝ) ^ n ≠ 0 := by
      intro hd
      rw [hd, zero_mul] at hd2
      norm_num at hd2
    have hr : (-1 : ℝ) ^ n * (r : ℝ) =
        (T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ) := by
      dsimp [r]
      push_cast
      calc
        (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
          ((T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ))) =
            ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              ((T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ)) := by ring
        _ = _ := by rw [neg_one_pow_mul_self, one_mul]
    have hs : (-1 : ℝ) ^ n * (s : ℝ) =
        (T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ) := by
      dsimp [s]
      push_cast
      calc
        (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
          ((T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ))) =
            ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              ((T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ)) := by ring
        _ = _ := by rw [neg_one_pow_mul_self, one_mul]
    have hE : (r : ℝ) * (T.B1 : ℝ) + (s : ℝ) * (T.B0 : ℝ) = (Q : ℝ) := by
      apply mul_left_cancel₀ hdne
      calc
        (-1 : ℝ) ^ n * ((r : ℝ) * (T.B1 : ℝ) + (s : ℝ) * (T.B0 : ℝ)) =
            ((-1 : ℝ) ^ n * (r : ℝ)) * (T.B1 : ℝ) +
              ((-1 : ℝ) ^ n * (s : ℝ)) * (T.B0 : ℝ) := by ring
        _ = ((T.A0 : ℝ) * (Q : ℝ) - (T.B0 : ℝ) * (P : ℝ)) * (T.B1 : ℝ) +
            ((T.B1 : ℝ) * (P : ℝ) - (T.A1 : ℝ) * (Q : ℝ)) * (T.B0 : ℝ) := by rw [hr, hs]
        _ = (-1 : ℝ) ^ n * (Q : ℝ) := by
          linear_combination (Q : ℝ) * T.hdet
    exact hE.symm
  have hQLt' : (Q : ℝ) < (T.b : ℝ) * (T.B1 : ℝ) + (T.B0 : ℝ) := by
    simpa only [T.den_next_real] using hQLt
  have hbound := abs_tail_lattice_bound r s T.b T.u (T.B0 : ℝ) (T.B1 : ℝ) (Q : ℝ)
    (by exact_mod_cast T.hB0) (by exact_mod_cast T.hB1pos) T.hb T.hbu
    (by exact_mod_cast hQ) hQLt' hrec
  rw [T.curr_error, T.error_abs]
  have hh := (div_le_div_iff_of_pos_right T.d_pos).2 hbound
  convert hh using 1 ; simp only [r, s] ; push_cast ; ring

theorem exists_nearest_integer (x : ℝ) : ∃ m : ℤ, |x - (m : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  have h₁ := Int.floor_le (x + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> push_cast at h₁ h₂ <;> linarith

theorem norm_exp_two_pi_ge_four_dist (x : ℝ) (m : ℤ)
    (hm : |x - (m : ℝ)| ≤ 1 / 2) :
    4 * |x - (m : ℝ)| ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ := by
  have hper : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x - (m : ℝ) : ℝ) : ℂ)) := by
    have hmexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I m using 1 ; push_cast ; ring_nf
    have hsplit : (x : ℂ) = ((x - (m : ℝ) : ℝ) : ℂ) + (m : ℂ) := by
      push_cast
      ring
    rw [hsplit, mul_add, Complex.exp_add, hmexp, mul_one]
  rw [hper]
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * ((x - (m : ℝ) : ℝ) : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * (x - (m : ℝ)))| := by
    have he : (2 : ℂ) * Real.pi * Complex.I * ((x - (m : ℝ) : ℝ) : ℂ) =
        Complex.I * (((2 * Real.pi * (x - (m : ℝ))) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
    have hs : (2 * Real.pi * (x - (m : ℝ))) / 2 = Real.pi * (x - (m : ℝ)) := by ring
    rw [hs, Real.norm_eq_abs, abs_mul]
    norm_num
  rw [hnorm]
  have hx : |Real.pi * (x - (m : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      Real.pi * |x - (m : ℝ)| ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hm Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin := Real.mul_abs_le_abs_sin hx
  have hs : 2 / Real.pi * |Real.pi * (x - (m : ℝ))| =
      2 * |x - (m : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  rw [hs] at hsin
  linarith

theorem small_divisors_aux {α : ℝ} {n K : ℕ}
    (h1 : MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n ≤ 2 * K)
    (h2 : 2 * K < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1))
    (k : ℤ) (hk0 : k ≠ 0) (hk : |k| ≤ 2 * (K : ℤ)) :
    1 ≤ (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) *
      ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * α : ℝ) : ℂ)) - 1‖ := by
  have hstrict : MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) := by
    omega
  obtain ⟨T⟩ := exists_tail_data (not_terminated_of_den_lt hstrict)
  obtain ⟨m, hm⟩ := exists_nearest_integer ((k : ℝ) * α)
  have hkabsZ : (k.natAbs : ℤ) ≤ (2 * K : ℕ) := by
    rw [Int.natCast_natAbs]
    exact_mod_cast hk
  have hkabs : k.natAbs ≤ 2 * K := by exact_mod_cast hkabsZ
  have hkltNat : k.natAbs < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) := by omega
  have hklt : ((k.natAbs : ℤ) : ℝ) <
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := by exact_mod_cast hkltNat
  have hQpos : 0 < (k.natAbs : ℤ) := by
    exact_mod_cast (Int.natAbs_pos.mpr hk0)
  have hbest : |(T.B1 : ℝ) * α - (T.A1 : ℝ)| ≤ |(k : ℝ) * α - (m : ℝ)| := by
    by_cases hkpos : 0 ≤ k
    · have hQeq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hkpos
      have h := T.convergent_best_approx (Q := (k.natAbs : ℤ)) (P := m) hQpos hklt
      rwa [hQeq] at h
    · have hkneg : k < 0 := lt_of_not_ge hkpos
      have hQeq : (k.natAbs : ℤ) = -k := by
        calc
          (k.natAbs : ℤ) = ((-k).natAbs : ℤ) := by rw [Int.natAbs_neg]
          _ = -k := Int.natAbs_of_nonneg (neg_nonneg.mpr hkneg.le)
      have hQpos' : 0 < -k := by omega
      have h := T.convergent_best_approx (Q := -k) (P := -m) hQpos' (by simpa [hQeq] using hklt)
      have heq : |(((-k : ℤ) : ℝ)) * α - (((-m : ℤ) : ℝ))| =
          |(k : ℝ) * α - (m : ℝ)| := by
        rw [show (((-k : ℤ) : ℝ)) * α - (((-m : ℤ) : ℝ)) =
          -((k : ℝ) * α - (m : ℝ)) by push_cast; ring, abs_neg]
      rwa [heq] at h
  have hcurr : |(T.B1 : ℝ) * α - (T.A1 : ℝ)| =
      |(MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n : ℝ) * α -(MobiusHeisenberg.Heisenberg.ContinuedFraction.num α n : ℝ)| := by
    rw [T.den_real, T.hB1, T.hA1]
  have hlow := T.curr_error_lower
  have hdist := hlow.trans_le hbest
  have hQ : (0 : ℝ) < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n : ℝ) := by
    exact_mod_cast den_pos_aux α n
  have hQ' : (0 : ℝ) < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := by
    exact_mod_cast den_pos_aux α (n + 1)
  have hQQ' : (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n : ℝ) <
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := by exact_mod_cast hstrict
  have hsum : (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n : ℝ) +
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) <
        2 * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := by linarith
  have hsumpos : 0 < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n : ℝ) +
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ) := add_pos hQ hQ'
  have hdist' : 1 / (2 * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ)) <
      |(k : ℝ) * α - (m : ℝ)| :=
    (one_div_lt_one_div_of_lt hsumpos hsum).trans hdist
  have hnorm := norm_exp_two_pi_ge_four_dist ((k : ℝ) * α) m hm
  have hdistpos : 0 < |(k : ℝ) * α - (m : ℝ)| :=
    (one_div_pos.mpr (by positivity)).trans hdist'
  have hmul : 1 < (2 * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ)) *
      |(k : ℝ) * α - (m : ℝ)| := by
    simpa [mul_comm] using
      (div_lt_iff₀ (by positivity : (0 : ℝ) <
        2 * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1) : ℝ))).mp hdist'
  have hnorm' := mul_le_mul_of_nonneg_left hnorm hQ'.le
  nlinarith

theorem den_zero (v : ℝ) : MobiusHeisenberg.Heisenberg.ContinuedFraction.den v 0 = 1 := by
  have h : MobiusHeisenberg.Heisenberg.ContinuedFraction.den_z v 0 = 1 := by
    have hc := congrArg GenContFract.Pair.b (conts_aux_succ_eq_num_den_z v 0)
    simpa [contsAux] using hc.symm
  unfold MobiusHeisenberg.Heisenberg.ContinuedFraction.den
  rw [h]
  rfl

theorem rat_den_le_of_conv_eq {v : ℝ} {N : ℕ} {q : ℚ}
    (hc : (of v).convs N = (q : ℝ)) :
    q.den ≤ MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N := by
  rw [conv_eq_num_div_den] at hc
  have hq : q = (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v N : ℚ) /
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N : ℚ) := by
    exact_mod_cast hc.symm
  have hcrossQ : (q.num : ℚ) * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N : ℚ) =
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v N : ℚ) * (q.den : ℚ) := by
    have heq : (q.num : ℚ) / (q.den : ℚ) =
        (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v N : ℚ) / (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N : ℚ) :=
      q.num_div_den.trans hq
    exact (div_eq_div_iff (by exact_mod_cast q.den_ne_zero)
      (by exact_mod_cast (den_pos_aux v N).ne')).mp heq
  have hcrossZ : q.num * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N : ℤ) =
      (MobiusHeisenberg.Heisenberg.ContinuedFraction.num v N : ℤ) * (q.den : ℤ) := by
    exact_mod_cast hcrossQ
  have hdvdZ : (q.den : ℤ) ∣ q.num * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N : ℤ) := by
    refine ⟨MobiusHeisenberg.Heisenberg.ContinuedFraction.num v N, ?_⟩
    rw [hcrossZ]
    ring
  have hdivabs : q.den ∣ (q.num * (MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N : ℤ)).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa using h
  have hdivprod : q.den ∣ q.num.natAbs * MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N := by
    simpa [Int.natAbs_mul] using hdivabs
  have hdiv : q.den ∣ MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N :=
    q.reduced.symm.dvd_of_dvd_mul_left hdivprod
  exact Nat.le_of_dvd (den_pos_aux v N) hdiv

theorem exists_den_cross {v : ℝ} {M N : ℕ} (hM : 1 ≤ M)
    (hN : M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v N) :
    ∃ n : ℕ, MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n ≤ M ∧
      M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v (n + 1) := by
  let P : ℕ → Prop := fun n => M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v n
  have hP : ∃ n, P n := ⟨N, hN⟩
  have hfind : P (Nat.find hP) := Nat.find_spec hP
  have hne : Nat.find hP ≠ 0 := by
    intro hz
    rw [hz] at hfind
    change M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den v 0 at hfind
    rw [den_zero] at hfind
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨m, ?_, ?_⟩
  · by_contra hle
    exact Nat.find_min hP (by omega) (Nat.lt_of_not_ge hle)
  · rw [hm] at hfind
    simpa [P, Nat.succ_eq_add_one] using hfind

theorem dichotomy_aux (α : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ M ∧ IsCoprime p (q : ℤ) ∧
      α = (p : ℝ) / (q : ℝ)) ∨
      (∃ n, MobiusHeisenberg.Heisenberg.ContinuedFraction.den α n ≤ M ∧
        M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α (n + 1)) := by
  by_cases hrat : ∃ q : ℚ, α = (q : ℝ)
  · obtain ⟨q, hq⟩ := hrat
    by_cases hqM : q.den ≤ M
    · left
      refine ⟨q.num, q.den, q.den_pos, hqM, ?_, ?_⟩
      · exact Int.isCoprime_iff_nat_coprime.mpr q.reduced
      · rw [hq, Rat.cast_def]
    · right
      have hterm : (of α).Terminates :=
        (GenContFract.terminates_iff_rat α).mpr ⟨q, hq⟩
      obtain ⟨N, hNterm⟩ := hterm
      have hcorrect := GenContFract.of_correctness_of_terminatedAt hNterm
      obtain ⟨r, hr⟩ := GenContFract.exists_rat_eq_nth_conv α N
      have hrq : (r : ℝ) = (q : ℝ) :=
        (hcorrect.trans hr).symm.trans hq
      have hrqQ : r = q := Rat.cast_injective hrq
      have hle : r.den ≤ MobiusHeisenberg.Heisenberg.ContinuedFraction.den α N :=
        rat_den_le_of_conv_eq hr
      rw [hrqQ] at hle
      have hMN : M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α N := by omega
      exact exists_den_cross (v := α) (N := N) hM hMN
  · right
    have hnot : ∀ N : ℕ, ¬(of α).TerminatedAt N := by
      intro N hN
      obtain ⟨q, hq⟩ := GenContFract.exists_rat_eq_of_terminates ⟨N, hN⟩
      exact hrat ⟨q, hq⟩
    let N := M + 6
    have hfib : (Nat.fib (N + 1) : ℝ) ≤
        (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α N : ℝ) := by
      rw [← den_eq_aux α N]
      exact GenContFract.succ_nth_fib_le_of_nth_den
        (Or.inr (hnot (N - 1)))
    have hnat : M < Nat.fib (N + 1) := by
      have hle := Nat.le_fib_self (n := N + 1) (by dsimp [N]; omega)
      dsimp [N] at hle ⊢
      omega
    have hreal : (M : ℝ) < (Nat.fib (N + 1) : ℝ) := by exact_mod_cast hnat
    have hMNreal : (M : ℝ) < (MobiusHeisenberg.Heisenberg.ContinuedFraction.den α N : ℝ) :=
      lt_of_lt_of_le hreal hfib
    have hMN : M < MobiusHeisenberg.Heisenberg.ContinuedFraction.den α N := by exact_mod_cast hMNreal
    exact exists_den_cross (v := α) (N := N) hM hMN

end MobiusHeisenberg.Heisenberg.ContinuedFraction.Convergents
