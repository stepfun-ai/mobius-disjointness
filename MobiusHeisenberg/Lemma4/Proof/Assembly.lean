import MobiusHeisenberg.Lemma4.Proof.Arithmetic
import MobiusHeisenberg.Lemma4.Assembly

open Finset Complex MeasureTheory
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 800000

namespace MobiusHeisenberg.ShortInterval.TuranKubilius

open MobiusHeisenberg.ShortInterval

lemma log_pow_le_rpow_eventually (L c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, (Real.log N) ^ L ≤ (N : ℝ) ^ c := by
  have h := (isLittleO_log_rpow_rpow_atTop L hc).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound zero_lt_one, Filter.eventually_ge_atTop 1] with N hN hN1
  have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hp0 : 0 ≤ (Real.log (N : ℝ)) ^ L := Real.rpow_nonneg hl0 L
  have hr0 : 0 ≤ (N : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg N) _
  simpa [Real.norm_eq_abs, abs_of_nonneg hp0, abs_of_nonneg hr0] using hN

lemma volume_bad_le_count (Z : MobiusHeisenberg.Nilmanifold.Filtered) (Ψ : Z.group ⧸ Z.lattice_group → ℂ) (H : ℕ) (τ : ℝ) (N : ℕ) :
    MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
        ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
          τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
            ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖} ≤
      ENNReal.ofReal (MobiusHeisenberg.ShortInterval.count_starts N (MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ) : ℝ) := by
  classical
  let P := MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ
  let S := {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
      ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
        τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
          ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖}
  have hsub : S ⊆ ⋃ M ∈ (Icc N (2 * N)).filter P, Set.Ico (M : ℝ) (M + 1) := by
    intro u hu
    have huP : P ⌊u⌋₊ := by
      obtain ⟨g, hg, hlt⟩ := hu.2
      refine ⟨g, hg, ?_⟩
      simpa only [Nat.floor_add_natCast (by linarith [hu.1.1] : (0 : ℝ) ≤ u) H] using hlt
    have hM : ⌊u⌋₊ ∈ (Icc N (2 * N)).filter P := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, huP⟩
      · exact Nat.le_floor (by exact_mod_cast hu.1.1)
      · have hfu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith [hu.1.1] : (0 : ℝ) ≤ u)
        exact_mod_cast hfu.trans hu.1.2
    apply Set.mem_iUnion.mpr
    refine ⟨⌊u⌋₊, Set.mem_iUnion.mpr ⟨hM, ?_⟩⟩
    exact ⟨Nat.floor_le (by linarith [hu.1.1] : (0 : ℝ) ≤ u), Nat.lt_floor_add_one u⟩
  change MeasureTheory.volume S ≤ _
  calc
    MeasureTheory.volume S ≤ MeasureTheory.volume (⋃ M ∈ (Icc N (2 * N)).filter P, Set.Ico (M : ℝ) (M + 1)) :=
      MeasureTheory.measure_mono hsub
    _ ≤ ∑ M ∈ (Icc N (2 * N)).filter P, MeasureTheory.volume (Set.Ico (M : ℝ) (M + 1)) :=
      MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ M ∈ (Icc N (2 * N)).filter P, ENNReal.ofReal (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro M _
      simp [Real.volume_Ico]
    _ = ENNReal.ofReal (((Icc N (2 * N)).filter P).card : ℝ) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
      simp
    _ = ENNReal.ofReal (MobiusHeisenberg.ShortInterval.count_starts N P : ℝ) := rfl

lemma norm_moebius_corr_sub_f_p (Z : MobiusHeisenberg.Nilmanifold.Filtered) (g : ℤ → Z.group)
    (Ψ : Z.group ⧸ Z.lattice_group → ℂ) (hΨ : ∀ p, ‖Ψ p‖ ≤ 1) (P : Finset ℕ) (a H : ℕ) :
    ‖(∑ n ∈ Ioc a (a + H), ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)) -
        (∑ n ∈ Ioc a (a + H), (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group))‖ ≤
      ∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n| := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ Ioc a (a + H),
        (((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group) -
          (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group))‖ ≤
        ∑ n ∈ Ioc a (a + H),
          ‖(((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group) -
            (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc a (a + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n| := by
      apply Finset.sum_le_sum
      intro n _
      have he : (((μ n : ℤ) : ℂ) - (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℂ)) = (((μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℝ) : ℂ) := by
        norm_cast
      rw [← sub_mul, he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n| * ‖Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖ ≤
            |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n| * 1 :=
          mul_le_mul_of_nonneg_left (hΨ _) (abs_nonneg _)
        _ = _ := mul_one _

lemma has_big_prog_sum_f_p_to_conv_p {P : Finset ℕ} (hY : 0 < MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)
    {T : ℝ} {M H : ℕ} {lam : ℝ}
    (h : MobiusHeisenberg.ShortInterval.has_large_progression_sum (MobiusHeisenberg.ShortInterval.archimedean_twist (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P) T) M H lam) :
    MobiusHeisenberg.ShortInterval.has_large_progression_sum (MobiusHeisenberg.ShortInterval.archimedean_twist (fun n => (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n : ℝ)) T) M H (MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P * lam) := by
  obtain ⟨q, r, a, b, hMa, hab, hb, hlt⟩ := h
  refine ⟨q, r, a, b, hMa, hab, hb, ?_⟩
  let c : ℂ := ((-(1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) : ℝ) : ℂ)
  have htw (n : ℕ) : MobiusHeisenberg.ShortInterval.archimedean_twist (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P) T n = c * MobiusHeisenberg.ShortInterval.archimedean_twist (fun n => (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n : ℝ)) T n := by
    simp only [MobiusHeisenberg.ShortInterval.archimedean_twist, MobiusHeisenberg.ShortInterval.Weight.convolution_weight]
    dsimp [c]
    push_cast
    ring
  have hs : (∑ n ∈ (Ioc a b).filter (fun n => n % q = r % q), MobiusHeisenberg.ShortInterval.archimedean_twist (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P) T n) =
      c * ∑ n ∈ (Ioc a b).filter (fun n => n % q = r % q),
        MobiusHeisenberg.ShortInterval.archimedean_twist (fun n => (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n : ℝ)) T n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact htw n
  have hc : ‖c‖ = 1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P)]
  rw [hs, norm_mul, hc] at hlt
  have hlt' : lam < ‖∑ n ∈ (Ioc a b).filter (fun n => n % q = r % q),
      MobiusHeisenberg.ShortInterval.archimedean_twist (fun n => (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n : ℝ)) T n‖ / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P := by
    calc
      lam < (1 / MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum P) * ‖∑ n ∈ (Ioc a b).filter (fun n => n % q = r % q),
          MobiusHeisenberg.ShortInterval.archimedean_twist (fun n => (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum P n : ℝ)) T n‖ := hlt
      _ = _ := by ring
  have hm := (lt_div_iff₀ hY).mp hlt'
  nlinarith

lemma HasBigProgSum.of_sum {w : ℕ → ℂ} {M H : ℕ} {lam : ℝ}
    (h : lam < ‖∑ n ∈ Ioc M (M + H), w n‖) : MobiusHeisenberg.ShortInterval.has_large_progression_sum w M H lam := by
  refine ⟨1, 0, M, M + H, le_rfl, Nat.le_add_right M H, le_rfl, ?_⟩
  simpa [Nat.mod_one] using h

lemma HasBigProgSum.mono {w : ℕ → ℂ} {M H : ℕ} {lam lam' : ℝ}
    (h : MobiusHeisenberg.ShortInterval.has_large_progression_sum w M H lam) (hle : lam' ≤ lam) : MobiusHeisenberg.ShortInterval.has_large_progression_sum w M H lam' := by
  obtain ⟨q, r, a, b, hMa, hab, hb, hlt⟩ := h
  exact ⟨q, r, a, b, hMa, hab, hb, lt_of_le_of_lt hle hlt⟩

lemma LipNormLE.mono {X : Type*} {d : X → X → ℝ} {F : X → ℂ} {K K' : ℝ}
    (h : MobiusHeisenberg.Heisenberg.lip_norm_le d F K) (hKK : K ≤ K') : MobiusHeisenberg.Heisenberg.lip_norm_le d F K' := by
  obtain ⟨B, L, hL, hB, hLip, hBL⟩ := h
  exact ⟨B, L, hL, hB, hLip, hBL.trans hKK⟩

lemma bad_start_transfer {Z : MobiusHeisenberg.Nilmanifold.Filtered} {Ψ : Z.group ⧸ Z.lattice_group → ℂ}
    {P : Finset ℕ} {H M : ℕ} {τ δ : ℝ}
    (hΨ : ∀ p, ‖Ψ p‖ ≤ 1) (hP : ∀ p ∈ P, p.Prime)
    (hδ : δ ≤ 3 * τ / 4)
    (herr : (∑ n ∈ Ioc M (M + H), |(μ n : ℝ) - MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n|) ≤ τ * H / 4)
    (hbad : MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ M) :
    ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
      δ * H ≤ ‖∑ n ∈ Ioc M (M + H), (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℂ) *
        Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖ := by
  obtain ⟨g, hg, hlt⟩ := hbad
  refine ⟨g, hg, ?_⟩
  have hd := norm_moebius_corr_sub_f_p Z g Ψ hΨ P M H
  have hs := norm_sub_norm_le
    (∑ n ∈ Ioc M (M + H), ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group))
    (∑ n ∈ Ioc M (M + H), (MobiusHeisenberg.ShortInterval.Weight.convolution_weight P n : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group))
  have hcoef := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg H)
  nlinarith

lemma exists_large_constant (Z : MobiusHeisenberg.Nilmanifold.Filtered)
    (hINV : ∀ ϵ κ : ℝ, 0 < ϵ → ϵ < 1 / 2 → 0 < κ → κ < ϵ / 20 → MobiusHeisenberg.ShortInterval.common_frequency_inverse Z ϵ κ)
    (hMAJ : ∀ ϵ κ : ℝ, 0 < ϵ → ϵ < 1 / 2 → 0 < κ → κ < ϵ / 20 → MobiusHeisenberg.ShortInterval.major_arc_bound ϵ κ)
    (B ϵ τ : ℝ) (_hB : 0 < B) (hϵ : 0 < ϵ) (hϵ' : ϵ < 1 / 2) (hτ : 0 < τ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H : ℕ,
      (N : ℝ) ^ ϵ ≤ H → (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) →
      ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) → MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ ((Real.log N) ^ B) →
      MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
          ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
            τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
              ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖} ≤
        ENNReal.ofReal (C * N * (Real.log N) ^ (-2 : ℝ)) := by
  classical
  obtain ⟨κ, K, hκ, hκeps, hK, Np, hparam⟩ :=
    exists_kappa_parameters ϵ τ hϵ hτ
  obtain ⟨b, b₀, c, hb, hb₀, hc, Ni, hinv⟩ :=
    hINV ϵ κ hϵ hϵ' hκ hκeps
  let L : ℝ := B + b₀ + b + 3
  let A : ℝ := L * b + 1
  have hLB : B + 1 < L := by dsimp [L]; linarith
  have hLb₀ : b₀ < L := by dsimp [L]; linarith
  have hL2 : 2 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C₀, Nm, hMaj⟩ := hMAJ ϵ κ hϵ hϵ' hκ hκeps A hA
  let Cm : ℝ := max 0 C₀ + 1
  have hC₀Cm : C₀ ≤ Cm := by
    dsimp [Cm]
    calc
      C₀ ≤ max 0 C₀ := le_max_right _ _
      _ ≤ max 0 C₀ + 1 := le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hCm1 : 1 ≤ Cm := by
    dsimp [Cm]
    calc
      1 ≤ max 0 C₀ + 1 := by
        simp [add_comm]
      _ = Cm := rfl
  have hlogc := log_pow_le_rpow_eventually L c hc
  have hlogone := log_pow_le_rpow_eventually A 1 zero_lt_one
  have hlogev : ∀ᶠ N : ℕ in Filter.atTop, (Cm + 1) ≤ Real.log N ∧ 4 / τ ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      ((Filter.eventually_ge_atTop (Cm + 1)).and (Filter.eventually_ge_atTop (4 / τ)))
  have hevent : ∀ᶠ N : ℕ in Filter.atTop,
      (2 ≤ N ∧ Np ≤ N ∧ Ni ≤ N ∧ Nm ≤ N ∧
        ((Cm + 1) ≤ Real.log N ∧ 4 / τ ≤ Real.log N) ∧
        (Real.log N) ^ L ≤ (N : ℝ) ^ c) ∧ (Real.log N) ^ A ≤ (N : ℝ) ^ (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop Np,
      Filter.eventually_ge_atTop Ni, Filter.eventually_ge_atTop Nm, hlogev, hlogc, hlogone] with
      N h2 hNp hNi hNm hl hlc hlo
    exact ⟨⟨h2, hNp, hNi, hNm, hl, hlc⟩, hlo⟩
  obtain ⟨Nr, hr⟩ := Filter.eventually_atTop.mp hevent
  let N₀ := max 2 Nr
  refine ⟨Cm, N₀, ?_⟩
  intro N hN H hHl hHu Ψ hΨ hLip
  rcases hr N (le_trans (le_max_right 2 Nr) hN) with
    ⟨⟨hN2, hNp, hNi, hNm, ⟨hlCm, hlτ⟩, hlc⟩, hlo⟩
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNnon : (0 : ℝ) ≤ N := by linarith
  have hlogN0 : 0 < Real.log N := by linarith
  have hlogN1 : 1 ≤ Real.log N := by linarith
  let ℓ : ℝ := Real.log N
  let δ : ℝ := ℓ ^ (-L)
  have hℓ0 : 0 < ℓ := hlogN0
  have hℓ1 : 1 ≤ ℓ := hlogN1
  have hpar := hparam N hNp H hHl
  rcases hpar with ⟨hYlo, hYhi, herr⟩
  have hY1 : 1 ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) := by linarith
  have hYpos : 0 < MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) := by linarith
  have hδlower : (N : ℝ) ^ (-c) ≤ δ := by
    dsimp [δ, ℓ]
    rw [Real.rpow_neg hlogN0.le L, Real.rpow_neg hNnon c]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < N) c)
      (Real.rpow_pos_of_pos hlogN0 L)).mpr hlc
  have hδupper : δ ≤ (Real.log N) ^ (-b₀) :=
    Real.rpow_le_rpow_of_exponent_le hlogN1 (by linarith)
  have hδtwo : δ ≤ ℓ ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hδone : δ ≤ ℓ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hrec : ℓ ^ (-1 : ℝ) ≤ τ / 4 := by
    have h := (div_le_iff₀ hτ).mp hlτ
    rw [Real.rpow_neg hℓ0.le, Real.rpow_one]
    rw [inv_eq_one_div, div_le_iff₀ hℓ0]
    nlinarith
  have hδτ : δ ≤ τ / 4 := hδone.trans hrec
  have hδinv : δ⁻¹ = ℓ ^ L := by
    dsimp [δ]
    rw [Real.rpow_neg hℓ0.le L]
    simp
  have hLipδ : MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ δ⁻¹ := by
    apply LipNormLE.mono hLip
    rw [hδinv]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  by_contra hnot
  have hgt : ENNReal.ofReal (Cm * N * ℓ ^ (-2 : ℝ)) <
      MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
        ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
          τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
            ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖} :=
    lt_of_not_ge hnot
  have hvol := volume_bad_le_count Z Ψ H τ N
  have hcountgt : Cm * N * ℓ ^ (-2 : ℝ) < (MobiusHeisenberg.ShortInterval.count_starts N (MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ) : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (p := Cm * N * ℓ ^ (-2 : ℝ))
      (q := (MobiusHeisenberg.ShortInterval.count_starts N (MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ) : ℝ)) (by positivity)).mp (hgt.trans_le hvol)
  have hδN : δ * N ≤ (MobiusHeisenberg.ShortInterval.count_starts N (MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ) : ℝ) := by
    calc
      δ * N ≤ ℓ ^ (-2 : ℝ) * N :=
        mul_le_mul_of_nonneg_right hδtwo (Nat.cast_nonneg N)
      _ ≤ Cm * N * ℓ ^ (-2 : ℝ) := by
        have hpow0 := Real.rpow_nonneg hℓ0.le (-2 : ℝ)
        nlinarith [mul_le_mul_of_nonneg_right hCm1 hpow0]
      _ ≤ _ := hcountgt.le
  let Qf : ℕ → Prop := fun M => ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
    δ * H ≤ ‖∑ n ∈ Ioc M (M + H), (MobiusHeisenberg.ShortInterval.Weight.convolution_weight (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) n : ℂ) *
      Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖
  have hsub : (Icc N (2 * N)).filter (MobiusHeisenberg.ShortInterval.bad_start Z Ψ H τ) ⊆ (Icc N (2 * N)).filter Qf := by
    intro M hM
    have hM' := Finset.mem_filter.mp hM
    refine Finset.mem_filter.mpr ⟨hM'.1, ?_⟩
    exact bad_start_transfer hΨ (fun p hp => prime_set_prime hp) (by linarith : δ ≤ 3 * τ / 4)
      (herr M) hM'.2
  have hcF : δ * N ≤ (MobiusHeisenberg.ShortInterval.count_starts N Qf : ℝ) := by
    apply hδN.trans
    exact_mod_cast Finset.card_le_card hsub
  obtain ⟨T, hT, hlow⟩ := hinv N hNi H hHl hHu δ hδlower hδupper Ψ hΨ hLipδ hcF
  have hHposN : 0 < H := by
    have hp : 0 < (N : ℝ) ^ ϵ := Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast (show 0 < H by exact_mod_cast (hp.trans_le hHl))
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hHposN
  have hHN : H ≤ N := by
    have h : (H : ℝ) ≤ N := by
      calc
        (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) := hHu
        _ ≤ N := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
            (by linarith : 1 - ϵ ≤ (1 : ℝ))
          convert h using 1 ; norm_num
    exact_mod_cast h
  have hNH : (N : ℝ) / H ≤ (N : ℝ) ^ (1 - ϵ) := by
    rw [div_le_iff₀ hHpos]
    have he : (N : ℝ) ^ (1 - ϵ) * (N : ℝ) ^ ϵ = N := by
      rw [← Real.rpow_add (x := (N : ℝ)) (y := 1 - ϵ) (z := ϵ) (lt_trans zero_lt_one hNpos : (0 : ℝ) < N)]
      have hexp : 1 - ϵ + ϵ = 1 := by ring
      rw [hexp, Real.rpow_one]
    have hm := mul_le_mul_of_nonneg_left hHl
      (Real.rpow_nonneg hNnon (1 - ϵ))
    rwa [he] at hm
  have hcub : ((N : ℝ) / H) ^ (3 : ℝ) ≤ (N : ℝ) ^ (3 * (1 - ϵ)) := by
    have h := Real.rpow_le_rpow (div_nonneg hNnon hHpos.le) hNH (by norm_num : (0 : ℝ) ≤ 3)
    rw [← Real.rpow_mul hNnon] at h
    simpa [mul_comm] using h
  have hδb : δ ^ b = ℓ ^ (-L * b) := by
    calc
      δ ^ b = ℓ ^ ((-L) * b) := (Real.rpow_mul hℓ0.le (-L) b).symm
      _ = ℓ ^ (-L * b) := by ring
  have hδbpos : δ ^ (-b) = ℓ ^ (L * b) := by
    calc
      δ ^ (-b) = ℓ ^ ((-L) * (-b)) := (Real.rpow_mul hℓ0.le (-L) (-b)).symm
      _ = ℓ ^ (L * b) := by ring_nf
  have hδbge : δ ^ (-b) ≤ ℓ ^ A := by
    rw [hδbpos]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by dsimp [A]; linarith)
  have hT4 : |T| ≤ (N : ℝ) ^ (4 : ℝ) := by
    calc
      |T| ≤ δ ^ (-b) * ((N : ℝ) / H) ^ (3 : ℝ) := hT
      _ ≤ ℓ ^ A * ((N : ℝ) / H) ^ (3 : ℝ) := mul_le_mul_of_nonneg_right hδbge (by positivity)
      _ ≤ ℓ ^ A * (N : ℝ) ^ (3 * (1 - ϵ)) := mul_le_mul_of_nonneg_left hcub (Real.rpow_nonneg hℓ0.le _)
      _ ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 * (1 - ϵ)) :=
        mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hNnon _)
      _ = (N : ℝ) ^ (1 + 3 * (1 - ϵ)) := by rw [Real.rpow_add (by linarith)]
      _ ≤ (N : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let Qs : ℕ → Prop := fun M => MobiusHeisenberg.ShortInterval.has_large_progression_sum (MobiusHeisenberg.ShortInterval.archimedean_twist (MobiusHeisenberg.ShortInterval.Weight.convolution_weight (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N)) T) M H (δ ^ b * H)
  have hlowQ : δ ^ b * N ≤ (MobiusHeisenberg.ShortInterval.count_starts N Qs : ℝ) := hlow
  let Qc : ℕ → Prop := fun M => MobiusHeisenberg.ShortInterval.has_large_progression_sum
    (MobiusHeisenberg.ShortInterval.archimedean_twist (fun n => (MobiusHeisenberg.ShortInterval.Weight.prime_divisor_moebius_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) n : ℝ)) T) M H (H * ℓ ^ (-A))
  have hthreshold : H * ℓ ^ (-A) ≤ MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) * (δ ^ b * H) := by
    have hrp : ℓ ^ (-A) ≤ ℓ ^ (-L * b) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by dsimp [A]; linarith)
    have hm := mul_le_mul_of_nonneg_left hrp
      (mul_nonneg (Nat.cast_nonneg H) hYpos.le)
    have hHY : (H : ℝ) ≤ H * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) := by
      have hh := mul_le_mul_of_nonneg_left hY1 (Nat.cast_nonneg H)
      nlinarith
    calc
      H * ℓ ^ (-A) ≤ (H * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N)) * ℓ ^ (-A) :=
        mul_le_mul_of_nonneg_right hHY (Real.rpow_nonneg hℓ0.le _)
      _ ≤ (H * MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N)) * ℓ ^ (-L * b) := hm
      _ = MobiusHeisenberg.ShortInterval.Weight.prime_reciprocal_sum (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N) * (δ ^ b * H) := by rw [hδb]; ring
  have hsubc : (Icc N (2 * N)).filter Qs ⊆ (Icc N (2 * N)).filter Qc := by
    intro M hM
    have hM' := Finset.mem_filter.mp hM
    refine Finset.mem_filter.mpr ⟨hM'.1, ?_⟩
    have hbig : MobiusHeisenberg.ShortInterval.has_large_progression_sum (MobiusHeisenberg.ShortInterval.archimedean_twist (MobiusHeisenberg.ShortInterval.Weight.convolution_weight (MobiusHeisenberg.ShortInterval.prime_set ϵ κ N)) T) M H (δ ^ b * H) := hM'.2
    exact HasBigProgSum.mono (has_big_prog_sum_f_p_to_conv_p hYpos hbig) hthreshold
  have hupper : (MobiusHeisenberg.ShortInterval.count_starts N Qs : ℝ) ≤ Cm * N * ℓ ^ (-A) := by
    have hcard : (MobiusHeisenberg.ShortInterval.count_starts N Qs : ℝ) ≤ (MobiusHeisenberg.ShortInterval.count_starts N Qc : ℝ) := by
      apply Nat.cast_le.mpr
      exact Finset.card_le_card hsubc
    have hmaj' : (MobiusHeisenberg.ShortInterval.count_starts N Qc : ℝ) ≤ C₀ * N * ℓ ^ (-A) := by
      simpa [ℓ] using hMaj N hNm H hHl hHN T hT4
    have hm := mul_le_mul_of_nonneg_right hC₀Cm (Nat.cast_nonneg N)
    have hm' := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hℓ0.le (-A))
    exact hcard.trans (hmaj'.trans hm')
  have hposA : 0 ≤ ℓ ^ A := Real.rpow_nonneg hℓ0.le _
  have hm₁ := mul_le_mul_of_nonneg_right hlowQ hposA
  have hm₂ := mul_le_mul_of_nonneg_right hupper hposA
  have he₁ : δ ^ b * N * ℓ ^ A = N * ℓ := by
    rw [hδb]
    calc
      ℓ ^ (-L * b) * N * ℓ ^ A = N * (ℓ ^ (-L * b) * ℓ ^ A) := by ring
      _ = N * ℓ := by
        rw [← Real.rpow_add hℓ0]
        have hexp : -L * b + A = 1 := by dsimp [A]; ring
        rw [hexp, Real.rpow_one]
  have he₂ : Cm * N * ℓ ^ (-A) * ℓ ^ A = Cm * N := by
    rw [mul_assoc, ← Real.rpow_add hℓ0]
    have hexp : -A + A = 0 := by ring
    rw [hexp, Real.rpow_zero]
    ring
  rw [he₁] at hm₁
  rw [he₂] at hm₂
  have hnells : Cm * N < N * ℓ := by
    have hlt : Cm < ℓ := by change Cm < Real.log N; linarith
    have h := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < N)
    simpa [mul_comm] using h
  exact False.elim ((not_le_of_gt hnells) (hm₁.trans hm₂))

lemma volume_bad_small_bound (Z : MobiusHeisenberg.Nilmanifold.Filtered) (Ψ : Z.group ⧸ Z.lattice_group → ℂ)
    (H : ℕ) (τ : ℝ) (N₀ : ℕ) (hN₀ : 2 ≤ N₀) (N : ℕ) (hN2 : 2 ≤ N) (hN : N ≤ N₀) :
    MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
        ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
          τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
            ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖} ≤
      ENNReal.ofReal ((2 * (Real.log N₀) ^ 2) * N * (Real.log N) ^ (-2 : ℝ)) := by
  classical
  have hN0pos : (2 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hN2pos : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (1 : ℝ) ≤ N := by linarith
  have hN0rpos : (1 : ℝ) ≤ N₀ := by linarith
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlN₀ : 0 < Real.log N₀ := Real.log_pos (by linarith)
  have hlelog : Real.log N ≤ Real.log N₀ := Real.log_le_log (by linarith) (by exact_mod_cast hN)
  have hv : MeasureTheory.volume {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
        ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
          τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
            ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖} ≤
      ENNReal.ofReal (N : ℝ) := by
    apply (MeasureTheory.measure_mono (show {u : ℝ | u ∈ Set.Icc (N : ℝ) (2 * N) ∧
        ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
          τ * H < ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊,
            ((μ n : ℤ) : ℂ) * Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖} ⊆ Set.Icc (N : ℝ) (2 * N) from fun _ h => h.1)).trans
    rw [Real.volume_Icc, show 2 * (N : ℝ) - N = N by ring]
  have hsq : (Real.log N) ^ 2 ≤ (Real.log N₀) ^ 2 := pow_le_pow_left₀ hlN.le hlelog 2
  have hinv : ((Real.log N₀) ^ 2)⁻¹ ≤ ((Real.log N) ^ 2)⁻¹ :=
    (inv_le_inv₀ (sq_pos_of_pos hlN₀) (sq_pos_of_pos hlN)).mpr hsq
  have hpowN : (Real.log N) ^ (-2 : ℝ) = ((Real.log N) ^ 2)⁻¹ := by
    calc
      (Real.log N) ^ (-2 : ℝ) = (Real.log N ^ (2 : ℝ))⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num]
        exact Real.rpow_neg hlN.le (2 : ℝ)
      _ = _ := by rw [Real.rpow_two]
  have hfactor : 0 ≤ (2 * (Real.log N₀) ^ 2) * (N : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hinv hfactor
  have heq : ((2 * (Real.log N₀) ^ 2) * (N : ℝ)) * ((Real.log N₀) ^ 2)⁻¹ = 2 * N := by
    field_simp [ne_of_gt (sq_pos_of_pos hlN₀)]
  rw [heq] at hm
  apply hv.trans
  apply ENNReal.ofReal_le_ofReal
  rw [hpowN]
  linarith

end MobiusHeisenberg.ShortInterval.TuranKubilius
