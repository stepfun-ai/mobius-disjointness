import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import Mathlib
import MobiusHeisenberg.Lemma2.Assembly
import MobiusHeisenberg.Lemma2.LipschitzApprox
import MobiusHeisenberg.Lemma2.CoveringNumber.Proof
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Lemma2.Eq7
import MobiusHeisenberg.Heisenberg.ProductEstimates
import MobiusHeisenberg.Lemma2.Eq8
import MobiusHeisenberg.External.SiegelWalfisz
import MobiusHeisenberg.Lemma2.Eq10
import MobiusHeisenberg.Lemma2.Proof.Density

open Finset Filter
open scoped NNReal ENNReal ArithmeticFunction.Moebius Manifold ContDiff Topology

namespace MobiusHeisenberg.PeriodicModel.Removal

lemma norm_theta_coe_le {N q n : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (θ : ℕ → ℝ) (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) :
    ‖(θ n : ℂ)‖ ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
  rcases hθ with ⟨χ, κ, hκ, hθ⟩
  rw [hθ n]
  split_ifs with hsq
  · let d := Nat.gcd n q
    have hd : d ∣ q := Nat.gcd_dvd_right n q
    have hk : |κ d| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
      rcases hκ d hd hsq with h | h
      · rw [h]
        exact MobiusHeisenberg.PeriodicModel.Coefficient.abs_le hN hq hd (χ d)
      · rw [h]
        simp only [abs_zero]
        positivity
    have hmu : |(((μ d : ℤ) : ℝ))| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hchar : |χ d ((n / d : ℕ) : ZMod (q / d))| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        DirichletCharacter.norm_le_one (χ d) ((n / d : ℕ) : ZMod (q / d))
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [abs_mul, abs_mul]
    calc
      |(((μ d : ℤ) : ℝ))| * |κ d| *
          |χ d ((n / d : ℕ) : ZMod (q / d))| ≤
          1 * |κ d| * 1 :=
        mul_le_mul
          (mul_le_mul hmu (le_refl _) (abs_nonneg _) zero_le_one)
          hchar (abs_nonneg _) (by positivity)
      _ = |κ d| := by ring
      _ ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := hk
  · simpa using (show (0 : ℝ) ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) by positivity)

/-- Approximation error in the normalized character correlation. -/
lemma corr_sub_norm_le {X : Type*} {ι : Type*} (S : ι → X → X)
    {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (θ : ℕ → ℝ) (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q)
    (F G : X → ℂ) (δ : ℝ)
    (hFG : ∀ x, ‖F x - G x‖ ≤ δ) (α : ι) (z : X) :
    ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * F ((S α)^[n] z) -
      (1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * G ((S α)^[n] z)‖ ≤
      (1 + (q : ℝ) / (3 * (N : ℝ))) * δ := by
  have hterm : ∀ n ∈ Finset.Ioc N (2 * N),
      ‖(θ n : ℂ) * F ((S α)^[n] z) - (θ n : ℂ) * G ((S α)^[n] z)‖ ≤
        (1 + (q : ℝ) / (3 * (N : ℝ))) * δ := by
    intro n hn
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (norm_theta_coe_le (n := n) hN hq θ hθ) (hFG _)
      (norm_nonneg _) (by positivity)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc
    ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * F ((S α)^[n] z) -
        (1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * G ((S α)^[n] z)‖ =
      (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ioc N (2 * N),
        ((θ n : ℂ) * F ((S α)^[n] z) - (θ n : ℂ) * G ((S α)^[n] z))‖ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one,
        Complex.norm_natCast]
    _ ≤ (1 / (N : ℝ)) *
        ∑ _n ∈ Finset.Ioc N (2 * N), (1 + (q : ℝ) / (3 * (N : ℝ))) * δ :=
      mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
    _ = (1 + (q : ℝ) / (3 * (N : ℝ))) * δ := by
      simp [Nat.cast_sub (by omega : N ≤ 2 * N)]
      field_simp [hN0]
      ring

lemma sum_ioc_div {N d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc N (2 * N), if d ∣ n then f (n / d) else 0) =
      ∑ m ∈ Finset.Ioc (N / d) (2 * N / d), f m := by
  classical
  symm
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun m _ => d * m)
  · intro m hm
    rcases Finset.mem_Ioc.mp hm with ⟨hlo, hhi⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Ioc.mpr
      constructor
      · have h := (Nat.div_lt_iff_lt_mul hd).mp hlo
        nlinarith
      · have h := (Nat.le_div_iff_mul_le hd).mp hhi
        nlinarith
    · exact dvd_mul_right d m
  · intro m₁ hm₁ m₂ hm₂ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hdn⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hlo, hhi⟩
    refine ⟨n / d, ?_, Nat.mul_div_cancel' hdn⟩
    apply Finset.mem_Ioc.mpr
    constructor
    · exact Nat.div_lt_div_of_lt_of_dvd hdn hlo
    · exact Nat.div_le_div_right hhi
  · intro m hm
    simp [Nat.mul_div_cancel_left m hd]

lemma sum_ioc_mul_bij {N d : ℕ} (hd : 0 < d) (f g : ℕ → ℂ)
    (hfg : ∀ m, f m = g (d * m)) :
    (∑ m ∈ Finset.Ioc (N / d) (2 * N / d), f m) =
      ∑ n ∈ Finset.Ioc N (2 * N), if d ∣ n then g n else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun m _ => d * m)
  · intro m hm
    rcases Finset.mem_Ioc.mp hm with ⟨hlo, hhi⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Ioc.mpr
      constructor
      · have h := (Nat.div_lt_iff_lt_mul hd).mp hlo
        nlinarith
      · have h := (Nat.le_div_iff_mul_le hd).mp hhi
        nlinarith
    · exact dvd_mul_right d m
  · intro m₁ hm₁ m₂ hm₂ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hdn⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hlo, hhi⟩
    refine ⟨n / d, ?_, Nat.mul_div_cancel' hdn⟩
    apply Finset.mem_Ioc.mpr
    constructor
    · exact Nat.div_lt_div_of_lt_of_dvd hdn hlo
    · exact Nat.div_le_div_right hhi
  · intro m hm
    exact hfg m

lemma sum_model_of_small_gcd {X : Type*} {ι : Type*} (S : ι → X → X)
    {N q : ℕ} (hq : 1 ≤ q) (D : ℝ) (F : X → ℂ)
    (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ)
    (θ : ℕ → ℝ)
    (hκ : ∀ d : ℕ, d ∣ q → Squarefree d → κ d = MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d) ∨ κ d = 0)
    (hθ : ∀ n : ℕ, θ n =
      if Squarefree (Nat.gcd n q) then
        ((μ (Nat.gcd n q) : ℤ) : ℝ) * κ (Nat.gcd n q) *
          χ (Nat.gcd n q) ((n / Nat.gcd n q : ℕ) : ZMod (q / Nat.gcd n q))
      else 0) (α : ι) (z : X) :
    (∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * F ((S α)^[n] z)) =
      (∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
        ∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          (((((μ d : ℤ) : ℝ) * κ d * χ d (m : ZMod (q / d))) : ℝ) : ℂ) *
            F ((S α)^[d * m] z)) +
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => ¬ (Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D)),
        (θ n : ℂ) * F ((S α)^[n] z) := by
  classical
  have hpoint (n : ℕ) :
      (if Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D then
          (θ n : ℂ) * F ((S α)^[n] z) else 0) =
        ∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
          if d ∣ n then
            (((((μ d : ℤ) : ℝ) * κ d * χ d ((n / d : ℕ) : ZMod (q / d))) : ℝ) : ℂ) *
              F ((S α)^[n] z)
          else 0 := by
    by_cases hnp : Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D
    · rw [ite_eq_left hnp, hθ n, ite_eq_left hnp.1]
      have hgdmem : Nat.gcd n q ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D := by
        apply Finset.mem_filter.mpr
        exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q, by omega⟩, hnp⟩
      symm
      calc
        (∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
            if d ∣ n then
              (((((μ d : ℤ) : ℝ) * κ d * χ d ((n / d : ℕ) : ZMod (q / d))) : ℝ) : ℂ) *
                F ((S α)^[n] z) else 0) =
          (if Nat.gcd n q ∣ n then
            (((((μ (Nat.gcd n q) : ℤ) : ℝ) * κ (Nat.gcd n q) *
              χ (Nat.gcd n q) ((n / Nat.gcd n q : ℕ) : ZMod (q / Nat.gcd n q))) : ℝ) : ℂ) *
              F ((S α)^[n] z) else 0) := by
          apply Finset.sum_eq_single (Nat.gcd n q)
          · intro d hd hne
            by_cases hdn : d ∣ n
            · simp only [ite_eq_left hdn]
              have hdmem := Finset.mem_filter.mp hd
              have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
              have hz := MobiusHeisenberg.PeriodicModel.character_term_eq_zero_of_gcd_ne hq hdvd hdn hne (χ d)
              simp [hz]
            · simp [hdn]
          · intro hnot
            exact (hnot hgdmem).elim
        _ = _ := by rw [ite_eq_left (Nat.gcd_dvd_left n q)]
    · rw [ite_eq_right hnp]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      by_cases hdn : d ∣ n
      · simp only [ite_eq_left hdn]
        have hdmem := Finset.mem_filter.mp hd
        have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
        by_cases hgd : d = Nat.gcd n q
        · subst d
          exact False.elim (hnp ⟨hdmem.2.1, hdmem.2.2⟩)
        · have hz := MobiusHeisenberg.PeriodicModel.character_term_eq_zero_of_gcd_ne hq hdvd hdn hgd (χ d)
          simp [hz]
      · simp [hdn]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Ioc N (2 * N))
    (p := fun n => Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D)]
  congr 1
  · calc
      (∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D),
          (θ n : ℂ) * F ((S α)^[n] z)) =
        ∑ n ∈ Finset.Ioc N (2 * N),
          ∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
            if d ∣ n then
              (((((μ d : ℤ) : ℝ) * κ d * χ d ((n / d : ℕ) : ZMod (q / d))) : ℝ) : ℂ) *
                F ((S α)^[n] z) else 0 :=
        by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun n hn => hpoint n)
      _ = ∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
          ∑ n ∈ Finset.Ioc N (2 * N),
            if d ∣ n then
              (((((μ d : ℤ) : ℝ) * κ d * χ d ((n / d : ℕ) : ZMod (q / d))) : ℝ) : ℂ) *
                F ((S α)^[n] z) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdmem := Finset.mem_filter.mp hd
        have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        symm
        apply sum_ioc_mul_bij hdpos
        intro m
        simp [Nat.mul_div_cancel_left m hdpos]


lemma card_small_divisors_le {q N : ℕ} (hq : 1 ≤ q) {B : ℝ}
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    ((MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B)).card : ℝ) ≤
      Real.log (N : ℝ) ^ B + 1 := by
  classical
  let D := Real.log (N : ℝ) ^ B
  let K := ⌊D⌋₊
  have hD : 0 ≤ D := Real.rpow_nonneg (by linarith) B
  have hK : (K : ℝ) ≤ D := Nat.floor_le hD
  have hsub : MobiusHeisenberg.PeriodicModel.small_divisors q D ⊆ Finset.Icc 1 K := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdv, hsq, hdle⟩
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hdv).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact Finset.mem_Icc.mpr ⟨hdpos, Nat.le_floor hdle⟩
  have hc := Finset.card_le_card hsub
  have hc' : (MobiusHeisenberg.PeriodicModel.small_divisors q D).card ≤ K := by simpa using hc
  have hc'' : ((MobiusHeisenberg.PeriodicModel.small_divisors q D).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc'
  dsimp [D, K] at hK ⊢
  linarith

lemma sum_inv_small_divisors_le {q N : ℕ} (hq : 1 ≤ q) {B : ℝ} (hB : 0 < B)
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    (∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B), 1 / (d : ℝ)) ≤
      1 + B * Real.log (Real.log (N : ℝ)) := by
  classical
  let D := Real.log (N : ℝ) ^ B
  let K := ⌊D⌋₊
  have hD : 0 ≤ D := Real.rpow_nonneg (by linarith) B
  have hD1 : 1 ≤ D := Real.one_le_rpow hlog hB.le
  have hK : (K : ℝ) ≤ D := Nat.floor_le hD
  have hsub : MobiusHeisenberg.PeriodicModel.small_divisors q D ⊆ Finset.Icc 1 K := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdv, hsq, hdle⟩
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hdv).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact Finset.mem_Icc.mpr ⟨hdpos, Nat.le_floor hdle⟩
  calc
    (∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D, 1 / (d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 K, 1 / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (harmonic K : ℝ) := by simp [harmonic_eq_sum_Icc, one_div]
    _ ≤ 1 + Real.log (K : ℝ) := harmonic_le_one_add_log K
    _ ≤ 1 + Real.log D := by
      exact add_le_add le_rfl
        (Real.log_le_log (by exact_mod_cast Nat.floor_pos.mpr hD1) hK)
    _ = 1 + B * Real.log (Real.log (N : ℝ)) := by
      rw [show D = Real.log (N : ℝ) ^ B from rfl, Real.log_rpow (by linarith)]

lemma char_orbit_sum_norm_le_window {X : Type*} {ι : Type*} (S : ι → X → X)
    {N d q : ℕ} (hd : 1 ≤ d) (hNd : 2 * d ≤ N)
    (χ : DirichletCharacter ℝ q) (F : X → ℂ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (α : ι) (z : X) :
    ‖∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
        ((χ (m : ZMod q) : ℝ) : ℂ) * F ((S α)^[d * m] z)‖ ≤
      2 * ((N : ℝ) / (d : ℝ)) := by
  have hterm : ∀ m ∈ Finset.Ioc (N / d) (2 * N / d),
      ‖((χ (m : ZMod q) : ℝ) : ℂ) * F ((S α)^[d * m] z)‖ ≤ 1 := by
    intro m hm
    rw [norm_mul]
    calc
      ‖((χ (m : ZMod q) : ℝ) : ℂ)‖ * ‖F ((S α)^[d * m] z)‖ ≤ 1 * 1 :=
        mul_le_mul (by simpa [Complex.norm_real, Real.norm_eq_abs] using
          DirichletCharacter.norm_le_one χ (m : ZMod q)) (hF1 _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb := (MobiusHeisenberg.PeriodicModel.window_nat_card_bounds hd hNd).2
  calc
    _ ≤ ∑ _m ∈ Finset.Ioc (N / d) (2 * N / d), (1 : ℝ) := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ((2 * N / d - N / d : ℕ) : ℝ) := by simp
    _ ≤ 2 * ((N : ℝ) / d) := by simpa using hb.2

lemma poly_lip_iterate {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s) (hS : MobiusHeisenberg.PeriodicModel.poly_lip S K s)
    (d : ℕ) :
    MobiusHeisenberg.PeriodicModel.poly_lip (fun α => (S α)^[d]) (K * (1 + (d : ℝ≥0)) ^ s) s := by
  intro α j
  have harg : 1 + ((d * j : ℕ) : ℝ≥0) ≤ (1 + (d : ℝ≥0)) * (1 + (j : ℝ≥0)) := by
    push_cast
    nlinarith
  have hpow := NNReal.rpow_le_rpow harg hs
  have hcoef : K * (1 + ((d * j : ℕ) : ℝ≥0)) ^ s ≤
      (K * (1 + (d : ℝ≥0)) ^ s) * (1 + (j : ℝ≥0)) ^ s := by
    calc
      _ ≤ K * ((1 + (d : ℝ≥0)) ^ s * (1 + (j : ℝ≥0)) ^ s) :=
        mul_le_mul_right (by simpa [NNReal.mul_rpow] using hpow) K
      _ = _ := by ring
  intro x y
  change edist (((S α)^[d])^[j] x) (((S α)^[d])^[j] y) ≤ _
  have h := hS α (d * j) x y
  rw [Function.iterate_mul] at h
  have hcoef' : ((K * (1 + ((d * j : ℕ) : ℝ≥0)) ^ s : ℝ≥0) : ℝ≥0∞) ≤
      (((K * (1 + (d : ℝ≥0)) ^ s) * (1 + (j : ℝ≥0)) ^ s : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast hcoef
  exact h.trans (mul_le_mul_of_nonneg_right hcoef' bot_le)

lemma model_inner_eq {X : Type*} {ι : Type*} (S : ι → X → X)
    {N q d : ℕ} (χ : DirichletCharacter ℝ (q / d)) (δ : ℝ)
    (F : X → ℂ) (α : ι) (z : X) :
    (∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
        (((((μ d : ℤ) : ℝ) * δ * χ (m : ZMod (q / d))) : ℝ) : ℂ) *
          F ((S α)^[d * m] z)) =
      (((((μ d : ℤ) : ℝ) * δ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          ((χ (m : ZMod (q / d)) : ℝ) : ℂ) * F ((S α)^[d * m] z)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  push_cast
  ring

lemma model_inner_norm_eq {X : Type*} {ι : Type*} (S : ι → X → X)
    {N q d : ℕ} (χ : DirichletCharacter ℝ (q / d)) (δ : ℝ)
    (F : X → ℂ) (α : ι) (z : X) (hd : Squarefree d) :
    ‖∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
        (((((μ d : ℤ) : ℝ) * δ * χ (m : ZMod (q / d))) : ℝ) : ℂ) *
          F ((S α)^[d * m] z)‖ =
      |δ| * ‖∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          ((χ (m : ZMod (q / d)) : ℝ) : ℂ) * F ((S α)^[d * m] z)‖ := by
  rw [model_inner_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hmu : |(((μ d : ℤ) : ℝ))| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
  rw [hmu, one_mul]

lemma model_sum_norm_le_of_bounds {X : Type*} {ι : Type*} (S : ι → X → X)
    (α : ι) (z : X) {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    {B A E C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hlog : 1 ≤ Real.log (N : ℝ))
    (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ) (F : X → ℂ)
    (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hκ : ∀ d : ℕ, d ∣ q → Squarefree d → κ d = MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d) ∨ κ d = 0)
    (hwindow : ∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B), 2 * d ≤ N)
    (hsmall : ∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
      (χ d).conductor ≤ Real.log (N : ℝ) ^ E → |κ d| ≤ C * Real.log (N : ℝ) ^ (-A))
    (hlarge : ∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
      Real.log (N : ℝ) ^ E < (χ d).conductor →
      ‖∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          ((χ d (m : ZMod (q / d)) : ℝ) : ℂ) * F ((S α)^[d * m] z)‖ ≤
        5 * ((N : ℝ) / (d : ℝ)) * Real.log (N : ℝ) ^ (-2 : ℝ)) :
    ‖∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
        ∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          (((((μ d : ℤ) : ℝ) * κ d * χ d (m : ZMod (q / d))) : ℝ) : ℂ) *
            F ((S α)^[d * m] z)‖ ≤
      2 * C * (N : ℝ) * Real.log (N : ℝ) ^ (-A) *
          (1 + B * Real.log (Real.log (N : ℝ))) +
      5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * (N : ℝ) *
          Real.log (N : ℝ) ^ (-2 : ℝ) *
          (1 + B * Real.log (Real.log (N : ℝ))) := by
  classical
  let D := Real.log (N : ℝ) ^ B
  let H := 1 + B * Real.log (Real.log (N : ℝ))
  let t := MobiusHeisenberg.PeriodicModel.small_divisors q D
  let p : ℕ → Prop := fun d => (χ d).conductor ≤ Real.log (N : ℝ) ^ E
  let f : ℕ → ℝ := fun d =>
    if p d then 2 * C * ((N : ℝ) / (d : ℝ)) * Real.log (N : ℝ) ^ (-A)
    else 5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * ((N : ℝ) / (d : ℝ)) *
      Real.log (N : ℝ) ^ (-2 : ℝ)
  have hH : (∑ d ∈ t, 1 / (d : ℝ)) ≤ H := by
    exact sum_inv_small_divisors_le hq hB hlog
  have hterm : ∀ d ∈ t,
      ‖∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          (((((μ d : ℤ) : ℝ) * κ d * χ d (m : ZMod (q / d))) : ℝ) : ℂ) *
            F ((S α)^[d * m] z)‖ ≤ f d := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdmem.1).1 (by omega)
    rw [model_inner_norm_eq S (χ d) (κ d) F α z hdmem.2.1]
    dsimp [f, p]
    split_ifs with hc
    · have hk := hsmall d hd hc
      have hw := char_orbit_sum_norm_le_window S (q := q / d) hdpos (hwindow d hd)
        (χ d) F hF1 α z
      calc
        |κ d| * _ ≤ (C * Real.log (N : ℝ) ^ (-A)) *
            (2 * ((N : ℝ) / (d : ℝ))) :=
          mul_le_mul hk hw (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hw := hlarge d hd (lt_of_not_ge hc)
      have hk : |κ d| ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
        have hsq : Squarefree d := hdmem.2.1
        have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
        rcases hκ d hdvd hsq with h | h
        · rw [h]
          exact MobiusHeisenberg.PeriodicModel.Coefficient.abs_le hN hq hdvd (χ d)
        · rw [h]
          simp only [abs_zero]
          positivity
      calc
        |κ d| * _ ≤ (1 + (q : ℝ) / (3 * (N : ℝ))) *
            (5 * ((N : ℝ) / (d : ℝ)) * Real.log (N : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul hk hw (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hsum :
      (∑ d ∈ t, f d) ≤
        2 * C * (N : ℝ) * Real.log (N : ℝ) ^ (-A) * H +
        5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * (N : ℝ) *
          Real.log (N : ℝ) ^ (-2 : ℝ) * H := by
    have hsplit : (∑ d ∈ t, f d) =
        (∑ d ∈ t.filter p, 2 * C * ((N : ℝ) / (d : ℝ)) * Real.log (N : ℝ) ^ (-A)) +
        (∑ d ∈ t.filter (fun d => ¬ p d),
          5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * ((N : ℝ) / (d : ℝ)) *
            Real.log (N : ℝ) ^ (-2 : ℝ)) := by
      simp only [f, Finset.sum_ite]
    rw [hsplit]
    have hsub1 : t.filter p ⊆ t := Finset.filter_subset _ _
    have hsub2 : t.filter (fun d => ¬ p d) ⊆ t := Finset.filter_subset _ _
    have hrec1 : (∑ d ∈ t.filter p, 1 / (d : ℝ)) ≤ H :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (by intros; positivity)).trans hH
    have hrec2 : (∑ d ∈ t.filter (fun d => ¬ p d), 1 / (d : ℝ)) ≤ H :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (by intros; positivity)).trans hH
    have heq1 : (∑ d ∈ t.filter p,
        2 * C * ((N : ℝ) / (d : ℝ)) * Real.log (N : ℝ) ^ (-A)) =
        2 * C * (N : ℝ) * Real.log (N : ℝ) ^ (-A) *
          (∑ d ∈ t.filter p, 1 / (d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      field_simp
    have heq2 : (∑ d ∈ t.filter (fun d => ¬ p d),
        5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * ((N : ℝ) / (d : ℝ)) *
          Real.log (N : ℝ) ^ (-2 : ℝ)) =
        5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * (N : ℝ) *
          Real.log (N : ℝ) ^ (-2 : ℝ) *
          (∑ d ∈ t.filter (fun d => ¬ p d), 1 / (d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos : (d : ℝ) ≠ 0 := by
        have hdA := (Finset.mem_filter.mp hd).1
        have hdmem := Finset.mem_filter.mp hdA
        have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
        have hq0 : q ≠ 0 := by omega
        exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdvd (by omega)))
      field_simp
    rw [heq1, heq2]
    have hpos1 : 0 ≤ 2 * C * (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by positivity
    have hpos2 : 0 ≤ 5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * (N : ℝ) *
        Real.log (N : ℝ) ^ (-2 : ℝ) := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left hrec1 hpos1)
      (mul_le_mul_of_nonneg_left hrec2 hpos2)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans hsum)

lemma model_sum_norm_le_of_s_wmu [Fact MobiusHeisenberg.Literature.SiegelWalfisz.coprime_moebius_character_bound] {X : Type*} [PseudoEMetricSpace X] {ι : Type*}
    (hM : MobiusHeisenberg.PeriodicModel.moment_bound)
    {CX m : ℝ} (hCX : 0 ≤ CX) (hm : 0 ≤ m)
    (hX : MobiusHeisenberg.PeriodicModel.has_poly_cover X CX m)
    {S : ι → X → X} {K : ℝ≥0} {s : ℝ} (hs : 0 ≤ s)
    (hS : MobiusHeisenberg.PeriodicModel.poly_lip S K s)
    {F : X → ℂ} {KF : ℝ≥0} (hF : LipschitzWith KF F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    {B A : ℝ} (hB : 0 < B) (hA : 0 < A) :
    ∃ (E C : ℝ) (N₀ : ℕ), 0 < E ∧ 0 ≤ C ∧
      ∀ (N q : ℕ), N₀ ≤ N → 3 ≤ N → 1 ≤ Real.log (N : ℝ) → 1 ≤ q →
        (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B), 2 * d ≤ N) →
        ∀ (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ),
          (∀ d : ℕ, d ∣ q → Squarefree d → κ d = MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d) ∨ κ d = 0) →
          ∀ (α : ι) (z : X),
          ‖∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
              ∑ mo ∈ Finset.Ioc (N / d) (2 * N / d),
                (((((μ d : ℤ) : ℝ) * κ d * χ d (mo : ZMod (q / d))) : ℝ) : ℂ) *
                  F ((S α)^[d * mo] z)‖ ≤
            (N : ℝ) * (2 * C * Real.log (N : ℝ) ^ (-A) *
                (1 + B * Real.log (Real.log (N : ℝ))) +
              5 * (1 + (q : ℝ) / (3 * (N : ℝ))) * Real.log (N : ℝ) ^ (-2 : ℝ) *
                (1 + B * Real.log (Real.log (N : ℝ)))) := by
  obtain ⟨E, hE, Nlarge, hlarge⟩ :=
    MobiusHeisenberg.PeriodicModel.LargeConductor.orbit_sum_bound hM hCX hm hX hs hS hF hF1 hB
  obtain ⟨C, hsmall⟩ :=
    MobiusHeisenberg.PeriodicModel.SmallConductor.coefficient_abs_le
      A B E hA hB hE
  refine ⟨E, |C|, Nlarge, hE, abs_nonneg C, ?_⟩
  intro N q hN hN3 hlog hq hqN hwindow χ κ hκ α z
  have hNlarge : Nlarge ≤ N := hN
  have hsmall' : ∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
      (χ d).conductor ≤ Real.log (N : ℝ) ^ E →
        |κ d| ≤ |C| * Real.log (N : ℝ) ^ (-A) := by
    intro d hd hc
    have hdmem := Finset.mem_filter.mp hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
    have hdle : (d : ℝ) ≤ Real.log (N : ℝ) ^ B := hdmem.2.2
    have hk := hsmall N hN3 q hq hqN d hdvd hdmem.2.1 hdle (χ d) hc
    have hpow : 0 ≤ Real.log (N : ℝ) ^ (-A) :=
      Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) (-A)
    rcases hκ d hdvd hdmem.2.1 with h | h
    · simpa [h] using hk.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpow)
    · simp [h]
      positivity
  have hlarge' : ∀ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q (Real.log (N : ℝ) ^ B),
      Real.log (N : ℝ) ^ E < (χ d).conductor →
      ‖∑ mo ∈ Finset.Ioc (N / d) (2 * N / d),
          ((χ d (mo : ZMod (q / d)) : ℝ) : ℂ) * F ((S α)^[d * mo] z)‖ ≤
        5 * ((N : ℝ) / (d : ℝ)) * Real.log (N : ℝ) ^ (-2 : ℝ) := by
    intro d hd hc
    have hdmem := Finset.mem_filter.mp hd
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hdmem.1).1
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : (d : ℝ) ≤ Real.log (N : ℝ) ^ B := hdmem.2.2
    have hdQ : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hdQ' : ((d * (q / d) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      have heq : d * (q / d) = q := Nat.mul_div_cancel' hdvd
      rw [heq]
      exact hqN
    have hiter : MobiusHeisenberg.PeriodicModel.poly_lip (fun α => (S α)^[d])
        (K * (1 + (d : ℝ≥0)) ^ s) s := poly_lip_iterate hs hS d
    have hh := hlarge N hNlarge d (q / d) hdpos hdQ hdle hdQ' (χ d) hc α z
    simpa only [Function.iterate_mul] using hh
  have hN1 : 1 ≤ N := by omega
  have hbound := model_sum_norm_le_of_bounds S α z hN1 hq hqN hB (abs_nonneg C) hlog
    χ κ F hF1 hκ hwindow hsmall' hlarge'
  convert hbound using 1 ; ring

lemma gcd_tail_sum_norm_le {X : Type*} {ι : Type*} (S : ι → X → X)
    {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) {D : ℝ} (hD : 1 < D)
    (θ : ℕ → ℝ) (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q) (F : X → ℂ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (α : ι) (z : X) (Cg : ℝ)
    (hcard : ∀ (N q : ℕ) (D : ℝ), 1 ≤ q → 1 < D →
      (#{n ∈ Ioc N (2 * N) | D < (Nat.gcd n q : ℝ)} : ℝ) ≤
        (Cg * N * Real.log (Real.log (3 * q)) + Real.log q) / Real.log D) :
    ‖∑ n ∈ (Finset.Ioc N (2 * N)).filter
        (fun n => ¬ (Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D)),
      (θ n : ℂ) * F ((S α)^[n] z)‖ ≤
    (1 + (q : ℝ) / (3 * (N : ℝ))) *
      ((Cg * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
        Real.log D) := by
  classical
  let s₁ := (Finset.Ioc N (2 * N)).filter (fun n => D < (Nat.gcd n q : ℝ))
  let s₂ := (Finset.Ioc N (2 * N)).filter
    (fun n => ¬ (Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D))
  have hsub : s₁ ⊆ s₂ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnD⟩
    apply Finset.mem_filter.mpr
    refine ⟨hnI, ?_⟩
    rintro ⟨_, hle⟩
    exact (not_lt_of_ge hle) hnD
  have heq : (∑ n ∈ s₁, (θ n : ℂ) * F ((S α)^[n] z)) =
      ∑ n ∈ s₂, (θ n : ℂ) * F ((S α)^[n] z) := by
    apply Finset.sum_subset hsub
    intro n hn hns1
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnp⟩
    have hnD : ¬ D < (Nat.gcd n q : ℝ) := by
      intro h
      exact hns1 (Finset.mem_filter.mpr ⟨hnI, h⟩)
    have hnsq : ¬ Squarefree (Nat.gcd n q) := by
      intro hsq
      exact hnp ⟨hsq, le_of_not_gt hnD⟩
    rcases hθ with ⟨χ, κ, hκ, hθeq⟩
    rw [hθeq n, ite_eq_right hnsq]
    simp
  rw [← heq]
  have hterm : ∀ n ∈ s₁,
      ‖(θ n : ℂ) * F ((S α)^[n] z)‖ ≤ 1 + (q : ℝ) / (3 * (N : ℝ)) := by
    intro n hn
    rw [norm_mul]
    calc
      _ ≤ (1 + (q : ℝ) / (3 * (N : ℝ))) * 1 :=
        mul_le_mul (norm_theta_coe_le (n := n) hN hq θ hθ) (hF1 _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hcard' : (s₁.card : ℝ) ≤
      (Cg * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
        Real.log D := by
    simpa [s₁] using hcard N q D hq hD
  calc
    _ ≤ ∑ n ∈ s₁, ‖(θ n : ℂ) * F ((S α)^[n] z)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s₁, (1 + (q : ℝ) / (3 * (N : ℝ))) := Finset.sum_le_sum hterm
    _ = (s₁.card : ℝ) * (1 + (q : ℝ) / (3 * (N : ℝ))) := by simp; ring
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hcard' (by positivity)

lemma normalized_corr_norm_le_of_estimates {X : Type*} {ι : Type*} (S : ι → X → X)
    {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (D : ℝ) (θ : ℕ → ℝ) (hθ : θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q)
    (F : X → ℂ) (α : ι) (z : X)
    (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ)
    (hκ : ∀ d : ℕ, d ∣ q → Squarefree d → κ d = MobiusHeisenberg.PeriodicModel.coefficient N q d (χ d) ∨ κ d = 0)
    (hθeq : ∀ n : ℕ, θ n =
      if Squarefree (Nat.gcd n q) then
        ((μ (Nat.gcd n q) : ℤ) : ℝ) * κ (Nat.gcd n q) *
          χ (Nat.gcd n q) ((n / Nat.gcd n q : ℕ) : ZMod (q / Nat.gcd n q))
      else 0)
    (E Cg : ℝ)
    (hmodel : ‖∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
        ∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
          (((((μ d : ℤ) : ℝ) * κ d * χ d (m : ZMod (q / d))) : ℝ) : ℂ) *
            F ((S α)^[d * m] z)‖ ≤ (N : ℝ) * E)
    (htail : ‖∑ n ∈ (Finset.Ioc N (2 * N)).filter
          (fun n => ¬ (Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D)),
        (θ n : ℂ) * F ((S α)^[n] z)‖ ≤
      (1 + (q : ℝ) / (3 * (N : ℝ))) *
        ((Cg * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
          Real.log D)) :
    ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Ioc N (2 * N), (θ n : ℂ) * F ((S α)^[n] z)‖ ≤
      E + (1 + (q : ℝ) / (3 * (N : ℝ))) *
        ((Cg * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
          ((N : ℝ) * Real.log D)) := by
  rw [sum_model_of_small_gcd S hq D F χ κ θ hκ hθeq α z]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc
    _ ≤ (1 / (N : ℝ)) *
        (‖∑ d ∈ MobiusHeisenberg.PeriodicModel.small_divisors q D,
            ∑ m ∈ Finset.Ioc (N / d) (2 * N / d),
              (((((μ d : ℤ) : ℝ) * κ d * χ d (m : ZMod (q / d))) : ℝ) : ℂ) *
                F ((S α)^[d * m] z)‖ +
          ‖∑ n ∈ (Finset.Ioc N (2 * N)).filter
              (fun n => ¬ (Squarefree (Nat.gcd n q) ∧ (Nat.gcd n q : ℝ) ≤ D)),
            (θ n : ℂ) * F ((S α)^[n] z)‖) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) *
        ((N : ℝ) * E + (1 + (q : ℝ) / (3 * (N : ℝ))) *
          ((Cg * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
            Real.log D)) :=
      mul_le_mul_of_nonneg_left (add_le_add hmodel htail) (by positivity)
    _ = E + (1 + (q : ℝ) / (3 * (N : ℝ))) *
        ((Cg * (N : ℝ) * Real.log (Real.log (3 * (q : ℝ))) + Real.log (q : ℝ)) /
          ((N : ℝ) * Real.log D)) := by
      field_simp [hN0]

end MobiusHeisenberg.PeriodicModel.Removal
