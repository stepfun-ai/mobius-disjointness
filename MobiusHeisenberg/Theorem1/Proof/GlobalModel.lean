import Mathlib
import MobiusHeisenberg.Lemma5.Proof
import MobiusHeisenberg.Theorem1.Heisenberg
import MobiusHeisenberg.Theorem1.Proof.RationalModel

open scoped NNReal ArithmeticFunction.Moebius
open scoped MobiusHeisenberg.Heisenberg.Metric
open Finset

namespace MobiusHeisenberg.Heisenberg.Skew.Assembly

lemma global_model_of_transfer
    {a b c : UnitAddCircle → ℝ}
    (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (L C5 : ℝ≥0)
    (hF : ∀ p, ‖F p‖ ≤ 1)
    (K N : ℕ) (B : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (CK : MobiusHeisenberg.Heisenberg.Group) {α : ℝ}
    (hconj : ∀ t : UnitAddCircle,
      MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.truncation K b) (MobiusHeisenberg.Heisenberg.Fourier.truncation K c) t *
        B (t + (α : UnitAddCircle)) = B t * CK)
    (hbound : ∀ R : ℝ, (∀ p, ‖F p‖ ≤ R) →
      ∀ p : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold, ‖F (p.1, p.2.rmul (B p.1)⁻¹)‖ ≤ R)
    (Q' R err : ℝ)
    (hPsiLip : LipschitzWith (C5 * Real.toNNReal Q' ^ 2 * L) (MobiusHeisenberg.Heisenberg.Fourier.transferred_observable B F))
    (htail : ∀ m : ℕ, m ≤ 3 * N → ∀ x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold,
      ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
          F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.truncation K b) (MobiusHeisenberg.Heisenberg.Fourier.truncation K c))
            α)^[m] x)‖ ≤ L * (C5 * (N : ℝ) ^ 2 * err))
    (hKlip : (C5 * Real.toNNReal Q' ^ 2 * L : ℝ) ≤ R)
    (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) :
    MobiusHeisenberg.Heisenberg.Skew.global_model (fun m => F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x))
      (UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) MobiusHeisenberg.Heisenberg.Skew.orbit_circle_nilmanifold N R (L * (C5 * (N : ℝ) ^ 2 * err)) := by
  let Ψ := MobiusHeisenberg.Heisenberg.Fourier.transferred_observable B F
  let o : ℕ → UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold := fun m =>
    (x.1 + m • (α : UnitAddCircle), x.2.rmul (B x.1 * CK ^ m))
  have ho : o ∈ MobiusHeisenberg.Heisenberg.Skew.orbit_circle_nilmanifold := by
    refine ⟨x.1, (α : UnitAddCircle), x.2.rmul (B x.1), CK, ?_⟩
    intro m
    simp only [o, MobiusHeisenberg.Heisenberg.Nilmanifold.rmul_rmul]
  refine ⟨Ψ, C5 * Real.toNNReal Q' ^ 2 * L, hbound 1 hF,
    by simpa only [NNReal.coe_mul, NNReal.coe_pow] using hKlip, hPsiLip, o, ho, ?_⟩
  intro m hm
  have hmN : m ≤ 3 * N := by
    have := Finset.mem_Ioc.mp hm
    omega
  have hmod := MobiusHeisenberg.Heisenberg.Fourier.exact_coboundary_model hconj F m x.1 x.2
  have htr := htail m hmN x
  calc
    ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) - Ψ (o m)‖ =
        ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) -
          F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components (MobiusHeisenberg.Heisenberg.Fourier.truncation K a) (MobiusHeisenberg.Heisenberg.Fourier.truncation K b) (MobiusHeisenberg.Heisenberg.Fourier.truncation K c))
            α)^[m] x)‖ := by
      rw [hmod]
    _ ≤ L * (C5 * (N : ℝ) ^ 2 * err) := htr

lemma global_model_ty_to_ytt
    {b : ℕ → ℂ} {N : ℕ} {R err : ℝ}
    (h : MobiusHeisenberg.Heisenberg.Skew.global_model b (UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold) MobiusHeisenberg.Heisenberg.Skew.orbit_circle_nilmanifold N R err) :
    MobiusHeisenberg.Heisenberg.Skew.global_model b (MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle) MobiusHeisenberg.Heisenberg.Skew.orbit_nilmanifold_circle_sq N R err := by
  obtain ⟨Ψ, K, hΨ, hK, hLip, o, ho, herr⟩ := h
  refine ⟨fun p => Ψ (p.2.1, p.1), K, (fun z => hΨ (z.2.1, z.1)), hK, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    have hh := hLip.dist_le_mul (p.2.1, p.1) (q.2.1, q.1)
    simp only [dist_eq_norm, Prod.dist_eq, Prod.norm_def] at hh ⊢
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hds : ‖p.2.1 - q.2.1‖ ≤
        max (dist p.1 q.1) (max ‖(p.2 - q.2).1‖ ‖(p.2 - q.2).2‖) :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact max_le hds (le_max_left _ _)
  · let o' : ℕ → MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle := fun m =>
      ((o m).2, (o m).1, 0)
    refine ⟨o', ?_, ?_⟩
    · obtain ⟨t, σ, y, c, heq⟩ := ho
      refine ⟨y, c, t, σ, 0, ?_⟩
      intro m
      simp [o', heq m]
    · intro m hm
      exact herr m hm

lemma dyadic_bound_of_global_model_at
    {a b c : UnitAddCircle → ℝ} (F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ) (α : ℝ)
    (x : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold)
    (Ψ : MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle → ℂ) (K : ℝ≥0)
    (o : ℕ → MobiusHeisenberg.Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle)
    (N : ℕ) (p δ η C3 ρ : ℝ) (hη : 0 ≤ η)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ ρ)
    (hL2 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      ∀ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ‖(1 / (N : ℂ)) *
        ∑ n ∈ Ioc N (2 * N),
          (θ n : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)‖ ≤ η)
    (herror : ℝ)
    (h3spec : ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
      ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q,
        ‖∑ n ∈ Ioc N (2 * N),
          (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)‖ ≤
          (C3 * Real.sqrt p + δ) * N)
    (herr : ∀ m ∈ Ioc N (2 * N),
      ‖F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[m] x) - Ψ (o m)‖ ≤ herror) :
    ‖(1 / (N : ℂ)) * ∑ n ∈ Ioc N (2 * N),
      ((μ n : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)‖ ≤
      η + C3 * Real.sqrt p + δ + 3 * herror := by
  classical
  obtain ⟨q, hq1, hqN, θ, hθ, hcomp⟩ := h3spec
  have hN : 0 < N := by
    by_contra hn
    have hN0 : N = 0 := by omega
    subst N
    norm_num at hqN
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq3 : q ≤ 3 * N := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hp : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at hp
    have hq3r : (q : ℝ) ≤ 3 * (N : ℝ) := hqN.trans (hp.trans (by linarith))
    exact_mod_cast hq3r
  have hθ2 := MobiusHeisenberg.PeriodicModel.theta_abs_le_two (by omega) hq1 hq3 hθ
  have hweight (n : ℕ) : ‖((μ n : ℤ) : ℂ) - (θ n : ℂ)‖ ≤ 3 := by
    calc
      ‖((μ n : ℤ) : ℂ) - (θ n : ℂ)‖ ≤
          ‖((μ n : ℤ) : ℂ)‖ + ‖(θ n : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + |θ n| := add_le_add (norm_moebius_complex_le_one n) (by
        simp [Complex.norm_real])
      _ ≤ 3 := by have := hθ2 n; linarith
  have hpoint (n : ℕ) (hn : n ∈ Ioc N (2 * N)) :
      ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ)) *
        (F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) - Ψ (o n))‖ ≤ 3 * herror := by
    rw [norm_mul]
    exact mul_le_mul (hweight n) (herr n hn) (norm_nonneg _) (by norm_num)
  let E : ℂ := ∑ n ∈ Ioc N (2 * N), (((μ n : ℤ) : ℂ) - (θ n : ℂ)) *
    (F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) - Ψ (o n))
  let D : ℂ := ∑ n ∈ Ioc N (2 * N),
    (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * Ψ (o n)
  let B : ℂ := ∑ n ∈ Ioc N (2 * N),
    (((μ n : ℤ) : ℂ) - (θ n : ℂ)) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)
  let A : ℂ := ∑ n ∈ Ioc N (2 * N),
    ((μ n : ℤ) : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)
  let C : ℂ := ∑ n ∈ Ioc N (2 * N),
    (θ n : ℂ) * F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x)
  have hA : A = B + C := by
    dsimp [A, B, C]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hB : B = E + D := by
    dsimp [B, E, D]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hE : ‖E‖ ≤ 3 * herror * N := by
    calc
      ‖E‖ ≤ ∑ n ∈ Ioc N (2 * N),
          ‖(((μ n : ℤ) : ℂ) - (θ n : ℂ)) *
            (F ((MobiusHeisenberg.Heisenberg.Skew.skew_product (MobiusHeisenberg.Heisenberg.Cocycle.of_components a b c) α)^[n] x) - Ψ (o n))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc N (2 * N), 3 * herror :=
        Finset.sum_le_sum fun n hn => hpoint n hn
      _ = 3 * herror * N := by
        simp [Nat.card_Ioc, show 2 * N - N = N by omega]
        ring
  have hD := hcomp
  have hC := hL2 q hq1 hqN θ hθ
  have hEscale : ‖(1 / (N : ℂ)) * E‖ ≤ 3 * herror := by
    rw [norm_mul, norm_div, norm_one, norm_natCast]
    calc
      1 / (N : ℝ) * ‖E‖ ≤ 1 / (N : ℝ) * (3 * herror * N) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 3 * herror := by field_simp
  have hDscale : ‖(1 / (N : ℂ)) * D‖ ≤ C3 * Real.sqrt p + δ := by
    rw [norm_mul, norm_div, norm_one, norm_natCast]
    calc
      1 / (N : ℝ) * ‖D‖ ≤ 1 / (N : ℝ) * ((C3 * Real.sqrt p + δ) * N) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = C3 * Real.sqrt p + δ := by field_simp
  calc
    ‖(1 / (N : ℂ)) * A‖ =
        ‖((1 / (N : ℂ)) * E + (1 / (N : ℂ)) * D) + (1 / (N : ℂ)) * C‖ := by
      rw [hA, hB]
      congr 1
      ring
    _ ≤ ‖(1 / (N : ℂ)) * E + (1 / (N : ℂ)) * D‖ + ‖(1 / (N : ℂ)) * C‖ :=
      norm_add_le _ _
    _ ≤ (‖(1 / (N : ℂ)) * E‖ + ‖(1 / (N : ℂ)) * D‖) + ‖(1 / (N : ℂ)) * C‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (3 * herror + (C3 * Real.sqrt p + δ)) + η :=
      add_le_add (add_le_add hEscale hDscale) hC
    _ = η + C3 * Real.sqrt p + δ + 3 * herror := by ring

end MobiusHeisenberg.Heisenberg.Skew.Assembly
