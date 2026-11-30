import Mathlib
import MobiusHeisenberg.Defs


namespace MobiusHeisenberg


namespace ShortInterval.Weight

open Finset
open scoped ArithmeticFunction.Moebius

/-- The normalizing sum `Y₀ = ∑_{p∈P} 1/p`. -/
noncomputable def prime_reciprocal_sum (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

def prime_divisor_moebius_sum (P : Finset ℕ) (n : ℕ) : ℤ := ∑ p ∈ P with p ∣ n, μ (n / p)

/-- The replacement weight `-Y₀⁻¹(1_P * μ)` used in Lemma 4. -/
noncomputable def convolution_weight (P : Finset ℕ) (n : ℕ) : ℝ := -(prime_divisor_moebius_sum P n : ℝ) / prime_reciprocal_sum P

/-- Primes `p` with `y < p ≤ w`. -/
noncomputable def primes_between (y w : ℝ) : Finset ℕ := {p ∈ Ioc ⌊y⌋₊ ⌊w⌋₊ | p.Prime}

end ShortInterval.Weight


section

open Finset Complex
open scoped ArithmeticFunction.Moebius

namespace ShortInterval

/-- The prime set `𝒫 = {p : N^κ < p ≤ N^{ϵ/10}}` from Lemma 4. -/
noncomputable def prime_set (ϵ κ : ℝ) (N : ℕ) : Finset ℕ :=
  Weight.primes_between ((N : ℝ) ^ κ) ((N : ℝ) ^ (ϵ / 10))

/-- Multiplication of an arithmetic weight by `n^{-iT}`. -/
noncomputable def archimedean_twist (w : ℕ → ℝ) (T : ℝ) (n : ℕ) : ℂ := (w n : ℂ) * (n : ℂ) ^ (-(T * I))

/-- Existence of a subprogression of `(M,M+H]` on which the `w`-sum has norm greater than `lam`. -/
def has_large_progression_sum (w : ℕ → ℂ) (M H : ℕ) (lam : ℝ) : Prop :=
  ∃ q r a b : ℕ, M ≤ a ∧ a ≤ b ∧ b ≤ M + H ∧
    lam < ‖∑ n ∈ (Ioc a b).filter (fun n => n % q = r % q), w n‖

open Classical in
/-- Number of integers in `[N,2N]` satisfying a predicate. -/
noncomputable def count_starts (N : ℕ) (p : ℕ → Prop) : ℕ := ((Icc N (2 * N)).filter p).card

/-- [3, Theorem 3.1(ii)] bounds by `C N (log N)^{-A}` the starts whose maximal progression sum of the twisted weight `1_𝒫 * μ` exceeds `H (log N)^{-A}`. -/
def major_arc_bound (ϵ κ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ H : ℕ, (N : ℝ) ^ ϵ ≤ H → H ≤ N →
    ∀ T : ℝ, |T| ≤ (N : ℝ) ^ (4 : ℝ) →
      (count_starts N (fun M => has_large_progression_sum
          (archimedean_twist (fun n => (Weight.prime_divisor_moebius_sum (prime_set ϵ κ N) n : ℝ)) T) M H
          (H * Real.log N ^ (-A))) : ℝ) ≤ C * N * Real.log N ^ (-A)

/-- A collection of large nilsequence correlations forces a single major-arc frequency `T` with correspondingly many large progression sums. -/
def common_frequency_inverse (Z : MobiusHeisenberg.Nilmanifold.Filtered) (ϵ κ : ℝ) : Prop :=
  ∃ b b₀ c : ℝ, 0 < b ∧ 0 < b₀ ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H : ℕ,
    (N : ℝ) ^ ϵ ≤ H → (H : ℝ) ≤ (N : ℝ) ^ (1 - ϵ) → ∀ δ : ℝ, (N : ℝ) ^ (-c) ≤ δ →
    δ ≤ Real.log N ^ (-b₀) → ∀ Ψ : Z.group ⧸ Z.lattice_group → ℂ, (∀ p, ‖Ψ p‖ ≤ 1) → MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance Ψ δ⁻¹ →
    δ * N ≤ (count_starts N (fun M => ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧
        δ * H ≤ ‖∑ n ∈ Ioc M (M + H), (Weight.convolution_weight (prime_set ϵ κ N) n : ℂ) *
          Ψ ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)‖) : ℝ) →
    ∃ T : ℝ, |T| ≤ δ ^ (-b) * ((N : ℝ) / H) ^ (3 : ℝ) ∧
      δ ^ b * N ≤ (count_starts N (fun M => has_large_progression_sum
        (archimedean_twist (Weight.convolution_weight (prime_set ϵ κ N)) T) M H (δ ^ b * H)) : ℝ)

/-- The major-arc input [3, Theorem 3.1(ii)] for the weight `1_𝒫 * μ`, in the parameter range used by Lemma 4. -/
def major_arc_estimate : Prop :=
  ∀ ϵ κ : ℝ, 0 < ϵ → ϵ ≤ 1 → 0 < κ → κ < ϵ / 20 → major_arc_bound ϵ κ

/-- The common-frequency inverse input for Lemma 4 in degree at most two, obtained by following the proofs of [3, Theorems 4.2(ii),(iii) and 4.8]; it is not a theorem printed in [3]. -/
def manuscript_common_frequency_inverse : Prop :=
  ∀ Z : MobiusHeisenberg.Nilmanifold.Filtered, Z.d ≤ 2 → ∀ ϵ κ : ℝ, 0 < ϵ → ϵ < 1 / 2 → 0 < κ → κ < ϵ / 20 →
    common_frequency_inverse Z ϵ κ

end ShortInterval

end

end MobiusHeisenberg
