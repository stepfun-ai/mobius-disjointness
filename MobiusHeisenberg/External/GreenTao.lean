import Mathlib
import MobiusHeisenberg.Defs
import MobiusHeisenberg.External.KMT


open Finset
open scoped fwdDiff ComplexConjugate ArithmeticFunction.Moebius

namespace MobiusHeisenberg

namespace Literature.GreenTao

/-- The smoothness bound `‖u‖_{C^∞[M]} ≤ B`: the weighted norms of `Δʲu(0)` for `j ≥ 1` are at most `B`. -/
def smoothness_norm_le (u : ℤ → UnitAddCircle) (M : ℕ) (B : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ‖(Δ_[(1 : ℤ)])^[j] u 0‖ * (M : ℝ) ^ j ≤ B

/-- Filtered-nilmanifold data used in [1, Proposition 2.1], including polynomial orbits, Haar means, horizontal characters and quantitative equidistribution. -/
structure LeibmanData (X : Type*) (d m C₀ : ℕ) (Q : ℝ) where
  orbits : Set (ℤ → X)
  affine_mem : ∀ o ∈ orbits, ∀ a b : ℤ, (fun n : ℤ => o (a + b * n)) ∈ orbits
  IsLip : (X → ℂ) → ℝ → Prop
  bound : ∀ {F : X → ℂ} {L : ℝ}, IsLip F L → ∀ x, ‖F x‖ ≤ L
  mean : (X → ℂ) → ℂ
  chars : ℝ → Set (X → UnitAddCircle)
  chars_card : ∀ B : ℝ, 0 ≤ B → ∃ s : Finset (X → UnitAddCircle),
    (∀ η ∈ chars B, η ∈ s) ∧ (s.card : ℝ) ≤ (2 * B + 1) ^ m
  chars_nsmul : ∀ {B : ℝ} {η : X → UnitAddCircle} (q : ℕ), η ∈ chars B → q • η ∈ chars (q * B)
  chars_nsmul_ne : ∀ {B : ℝ} {η : X → UnitAddCircle} (q : ℕ), η ∈ chars B → η ≠ 0 → 1 ≤ q →
    q • η ≠ 0
  char_poly : ∀ {B : ℝ} {η : X → UnitAddCircle} {o : ℤ → X}, η ∈ chars B → o ∈ orbits →
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ n : ℤ, η (o n) = ((p.eval (n : ℝ) : ℝ) : UnitAddCircle)
  /-- A Lipschitz, mean-zero function equal to one on a specified level-set neighborhood of a nontrivial horizontal character. -/
  bump : ∀ {B : ℝ} {η : X → UnitAddCircle}, 1 ≤ B → η ∈ chars B → η ≠ 0 →
    ∀ θ₀ : UnitAddCircle, ∃ F : X → ℂ, IsLip F (C₀ * B) ∧ mean F = 0 ∧
      ∀ x, ‖η x - θ₀‖ ≤ 1 / 10 → F x = 1
  leibman : ∀ {o : ℤ → X} {F : X → ℂ} {L δ : ℝ} {M : ℕ}, o ∈ orbits → IsLip F L →
    0 < δ → δ < 1 / 2 → Q ≤ 1 / δ → 1 ≤ M →
    δ * L * M < ‖∑ n ∈ Icc 1 M, F (o (n : ℤ)) - M * mean F‖ →
    ∃ η ∈ chars (C₀ / δ ^ C₀), η ≠ 0 ∧
      smoothness_norm_le (fun n => η (o n)) M (C₀ / δ ^ C₀)
  leibman₂ : ∀ {o₁ o₂ : ℤ → X} {F₁ F₂ : X → ℂ} {L₁ L₂ δ : ℝ} {M : ℕ}, o₁ ∈ orbits → o₂ ∈ orbits →
    IsLip F₁ L₁ → IsLip F₂ L₂ → 0 < δ → δ < 1 / 2 → Q ≤ 1 / δ → 1 ≤ M →
    δ * (L₁ * L₂) * M <
      ‖∑ n ∈ Icc 1 M, F₁ (o₁ (n : ℤ)) * conj (F₂ (o₂ (n : ℤ))) - M * (mean F₁ * conj (mean F₂))‖ →
    ∃ η₁ ∈ chars (C₀ / δ ^ C₀), ∃ η₂ ∈ chars (C₀ / δ ^ C₀), (η₁ ≠ 0 ∨ η₂ ≠ 0) ∧
      smoothness_norm_le (fun n => η₁ (o₁ n) + η₂ (o₂ n)) M (C₀ / δ ^ C₀)

namespace LeibmanData

variable {X : Type*} {d m C₀ : ℕ} {Q : ℝ}

/-- Total equidistribution on `[N]`, tested against Lipschitz observables on long arithmetic progressions. -/
def totally_equidistributed (D : LeibmanData X d m C₀ Q) (o : ℤ → X) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ (F : X → ℂ) (L : ℝ), D.IsLip F L → ∀ a r M : ℕ, 1 ≤ a → 1 ≤ r → 1 ≤ M →
    a + r * (M - 1) ≤ N → δ * N ≤ M →
    ‖∑ j ∈ range M, F (o ((a + r * j : ℕ) : ℤ)) - M * D.mean F‖ ≤ δ * L * M

end LeibmanData

end Literature.GreenTao

namespace Nilsequence.GrowthComparison

open MobiusHeisenberg.Literature.GreenTao

/-- Equation (12): one periodic model controls the integrated residue-class discrepancy of `μ - θ` on windows of length `N^{1-ρ′}` to `N`. -/
def windowed_average_comparison : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < 1 / 100 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ (N : ℝ) ^ ρ' →
    ∃ θ ∈ MobiusHeisenberg.PeriodicModel.theta_class N q, ∀ H : ℝ, (N : ℝ) ^ (1 - ρ') ≤ H → H ≤ N →
      1 / (N : ℝ) * ∫ x in (N : ℝ)..2 * (N : ℝ), ∑ a ∈ range q,
        |MobiusHeisenberg.Literature.KMT.window_residue_sum (fun n => ((μ n : ℤ) : ℝ) - θ n) q a x H| ≤ Real.sqrt ε * H + 4 * q

/-- The progression form of Möbius orthogonality [1, Proposition 2.1], with a saving `1/T` on totally equidistributed nilsequences. -/
def moebius_orthogonality_prefix (d m C₀ : ℕ) : Prop :=
  ∃ A : ℕ, ∀ (X : Type) (Q : ℝ) (D : MobiusHeisenberg.Literature.GreenTao.LeibmanData X d m C₀ Q) (T δ L : ℝ) (N₀ l a A₀ B₀ : ℕ)
    (o : ℤ → X) (F : X → ℂ),
    2 ≤ T → Q ≤ T → Real.log N₀ ≤ T → T ^ A ≤ N₀ → B₀ ≤ N₀ →
    0 < δ → δ * T ^ A ≤ 1 → 1 ≤ l → (l : ℝ) ≤ Q →
    o ∈ D.orbits → D.totally_equidistributed o δ N₀ → D.IsLip F L → D.mean F = 0 →
    ‖∑ n ∈ (Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l]),
        ((μ n : ℤ) : ℂ) * F (o (n : ℤ))‖ ≤ L * N₀ / T

/-- A periodic weight contributes at most `|θ(a)| δ L` times the progression length against a mean-zero, totally equidistributed observable. -/
def periodic_weight_equidistribution (d m C₀ : ℕ) : Prop :=
  ∀ (X : Type) (Q : ℝ) (D : MobiusHeisenberg.Literature.GreenTao.LeibmanData X d m C₀ Q) (δ L : ℝ) (N₀ l a A₀ B₀ : ℕ)
    (o : ℤ → X) (F : X → ℂ) (θ : ℕ → ℝ), (∀ n, θ (n + l) = θ n) → 1 ≤ l → B₀ ≤ N₀ →
    D.totally_equidistributed o δ N₀ → D.IsLip F L → D.mean F = 0 →
    δ * N₀ ≤ #((Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l])) →
    ‖∑ n ∈ (Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l]), (θ n : ℂ) * F (o (n : ℤ))‖ ≤
      |θ a| * δ * L * #((Ioc A₀ B₀).filter (fun n => n ≡ a [MOD l]))

/-- Green–Tao factorization [2, Theorem 1.19], with the conjugation and metric estimates of [1, Section 2], expressed as an error `C/M` on windows of length about `N/M³`. -/
def factorization_model {Z : Type*} (LipZ : (Z → ℂ) → ℝ → Prop) (𝒪 : Set (ℕ → Z)) (d m C₀ : ℕ) : Prop :=
  ∃ b C : ℝ, 0 < b ∧ 1 ≤ C ∧ ∀ A : ℝ, 0 < A → ∃ CA M₁ : ℝ, 1 ≤ CA ∧
    ∀ (N : ℕ) (M₀ : ℝ), M₁ ≤ M₀ → 2 ≤ M₀ → ∀ o ∈ 𝒪, ∃ (M : ℝ) (q : ℕ),
      M₀ ≤ M ∧ M ≤ M₀ ^ CA ∧ 1 ≤ q ∧ (q : ℝ) ≤ M ∧
      ∀ Ψ : Z → ℂ, (∀ z, ‖Ψ z‖ ≤ 1) → LipZ Ψ M₀ → ∀ a < q, ∀ x ∈ Ico N (2 * N),
        ∃ (X : Type) (D : MobiusHeisenberg.Literature.GreenTao.LeibmanData X d m C₀ (M ^ C)) (o' : ℤ → X) (V₀ : X → ℂ) (c : ℂ),
          o' ∈ D.orbits ∧ D.totally_equidistributed o' (M ^ (C - b * A)) (3 * N) ∧
          D.IsLip V₀ (M ^ C) ∧ D.mean V₀ = 0 ∧ ‖c‖ ≤ 1 ∧
          ∀ n ∈ Ioc x (x + ⌊(N : ℝ) / M ^ 3⌋₊), n % q = a →
            ‖Ψ (o n) - (V₀ (o' (n : ℤ)) + c)‖ ≤ C / M

end Nilsequence.GrowthComparison

namespace Nilmanifold.Filtered

/-- Polynomial nilsequences on a filtered nilmanifold, indexed by natural numbers. -/
def polynomial_orbits (Z : MobiusHeisenberg.Nilmanifold.Filtered) : Set (ℕ → Z.group ⧸ Z.lattice_group) :=
  {o | ∃ g : ℤ → Z.group, Z.IsPolynomial g ∧ ∀ n : ℕ, o n = ((g (n : ℤ) : Z.group) : Z.group ⧸ Z.lattice_group)}

end Nilmanifold.Filtered

namespace Nilsequence.GrowthComparison

/-- Specialization of `factorization_model` to the polynomial orbits of every filtered nilmanifold. -/
def factorization : Prop :=
  ∀ Z : MobiusHeisenberg.Nilmanifold.Filtered,
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ factorization_model (MobiusHeisenberg.Heisenberg.lip_norm_le Z.quotient_distance) (MobiusHeisenberg.Nilmanifold.Filtered.polynomial_orbits Z) Z.d Z.D C₀

end Nilsequence.GrowthComparison

namespace Literature.GreenTao

/-- Möbius orthogonality [1, Proposition 2.1], for every dimension, degree bound and admissible `C₀`. -/
def moebius_orthogonality : Prop :=
  ∀ d m C₀ : ℕ, 1 ≤ C₀ → MobiusHeisenberg.Nilsequence.GrowthComparison.moebius_orthogonality_prefix d m C₀

end Literature.GreenTao

end MobiusHeisenberg
