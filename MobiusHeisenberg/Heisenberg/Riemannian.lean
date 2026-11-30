import MobiusHeisenberg.Heisenberg.QuotientMetric

open scoped NNReal Topology

open Set Filter Matrix

namespace MobiusHeisenberg

namespace Heisenberg.Group

/-- Norm on the Lie algebra determined by the Gram matrix `B`. -/
noncomputable def bnorm (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ B.mulVec v)

/-- Two-sided comparison between the `B`-norm and the coordinate `ℓ¹` norm. -/
structure MetricBounds (B : Matrix (Fin 3) (Fin 3) ℝ) (κ M : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ
  M_nonneg : 0 ≤ M
  lower : ∀ v : Fin 3 → ℝ, |v 0| + |v 1| + |v 2| ≤ κ * bnorm B v
  upper : ∀ v : Fin 3 → ℝ, bnorm B v ≤ M * (|v 0| + |v 1| + |v 2|)

/-- Speed of a path in a left-invariant Riemannian metric. -/
noncomputable def speed (B : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ → Group) (t : ℝ) : ℝ :=
  bnorm B (velocity γ t)

lemma path_length_eq_integral_speed (B : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ → Group) :
    path_length B γ = ∫ t in (0 : ℝ)..1, speed B γ t := rfl

@[simp] lemma velocity_zero (γ : ℝ → Group) (t : ℝ) :
    velocity γ t 0 = deriv (fun s => (γ s).x) t := rfl

@[simp] lemma velocity_one (γ : ℝ → Group) (t : ℝ) :
    velocity γ t 1 = deriv (fun s => (γ s).y) t := rfl

@[simp] lemma velocity_two (γ : ℝ → Group) (t : ℝ) :
    velocity γ t 2 = deriv (fun s => (γ s).z) t - (γ t).x * deriv (fun s => (γ s).y) t := rfl

/-- Lengths of coordinatewise `C¹` paths between two group elements. -/
def path_lengths (B : Matrix (Fin 3) (Fin 3) ℝ) (g h : Group) : Set ℝ :=
  {r : ℝ | ∃ γ : ℝ → Group, ContDiff ℝ 1 (fun s => (γ s).x) ∧ ContDiff ℝ 1 (fun s => (γ s).y) ∧
    ContDiff ℝ 1 (fun s => (γ s).z) ∧ γ 0 = g ∧ γ 1 = h ∧ r = path_length B γ}

lemma rdist_eq_s_inf (B : Matrix (Fin 3) (Fin 3) ℝ) (g h : Group) :
    riemannian_distance B g h = sInf (path_lengths B g h) := rfl

end Heisenberg.Group

namespace Heisenberg.Nilmanifold

/-- Unpacking of the infimum defining the quotient Riemannian distance. -/
def rep_dists (B : Matrix (Fin 3) (Fin 3) ℝ) (p q : MobiusHeisenberg.Heisenberg.Nilmanifold) : Set ℝ :=
  {r : ℝ | ∃ g h : MobiusHeisenberg.Heisenberg.Group, mk g = p ∧ mk h = q ∧ r = MobiusHeisenberg.Heisenberg.Group.riemannian_distance B g h}

lemma rdist_eq_s_inf (B : Matrix (Fin 3) (Fin 3) ℝ) (p q : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    riemannian_distance B p q = sInf (rep_dists B p q) := rfl

end Heisenberg.Nilmanifold

end MobiusHeisenberg

