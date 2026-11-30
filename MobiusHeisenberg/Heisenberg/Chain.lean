import Mathlib

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Chain

variable {X Y : Type*}

/-- Sum of the gauge along a chain, including its two endpoint steps. -/
def cost (d : X → X → ℝ≥0) (x : X) (l : List X) (y : X) : ℝ≥0 :=
  ((x :: l).zipWith d (l ++ [y])).sum

/-- Infimum of chain costs, with finite lists as intermediate points. -/
noncomputable def cdist (d : X → X → ℝ≥0) (x y : X) : ℝ≥0 := ⨅ l : List X, cost d x l y

lemma coe_cdist_eq_dist_of_pre_nn_dist (d : X → X → ℝ≥0) (h0 : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (x y : X) :
    (cdist d x y : ℝ) =
      @dist X (@PseudoMetricSpace.toDist X (PseudoMetricSpace.ofPreNNDist d h0 hs)) x y := rfl

end Heisenberg.Chain

namespace Heisenberg.Chain

variable {X : Type*} {Γ : Type*} [_root_.Group Γ] [MulAction Γ X]

/-- Minimum chain cost after moving the first endpoint through the group action. -/
noncomputable def qdist (Γ : Type*) [_root_.Group Γ] [MulAction Γ X] (d : X → X → ℝ≥0) (x y : X) : ℝ≥0 :=
  ⨅ γ : Γ, cdist d (γ • x) y

end Heisenberg.Chain

end MobiusHeisenberg
