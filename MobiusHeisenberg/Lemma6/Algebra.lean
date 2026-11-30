import Mathlib

import MobiusHeisenberg.Defs

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

/-- Real powers in the Heisenberg group: `(x,y,z)^s = (sx,sy,sz + s(s-1)xy/2)`. -/
noncomputable def rpow (g : MobiusHeisenberg.Heisenberg.Group) (s : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  ⟨s * g.x, s * g.y, s * g.z + s * (s - 1) / 2 * (g.x * g.y)⟩

@[simp] lemma rpow_x (g : MobiusHeisenberg.Heisenberg.Group) (s : ℝ) : (rpow g s).x = s * g.x := rfl

@[simp] lemma rpow_y (g : MobiusHeisenberg.Heisenberg.Group) (s : ℝ) : (rpow g s).y = s * g.y := rfl

@[simp] lemma rpow_z (g : MobiusHeisenberg.Heisenberg.Group) (s : ℝ) :
    (rpow g s).z = s * g.z + s * (s - 1) / 2 * (g.x * g.y) := rfl

/-- Ordered cocycle product for a cocycle on `ℝ`, with the earliest factor leftmost. -/
def lifted_product (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) : ℕ → ℝ → MobiusHeisenberg.Heisenberg.Group
  | 0, _ => 1
  | m + 1, t => lifted_product φ α m t * φ (t + m * α)

@[simp] lemma lifted_product_zero (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α t : ℝ) : lifted_product φ α 0 t = 1 := rfl

lemma lifted_product_succ (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (m : ℕ) (t : ℝ) :
    lifted_product φ α (m + 1) t = lifted_product φ α m t * φ (t + m * α) := rfl

lemma lifted_product_add_one (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (hφ : ∀ t, φ (t + 1) = φ t) (α : ℝ) (m : ℕ) (t : ℝ) :
    lifted_product φ α m (t + 1) = lifted_product φ α m t := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lifted_product_succ, lifted_product_succ, ih, show t + 1 + m * α = (t + m * α) + 1 by ring, hφ]

/-- On `u=r+v`, `0≤v<1`, use the integer product through `r` followed by the real power of the next factor. -/
noncomputable def interpolation (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (t u : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  lifted_product φ α ⌊u⌋₊ t * rpow (φ (t + ⌊u⌋₊ * α)) (u - ⌊u⌋₊)

lemma interp_add_one (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (hφ : ∀ t, φ (t + 1) = φ t) (α t u : ℝ) :
    interpolation φ α (t + 1) u = interpolation φ α t u := by
  unfold interpolation
  rw [lifted_product_add_one φ hφ, show t + 1 + ⌊u⌋₊ * α = (t + ⌊u⌋₊ * α) + 1 by ring, hφ]

/-- The correction `D_t(s)=A_t^{-s} C_t(Qs)` on `[0,1]`, where `A_t` is the full period product. -/
noncomputable def interpolated_correction (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (Q : ℕ) (t s : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  rpow (lifted_product φ α Q t) (-s) * interpolation φ α t (Q * s)

/-- Periodic extension of `D_t` using the fractional part of `s`. -/
noncomputable def d (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (Q : ℕ) (t s : ℝ) : MobiusHeisenberg.Heisenberg.Group :=
  interpolated_correction φ α Q t (Int.fract s)

lemma d_add_one_right (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (Q : ℕ) (t s : ℝ) :
    d φ α Q t (s + 1) = d φ α Q t s := by
  simp [d]

lemma d_add_one_left (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (hφ : ∀ t, φ (t + 1) = φ t) (α : ℝ) (Q : ℕ) (t s : ℝ) :
    d φ α Q (t + 1) s = d φ α Q t s := by
  simp only [d, interpolated_correction, interp_add_one φ hφ, lifted_product_add_one φ hφ]

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg
