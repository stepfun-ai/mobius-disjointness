import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.Basic
import MobiusHeisenberg.Heisenberg.Algebra.HeisAux


section

open Finset

open scoped commutatorElement

noncomputable section

namespace MobiusHeisenberg

namespace Heisenberg.Group

theorem inv_mul_x (g h : Group) : (g⁻¹ * h).x = h.x - g.x := by
  change -g.x + h.x = h.x - g.x
  ring

theorem inv_mul_y (g h : Group) : (g⁻¹ * h).y = h.y - g.y := by
  change -g.y + h.y = h.y - g.y
  ring

theorem inv_mul_z (g h : Group) : (g⁻¹ * h).z = h.z - g.z - g.x * (h.y - g.y) := by
  simp only [mul_z, inv_x, inv_z]
  ring

theorem pow_rpow_one_div (g : Group) {Q : ℕ} (hQ : 1 ≤ Q) : rpow g (1 / Q) ^ Q = g := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.rpow_one_div_pow g hQ

theorem abs_ordered_product_x_le {f : ℕ → Group} {n : ℕ} {A : ℝ} (hx : ∀ i < n, |(f i).x| ≤ A) :
    |(ordered_product f n).x| ≤ n * A := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.abs_ordered_product_x_le hx

theorem abs_ordered_product_y_le {f : ℕ → Group} {n : ℕ} {B : ℝ} (hy : ∀ i < n, |(f i).y| ≤ B) :
    |(ordered_product f n).y| ≤ n * B := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.abs_ordered_product_y_le hy

theorem abs_ordered_product_z_le {f : ℕ → Group} {n : ℕ} {A B C : ℝ} (hx : ∀ i < n, |(f i).x| ≤ A)
    (hy : ∀ i < n, |(f i).y| ≤ B) (hz : ∀ i < n, |(f i).z| ≤ C) :
    |(ordered_product f n).z| ≤ n * C + (n : ℝ) * ((n : ℝ) - 1) / 2 * (A * B) := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.abs_ordered_product_z_le hx hy hz

/-- Central-coordinate comparison for two ordered products with entrywise errors `ρ₁,ρ₂,ρ₃`, contributing to (15). -/
theorem abs_ordered_product_inv_mul_ordered_product_z_le' {f f' : ℕ → Group} {n : ℕ} {A B ρ₁ ρ₂ ρ₃ : ℝ}
    (hx : ∀ i < n, |(f i).x| ≤ A) (hy : ∀ i < n, |(f i).y| ≤ B)
    (h₁ : ∀ i < n, |(f' i).x - (f i).x| ≤ ρ₁) (h₂ : ∀ i < n, |(f' i).y - (f i).y| ≤ ρ₂)
    (h₃ : ∀ i < n, |(f' i).z - (f i).z| ≤ ρ₃) :
    |((ordered_product f n)⁻¹ * ordered_product f' n).z| ≤
      n * ρ₃ + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ρ₁ * B + ρ₁ * ρ₂) +
        (n : ℝ) * ((n : ℝ) + 1) / 2 * (A * ρ₂) := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.abs_rel_z_le' hx hy h₁ h₂ h₃

theorem abs_ordered_product_inv_mul_ordered_product_x_le {f f' : ℕ → Group} {n : ℕ} {ρ : ℝ}
    (hρ : ∀ i < n, |(f' i).x - (f i).x| ≤ ρ) :
    |((ordered_product f n)⁻¹ * ordered_product f' n).x| ≤ n * ρ := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.abs_rel_x_le hρ

theorem abs_ordered_product_inv_mul_ordered_product_y_le {f f' : ℕ → Group} {n : ℕ} {ρ : ℝ}
    (hρ : ∀ i < n, |(f' i).y - (f i).y| ≤ ρ) :
    |((ordered_product f n)⁻¹ * ordered_product f' n).y| ≤ n * ρ := by
  exact MobiusHeisenberg.Heisenberg.Cocycle.Product.abs_rel_y_le hρ

end Heisenberg.Group

namespace Heisenberg.Nilmanifold

theorem mk_surjective : Function.Surjective mk := by
  exact Quotient.mk_surjective

theorem exists_rep_mem_ico (y : MobiusHeisenberg.Heisenberg.Nilmanifold) :
    ∃ g : MobiusHeisenberg.Heisenberg.Group, mk g = y ∧ g.x ∈ Set.Ico (0 : ℝ) 1 ∧ g.y ∈ Set.Ico (0 : ℝ) 1 ∧
      g.z ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep y
  let a : ℤ := -⌊g.x⌋
  let b : ℤ := -⌊g.y⌋
  let c : ℤ := -⌊g.z + (a : ℝ) * g.y⌋
  let k : MobiusHeisenberg.Heisenberg.Group := ⟨a, b, c⟩
  have hk : k ∈ MobiusHeisenberg.Heisenberg.lattice := ⟨a, b, c, rfl⟩
  refine ⟨k * g, ?_, ?_, ?_, ?_⟩
  · rw [← hg]
    apply Quotient.sound
    change QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice (k * g) g
    rw [QuotientGroup.rightRel_apply]
    have hkg : g * (k * g)⁻¹ = k⁻¹ := by simp
    rw [hkg]
    exact MobiusHeisenberg.Heisenberg.lattice.inv_mem hk
  · simp only [MobiusHeisenberg.Heisenberg.Group.mul_x]
    change (a : ℝ) + g.x ∈ Set.Ico (0 : ℝ) 1
    have ha : (a : ℝ) + g.x = Int.fract g.x := by
      dsimp only [a]
      rw [Int.cast_neg, add_comm, ← sub_eq_add_neg]
      exact Int.self_sub_floor g.x
    rw [ha]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · simp only [MobiusHeisenberg.Heisenberg.Group.mul_y]
    change (b : ℝ) + g.y ∈ Set.Ico (0 : ℝ) 1
    have hb : (b : ℝ) + g.y = Int.fract g.y := by
      dsimp only [b]
      rw [Int.cast_neg, add_comm, ← sub_eq_add_neg]
      exact Int.self_sub_floor g.y
    rw [hb]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · simp only [MobiusHeisenberg.Heisenberg.Group.mul_z]
    change (c : ℝ) + g.z + (a : ℝ) * g.y ∈ Set.Ico (0 : ℝ) 1
    have hc : (c : ℝ) + g.z + (a : ℝ) * g.y =
        Int.fract (g.z + (a : ℝ) * g.y) := by
      calc
        (c : ℝ) + g.z + (a : ℝ) * g.y =
            (c : ℝ) + (g.z + (a : ℝ) * g.y) := by ac_rfl
        _ = Int.fract (g.z + (a : ℝ) * g.y) := by
          dsimp only [c]
          rw [Int.cast_neg]
          calc
            -(⌊g.z + (a : ℝ) * g.y⌋ : ℝ) + (g.z + (a : ℝ) * g.y) =
                (g.z + (a : ℝ) * g.y) - (⌊g.z + (a : ℝ) * g.y⌋ : ℝ) := by
              rw [add_comm, ← sub_eq_add_neg]
            _ = Int.fract (g.z + (a : ℝ) * g.y) :=
              Int.self_sub_floor (g.z + (a : ℝ) * g.y)
    rw [hc]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

end Heisenberg.Nilmanifold

theorem Heisenberg.Group.cocycle_product_succ (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (m : ℕ) (t : UnitAddCircle) :
    Heisenberg.Group.cocycle_product φ α (m + 1) t =
      Heisenberg.Group.cocycle_product φ α m t * φ (t + m • (α : UnitAddCircle)) := by
  exact List.prod_range_succ (fun j : ℕ => φ (t + j • (α : UnitAddCircle))) m

theorem Heisenberg.Group.cocycle_product_coe (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (m : ℕ) (t : ℝ) :
    Heisenberg.Group.cocycle_product φ α m (t : UnitAddCircle) =
      Heisenberg.Group.ordered_product (fun j => φ ((t + j * α : ℝ) : UnitAddCircle)) m := by
  simp [Heisenberg.Group.cocycle_product, Heisenberg.Group.ordered_product]

theorem Heisenberg.Skew.iterate_eq_cocycle_product (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (m : ℕ)
    (p : UnitAddCircle × Heisenberg.Nilmanifold) :
    (Heisenberg.Skew.skew_product φ α)^[m] p = (p.1 + m • (α : UnitAddCircle), p.2.rmul (Heisenberg.Group.cocycle_product φ α m p.1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [Heisenberg.Skew.skew_product_apply, Heisenberg.Nilmanifold.rmul_rmul, Heisenberg.Group.cocycle_product_succ, add_nsmul,
        add_comm, add_left_comm]

theorem Heisenberg.Skew.skew_product_congr (φ : UnitAddCircle → Heisenberg.Group) {α β : ℝ}
    (h : (α : UnitAddCircle) = (β : UnitAddCircle)) : Heisenberg.Skew.skew_product φ α = Heisenberg.Skew.skew_product φ β := by
  funext p
  simp [Heisenberg.Skew.skew_product, h]

end MobiusHeisenberg

end

end
