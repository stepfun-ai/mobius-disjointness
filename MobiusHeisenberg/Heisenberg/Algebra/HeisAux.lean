import MobiusHeisenberg.Heisenberg.Basic

namespace MobiusHeisenberg.Heisenberg.Cocycle.Product

open MobiusHeisenberg

/-! ### Coordinate formulas for powers and ordered products -/

@[simp] theorem pow_x (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) : (g ^ n).x = (n : ℝ) * g.x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, MobiusHeisenberg.Heisenberg.Group.mul_x, ih]
      push_cast
      ring

@[simp] theorem pow_y (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) : (g ^ n).y = (n : ℝ) * g.y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, MobiusHeisenberg.Heisenberg.Group.mul_y, ih]
      push_cast
      ring

@[simp] theorem pow_z (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    (g ^ n).z = (n : ℝ) * g.z + ((n : ℝ) * ((n : ℝ) - 1) / 2) * g.x * g.y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, MobiusHeisenberg.Heisenberg.Group.mul_z, ih, pow_x]
      push_cast
      ring

theorem rpow_one_div_pow (g : MobiusHeisenberg.Heisenberg.Group) {Q : ℕ} (hQ : 1 ≤ Q) :
    MobiusHeisenberg.Heisenberg.Group.rpow g (1 / Q) ^ Q = g := by
  have hQ0 : (Q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hQ))
  have hQmul : (Q : ℝ) * (1 / (Q : ℝ)) = 1 := by
    field_simp
  ext
  · simp only [pow_x, MobiusHeisenberg.Heisenberg.Group.rpow_x]
    calc
      (Q : ℝ) * ((1 / (Q : ℝ)) * g.x) = ((Q : ℝ) * (1 / (Q : ℝ))) * g.x := by ring
      _ = g.x := by rw [hQmul, one_mul]
  · simp only [pow_y, MobiusHeisenberg.Heisenberg.Group.rpow_y]
    calc
      (Q : ℝ) * ((1 / (Q : ℝ)) * g.y) = ((Q : ℝ) * (1 / (Q : ℝ))) * g.y := by ring
      _ = g.y := by rw [hQmul, one_mul]
  · rw [pow_z]
    simp only [MobiusHeisenberg.Heisenberg.Group.rpow_x, MobiusHeisenberg.Heisenberg.Group.rpow_y, MobiusHeisenberg.Heisenberg.Group.rpow_z]
    field_simp
    ring

theorem ordered_product_succ (f : ℕ → MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1) = MobiusHeisenberg.Heisenberg.Group.ordered_product f n * f n := by
  exact List.prod_range_succ f n

theorem abs_ordered_product_x_le {f : ℕ → MobiusHeisenberg.Heisenberg.Group} {n : ℕ} {A : ℝ}
    (hx : ∀ i < n, |(f i).x| ≤ A) : |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x| ≤ (n : ℝ) * A := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hx' : ∀ i < n, |(f i).x| ≤ A :=
        fun i hi => hx i (Nat.lt_trans hi (Nat.lt_succ_self n))
      rw [ordered_product_succ, MobiusHeisenberg.Heisenberg.Group.mul_x]
      calc
        |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x + (f n).x| ≤ |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x| + |(f n).x| :=
          abs_add_le _ _
        _ ≤ (n : ℝ) * A + A := add_le_add (ih hx') (hx n (Nat.lt_succ_self n))
        _ = ((n + 1 : ℕ) : ℝ) * A := by push_cast; ring

theorem abs_ordered_product_y_le {f : ℕ → MobiusHeisenberg.Heisenberg.Group} {n : ℕ} {B : ℝ}
    (hy : ∀ i < n, |(f i).y| ≤ B) : |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).y| ≤ (n : ℝ) * B := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hy' : ∀ i < n, |(f i).y| ≤ B :=
        fun i hi => hy i (Nat.lt_trans hi (Nat.lt_succ_self n))
      rw [ordered_product_succ, MobiusHeisenberg.Heisenberg.Group.mul_y]
      calc
        |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).y + (f n).y| ≤ |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).y| + |(f n).y| :=
          abs_add_le _ _
        _ ≤ (n : ℝ) * B + B := add_le_add (ih hy') (hy n (Nat.lt_succ_self n))
        _ = ((n + 1 : ℕ) : ℝ) * B := by push_cast; ring

theorem abs_ordered_product_z_le {f : ℕ → MobiusHeisenberg.Heisenberg.Group} {n : ℕ} {A B C : ℝ}
    (hx : ∀ i < n, |(f i).x| ≤ A) (hy : ∀ i < n, |(f i).y| ≤ B)
    (hz : ∀ i < n, |(f i).z| ≤ C) :
    |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).z| ≤
      (n : ℝ) * C + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (A * B) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hx' : ∀ i < n, |(f i).x| ≤ A :=
        fun i hi => hx i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have hy' : ∀ i < n, |(f i).y| ≤ B :=
        fun i hi => hy i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have hz' : ∀ i < n, |(f i).z| ≤ C :=
        fun i hi => hz i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have hA : 0 ≤ A := le_trans (abs_nonneg _) (hx 0 (Nat.zero_lt_succ n))
      have hB : 0 ≤ B := le_trans (abs_nonneg _) (hy 0 (Nat.zero_lt_succ n))
      have hcross : |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x * (f n).y| ≤ ((n : ℝ) * A) * B := by
        rw [abs_mul]
        exact mul_le_mul (abs_ordered_product_x_le hx') (hy n (Nat.lt_succ_self n))
          (abs_nonneg _) (le_trans (abs_nonneg _) (abs_ordered_product_x_le hx'))
      rw [ordered_product_succ, MobiusHeisenberg.Heisenberg.Group.mul_z]
      calc
        |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).z + (f n).z + (MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x * (f n).y| ≤
            |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).z + (f n).z| + |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x * (f n).y| :=
          abs_add_le _ _
        _ ≤ (|(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).z| + |(f n).z|) +
            |(MobiusHeisenberg.Heisenberg.Group.ordered_product f n).x * (f n).y| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (((n : ℝ) * C + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (A * B)) + C) +
            (((n : ℝ) * A) * B) :=
          add_le_add (add_le_add (ih hx' hy' hz') (hz n (Nat.lt_succ_self n))) hcross
        _ = (((n + 1 : ℕ) : ℝ) * C +
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * (A * B)) := by
          push_cast
          ring

/-! ### Relative ordered products -/
theorem rel_succ (f f' : ℕ → MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)) =
      (f n)⁻¹ * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n) * f n *
        ((f n)⁻¹ * f' n) := by
  rw [ordered_product_succ, ordered_product_succ]
  simp [mul_assoc]

theorem rel_succ_x (f f' : ℕ → MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).x =
      ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x +
        ((f' n).x - (f n).x) := by
  rw [rel_succ]
  simp
  ring

theorem rel_succ_y (f f' : ℕ → MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y =
      ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).y +
        ((f' n).y - (f n).y) := by
  rw [rel_succ]
  simp
  ring

theorem rel_succ_z (f f' : ℕ → MobiusHeisenberg.Heisenberg.Group) (n : ℕ) :
    ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).z =
      ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).z + ((f' n).z - (f n).z) +
        ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x * (f' n).y -
          (f n).x * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y := by
  rw [rel_succ]
  simp only [MobiusHeisenberg.Heisenberg.Group.mul_z, MobiusHeisenberg.Heisenberg.Group.inv_z, MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.inv_x,
    MobiusHeisenberg.Heisenberg.Group.inv_y]
  ring

theorem abs_rel_x_le {f f' : ℕ → MobiusHeisenberg.Heisenberg.Group} {n : ℕ} {ρ : ℝ}
    (hρ : ∀ i < n, |(f' i).x - (f i).x| ≤ ρ) :
    |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x| ≤ (n : ℝ) * ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hρ' : ∀ i < n, |(f' i).x - (f i).x| ≤ ρ :=
        fun i hi => hρ i (Nat.lt_trans hi (Nat.lt_succ_self n))
      rw [rel_succ_x]
      calc
        |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x +
            ((f' n).x - (f n).x)| ≤
          |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x| + |(f' n).x - (f n).x| :=
            abs_add_le _ _
        _ ≤ (n : ℝ) * ρ + ρ := add_le_add (ih hρ') (hρ n (Nat.lt_succ_self n))
        _ = ((n + 1 : ℕ) : ℝ) * ρ := by push_cast; ring

theorem abs_rel_y_le {f f' : ℕ → MobiusHeisenberg.Heisenberg.Group} {n : ℕ} {ρ : ℝ}
    (hρ : ∀ i < n, |(f' i).y - (f i).y| ≤ ρ) :
    |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).y| ≤ (n : ℝ) * ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hρ' : ∀ i < n, |(f' i).y - (f i).y| ≤ ρ :=
        fun i hi => hρ i (Nat.lt_trans hi (Nat.lt_succ_self n))
      rw [rel_succ_y]
      calc
        |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).y +
            ((f' n).y - (f n).y)| ≤
          |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).y| + |(f' n).y - (f n).y| :=
            abs_add_le _ _
        _ ≤ (n : ℝ) * ρ + ρ := add_le_add (ih hρ') (hρ n (Nat.lt_succ_self n))
        _ = ((n + 1 : ℕ) : ℝ) * ρ := by push_cast; ring

theorem abs_rel_z_le' {f f' : ℕ → MobiusHeisenberg.Heisenberg.Group} {n : ℕ} {A B ρ₁ ρ₂ ρ₃ : ℝ}
    (hx : ∀ i < n, |(f i).x| ≤ A) (hy : ∀ i < n, |(f i).y| ≤ B)
    (h₁ : ∀ i < n, |(f' i).x - (f i).x| ≤ ρ₁)
    (h₂ : ∀ i < n, |(f' i).y - (f i).y| ≤ ρ₂)
    (h₃ : ∀ i < n, |(f' i).z - (f i).z| ≤ ρ₃) :
    |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).z| ≤
      (n : ℝ) * ρ₃ +
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ρ₁ * B + ρ₁ * ρ₂) +
        ((n : ℝ) * ((n : ℝ) + 1) / 2) * (A * ρ₂) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hx' : ∀ i < n, |(f i).x| ≤ A :=
        fun i hi => hx i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have hy' : ∀ i < n, |(f i).y| ≤ B :=
        fun i hi => hy i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have h₁' : ∀ i < n, |(f' i).x - (f i).x| ≤ ρ₁ :=
        fun i hi => h₁ i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have h₂' : ∀ i < n, |(f' i).y - (f i).y| ≤ ρ₂ :=
        fun i hi => h₂ i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have h₃' : ∀ i < n, |(f' i).z - (f i).z| ≤ ρ₃ :=
        fun i hi => h₃ i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have hA : 0 ≤ A := le_trans (abs_nonneg _) (hx 0 (Nat.zero_lt_succ n))
      have hxlast := hx n (Nat.lt_succ_self n)
      have hylast := hy n (Nat.lt_succ_self n)
      have hxlast' := abs_rel_x_le (f := f) (f' := f') h₁
      have hylast' := abs_rel_y_le (f := f) (f' := f') h₂
      have hf'y : |(f' n).y| ≤ B + ρ₂ := by
        calc
          |(f' n).y| = |(f n).y + ((f' n).y - (f n).y)| := by
            congr 1
            ring
          _ ≤ |(f n).y| + |(f' n).y - (f n).y| := abs_add_le _ _
          _ ≤ B + ρ₂ := add_le_add hylast (h₂ n (Nat.lt_succ_self n))
      have hrx : |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x| ≤ (n : ℝ) * ρ₁ :=
        abs_rel_x_le h₁'
      have hrxn : 0 ≤ (n : ℝ) * ρ₁ := le_trans (abs_nonneg _) hrx
      have hqyn : 0 ≤ (((n + 1 : ℕ) : ℝ) * ρ₂) :=
        le_trans (abs_nonneg _) hylast'
      have hcross₁ :
          |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x * (f' n).y| ≤
            ((n : ℝ) * ρ₁) * (B + ρ₂) := by
        rw [abs_mul]
        exact mul_le_mul hrx hf'y (abs_nonneg _) hrxn
      have hcross₂ :
          |(f n).x * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y| ≤
            A * (((n + 1 : ℕ) : ℝ) * ρ₂) := by
        rw [abs_mul]
        exact mul_le_mul hxlast hylast' (abs_nonneg _) hA
      rw [rel_succ_z]
      calc
        |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).z + ((f' n).z - (f n).z) +
            ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x * (f' n).y -
              (f n).x * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y| ≤
            |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).z + ((f' n).z - (f n).z) +
                ((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x * (f' n).y| +
              |(f n).x * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y| :=
          abs_sub _ _
        _ ≤ (|((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).z + ((f' n).z - (f n).z)| +
              |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x * (f' n).y|) +
              |(f n).x * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (((|((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).z| +
                |(f' n).z - (f n).z|) +
              |((MobiusHeisenberg.Heisenberg.Group.ordered_product f n)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' n).x * (f' n).y|) +
              |(f n).x * ((MobiusHeisenberg.Heisenberg.Group.ordered_product f (n + 1))⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' (n + 1)).y|) :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ (((((n : ℝ) * ρ₃ +
                ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ρ₁ * B + ρ₁ * ρ₂)) +
                ((n : ℝ) * ((n : ℝ) + 1) / 2) * (A * ρ₂)) + ρ₃) +
              (((n : ℝ) * ρ₁) * (B + ρ₂))) +
              (A * (((n + 1 : ℕ) : ℝ) * ρ₂)) :=
          add_le_add (add_le_add (add_le_add (ih hx' hy' h₁' h₂' h₃')
            (h₃ n (Nat.lt_succ_self n))) hcross₁) hcross₂
        _ = ((n + 1 : ℕ) : ℝ) * ρ₃ +
              (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) *
                (ρ₁ * B + ρ₁ * ρ₂) +
              (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * (A * ρ₂) := by
          push_cast
          ring

end MobiusHeisenberg.Heisenberg.Cocycle.Product
