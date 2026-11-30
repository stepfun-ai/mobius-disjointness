import MobiusHeisenberg.Heisenberg.SkewEstimates
import MobiusHeisenberg.Heisenberg.QuotientMetric
import MobiusHeisenberg.Heisenberg.Algebra
import MobiusHeisenberg.Lemma6.Proof
import MobiusHeisenberg.Heisenberg.TopologyAndChains

open scoped NNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg.Heisenberg.Skew.ProductEstimates

open MobiusHeisenberg.Heisenberg.RationalPeriod
open MobiusHeisenberg.Heisenberg.Skew.ProductEstimates

lemma dist_coe_le_abs (a b : ℝ) : dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  have h₁ : 0 ≤ Int.fract (a - b) := Int.fract_nonneg _
  have h₂ : Int.fract (a - b) < 1 := Int.fract_lt_one _
  have hf : ((⌊a - b⌋ : ℤ) : ℝ) ≤ a - b := Int.floor_le _
  have hx : a - b = ((⌊a - b⌋ : ℤ) : ℝ) + Int.fract (a - b) := by
    rw [Int.fract]
    ring
  rcases lt_or_ge (a - b) 0 with hxneg | hxnonneg
  · apply min_le_iff.mpr
    right
    have hfloor' : ((⌊a - b⌋ : ℤ) : ℝ) < 0 := by linarith
    have hz : (⌊a - b⌋ : ℤ) < 0 := by exact_mod_cast hfloor'
    have hfloor : ((⌊a - b⌋ : ℤ) : ℝ) ≤ -1 := by
      exact_mod_cast (show ⌊a - b⌋ ≤ -1 by omega)
    rw [abs_of_neg hxneg]
    linarith
  · apply min_le_iff.mpr
    left
    have hf₀ : (0 : ℝ) ≤ ((⌊a - b⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.floor_nonneg.mpr hxnonneg)
    rw [abs_of_nonneg hxnonneg]
    linarith

lemma dist_nsmul_coe_le (h : ℕ) (a b : ℝ) :
    dist (h • (a : UnitAddCircle)) (h • (b : UnitAddCircle)) ≤ (h : ℝ) * |a - b| := by
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]
  simpa only [nsmul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))] using
    dist_coe_le_abs ((h : ℝ) * a) ((h : ℝ) * b)

lemma gskew_iterate {Y : Type*} [PseudoMetricSpace Y] {act : Y → MobiusHeisenberg.Heisenberg.Group → Y} {cN cR : ℝ}
    (hY : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.MetricAction act cN cR) (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (h : ℕ)
    (p : UnitAddCircle × Y) :
    (generalized_skew_product act φ α)^[h] p =
      (p.1 + h • (α : UnitAddCircle), act p.2 (MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h p.1)) := by
  induction h generalizing p with
  | zero => simp [hY.act_one]
  | succ h ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [generalized_skew_product, hY.act_mul, MobiusHeisenberg.Heisenberg.Group.cocycle_product_succ, add_nsmul, add_assoc]

lemma lifted_product_eq_cocycle_prod (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (h : ℕ) (t : ℝ) :
    MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lifted_product (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) α h t = MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle) := by
  rw [MobiusHeisenberg.Heisenberg.Group.cocycle_product_coe, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.product_lift_eq_list_product]
  unfold MobiusHeisenberg.Heisenberg.Group.ordered_product
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  congr 2
  rw [AddCircle.coe_add]
  simp

lemma cocycle_prod_coords_le {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ}
    (hφ : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) M M M M) (α : ℝ) (h : ℕ) (t : ℝ) :
    |(MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle)).x| ≤ (h : ℝ) * M ∧
    |(MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle)).y| ≤ (h : ℝ) * M ∧
    |(MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle)).z| ≤
      (h : ℝ) * M + (h : ℝ) ^ 2 * M ^ 2 := by
  rw [MobiusHeisenberg.Heisenberg.Group.cocycle_product_coe]
  let f : ℕ → MobiusHeisenberg.Heisenberg.Group := fun i => φ ((t + (i : ℝ) * α : ℝ) : UnitAddCircle)
  have hx : ∀ i < h, |(f i).x| ≤ M := by
    intro i hi
    simpa [f, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.bdx (t + (i : ℝ) * α)
  have hy : ∀ i < h, |(f i).y| ≤ M := by
    intro i hi
    simpa [f, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.bdy (t + (i : ℝ) * α)
  have hz : ∀ i < h, |(f i).z| ≤ M := by
    intro i hi
    simpa [f, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.bdz (t + (i : ℝ) * α)
  refine ⟨MobiusHeisenberg.Heisenberg.Group.abs_ordered_product_x_le hx, MobiusHeisenberg.Heisenberg.Group.abs_ordered_product_y_le hy, ?_⟩
  calc
    |(MobiusHeisenberg.Heisenberg.Group.ordered_product f h).z| ≤ (h : ℝ) * M + (h : ℝ) * ((h : ℝ) - 1) / 2 * (M * M) :=
      MobiusHeisenberg.Heisenberg.Group.abs_ordered_product_z_le hx hy hz
    _ ≤ (h : ℝ) * M + (h : ℝ) ^ 2 * M ^ 2 := by
      nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ)), hφ.nonneg_sup]

lemma rel_cocycle_prod_nrm_coarse {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ}
    (hφ : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) M M M M) (α β : ℝ) (h : ℕ) (t : ℝ) :
    (MobiusHeisenberg.Heisenberg.Group.nrm ((MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle))⁻¹ *
      MobiusHeisenberg.Heisenberg.Group.cocycle_product φ β h (t : UnitAddCircle)) : ℝ) ≤
      6 * (h : ℝ) * M + 4 * (h : ℝ) ^ 2 * M ^ 2 := by
  have hM0 : 0 ≤ M := hφ.nonneg_sup
  let P := MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle)
  let P' := MobiusHeisenberg.Heisenberg.Group.cocycle_product φ β h (t : UnitAddCircle)
  obtain ⟨hPx, hPy, hPz⟩ := cocycle_prod_coords_le hφ α h t
  obtain ⟨hPx', hPy', hPz'⟩ := cocycle_prod_coords_le hφ β h t
  have hx : |(P⁻¹ * P').x| ≤ 2 * (h : ℝ) * M := by
    rw [MobiusHeisenberg.Heisenberg.Group.inv_mul_x]
    exact (abs_sub _ _).trans (by nlinarith [abs_nonneg P.x, abs_nonneg P'.x])
  have hy : |(P⁻¹ * P').y| ≤ 2 * (h : ℝ) * M := by
    rw [MobiusHeisenberg.Heisenberg.Group.inv_mul_y]
    exact (abs_sub _ _).trans (by nlinarith [abs_nonneg P.y, abs_nonneg P'.y])
  have hcross : |P.x * (P'.y - P.y)| ≤ 2 * (h : ℝ) ^ 2 * M ^ 2 := by
    rw [abs_mul]
    calc
      |P.x| * |P'.y - P.y| ≤ ((h : ℝ) * M) * (2 * (h : ℝ) * M) :=
        mul_le_mul hPx ((abs_sub _ _).trans (by nlinarith [abs_nonneg P'.y, abs_nonneg P.y]))
          (abs_nonneg _) (by positivity)
      _ = 2 * (h : ℝ) ^ 2 * M ^ 2 := by ring
  have hz : |(P⁻¹ * P').z| ≤ 2 * (h : ℝ) * M + 4 * (h : ℝ) ^ 2 * M ^ 2 := by
    rw [MobiusHeisenberg.Heisenberg.Group.inv_mul_z]
    calc
      |P'.z - P.z - P.x * (P'.y - P.y)| ≤
          |P'.z - P.z| + |P.x * (P'.y - P.y)| := abs_sub _ _
      _ ≤ (2 * ((h : ℝ) * M + (h : ℝ) ^ 2 * M ^ 2)) +
          (2 * (h : ℝ) ^ 2 * M ^ 2) :=
        add_le_add ((abs_sub _ _).trans (by nlinarith [abs_nonneg P'.z, abs_nonneg P.z])) hcross
      _ = 2 * (h : ℝ) * M + 4 * (h : ℝ) ^ 2 * M ^ 2 := by ring
  rw [MobiusHeisenberg.Heisenberg.Group.coe_nrm]
  change |(P⁻¹ * P').x| + |(P⁻¹ * P').y| + |(P⁻¹ * P').z| ≤ _
  nlinarith

lemma rel_cocycle_prod_nrm_le_of_mul_dist_le_two {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ}
    (hφ : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) M M M M) (hM : 1 ≤ M) (α β : ℝ) (h : ℕ) (t : ℝ)
    (hh : 1 ≤ h) (hq : (h : ℝ) * |α - β| ≤ 2) :
    (MobiusHeisenberg.Heisenberg.Group.nrm ((MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle))⁻¹ *
      MobiusHeisenberg.Heisenberg.Group.cocycle_product φ β h (t : UnitAddCircle)) : ℝ) ≤
      5 * M ^ 2 * (h : ℝ) ^ 3 * |α - β| := by
  have hM0 : 0 ≤ M := by linarith
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  let f : ℕ → MobiusHeisenberg.Heisenberg.Group := fun i => φ ((t + (i : ℝ) * α : ℝ) : UnitAddCircle)
  let f' : ℕ → MobiusHeisenberg.Heisenberg.Group := fun i => φ ((t + (i : ℝ) * β : ℝ) : UnitAddCircle)
  let ρ : ℝ := (h : ℝ) * M * |α - β|
  have hx : ∀ i < h, |(f i).x| ≤ M := by
    intro i hi
    simpa [f, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.bdx (t + (i : ℝ) * α)
  have hy : ∀ i < h, |(f i).y| ≤ M := by
    intro i hi
    simpa [f, MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.bdy (t + (i : ℝ) * α)
  have h₁ : ∀ i < h, |(f' i).x - (f i).x| ≤ ρ := by
    intro i hi
    calc
      |(f' i).x - (f i).x| ≤ M * |(t + (i : ℝ) * β) - (t + (i : ℝ) * α)| := by
        simpa [f, f', MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.lipx (t + (i : ℝ) * β) (t + (i : ℝ) * α)
      _ = M * ((i : ℝ) * |α - β|) := by
        rw [show (t + (i : ℝ) * β) - (t + (i : ℝ) * α) =
          (i : ℝ) * (β - α) by ring, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ)), abs_sub_comm β α]
      _ ≤ M * ((h : ℝ) * |α - β|) := by
        have hih : (i : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_lt hi
        exact mul_le_mul_of_nonneg_left (a := M)
          (mul_le_mul_of_nonneg_right hih (abs_nonneg _)) hM0
      _ = ρ := by dsimp [ρ]; ring
  have h₂ : ∀ i < h, |(f' i).y - (f i).y| ≤ ρ := by
    intro i hi
    calc
      |(f' i).y - (f i).y| ≤ M * |(t + (i : ℝ) * β) - (t + (i : ℝ) * α)| := by
        simpa [f, f', MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.lipy (t + (i : ℝ) * β) (t + (i : ℝ) * α)
      _ = M * ((i : ℝ) * |α - β|) := by
        rw [show (t + (i : ℝ) * β) - (t + (i : ℝ) * α) =
          (i : ℝ) * (β - α) by ring, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ)), abs_sub_comm β α]
      _ ≤ M * ((h : ℝ) * |α - β|) := by
        have hih : (i : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_lt hi
        exact mul_le_mul_of_nonneg_left (a := M)
          (mul_le_mul_of_nonneg_right hih (abs_nonneg _)) hM0
      _ = ρ := by dsimp [ρ]; ring
  have h₃ : ∀ i < h, |(f' i).z - (f i).z| ≤ ρ := by
    intro i hi
    calc
      |(f' i).z - (f i).z| ≤ M * |(t + (i : ℝ) * β) - (t + (i : ℝ) * α)| := by
        simpa [f, f', MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift] using hφ.lipz (t + (i : ℝ) * β) (t + (i : ℝ) * α)
      _ = M * ((i : ℝ) * |α - β|) := by
        rw [show (t + (i : ℝ) * β) - (t + (i : ℝ) * α) =
          (i : ℝ) * (β - α) by ring, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ)), abs_sub_comm β α]
      _ ≤ M * ((h : ℝ) * |α - β|) := by
        have hih : (i : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_lt hi
        exact mul_le_mul_of_nonneg_left (a := M)
          (mul_le_mul_of_nonneg_right hih (abs_nonneg _)) hM0
      _ = ρ := by dsimp [ρ]; ring
  have hrelx := MobiusHeisenberg.Heisenberg.Group.abs_ordered_product_inv_mul_ordered_product_x_le h₁
  have hrely := MobiusHeisenberg.Heisenberg.Group.abs_ordered_product_inv_mul_ordered_product_y_le h₂
  have hrelz := MobiusHeisenberg.Heisenberg.Group.abs_ordered_product_inv_mul_ordered_product_z_le' hx hy h₁ h₂ h₃
  have hz : |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).z| ≤
      (h : ℝ) * ρ + (h : ℝ) ^ 2 * M * ρ + (h : ℝ) ^ 2 / 2 * ρ ^ 2 := by
    calc
      |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).z| ≤
          (h : ℝ) * ρ + (h : ℝ) * ((h : ℝ) - 1) / 2 * (ρ * M + ρ * ρ) +
            (h : ℝ) * ((h : ℝ) + 1) / 2 * (M * ρ) := hrelz
      _ = (h : ℝ) * ρ + (h : ℝ) ^ 2 * M * ρ +
          (h : ℝ) * ((h : ℝ) - 1) / 2 * ρ ^ 2 := by ring
      _ ≤ (h : ℝ) * ρ + (h : ℝ) ^ 2 * M * ρ + (h : ℝ) ^ 2 / 2 * ρ ^ 2 := by
        apply add_le_add (add_le_add le_rfl le_rfl)
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ρ)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith
  have hsum : |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).x| +
        |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).y| +
        |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).z| ≤
      3 * (h : ℝ) * ρ + (h : ℝ) ^ 2 * M * ρ + (h : ℝ) ^ 2 / 2 * ρ ^ 2 := by
    linarith
  have hfirst : 3 * (h : ℝ) ^ 2 * M * |α - β| ≤ 3 * (h : ℝ) ^ 3 * M ^ 2 * |α - β| := by
    calc
      3 * (h : ℝ) ^ 2 * M * |α - β| =
          (3 * (h : ℝ) ^ 2 * M * |α - β|) * 1 := by ring
      _ ≤ (3 * (h : ℝ) ^ 2 * M * |α - β|) * ((h : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = 3 * (h : ℝ) ^ 3 * M ^ 2 * |α - β| := by ring
  have hsecond : (1 / 2 : ℝ) * (h : ℝ) ^ 4 * M ^ 2 * |α - β| ^ 2 ≤
      (h : ℝ) ^ 3 * M ^ 2 * |α - β| := by
    calc
      (1 / 2 : ℝ) * (h : ℝ) ^ 4 * M ^ 2 * |α - β| ^ 2 =
          ((h : ℝ) ^ 3 * M ^ 2 * |α - β|) * ((1 / 2 : ℝ) * ((h : ℝ) * |α - β|)) := by ring
      _ ≤ ((h : ℝ) ^ 3 * M ^ 2 * |α - β|) * ((1 / 2 : ℝ) * 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (h : ℝ) ^ 3 * M ^ 2 * |α - β| := by ring
  rw [MobiusHeisenberg.Heisenberg.Group.coe_nrm, MobiusHeisenberg.Heisenberg.Group.cocycle_product_coe, MobiusHeisenberg.Heisenberg.Group.cocycle_product_coe]
  change |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).x| +
    |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).y| +
    |((MobiusHeisenberg.Heisenberg.Group.ordered_product f h)⁻¹ * MobiusHeisenberg.Heisenberg.Group.ordered_product f' h).z| ≤ _
  calc
    _ ≤ 3 * (h : ℝ) * ρ + (h : ℝ) ^ 2 * M * ρ + (h : ℝ) ^ 2 / 2 * ρ ^ 2 := hsum
    _ = 3 * (h : ℝ) ^ 2 * M * |α - β| + (h : ℝ) ^ 3 * M ^ 2 * |α - β| +
        (1 / 2 : ℝ) * (h : ℝ) ^ 4 * M ^ 2 * |α - β| ^ 2 := by dsimp [ρ]; ring
    _ ≤ 3 * (h : ℝ) ^ 3 * M ^ 2 * |α - β| + (h : ℝ) ^ 3 * M ^ 2 * |α - β| +
        (h : ℝ) ^ 3 * M ^ 2 * |α - β| := add_le_add (add_le_add hfirst le_rfl) hsecond
    _ = 5 * M ^ 2 * (h : ℝ) ^ 3 * |α - β| := by ring

lemma rel_cocycle_prod_nrm_le_of_two_lt_mul_dist {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ}
    (hφ : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.lift φ) M M M M) (hM : 1 ≤ M) (α β : ℝ) (h : ℕ) (t : ℝ)
    (hh : 1 ≤ h) (hq : 2 < (h : ℝ) * |α - β|) :
    (MobiusHeisenberg.Heisenberg.Group.nrm ((MobiusHeisenberg.Heisenberg.Group.cocycle_product φ α h (t : UnitAddCircle))⁻¹ *
      MobiusHeisenberg.Heisenberg.Group.cocycle_product φ β h (t : UnitAddCircle)) : ℝ) ≤
      5 * M ^ 2 * (h : ℝ) ^ 3 * |α - β| := by
  have hM0 : 0 ≤ M := by linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh2 : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
  have hM2 : M ≤ M ^ 2 := by nlinarith [sq_nonneg (M - 1)]
  have hmul : (h : ℝ) * M ≤ (h : ℝ) ^ 2 * M ^ 2 :=
    (mul_le_mul_of_nonneg_right hh2 hM0).trans
      (mul_le_mul_of_nonneg_left hM2 (sq_nonneg (h : ℝ)))
  have hlarge : 6 * (h : ℝ) * M + 4 * (h : ℝ) ^ 2 * M ^ 2 ≤
      10 * (h : ℝ) ^ 2 * M ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 6 by norm_num)
    linarith
  have hlarge' : 10 * (h : ℝ) ^ 2 * M ^ 2 ≤
      5 * M ^ 2 * (h : ℝ) ^ 3 * |α - β| := by
    have ht : (10 : ℝ) ≤ 5 * ((h : ℝ) * |α - β|) := by linarith
    have hp := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ (h : ℝ) ^ 2 * M ^ 2 by positivity)
    nlinarith
  exact (rel_cocycle_prod_nrm_coarse hφ α β h t).trans (hlarge.trans hlarge')

end MobiusHeisenberg.Heisenberg.Skew.ProductEstimates
