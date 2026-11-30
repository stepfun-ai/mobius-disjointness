import MobiusHeisenberg.Lemma6.Bounds
import MobiusHeisenberg.Lemma6.Proof.Algebra

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
open HorizontalBoundedLipschitz

lemma HorizontalBoundedLipschitz.nonneg_b_aux {f : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ} (hf : HorizontalBoundedLipschitz f B L B₂ L₂) : 0 ≤ B := by
  have h := abs_nonneg (f 0).x
  exact le_trans h (hf.bdx 0)

lemma HorizontalBoundedLipschitz.nonneg_b2_aux {f : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ} (hf : HorizontalBoundedLipschitz f B L B₂ L₂) : 0 ≤ B₂ := by
  have h := abs_nonneg (f 0).z
  exact le_trans h (hf.bdz 0)

lemma HorizontalBoundedLipschitz.nonneg_l_aux {f : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ} (hf : HorizontalBoundedLipschitz f B L B₂ L₂) : 0 ≤ L := by
  have h := hf.lipx 0 1
  norm_num at h
  exact (abs_nonneg _).trans h

lemma HorizontalBoundedLipschitz.nonneg_l2_aux {f : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ} (hf : HorizontalBoundedLipschitz f B L B₂ L₂) : 0 ≤ L₂ := by
  have h := hf.lipz 0 1
  norm_num at h
  exact (abs_nonneg _).trans h

lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := by linarith [abs_add_le a b]

lemma abs_sub_three (a b c d e f : ℝ) :
    |a + b + c - (d + e + f)| ≤ |a - d| + |b - e| + |c - f| := by
  calc
    |a + b + c - (d + e + f)| = |(a - d) + (b - e) + (c - f)| := by congr 1; ring
    _ ≤ _ := abs_add_three _ _ _

lemma HorizontalBoundedLipschitz.shift {f : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ} (hf : HorizontalBoundedLipschitz f B L B₂ L₂) (u : ℝ) :
    HorizontalBoundedLipschitz (fun t => f (t + u)) B L B₂ L₂ := by
  refine ⟨fun t => hf.bdx _, fun t => hf.bdy _, fun t => hf.bdz _, ?_, ?_, ?_⟩
  · intro t t'
    simpa only [add_sub_add_right_eq_sub] using hf.lipx (t + u) (t' + u)
  · intro t t'
    simpa only [add_sub_add_right_eq_sub] using hf.lipy (t + u) (t' + u)
  · intro t t'
    simpa only [add_sub_add_right_eq_sub] using hf.lipz (t + u) (t' + u)

lemma HorizontalBoundedLipschitz.nrm_inv_mul_le_aux {f : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ}
    (hf : HorizontalBoundedLipschitz f B L B₂ L₂) (t t' : ℝ) :
    group_norm ((f t)⁻¹ * f t') ≤ (2 * L + L₂ + B * L) * |t - t'| := by
  let d : ℝ := |t - t'|
  have hx := hf.lipx t t'
  have hy := hf.lipy t t'
  have hz := hf.lipz t t'
  have hB := (HorizontalBoundedLipschitz.nonneg_b_aux hf)
  have hL := (HorizontalBoundedLipschitz.nonneg_l_aux hf)
  have hz' : |((f t)⁻¹ * f t').z| ≤ (L₂ + B * L) * d := by
    have heq : ((f t)⁻¹ * f t').z =
        ((f t').z - (f t).z) + (f t).x * ((f t).y - (f t').y) := by
      simp only [MobiusHeisenberg.Heisenberg.Group.inv_z, MobiusHeisenberg.Heisenberg.Group.mul_z, MobiusHeisenberg.Heisenberg.Group.inv_x ]
      ring
    rw [heq]
    calc
      |((f t').z - (f t).z) + (f t).x * ((f t).y - (f t').y)| ≤
          |(f t').z - (f t).z| + |(f t).x * ((f t).y - (f t').y)| := abs_add_le _ _
      _ = |(f t).z - (f t').z| + |(f t).x| * |(f t).y - (f t').y| := by
        rw [abs_sub_comm, abs_mul]
      _ ≤ L₂ * d + B * (L * d) :=
        add_le_add hz (mul_le_mul (hf.bdx t) hy (abs_nonneg _) hB)
      _ = (L₂ + B * L) * d := by ring
  unfold group_norm
  simp only [MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.inv_x, MobiusHeisenberg.Heisenberg.Group.inv_y]
  change |-(f t).x + (f t').x| + |-(f t).y + (f t').y| + _ ≤ _
  have hx' : |-(f t).x + (f t').x| ≤ L * d := by
    change |-(f t).x + (f t').x| ≤ L * |t - t'|
    rw [show -(f t).x + (f t').x = (f t').x - (f t).x by ring, abs_sub_comm]
    exact hx
  have hy' : |-(f t).y + (f t').y| ≤ L * d := by
    change |-(f t).y + (f t').y| ≤ L * |t - t'|
    rw [show -(f t).y + (f t').y = (f t').y - (f t).y by ring, abs_sub_comm]
    exact hy
  dsimp [d] at hz' hx' hy' ⊢
  linarith

lemma HorizontalBoundedLipschitz.mul_aux {f g : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ B' L' B₂' L₂' : ℝ}
    (hf : HorizontalBoundedLipschitz f B L B₂ L₂) (hg : HorizontalBoundedLipschitz g B' L' B₂' L₂') :
    HorizontalBoundedLipschitz (fun t => f t * g t) (B + B') (L + L') (B₂ + B₂' + B * B')
      (L₂ + L₂' + B * L' + L * B') := by
  have hB : 0 ≤ B := (HorizontalBoundedLipschitz.nonneg_b_aux hf)
  have hB' : 0 ≤ B' := (HorizontalBoundedLipschitz.nonneg_b_aux hg)
  have hL : 0 ≤ L := (HorizontalBoundedLipschitz.nonneg_l_aux hf)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [MobiusHeisenberg.Heisenberg.Group.mul_x]
    calc
      |(f t).x + (g t).x| ≤ |(f t).x| + |(g t).x| := abs_add_le _ _
      _ ≤ B + B' := add_le_add (hf.bdx t) (hg.bdx t)
  · intro t
    simp only [MobiusHeisenberg.Heisenberg.Group.mul_y]
    exact (abs_add_le _ _).trans (add_le_add (hf.bdy t) (hg.bdy t))
  · intro t
    simp only [MobiusHeisenberg.Heisenberg.Group.mul_z]
    calc
      |(f t).z + (g t).z + (f t).x * (g t).y| ≤
          |(f t).z| + |(g t).z| + |(f t).x * (g t).y| := abs_add_three _ _ _
      _ = |(f t).z| + |(g t).z| + |(f t).x| * |(g t).y| := by rw [abs_mul]
      _ ≤ B₂ + B₂' + B * B' := by
        gcongr
        · exact hf.bdz t
        · exact hg.bdz t
        · exact hf.bdx t
        · exact hg.bdy t
  · intro t t'
    simp only [MobiusHeisenberg.Heisenberg.Group.mul_x]
    have heq : ((f t).x + (g t).x) - ((f t').x + (g t').x) =
        ((f t).x - (f t').x) + ((g t).x - (g t').x) := by ring
    rw [heq]
    calc
      |((f t).x - (f t').x) + ((g t).x - (g t').x)| ≤
          |(f t).x - (f t').x| + |(g t).x - (g t').x| := abs_add_le _ _
      _ ≤ L * |t - t'| + L' * |t - t'| := add_le_add (hf.lipx t t') (hg.lipx t t')
      _ = (L + L') * |t - t'| := by ring
  · intro t t'
    simp only [MobiusHeisenberg.Heisenberg.Group.mul_y]
    have heq : ((f t).y + (g t).y) - ((f t').y + (g t').y) =
        ((f t).y - (f t').y) + ((g t).y - (g t').y) := by ring
    rw [heq]
    calc
      |((f t).y - (f t').y) + ((g t).y - (g t').y)| ≤
          |(f t).y - (f t').y| + |(g t).y - (g t').y| := abs_add_le _ _
      _ ≤ L * |t - t'| + L' * |t - t'| := add_le_add (hf.lipy t t') (hg.lipy t t')
      _ = (L + L') * |t - t'| := by ring
  · intro t t'
    simp only [MobiusHeisenberg.Heisenberg.Group.mul_z]
    have heq : ((f t).z + (g t).z + (f t).x * (g t).y) -
        ((f t').z + (g t').z + (f t').x * (g t').y) =
        ((f t).z - (f t').z) + ((g t).z - (g t').z) +
          (((f t).x - (f t').x) * (g t').y + (f t).x * ((g t).y - (g t').y)) := by ring
    rw [heq]
    have hcross1 : |((f t).x - (f t').x) * (g t').y| ≤ (L * B') * |t - t'| := by
      rw [abs_mul]
      calc
        |(f t).x - (f t').x| * |(g t').y| ≤ (L * |t - t'|) * B' :=
          mul_le_mul (hf.lipx t t') (hg.bdy t') (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
        _ = (L * B') * |t - t'| := by ring
    have hcross2 : |(f t).x * ((g t).y - (g t').y)| ≤ (B * L') * |t - t'| := by
      rw [abs_mul]
      calc
        |(f t).x| * |(g t).y - (g t').y| ≤ B * (L' * |t - t'|) :=
          mul_le_mul (hf.bdx t) (hg.lipy t t') (abs_nonneg _) hB
        _ = (B * L') * |t - t'| := by ring
    calc
      |((f t).z - (f t').z) + ((g t).z - (g t').z) +
          (((f t).x - (f t').x) * (g t').y + (f t).x * ((g t).y - (g t').y))| ≤
          |(f t).z - (f t').z| + |(g t).z - (g t').z| +
            (|((f t).x - (f t').x) * (g t').y| + |(f t).x * ((g t).y - (g t').y)|) := by
        exact (abs_add_three _ _ _).trans (add_le_add (le_refl _) (abs_add_le _ _))
      _ ≤ (L₂ * |t - t'|) + (L₂' * |t - t'|) +
          ((L * B') * |t - t'| + (B * L') * |t - t'|) :=
        add_le_add (add_le_add (hf.lipz t t') (hg.lipz t t')) (add_le_add hcross1 hcross2)
      _ = (L₂ + L₂' + B * L' + L * B') * |t - t'| := by ring

lemma HorizontalBoundedLipschitz.lifted_product_aux {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M) (α : ℝ) (m : ℕ) :
    HorizontalBoundedLipschitz (fun t => lifted_product φ α m t) (m * M) (m * M) (m * M + m ^ 2 * M ^ 2)
      (m * M + m ^ 2 * M ^ 2) := by
  induction m with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp
  | succ m ih =>
      have hs := (HorizontalBoundedLipschitz.shift hφ ((m : ℝ) * α))
      have hm := (HorizontalBoundedLipschitz.mul_aux ih hs)
      have hB2 : (m : ℝ) * M + (m : ℝ) ^ 2 * M ^ 2 + M + (m : ℝ) * M * M ≤
          ((m + 1 : ℕ) : ℝ) * M + ((m + 1 : ℕ) : ℝ) ^ 2 * M ^ 2 := by
        push_cast
        nlinarith [sq_nonneg M]
      have hL2 : (m : ℝ) * M + (m : ℝ) ^ 2 * M ^ 2 + M + (m : ℝ) * M * M +
          (m : ℝ) * M * M ≤ ((m + 1 : ℕ) : ℝ) * M + ((m + 1 : ℕ) : ℝ) ^ 2 * M ^ 2 := by
        push_cast
        nlinarith [sq_nonneg M]
      refine ⟨?_, ?_, fun t => (hm.bdz t).trans hB2, ?_, ?_, ?_⟩
      · simpa only [lifted_product_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hm.bdx
      · simpa only [lifted_product_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hm.bdy
      · simpa only [lifted_product_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hm.lipx
      · simpa only [lifted_product_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hm.lipy
      intro t t'
      exact (hm.lipz t t').trans (mul_le_mul_of_nonneg_right hL2 (abs_nonneg _))

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
