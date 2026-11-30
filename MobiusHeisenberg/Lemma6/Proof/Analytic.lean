import MobiusHeisenberg.Lemma6.Proof.ExistsHBL

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

lemma nrm_nonneg (g : MobiusHeisenberg.Heisenberg.Group) : 0 ≤ group_norm g := by
  unfold group_norm
  positivity

lemma nrm_one : group_norm (1 : MobiusHeisenberg.Heisenberg.Group) = 0 := by simp [group_norm]

/-- Coordinate bounds and one-variable Lipschitz bounds in each coordinate. -/
structure TwoVariableHorizontalBoundedLipschitz (f : ℝ → ℝ → MobiusHeisenberg.Heisenberg.Group) (B Lt Lu B₂ L₂t L₂u : ℝ) : Prop where
  bdx : ∀ t u, |(f t u).x| ≤ B
  bdy : ∀ t u, |(f t u).y| ≤ B
  bdz : ∀ t u, |(f t u).z| ≤ B₂
  lipxt : ∀ t t' u, |(f t u).x - (f t' u).x| ≤ Lt * |t - t'|
  lipxu : ∀ t u u', |(f t u).x - (f t u').x| ≤ Lu * |u - u'|
  lipyt : ∀ t t' u, |(f t u).y - (f t' u).y| ≤ Lt * |t - t'|
  lipyu : ∀ t u u', |(f t u).y - (f t u').y| ≤ Lu * |u - u'|
  lipzt : ∀ t t' u, |(f t u).z - (f t' u).z| ≤ L₂t * |t - t'|
  lipzu : ∀ t u u', |(f t u).z - (f t u').z| ≤ L₂u * |u - u'|

namespace TwoVariableHorizontalBoundedLipschitz

variable {f g : ℝ → ℝ → MobiusHeisenberg.Heisenberg.Group}
variable {B Lt Lu B₂ L₂t L₂u B' Lt' Lu' B₂' L₂t' L₂u' : ℝ}

lemma pure_t (hf : TwoVariableHorizontalBoundedLipschitz f B Lt Lu B₂ L₂t L₂u) (u : ℝ) : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (fun t => f t u) B Lt B₂ L₂t :=
  ⟨fun t => hf.bdx t u, fun t => hf.bdy t u, fun t => hf.bdz t u,
    fun t t' => hf.lipxt t t' u, fun t t' => hf.lipyt t t' u, fun t t' => hf.lipzt t t' u⟩

lemma pure_u (hf : TwoVariableHorizontalBoundedLipschitz f B Lt Lu B₂ L₂t L₂u) (t : ℝ) : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz (fun u => f t u) B Lu B₂ L₂u :=
  ⟨fun u => hf.bdx t u, fun u => hf.bdy t u, fun u => hf.bdz t u,
    fun u u' => hf.lipxu t u u', fun u u' => hf.lipyu t u u', fun u u' => hf.lipzu t u u'⟩

lemma of_hbl {h : ℝ → MobiusHeisenberg.Heisenberg.Group} {b l b₂ l₂ : ℝ} (hh : MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz h b l b₂ l₂) :
    TwoVariableHorizontalBoundedLipschitz (fun t _ => h t) b l 0 b₂ l₂ 0 := by
  refine ⟨fun t u => hh.bdx t, fun t u => hh.bdy t, fun t u => hh.bdz t,
    fun t t' u => hh.lipx t t', ?_, fun t t' u => hh.lipy t t', ?_,
    fun t t' u => hh.lipz t t', ?_⟩
  · intro t u u'; simp
  · intro t u u'; simp
  · intro t u u'; simp

lemma mono (hf : TwoVariableHorizontalBoundedLipschitz f B Lt Lu B₂ L₂t L₂u) (hB : B ≤ B') (hLt : Lt ≤ Lt') (hLu : Lu ≤ Lu')
    (hB₂ : B₂ ≤ B₂') (hL₂t : L₂t ≤ L₂t') (hL₂u : L₂u ≤ L₂u') :
    TwoVariableHorizontalBoundedLipschitz f B' Lt' Lu' B₂' L₂t' L₂u' := by
  refine ⟨fun t u => (hf.bdx t u).trans hB, fun t u => (hf.bdy t u).trans hB,
    fun t u => (hf.bdz t u).trans hB₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t t' u
    exact (hf.lipxt t t' u).trans (mul_le_mul_of_nonneg_right hLt (abs_nonneg _))
  · intro t u u'
    exact (hf.lipxu t u u').trans (mul_le_mul_of_nonneg_right hLu (abs_nonneg _))
  · intro t t' u
    exact (hf.lipyt t t' u).trans (mul_le_mul_of_nonneg_right hLt (abs_nonneg _))
  · intro t u u'
    exact (hf.lipyu t u u').trans (mul_le_mul_of_nonneg_right hLu (abs_nonneg _))
  · intro t t' u
    exact (hf.lipzt t t' u).trans (mul_le_mul_of_nonneg_right hL₂t (abs_nonneg _))
  · intro t u u'
    exact (hf.lipzu t u u').trans (mul_le_mul_of_nonneg_right hL₂u (abs_nonneg _))

lemma mul (hf : TwoVariableHorizontalBoundedLipschitz f B Lt Lu B₂ L₂t L₂u) (hg : TwoVariableHorizontalBoundedLipschitz g B' Lt' Lu' B₂' L₂t' L₂u') :
    TwoVariableHorizontalBoundedLipschitz (fun t u => f t u * g t u) (B + B') (Lt + Lt') (Lu + Lu')
      (B₂ + B₂' + B * B') (L₂t + L₂t' + B * Lt' + Lt * B')
      (L₂u + L₂u' + B * Lu' + Lu * B') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_t u) (hg.pure_t u)).bdx t
  · intro t u
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_t u) (hg.pure_t u)).bdy t
  · intro t u
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_t u) (hg.pure_t u)).bdz t
  · intro t t' u
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_t u) (hg.pure_t u)).lipx t t'
  · intro t u u'
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_u t) (hg.pure_u t)).lipx u u'
  · intro t t' u
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_t u) (hg.pure_t u)).lipy t t'
  · intro t u u'
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_u t) (hg.pure_u t)).lipy u u'
  · intro t t' u
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_t u) (hg.pure_t u)).lipz t t'
  · intro t u u'
    exact (MobiusHeisenberg.Heisenberg.RationalPeriod.Construction.HorizontalBoundedLipschitz.mul_aux (hf.pure_u t) (hg.pure_u t)).lipz u u'

end TwoVariableHorizontalBoundedLipschitz

lemma abs_coefficient_le_one {s : ℝ} (hs : |s| ≤ 1) : |s * (s - 1) / 2| ≤ 1 := by
  have hs' : |s| ≤ 1 := hs
  have hsm : |s - 1| ≤ 2 := by
    calc
      |s - 1| ≤ |s| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 2 := by norm_num at *; linarith
  have hp : |s * (s - 1)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hs' hsm (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_one (by norm_num)).mpr hp

lemma TwoVariableHorizontalBoundedLipschitz.rpow {h : ℝ → MobiusHeisenberg.Heisenberg.Group} {B L B₂ L₂ : ℝ} (hh : HorizontalBoundedLipschitz h B L B₂ L₂)
    (hB : 0 ≤ B) (q : ℝ → ℝ → ℝ) (hq : ∀ t u, |q t u| ≤ 1)
    (hqt : ∀ t t' u, q t u = q t' u) (hqu : ∀ t u u', |q t u - q t u'| ≤ |u - u'|) :
    TwoVariableHorizontalBoundedLipschitz (fun t u => rpow (h t) (q t u)) B L B (B₂ + (B ^ 2))
      (L₂ + 2 * B * L) (B₂ + 2 * (B ^ 2)) := by
  have hL : 0 ≤ L := HorizontalBoundedLipschitz.nonneg_l_aux hh
  have hxy : ∀ t, |(h t).x * (h t).y| ≤ (B ^ 2) := by
    intro t
    rw [abs_mul]
    calc
      |(h t).x| * |(h t).y| ≤ B * B :=
        mul_le_mul (hh.bdx t) (hh.bdy t) (abs_nonneg _) hB
      _ = (B ^ 2) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u
    simp only [rpow_x, abs_mul]
    calc
      |q t u| * |(h t).x| ≤ 1 * B := mul_le_mul (hq t u) (hh.bdx t) (abs_nonneg _) (by norm_num)
      _ = B := one_mul B
  · intro t u
    simp only [rpow_y, abs_mul]
    calc
      |q t u| * |(h t).y| ≤ 1 * B := mul_le_mul (hq t u) (hh.bdy t) (abs_nonneg _) (by norm_num)
      _ = B := one_mul B
  · intro t u
    simp only [rpow_z]
    calc
      |q t u * (h t).z + q t u * (q t u - 1) / 2 * ((h t).x * (h t).y)| ≤
          |q t u * (h t).z| + |q t u * (q t u - 1) / 2 * ((h t).x * (h t).y)| := abs_add_le _ _
      _ = |q t u| * |(h t).z| + |q t u * (q t u - 1) / 2| * |(h t).x * (h t).y| := by
        rw [abs_mul, abs_mul]
      _ ≤ 1 * B₂ + 1 * (B ^ 2) :=
        add_le_add (mul_le_mul (hq t u) (hh.bdz t) (abs_nonneg _) (by norm_num))
          (mul_le_mul (abs_coefficient_le_one (hq t u)) (hxy t) (abs_nonneg _) (by norm_num))
      _ = B₂ + (B ^ 2) := by ring
  · intro t t' u
    simp only [rpow_x]
    rw [hqt t' t u]
    rw [show q t u * (h t).x - q t u * (h t').x = q t u * ((h t).x - (h t').x) by ring,
      abs_mul]
    calc
      |q t u| * |(h t).x - (h t').x| ≤ 1 * (L * |t - t'|) :=
        mul_le_mul (hq t u) (hh.lipx t t') (abs_nonneg _) (by norm_num)
      _ = L * |t - t'| := by ring
  · intro t u u'
    simp only [rpow_x]
    rw [show q t u * (h t).x - q t u' * (h t).x = (q t u - q t u') * (h t).x by ring,
      abs_mul]
    calc
      |q t u - q t u'| * |(h t).x| ≤ |u - u'| * B :=
        mul_le_mul (hqu t u u') (hh.bdx t) (abs_nonneg _) (abs_nonneg _)
      _ = B * |u - u'| := by ring
  · intro t t' u
    simp only [rpow_y]
    rw [hqt t' t u]
    rw [show q t u * (h t).y - q t u * (h t').y = q t u * ((h t).y - (h t').y) by ring,
      abs_mul]
    calc
      |q t u| * |(h t).y - (h t').y| ≤ 1 * (L * |t - t'|) :=
        mul_le_mul (hq t u) (hh.lipy t t') (abs_nonneg _) (by norm_num)
      _ = L * |t - t'| := by ring
  · intro t u u'
    simp only [rpow_y]
    rw [show q t u * (h t).y - q t u' * (h t).y = (q t u - q t u') * (h t).y by ring,
      abs_mul]
    calc
      |q t u - q t u'| * |(h t).y| ≤ |u - u'| * B :=
        mul_le_mul (hqu t u u') (hh.bdy t) (abs_nonneg _) (abs_nonneg _)
      _ = B * |u - u'| := by ring
  · intro t t' u
    simp only [rpow_z]
    have hprod : |(h t).x * (h t).y - (h t').x * (h t').y| ≤ 2 * B * L * |t - t'| := by
      have heq : (h t).x * (h t).y - (h t').x * (h t').y =
          ((h t).x - (h t').x) * (h t').y + (h t).x * ((h t).y - (h t').y) := by ring
      rw [heq]
      calc
        |((h t).x - (h t').x) * (h t').y + (h t).x * ((h t).y - (h t').y)| ≤
            |((h t).x - (h t').x) * (h t').y| + |(h t).x * ((h t).y - (h t').y)| := abs_add_le _ _
        _ = |(h t).x - (h t').x| * |(h t').y| + |(h t).x| * |(h t).y - (h t').y| := by
          rw [abs_mul, abs_mul]
        _ ≤ (L * |t - t'|) * B + B * (L * |t - t'|) :=
          add_le_add (mul_le_mul (hh.lipx t t') (hh.bdy t') (abs_nonneg _) (mul_nonneg hL (abs_nonneg _)))
            (mul_le_mul (hh.bdx t) (hh.lipy t t') (abs_nonneg _) hB)
        _ = 2 * B * L * |t - t'| := by ring
    rw [hqt t' t u]
    have heq : (q t u * (h t).z + q t u * (q t u - 1) / 2 * ((h t).x * (h t).y)) -
        (q t u * (h t').z + q t u * (q t u - 1) / 2 * ((h t').x * (h t').y)) =
        q t u * ((h t).z - (h t').z) +
          q t u * (q t u - 1) / 2 * ((h t).x * (h t).y - (h t').x * (h t').y) := by ring
    rw [heq]
    calc
      |q t u * ((h t).z - (h t').z) +
          q t u * (q t u - 1) / 2 * ((h t).x * (h t).y - (h t').x * (h t').y)| ≤
          |q t u * ((h t).z - (h t').z)| +
            |q t u * (q t u - 1) / 2 * ((h t).x * (h t).y - (h t').x * (h t').y)| := abs_add_le _ _
      _ = |q t u| * |(h t).z - (h t').z| +
          |q t u * (q t u - 1) / 2| * |(h t).x * (h t).y - (h t').x * (h t').y| := by
        rw [abs_mul, abs_mul]
      _ ≤ 1 * (L₂ * |t - t'|) + 1 * (2 * B * L * |t - t'|) :=
        add_le_add (mul_le_mul (hq t u) (hh.lipz t t') (abs_nonneg _) (by norm_num))
          (mul_le_mul (abs_coefficient_le_one (hq t u)) hprod (abs_nonneg _) (by norm_num))
      _ = (L₂ + 2 * B * L) * |t - t'| := by ring
  · intro t u u'
    simp only [rpow_z]
    let d : ℝ := q t u - q t u'
    have hd : |d| ≤ |u - u'| := hqu t u u'
    have hcoef : |q t u + q t u' - 1| / 2 ≤ 2 := by
      have hsum : |q t u + q t u' - 1| ≤ 3 := by
        calc
          |q t u + q t u' - 1| ≤ |q t u| + |q t u'| + 1 := by
            calc
              |q t u + q t u' - 1| = |(q t u + q t u') + (-1)| := by congr 1
              _ ≤ |q t u + q t u'| + |(-1 : ℝ)| := abs_add_le _ _
              _ ≤ (|q t u| + |q t u'|) + 1 := by
                rw [abs_neg, abs_one]
                have hh := abs_add_le (q t u) (q t u')
                linarith
          _ ≤ 3 := by norm_num; linarith [hq t u, hq t u']
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have heq : (q t u * (h t).z + q t u * (q t u - 1) / 2 * ((h t).x * (h t).y)) -
        (q t u' * (h t).z + q t u' * (q t u' - 1) / 2 * ((h t).x * (h t).y)) =
        d * (h t).z + d * (q t u + q t u' - 1) / 2 * ((h t).x * (h t).y) := by
      dsimp [d]
      ring
    rw [heq]
    calc
      |d * (h t).z + d * (q t u + q t u' - 1) / 2 * ((h t).x * (h t).y)| ≤
          |d * (h t).z| + |d * (q t u + q t u' - 1) / 2 * ((h t).x * (h t).y)| := abs_add_le _ _
      _ = |d| * |(h t).z| + |d| * (|q t u + q t u' - 1| / 2) * |(h t).x * (h t).y| := by
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ |u - u'| * B₂ + |u - u'| * 2 * (B ^ 2) := by
        have h1 : |d| * |(h t).z| ≤ |u - u'| * B₂ :=
          mul_le_mul hd (hh.bdz t) (abs_nonneg _) (abs_nonneg (u - u'))
        have hdc : |d| * (|q t u + q t u' - 1| / 2) ≤ |u - u'| * 2 :=
          (mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ 2 by norm_num))
        have h2 : |d| * (|q t u + q t u' - 1| / 2) * |(h t).x * (h t).y| ≤
            (|u - u'| * 2) * (B ^ 2) :=
          mul_le_mul hdc (hxy t) (by positivity) (by positivity)
        exact add_le_add h1 h2
      _ = (B₂ + 2 * (B ^ 2)) * |u - u'| := by ring

def clamp1 (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma abs_clamp1_le (x : ℝ) : |clamp1 x| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clamp1_lipschitz (x y : ℝ) : |clamp1 x - clamp1 y| ≤ |x - y| := by
  calc
    |clamp1 x - clamp1 y| ≤ max |(-1) - (-1)| |min 1 x - min 1 y| :=
      abs_max_sub_max_le_max (-1) (min 1 x) (-1) (min 1 y)
    _ = max |min 1 x - min 1 y| |(-1) - (-1)| := max_comm _ _
    _ ≤ |x - y| := by
      apply max_le
      · simpa using abs_min_sub_min_le_max 1 x 1 y
      · simp

lemma clamp1_eq_self {x : ℝ} (hx : |x| ≤ 1) : clamp1 x = x := by
  rw [clamp1, min_eq_right (by linarith [(abs_le.mp hx).2]),
    max_eq_right (by linarith [(abs_le.mp hx).1])]

lemma interp_eq_cell {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} (α : ℝ) (r : ℕ) (t u : ℝ) (hu0 : 0 ≤ u)
    (hu : ⌊u⌋₊ = r) :
    interpolation φ α t u = lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 (u - r)) := by
  have hule : (r : ℝ) ≤ u := by
    rw [← hu]
    exact Nat.floor_le hu0
  have hult : u < (r : ℝ) + 1 := by
    rw [← hu]
    exact Nat.lt_floor_add_one u
  have hu' : 0 ≤ u - (r : ℝ) ∧ u - (r : ℝ) < 1 :=
    ⟨sub_nonneg.mpr hule, by linarith⟩
  have habs : |u - (r : ℝ)| ≤ 1 := by rw [abs_of_nonneg hu'.1]; linarith
  simp [interpolation, hu, clamp1_eq_self habs]

lemma interp_hbl2_cell {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q) :
    TwoVariableHorizontalBoundedLipschitz (fun t v => lifted_product φ α r t *
      rpow (φ (t + (r : ℝ) * α)) (clamp1 (v - r)))
      (2 * Q * M) (2 * Q * M) (2 * M) (8 * Q ^ 2 * M ^ 2)
      (8 * Q ^ 2 * M ^ 2) (4 * Q * M ^ 2) := by
  have hp : TwoVariableHorizontalBoundedLipschitz (fun t _ => lifted_product φ α r t) ((r : ℝ) * M) ((r : ℝ) * M) 0
      ((r : ℝ) * M + (r : ℝ) ^ 2 * M ^ 2) ((r : ℝ) * M + (r : ℝ) ^ 2 * M ^ 2) 0 :=
    TwoVariableHorizontalBoundedLipschitz.of_hbl (HorizontalBoundedLipschitz.lifted_product_aux hφ α r)
  have hg : HorizontalBoundedLipschitz (fun t => φ (t + (r : ℝ) * α)) M M M M :=
    HorizontalBoundedLipschitz.shift hφ ((r : ℝ) * α)
  have hrp := TwoVariableHorizontalBoundedLipschitz.rpow hg (by linarith) (fun _ v => clamp1 (v - r))
    (by intro t v; exact abs_clamp1_le _) (by intros; rfl)
    (by intro t u u'; simpa using clamp1_lipschitz (u - r) (u' - r))
  have hm := hp.mul hrp
  simp only [zero_add, zero_mul, add_zero] at hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have h1 : ((r : ℝ) + 1) * M ≤ 2 * Q * M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hM0]
  have h2 : ((r : ℝ) ^ 2 + r) * M ^ 2 ≤ 2 * Q ^ 2 * M ^ 2 := by
    have hc : (r : ℝ) ^ 2 + r ≤ 2 * Q ^ 2 := by
      nlinarith [sq_nonneg Q, mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hr0 hQ0)]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg M)
  have h3 : ((r : ℝ) ^ 2 + 2 * r + 2) * M ^ 2 ≤ 5 * Q ^ 2 * M ^ 2 := by
    have hc : (r : ℝ) ^ 2 + 2 * r + 2 ≤ 5 * Q ^ 2 := by
      nlinarith [sq_nonneg Q]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg M)
  have hM2 : M ^ 2 ≤ Q ^ 2 * M ^ 2 := by
    have hq2 : 1 ≤ Q ^ 2 := by nlinarith
    simpa using mul_le_mul_of_nonneg_right hq2 (sq_nonneg M)
  have hQm : Q * M ≤ Q ^ 2 * M ^ 2 := by
    have hq2 : Q ≤ Q ^ 2 := by nlinarith
    calc
      Q * M ≤ Q ^ 2 * M := mul_le_mul_of_nonneg_right hq2 hM0
      _ ≤ Q ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Q)
  have hB2 : (r : ℝ) * M + (r : ℝ) ^ 2 * M ^ 2 + (M + M ^ 2) + (r : ℝ) * M * M ≤
      8 * Q ^ 2 * M ^ 2 := by
    have hh : (r : ℝ) ^ 2 * M ^ 2 + (r : ℝ) * M * M ≤ 3 * Q ^ 2 * M ^ 2 := by
      nlinarith [h2]
    nlinarith [h1, h2, hM2, hQm]
  have hL2 : (r : ℝ) * M + (r : ℝ) ^ 2 * M ^ 2 + (M + 2 * M * M) +
      (r : ℝ) * M * M + (r : ℝ) * M * M ≤ 8 * Q ^ 2 * M ^ 2 := by
    nlinarith [h1, h3, hQm]
  have hMleQM2 : M ≤ Q * M ^ 2 := by nlinarith [sq_nonneg M]
  have hLu2 : M + 2 * M ^ 2 + (r : ℝ) * M * M ≤ 4 * Q * M ^ 2 := by
    have hr2 : (r : ℝ) * M * M + 2 * M ^ 2 ≤ 3 * Q * M ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg M)]
    nlinarith [hMleQM2, hr2]
  apply hm.mono
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [hB2]
  · nlinarith [hL2]
  · nlinarith [hLu2]

lemma interp_cell_bdx {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t u : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) : |(interpolation φ α t u).x| ≤ 2 * Q * M := by
  rw [interp_eq_cell α r t u hu0 hu]
  exact (interp_hbl2_cell hφ hM hQ α r hr).bdx t u

lemma interp_cell_bdy {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t u : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) : |(interpolation φ α t u).y| ≤ 2 * Q * M := by
  rw [interp_eq_cell α r t u hu0 hu]
  exact (interp_hbl2_cell hφ hM hQ α r hr).bdy t u

lemma interp_cell_bdz {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t u : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) : |(interpolation φ α t u).z| ≤ 8 * Q ^ 2 * M ^ 2 := by
  rw [interp_eq_cell α r t u hu0 hu]
  exact (interp_hbl2_cell hφ hM hQ α r hr).bdz t u

lemma interp_cell_lipxt {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t t' u : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) :
    |(interpolation φ α t u).x - (interpolation φ α t' u).x| ≤ 2 * Q * M * |t - t'| := by
  rw [interp_eq_cell α r t u hu0 hu, interp_eq_cell α r t' u hu0 hu]
  exact (interp_hbl2_cell hφ hM hQ α r hr).lipxt t t' u

lemma interp_cell_lipxu {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t u u' : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) (hu'0 : 0 ≤ u') (hu' : ⌊u'⌋₊ = r) :
    |(interpolation φ α t u).x - (interpolation φ α t u').x| ≤ 2 * M * |u - u'| := by
  rw [interp_eq_cell α r t u hu0 hu, interp_eq_cell α r t u' hu'0 hu']
  exact (interp_hbl2_cell hφ hM hQ α r hr).lipxu t u u'

lemma interp_cell_lipyt {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t t' u : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) :
    |(interpolation φ α t u).y - (interpolation φ α t' u).y| ≤ 2 * Q * M * |t - t'| := by
  rw [interp_eq_cell α r t u hu0 hu, interp_eq_cell α r t' u hu0 hu]
  exact (interp_hbl2_cell hφ hM hQ α r hr).lipyt t t' u

lemma interp_cell_lipyu {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t u u' : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) (hu'0 : 0 ≤ u') (hu' : ⌊u'⌋₊ = r) :
    |(interpolation φ α t u).y - (interpolation φ α t u').y| ≤ 2 * M * |u - u'| := by
  rw [interp_eq_cell α r t u hu0 hu, interp_eq_cell α r t u' hu'0 hu']
  exact (interp_hbl2_cell hφ hM hQ α r hr).lipyu t u u'

lemma interp_cell_lipzt {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t t' u : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) :
    |(interpolation φ α t u).z - (interpolation φ α t' u).z| ≤ 8 * Q ^ 2 * M ^ 2 * |t - t'| := by
  rw [interp_eq_cell α r t u hu0 hu, interp_eq_cell α r t' u hu0 hu]
  exact (interp_hbl2_cell hφ hM hQ α r hr).lipzt t t' u

lemma interp_cell_lipzu {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M Q : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t u u' : ℝ) (hu0 : 0 ≤ u) (hu : ⌊u⌋₊ = r) (hu'0 : 0 ≤ u') (hu' : ⌊u'⌋₊ = r) :
    |(interpolation φ α t u).z - (interpolation φ α t u').z| ≤ 4 * Q * M ^ 2 * |u - u'| := by
  rw [interp_eq_cell α r t u hu0 hu, interp_eq_cell α r t u' hu'0 hu']
  exact (interp_hbl2_cell hφ hM hQ α r hr).lipzu t u u'

lemma TwoVariableHorizontalBoundedLipschitz.congr {f g : ℝ → ℝ → MobiusHeisenberg.Heisenberg.Group} {B Lt Lu B₂ L₂t L₂u : ℝ}
    (hfg : ∀ t u, f t u = g t u) (hf : TwoVariableHorizontalBoundedLipschitz f B Lt Lu B₂ L₂t L₂u) :
    TwoVariableHorizontalBoundedLipschitz g B Lt Lu B₂ L₂t L₂u := by
  refine ⟨fun t u => ?_, fun t u => ?_, fun t u => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hfg] using hf.bdx t u
  · simpa only [hfg] using hf.bdy t u
  · simpa only [hfg] using hf.bdz t u
  · intro t t' u
    simpa only [hfg] using hf.lipxt t t' u
  · intro t u u'
    simpa only [hfg] using hf.lipxu t u u'
  · intro t t' u
    simpa only [hfg] using hf.lipyt t t' u
  · intro t u u'
    simpa only [hfg] using hf.lipyu t u u'
  · intro t t' u
    simpa only [hfg] using hf.lipzt t t' u
  · intro t u u'
    simpa only [hfg] using hf.lipzu t u u'

lemma TwoVariableHorizontalBoundedLipschitz.scale_u {f : ℝ → ℝ → MobiusHeisenberg.Heisenberg.Group} {B Lt Lu B₂ L₂t L₂u : ℝ}
    (hf : TwoVariableHorizontalBoundedLipschitz f B Lt Lu B₂ L₂t L₂u) (q : ℝ) :
    TwoVariableHorizontalBoundedLipschitz (fun t u => f t (q * u)) B Lt (|q| * Lu) B₂ L₂t (|q| * L₂u) := by
  refine ⟨fun t u => hf.bdx t _, fun t u => hf.bdy t _, fun t u => hf.bdz t _,
    fun t t' u => hf.lipxt t t' _, ?_, fun t t' u => hf.lipyt t t' _, ?_,
    fun t t' u => hf.lipzt t t' _, ?_⟩
  · intro t u u'
    have h := hf.lipxu t (q * u) (q * u')
    rw [show q * u - q * u' = q * (u - u') by ring, abs_mul] at h
    convert h using 1 ; ring
  · intro t u u'
    have h := hf.lipyu t (q * u) (q * u')
    rw [show q * u - q * u' = q * (u - u') by ring, abs_mul] at h
    convert h using 1 ; ring
  · intro t u u'
    have h := hf.lipzu t (q * u) (q * u')
    rw [show q * u - q * u' = q * (u - u') by ring, abs_mul] at h
    convert h using 1 ; ring

lemma dhat_cell_hbl2 {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q) :
    TwoVariableHorizontalBoundedLipschitz (fun t s => rpow (lifted_product φ α Q t) (-clamp1 s) *
      (lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 (Q * s - r))))
      (4 * Q * M) (4 * Q * M) (4 * Q * M) (16 * Q ^ 2 * M ^ 2)
      (16 * Q ^ 2 * M ^ 2) (16 * Q ^ 2 * M ^ 2) := by
  have hA := HorizontalBoundedLipschitz.lifted_product_aux hφ α Q
  have hB0 : 0 ≤ (Q : ℝ) * M := mul_nonneg (Nat.cast_nonneg Q) (by linarith)
  have hR := TwoVariableHorizontalBoundedLipschitz.rpow hA hB0 (fun _ s => -clamp1 s)
    (by intro t s; simpa using abs_clamp1_le s) (by intros; rfl)
    (by
      intro t s s'
      have h := clamp1_lipschitz s s'
      simpa only [neg_sub_neg, abs_sub_comm] using h)
  have hI0 := interp_hbl2_cell hφ hM hQ α r hr
  have hI := hI0.scale_u Q
  have hm := hR.mul hI
  simp only [abs_of_nonneg (show (0 : ℝ) ≤ (Q : ℝ) from Nat.cast_nonneg Q)  ] at hm
  ring_nf at hm
  have hm' := TwoVariableHorizontalBoundedLipschitz.congr (f := fun t s => rpow (lifted_product φ α Q t) (-clamp1 s) *
      (lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 (-(r : ℝ) + Q * s))))
    (g := fun t s => rpow (lifted_product φ α Q t) (-clamp1 s) *
      (lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 (Q * s - r))))
    (by intro t s; congr 2; ring_nf) hm
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hQm : (Q : ℝ) * M ≤ (Q : ℝ) ^ 2 * M ^ 2 := by
    have hq2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc
      (Q : ℝ) * M ≤ (Q : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_right hq2 hM0
      _ ≤ (Q : ℝ) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg (Q : ℝ))
  apply hm'.mono <;> push_cast at * <;> nlinarith [sq_nonneg Q, sq_nonneg M, hQm]

lemma dhat_eq_cell {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} (α : ℝ) (Q : ℕ) (r : ℕ) (t s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s) (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) :
    interpolated_correction φ α Q t s = rpow (lifted_product φ α Q t) (-clamp1 s) *
      (lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 ((Q : ℝ) * s - r))) := by
  have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
  rw [interpolated_correction, interp_eq_cell α r t ((Q : ℝ) * s) hQs0 hfloor, clamp1_eq_self hsabs]

lemma dhat_cell_bdx {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) : |(interpolated_correction φ α Q t s).x| ≤ 4 * Q * M := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor]
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).bdx t s

lemma dhat_cell_bdy {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) : |(interpolated_correction φ α Q t s).y| ≤ 4 * Q * M := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor]
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).bdy t s

lemma dhat_cell_bdz {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) : |(interpolated_correction φ α Q t s).z| ≤ 16 * Q ^ 2 * M ^ 2 := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor]
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).bdz t s

lemma dhat_cell_lipxt {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t t' s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) :
    |(interpolated_correction φ α Q t s).x - (interpolated_correction φ α Q t' s).x| ≤ 4 * Q * M * |t - t'| := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor,
    dhat_eq_cell α Q r t' s hs0 hs1 hQs0 hfloor]
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).lipxt t t' s

lemma dhat_cell_lipxu {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t s s' : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1)
    (hQs'0 : 0 ≤ (Q : ℝ) * s') (hfloor' : ⌊(Q : ℝ) * s'⌋₊ = r) :
    |(interpolated_correction φ α Q t s).x - (interpolated_correction φ α Q t s').x| ≤ 4 * Q * M * |s - s'| := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor,
    dhat_eq_cell α Q r t s' hs'0 hs'1 hQs'0 hfloor']
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).lipxu t s s'

lemma dhat_cell_lipyt {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t t' s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) :
    |(interpolated_correction φ α Q t s).y - (interpolated_correction φ α Q t' s).y| ≤ 4 * Q * M * |t - t'| := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor,
    dhat_eq_cell α Q r t' s hs0 hs1 hQs0 hfloor]
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).lipyt t t' s

lemma dhat_cell_lipyu {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t s s' : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1)
    (hQs'0 : 0 ≤ (Q : ℝ) * s') (hfloor' : ⌊(Q : ℝ) * s'⌋₊ = r) :
    |(interpolated_correction φ α Q t s).y - (interpolated_correction φ α Q t s').y| ≤ 4 * Q * M * |s - s'| := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor,
    dhat_eq_cell α Q r t s' hs'0 hs'1 hQs'0 hfloor']
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).lipyu t s s'

lemma dhat_cell_lipzt {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t t' s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) :
    |(interpolated_correction φ α Q t s).z - (interpolated_correction φ α Q t' s).z| ≤ 16 * Q ^ 2 * M ^ 2 * |t - t'| := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor,
    dhat_eq_cell α Q r t' s hs0 hs1 hQs0 hfloor]
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).lipzt t t' s

lemma dhat_cell_lipzu {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz φ M M M M)
    (hM : 1 ≤ M) (Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (α : ℝ) (r : ℕ) (hr : (r : ℝ) ≤ Q)
    (t s s' : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hfloor : ⌊(Q : ℝ) * s⌋₊ = r) (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1)
    (hQs'0 : 0 ≤ (Q : ℝ) * s') (hfloor' : ⌊(Q : ℝ) * s'⌋₊ = r) :
    |(interpolated_correction φ α Q t s).z - (interpolated_correction φ α Q t s').z| ≤ 16 * Q ^ 2 * M ^ 2 * |s - s'| := by
  rw [dhat_eq_cell α Q r t s hs0 hs1 hQs0 hfloor,
    dhat_eq_cell α Q r t s' hs'0 hs'1 hQs'0 hfloor']
  exact (dhat_cell_hbl2 hφ hM Q hQ α r hr).lipzu t s s'

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
