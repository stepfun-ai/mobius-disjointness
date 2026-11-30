import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Heisenberg.Chain
import MobiusHeisenberg.Heisenberg.Topology


section

open scoped NNReal

namespace MobiusHeisenberg

namespace Heisenberg.Chain

variable {X : Type*}

lemma bdd_below_range_nnreal {ι : Sort*} (f : ι → ℝ≥0) : BddBelow (Set.range f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact zero_le

lemma nnreal_i_inf_le {ι : Sort*} (f : ι → ℝ≥0) (i : ι) :
    (⨅ i, f i) ≤ f i :=
  ciInf_le (bdd_below_range_nnreal f) i

@[simp] lemma cost_nil (d : X → X → ℝ≥0) (x y : X) :
    cost d x [] y = d x y := by
  simp [cost]

lemma cost_cons (d : X → X → ℝ≥0) (x a : X) (l : List X) (y : X) :
    cost d x (a :: l) y = d x a + cost d a l y := by
  simp [cost]

lemma cost_append_middle (d : X → X → ℝ≥0) (x y z : X) (l₁ l₂ : List X) :
    cost d x (l₁ ++ y :: l₂) z =
      cost d x l₁ y + cost d y l₂ z := by
  induction l₁ generalizing x with
  | nil => simp [cost_cons]
  | cons a l ih =>
      simp only [List.cons_append, cost_cons, ih, add_assoc]

/-- The sum of the `D`-costs of a chain bounds its endpoint distance. -/
lemma endpoint_le_cost {D : X → X → ℝ≥0}
    (tri : ∀ x y z, D x z ≤ D x y + D y z) (x : X) (l : List X) (y : X) :
    D x y ≤ cost D x l y := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
      rw [cost_cons]
      exact (tri x a y).trans (add_le_add_right (ih a) (D x a))

/-- Pointwise domination by `K * d` passes to chain costs. -/
lemma cost_le_mul_cost {d D : X → X → ℝ≥0} {K : ℝ≥0}
    (h : ∀ x y, D x y ≤ K * d x y) (x : X) (l : List X) (y : X) :
    cost D x l y ≤ K * cost d x l y := by
  induction l generalizing x with
  | nil => simpa using h x y
  | cons a l ih =>
      rw [cost_cons, cost_cons]
      calc
        D x a + cost D a l y ≤ (K * d x a) + (K * cost d a l y) :=
          add_le_add (h x a) (ih a)
        _ = K * (d x a + cost d a l y) := (mul_add K _ _).symm

end Heisenberg.Chain

namespace Heisenberg.Chain

variable {X Y : Type*}

lemma cdist_le (d : X → X → ℝ≥0) (x y : X) : cdist d x y ≤ d x y := by
  simpa [cdist] using nnreal_i_inf_le (fun l : List X => cost d x l y) []

lemma cdist_self {d : X → X → ℝ≥0} (h0 : ∀ x, d x x = 0) (x : X) : cdist d x x = 0 := by
  apply le_antisymm
  · simpa [h0] using cdist_le d x x
  · exact zero_le

lemma cdist_comm {d : X → X → ℝ≥0} (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x) (x y : X) :
    cdist d x y = cdist d y x := by
  apply NNReal.coe_injective
  rw [coe_cdist_eq_dist_of_pre_nn_dist d h0 hs,
    coe_cdist_eq_dist_of_pre_nn_dist d h0 hs]
  exact @dist_comm X (PseudoMetricSpace.ofPreNNDist d h0 hs) x y

lemma cdist_triangle (d : X → X → ℝ≥0) (x y z : X) :
    cdist d x z ≤ cdist d x y + cdist d y z := by
  unfold cdist
  refine NNReal.le_iInf_add_iInf ?_
  intro l₁ l₂
  calc
    cdist d x z ≤ cost d x (l₁ ++ y :: l₂) z :=
      nnreal_i_inf_le (fun l : List X => cost d x l z) _
    _ = cost d x l₁ y + cost d y l₂ z := cost_append_middle d x y z l₁ l₂

/-- Any triangle-inequality function dominated by `K d` is dominated by `K cdist d`. -/
lemma le_mul_cdist {d : X → X → ℝ≥0} {D : X → X → ℝ≥0} {K : ℝ≥0}
    (tri : ∀ x y z, D x z ≤ D x y + D y z) (h : ∀ x y, D x y ≤ K * d x y)
    (x y : X) : D x y ≤ K * cdist d x y := by
  unfold cdist
  rw [NNReal.mul_iInf]
  refine le_ciInf (fun l => ?_)
  exact (endpoint_le_cost tri x l y).trans
    (cost_le_mul_cost h x l y)

lemma cdist_map_le {d : X → X → ℝ≥0} {d' : Y → Y → ℝ≥0} {K : ℝ≥0} (f : X → Y)
    (h : ∀ x y, d' (f x) (f y) ≤ K * d x y) (x y : X) :
    cdist d' (f x) (f y) ≤ K * cdist d x y := by
  exact le_mul_cdist
    (D := fun a b => cdist d' (f a) (f b))
    (fun a b c => cdist_triangle d' (f a) (f b) (f c))
    (fun a b => (cdist_le d' (f a) (f b)).trans (h a b)) x y

lemma cdist_map_eq {d : X → X → ℝ≥0} (e : X ≃ X)
    (h : ∀ x y, d (e x) (e y) = d x y) (x y : X) :
    cdist d (e x) (e y) = cdist d x y := by
  apply le_antisymm
  · simpa using cdist_map_le (K := 1) e (fun a b => by simpa using (h a b).le) x y
  · have h' : ∀ a b, d (e.symm a) (e.symm b) = d a b := by
      intro a b
      rw [← h (e.symm a) (e.symm b)]
      simp
    simpa using cdist_map_le (K := 1) e.symm
      (fun a b => by simpa using (h' a b).le) (e x) (e y)

lemma abs_sub_le_mul_cdist {d : X → X → ℝ≥0} {K : ℝ≥0} (F : X → ℝ)
    (h : ∀ x y, |F x - F y| ≤ K * d x y) (x y : X) :
    |F x - F y| ≤ K * cdist d x y := by
  let D : X → X → ℝ≥0 := fun a b => (|F a - F b|).toNNReal
  have htri : ∀ a b c, D a c ≤ D a b + D b c := by
    intro a b c
    dsimp [D]
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (abs_nonneg _)]
    exact abs_sub_le (F a) (F b) (F c)
  have hD : ∀ a b, D a b ≤ K * d a b := by
    intro a b
    dsimp [D]
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _)]
    exact h a b
  have H := le_mul_cdist htri hD x y
  have H' := NNReal.coe_le_coe.mpr H
  simpa only [D, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _)] using H'

end Heisenberg.Chain

namespace Heisenberg.Chain

variable {X : Type*} {Γ : Type*} [_root_.Group Γ] [MulAction Γ X]

lemma cdist_smul {d : X → X → ℝ≥0}
    (hd : ∀ (γ : Γ) x y, d (γ • x) (γ • y) = d x y) (γ : Γ) (x y : X) :
    cdist d (γ • x) (γ • y) = cdist d x y := by
  exact cdist_map_eq (MulAction.toPerm γ) (fun a b => hd γ a b) x y

end Heisenberg.Chain

namespace Heisenberg.Chain

variable {X : Type*} {Γ : Type*} [_root_.Group Γ] [MulAction Γ X]

lemma qdist_le_cdist_smul (d : X → X → ℝ≥0) (γ : Γ) (x y : X) :
    qdist Γ d x y ≤ cdist d (γ • x) y := by
  exact nnreal_i_inf_le (fun δ : Γ => cdist d (δ • x) y) γ

lemma qdist_le_cdist (d : X → X → ℝ≥0) (x y : X) : qdist Γ d x y ≤ cdist d x y := by
  simpa using qdist_le_cdist_smul d (1 : Γ) x y

lemma qdist_smul_left (d : X → X → ℝ≥0) (γ : Γ) (x y : X) :
    qdist Γ d (γ • x) y = qdist Γ d x y := by
  unfold qdist
  simpa only [mul_smul, Equiv.coe_mulRight] using
    (Equiv.iInf_comp (g := fun δ : Γ => cdist d (δ • x) y) (Equiv.mulRight γ))

lemma qdist_smul_right {d : X → X → ℝ≥0} (hd : ∀ (γ : Γ) x y, d (γ • x) (γ • y) = d x y)
    (γ : Γ) (x y : X) : qdist Γ d x (γ • y) = qdist Γ d x y := by
  calc
    qdist Γ d x (γ • y) = ⨅ δ : Γ, cdist d ((γ⁻¹ * δ) • x) y := by
      apply iInf_congr
      intro δ
      rw [mul_smul]
      have h := cdist_smul hd γ⁻¹ (δ • x) (γ • y)
      simpa only [inv_smul_smul] using h.symm
    _ = qdist Γ d x y := by
      unfold qdist
      simpa only [mul_smul, Equiv.coe_mulLeft] using
        (Equiv.iInf_comp (g := fun δ : Γ => cdist d (δ • x) y) (Equiv.mulLeft γ⁻¹))

lemma qdist_self {d : X → X → ℝ≥0} (h0 : ∀ x, d x x = 0) (x : X) : qdist Γ d x x = 0 := by
  apply le_antisymm
  · exact (qdist_le_cdist d x x).trans_eq (cdist_self h0 x)
  · exact zero_le

lemma qdist_comm {d : X → X → ℝ≥0} (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (hd : ∀ (γ : Γ) x y, d (γ • x) (γ • y) = d x y) (x y : X) :
    qdist Γ d x y = qdist Γ d y x := by
  apply le_antisymm
  · change qdist Γ d x y ≤ ⨅ δ : Γ, cdist d (δ • y) x
    refine le_ciInf (fun δ => ?_)
    calc
      qdist Γ d x y ≤ cdist d (δ⁻¹ • x) y := qdist_le_cdist_smul d δ⁻¹ x y
      _ = cdist d y (δ⁻¹ • x) := cdist_comm h0 hs _ _
      _ = cdist d (δ • y) x := by
        have h := cdist_smul hd δ y (δ⁻¹ • x)
        simpa using h.symm
  · change qdist Γ d y x ≤ ⨅ δ : Γ, cdist d (δ • x) y
    refine le_ciInf (fun δ => ?_)
    calc
      qdist Γ d y x ≤ cdist d (δ⁻¹ • y) x := qdist_le_cdist_smul d δ⁻¹ y x
      _ = cdist d x (δ⁻¹ • y) := cdist_comm h0 hs _ _
      _ = cdist d (δ • x) y := by
        have h := cdist_smul hd δ x (δ⁻¹ • y)
        simpa using h.symm

lemma qdist_triangle {d : X → X → ℝ≥0} (hd : ∀ (γ : Γ) x y, d (γ • x) (γ • y) = d x y)
    (x y z : X) : qdist Γ d x z ≤ qdist Γ d x y + qdist Γ d y z := by
  unfold qdist
  refine NNReal.le_iInf_add_iInf ?_
  intro γ δ
  calc
    qdist Γ d x z ≤ cdist d ((δ * γ) • x) z := qdist_le_cdist_smul d (δ * γ) x z
    _ ≤ cdist d ((δ * γ) • x) (δ • y) + cdist d (δ • y) z :=
      cdist_triangle d _ _ _
    _ = cdist d (γ • x) y + cdist d (δ • y) z := by
      rw [mul_smul, cdist_smul hd δ (γ • x) y]

lemma exists_cdist_lt_of_qdist_lt {d : X → X → ℝ≥0} {x y : X} {r : ℝ≥0}
    (h : qdist Γ d x y < r) : ∃ γ : Γ, cdist d (γ • x) y < r := by
  unfold qdist at h
  exact (ciInf_lt_iff (bdd_below_range_nnreal
    (fun γ : Γ => cdist d (γ • x) y))).mp h

lemma qdist_map_le {X' : Type*} {Γ' : Type*} [_root_.Group Γ'] [MulAction Γ' X']
    {d : X → X → ℝ≥0} {d' : X' → X' → ℝ≥0} {K : ℝ≥0} (f : X → X')
    (hf : ∀ (γ : Γ) x, ∃ γ' : Γ', f (γ • x) = γ' • f x)
    (h : ∀ x y, cdist d' (f x) (f y) ≤ K * cdist d x y) (x y : X) :
    qdist Γ' d' (f x) (f y) ≤ K * qdist Γ d x y := by
  unfold qdist
  rw [NNReal.mul_iInf]
  refine le_ciInf (fun γ => ?_)
  obtain ⟨γ', hγ'⟩ := hf γ x
  calc
    qdist Γ' d' (f x) (f y) ≤ cdist d' (γ' • f x) (f y) :=
      nnreal_i_inf_le (fun γ' : Γ' => cdist d' (γ' • f x) (f y)) γ'
    _ = cdist d' (f (γ • x)) (f y) := by rw [hγ']
    _ ≤ K * cdist d (γ • x) y := h _ _

end Heisenberg.Chain

end MobiusHeisenberg

end
