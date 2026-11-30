import MobiusHeisenberg.Theorem1.Bridge.Maps

open Matrix

open scoped NNReal ENNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg.Nilmanifold.HeisenbergModel.Metric

open MobiusHeisenberg MobiusHeisenberg.Nilmanifold.HeisenbergModel

/-! The elementary algebra behind the estimate. -/

lemma heis_raw_norm_min_le (a b z : ℝ) :
    min (MobiusHeisenberg.Heisenberg.Group.nrm (⟨a, b, z⟩ : MobiusHeisenberg.Heisenberg.Group) : ℝ)
        (MobiusHeisenberg.Heisenberg.Group.nrm ((⟨a, b, z⟩ : MobiusHeisenberg.Heisenberg.Group)⁻¹) : ℝ)
      ≤ 3 * max (max |a| |b|) (min |z - a * b| |z|) := by
  rw [MobiusHeisenberg.Heisenberg.Group.coe_nrm, MobiusHeisenberg.Heisenberg.Group.coe_nrm]
  simp only [MobiusHeisenberg.Heisenberg.Group.inv_x, MobiusHeisenberg.Heisenberg.Group.inv_y, MobiusHeisenberg.Heisenberg.Group.inv_z, abs_neg]
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have he : 0 ≤ min |a * b - z| |z| := le_min (abs_nonneg _) (abs_nonneg _)
  have he' : |a * b - z| = |z - a * b| := abs_sub_comm _ _
  rw [he']
  have h1 : |a| ≤ max (max |a| |b|) (min |z - a * b| |z|) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |b| ≤ max (max |a| |b|) (min |z - a * b| |z|) :=
    (le_max_right _ _).trans (le_max_left _ _)
  rcases le_total |z| |z - a * b| with h | h
  · rw [min_eq_left (by linarith)]
    have h3 : |z| ≤ max (max |a| |b|) (min |z - a * b| |z|) :=
      (le_min h (le_refl _)).trans (le_max_right _ _)
    nlinarith
  · rw [min_eq_right (by linarith)]
    have h3 : |z - a * b| ≤ max (max |a| |b|) (min |z - a * b| |z|) :=
      (le_min (le_refl _) h).trans (le_max_right _ _)
    nlinarith

/-- The Mal'cev coordinates are genuinely the coordinates specified by `MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of`. -/
lemma coords_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates (MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g s t g) = MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of s t g := by
  have hinj : Function.Injective (MobiusHeisenberg.Nilmanifold.malcev_product MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.X) := by
    intro u v huv
    rw [show MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.X = MobiusHeisenberg.Nilmanifold.HeisenbergModel.basis_x from rfl, MobiusHeisenberg.Nilmanifold.HeisenbergModel.malcev_prod_basis_x, MobiusHeisenberg.Nilmanifold.HeisenbergModel.malcev_prod_basis_x] at huv
    obtain ⟨hu, hv, hg⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_injective huv
    funext i
    fin_cases i
    · exact hu
    · exact hv
    · exact congrArg MobiusHeisenberg.Heisenberg.Group.x hg
    · exact congrArg MobiusHeisenberg.Heisenberg.Group.y hg
    · have h2 : u 2 = v 2 := congrArg MobiusHeisenberg.Heisenberg.Group.x hg
      have h3 : u 3 = v 3 := congrArg MobiusHeisenberg.Heisenberg.Group.y hg
      have hz := congrArg MobiusHeisenberg.Heisenberg.Group.z hg
      change u 4 + u 2 * u 3 = v 4 + v 2 * v 3 at hz
      rw [h2, h3] at hz
      exact add_right_cancel hz
  have hcoe : MobiusHeisenberg.Nilmanifold.malcev_product MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.X (MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of s t g) =
      ((MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g s t g : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : (Matrix (Fin 5) (Fin 5) ℝ)ˣ).val := by
    rw [show MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.X = MobiusHeisenberg.Nilmanifold.HeisenbergModel.basis_x from rfl, MobiusHeisenberg.Nilmanifold.HeisenbergModel.malcev_prod_basis_x]
    change MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat _ _ _ = MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat s t g
    congr 1
    ext <;> simp [MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of, MobiusHeisenberg.Nilmanifold.HeisenbergModel.heis_of]
  unfold MobiusHeisenberg.Nilmanifold.Filtered.coordinates
  rw [← hcoe]
  exact Function.leftInverse_invFun hinj (MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of s t g)

lemma mat_g_inv (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    (MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g s t g)⁻¹ = MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g (-s) (-t) g⁻¹ := by
  have hone : MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g 0 0 1 = 1 := Subtype.ext MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_u_one
  apply inv_eq_of_mul_eq_one_right
  rw [MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_mul]
  simp [hone]

@[simp] lemma coords_apply_zero (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 0 = MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  simp [coords_mat_g, MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of]

@[simp] lemma coords_apply_one (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 1 = MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  simp [coords_mat_g, MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of]

@[simp] lemma coords_apply_two (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 2 = (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).x := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [coords_mat_g, MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of_mat_g]
  rfl

@[simp] lemma coords_apply_three (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 3 = (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).y := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [coords_mat_g, MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of_mat_g]
  rfl

@[simp] lemma coords_apply_four (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 4 = (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).z - (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).x * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).y := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [coords_mat_g, MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of_mat_g]
  rfl

@[simp] lemma coords_inv_apply_zero (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 0 = -MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 0 := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp []

@[simp] lemma coords_inv_apply_one (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 1 = -MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 1 := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp []

@[simp] lemma coords_inv_apply_two (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 2 = -MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 2 := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp []

@[simp] lemma coords_inv_apply_three (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 3 = -MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 3 := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp []

@[simp] lemma coords_inv_apply_four (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 4 = -(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).z := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  rw [coords_mat_g, MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of_mat_g]
  simp [MobiusHeisenberg.Nilmanifold.HeisenbergModel.coords_of]

@[simp] lemma s_of_mul (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of (u * v) = MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u + MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of v := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  obtain ⟨s', t', g', rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g v
  rw [MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_mul]
  simp

@[simp] lemma t_of_mul (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of (u * v) = MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u + MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of v := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  obtain ⟨s', t', g', rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g v
  rw [MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_mul]
  simp

@[simp] lemma g_of_mul (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of (u * v) = MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  obtain ⟨s', t', g', rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g v
  rw [MobiusHeisenberg.Nilmanifold.HeisenbergModel.mat_g_mul]
  simp

@[simp] lemma s_of_inv (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u⁻¹ = -MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp

@[simp] lemma t_of_inv (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u⁻¹ = -MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp

@[simp] lemma g_of_inv (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u⁻¹ = (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ := by
  obtain ⟨s, t, g, rfl⟩ := MobiusHeisenberg.Nilmanifold.HeisenbergModel.exists_eq_mat_g u
  rw [mat_g_inv]
  simp

lemma abs_coords_zero_le_gauge (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 0| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u := by
  have h₁ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u) 0
  have h₂ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹) 0
  rw [coords_inv_apply_zero, Real.norm_eq_abs, abs_neg] at h₂
  exact le_min h₁ h₂

lemma abs_coords_one_le_gauge (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 1| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u := by
  have h₁ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u) 1
  have h₂ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹) 1
  rw [coords_inv_apply_one, Real.norm_eq_abs, abs_neg] at h₂
  exact le_min h₁ h₂

lemma abs_coords_two_le_gauge (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 2| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u := by
  have h₁ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u) 2
  have h₂ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹) 2
  rw [coords_inv_apply_two, Real.norm_eq_abs, abs_neg] at h₂
  exact le_min h₁ h₂

lemma abs_coords_three_le_gauge (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 3| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u := by
  have h₁ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u) 3
  have h₂ := norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹) 3
  rw [coords_inv_apply_three, Real.norm_eq_abs, abs_neg] at h₂
  exact le_min h₁ h₂

lemma abs_coords_four_le_norm (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 4| ≤ ‖MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u‖ :=
  norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u) 4

lemma abs_coords_inv_four_le_norm (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 4| ≤ ‖MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹‖ :=
  norm_le_pi_norm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹) 4

/-- Distance on the circle is bounded by the absolute value of any lift difference. -/
lemma circle_dist_le (s t : ℝ) : dist (s : UnitAddCircle) (t : UnitAddCircle) ≤ |s - t| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.norm_mk_le_norm).trans_eq (Real.norm_eq_abs _)

/-- The auxiliary NNReal-valued gauge giving the Green–Tao metric on the model group. -/
noncomputable def model_gauge (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : ℝ≥0 :=
  ⟨MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹), by
    unfold MobiusHeisenberg.Nilmanifold.Filtered.gauge
    exact le_min (norm_nonneg _) (norm_nonneg _)⟩

@[simp] lemma coe_model_gauge (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    (model_gauge u v : ℝ) = MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := rfl

lemma model_dist_eq_cdist (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    (MobiusHeisenberg.Heisenberg.Chain.cdist model_gauge u v : ℝ) = MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group_distance u v := by
  unfold MobiusHeisenberg.Heisenberg.Chain.cdist MobiusHeisenberg.Heisenberg.Chain.cost MobiusHeisenberg.Nilmanifold.Filtered.group_distance
  rw [NNReal.coe_iInf]
  congr 1
  funext l
  rw [NNReal.coe_list_sum, List.map_zipWith]
  rfl

lemma gauge_nonneg (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : 0 ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u := by
  unfold MobiusHeisenberg.Nilmanifold.Filtered.gauge
  exact le_min (norm_nonneg _) (norm_nonneg _)

lemma max_abs_xy_le_gauge (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    max |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 2| |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 3| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u :=
  max_le (abs_coords_two_le_gauge u) (abs_coords_three_le_gauge u)

lemma min_central_abs_le_gauge (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    min |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u 4| |(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).z| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge u := by
  have hz : |(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u).z| = |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates u⁻¹ 4| := by
    rw [coords_inv_apply_four, abs_neg]
  rw [hz]
  exact (min_le_min (abs_coords_four_le_norm u) (abs_coords_inv_four_le_norm u))

lemma qdist_inv_mul_le_gauge (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    (MobiusHeisenberg.Heisenberg.Group.qdist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹ : ℝ) ≤ 3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := by
  let w := u * v⁻¹
  let h : MobiusHeisenberg.Heisenberg.Group := MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹
  have hw : MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of w = h := by
    dsimp [w, h]
    rw [g_of_mul, g_of_inv]
  have hq₁ : MobiusHeisenberg.Heisenberg.Group.qdist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹ ≤ MobiusHeisenberg.Heisenberg.Group.nrm h := by
    have ht := MobiusHeisenberg.Heisenberg.Group.qdist_le_nrm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹
    simpa [h, mul_assoc] using ht
  have hq₂ : MobiusHeisenberg.Heisenberg.Group.qdist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹ ≤ MobiusHeisenberg.Heisenberg.Group.nrm h⁻¹ := by
    have ht := MobiusHeisenberg.Heisenberg.Group.qdist_le_nrm (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹
    rw [MobiusHeisenberg.Heisenberg.Group.qdist_comm] at ht
    simpa [h, _root_.mul_inv_rev] using ht
  have hq : (MobiusHeisenberg.Heisenberg.Group.qdist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹ : ℝ) ≤
      min (MobiusHeisenberg.Heisenberg.Group.nrm h : ℝ) (MobiusHeisenberg.Heisenberg.Group.nrm h⁻¹ : ℝ) :=
    le_min (by exact_mod_cast hq₁) (by exact_mod_cast hq₂)
  have hraw : min (MobiusHeisenberg.Heisenberg.Group.nrm h : ℝ) (MobiusHeisenberg.Heisenberg.Group.nrm h⁻¹ : ℝ) ≤
      3 * max (max |(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹).x| |(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹).y|)
        (min |(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹).z - (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹).x * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹).y|
          |(MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u * (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹).z|) := by
    exact heis_raw_norm_min_le _ _ _
  have h4 : |h.z - h.x * h.y| = |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates w 4| := by
    rw [coords_apply_four, ← hw]
  have hxy : max |h.x| |h.y| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge w := by
    simpa only [← hw, coords_apply_two, coords_apply_three] using max_abs_xy_le_gauge w
  have hc : min |h.z - h.x * h.y| |h.z| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge w := by
    rw [h4]
    simpa only [hw] using min_central_abs_le_gauge w
  calc
    (MobiusHeisenberg.Heisenberg.Group.qdist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of u)⁻¹ (MobiusHeisenberg.Nilmanifold.HeisenbergModel.g_of v)⁻¹ : ℝ)
        ≤ min (MobiusHeisenberg.Heisenberg.Group.nrm h : ℝ) (MobiusHeisenberg.Heisenberg.Group.nrm h⁻¹ : ℝ) := hq
    _ ≤ 3 * max (max |h.x| |h.y|) (min |h.z - h.x * h.y| |h.z|) := hraw
    _ ≤ 3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge w := by
      exact mul_le_mul_of_nonneg_left (max_le hxy hc) (by norm_num)
    _ = 3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := rfl

lemma circle_output_le_gauge (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    dist ((MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u : ℝ) : UnitAddCircle) ((MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of v : ℝ) : UnitAddCircle) ≤
      3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := by
  have hs : |MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u - MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of v| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := by
    calc
      |MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of u - MobiusHeisenberg.Nilmanifold.HeisenbergModel.s_of v| = |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates (u * v⁻¹) 0| := by
        rw [coords_apply_zero, s_of_mul, s_of_inv, sub_eq_add_neg]
      _ ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := abs_coords_zero_le_gauge _
  exact (circle_dist_le _ _).trans (by nlinarith [gauge_nonneg (u * v⁻¹)])

lemma circle_output_le_gauge_t (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    dist ((MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u : ℝ) : UnitAddCircle) ((MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of v : ℝ) : UnitAddCircle) ≤
      3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := by
  have ht : |MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u - MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of v| ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := by
    calc
      |MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of u - MobiusHeisenberg.Nilmanifold.HeisenbergModel.t_of v| = |MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.coordinates (u * v⁻¹) 1| := by
        rw [coords_apply_one, t_of_mul, t_of_inv, sub_eq_add_neg]
      _ ≤ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := abs_coords_one_le_gauge _
  exact (circle_dist_le _ _).trans (by nlinarith [gauge_nonneg (u * v⁻¹)])

lemma dist_xi_g_le_gauge (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    dist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g u) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g v) ≤ 3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (u * v⁻¹) := by
  simp only [MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g, Prod.dist_eq, MobiusHeisenberg.Heisenberg.Metric.dist_heis_nil, MobiusHeisenberg.Heisenberg.Nilmanifold.ndist_mk]
  exact max_le (qdist_inv_mul_le_gauge u v)
    (max_le (circle_output_le_gauge u v) (circle_output_le_gauge_t u v))

lemma dist_xi_g_le_dist_g (u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) :
    dist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g u) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g v) ≤ 3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group_distance u v := by
  have hgauge (x y : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group) : nndist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g x) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g y) ≤ (3 : ℝ≥0) * model_gauge x y := by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.coe_mul]
    change dist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g x) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g y) ≤ (3 : ℝ) * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.gauge (x * y⁻¹)
    exact dist_xi_g_le_gauge x y
  have hcd := MobiusHeisenberg.Heisenberg.Chain.le_mul_cdist (d := model_gauge)
    (D := fun x y => nndist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g x) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g y)) (K := (3 : ℝ≥0))
    (fun x y z => nndist_triangle (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g x) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g y) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g z)) hgauge u v
  have htotal : (nndist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g u) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g v) : ℝ) ≤
      3 * (MobiusHeisenberg.Heisenberg.Chain.cdist model_gauge u v : ℝ) := by
    exact_mod_cast hcd
  rw [model_dist_eq_cdist] at htotal
  exact htotal

/-- Passing from the group to the lattice quotient is an infimum over representatives. -/
lemma edist_xi_le_aux (p q : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group) :
    edist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q) ≤ (3 : ℝ≥0) * ENNReal.ofReal (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance p q) := by
  let S : Set ℝ := {r | ∃ u v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group,
    (u : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group) = p ∧ (v : MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group ⧸ MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.lattice_group) = q ∧
      r = MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group_distance u v}
  let I := {r : ℝ // r ∈ S}
  have hI : Nonempty I := by
    obtain ⟨u, hu⟩ := Quotient.exists_rep p
    obtain ⟨v, hv⟩ := Quotient.exists_rep q
    exact ⟨⟨MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group_distance u v, u, v, hu, hv, rfl⟩⟩
  have hmain : ∀ r : I, edist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q) ≤
      (3 : ℝ≥0∞) * ENNReal.ofReal (r : ℝ) := by
    rintro ⟨r, u, v, hu, hv, rfl⟩
    have hpq : edist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q) = edist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g u) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g v) := by
      rw [← hu, ← hv]
      rfl
    rw [hpq, edist_dist]
    calc
      ENNReal.ofReal (dist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g u) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi_g v))
          ≤ ENNReal.ofReal (3 * MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group_distance u v) :=
        ENNReal.ofReal_le_ofReal (dist_xi_g_le_dist_g u v)
      _ = (3 : ℝ≥0∞) * ENNReal.ofReal (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.group_distance u v) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
  calc
    edist (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi p) (MobiusHeisenberg.Nilmanifold.HeisenbergModel.xi q) ≤ ⨅ r : I, (3 : ℝ≥0∞) * ENNReal.ofReal (r : ℝ) :=
      le_iInf hmain
    _ = (3 : ℝ≥0∞) * ⨅ r : I, ENNReal.ofReal (r : ℝ) :=
      (ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)).symm
    _ = (3 : ℝ≥0∞) * ENNReal.ofReal (⨅ r : I, (r : ℝ)) := by
      rw [ENNReal.ofReal_iInf]
    _ = (3 : ℝ≥0) * ENNReal.ofReal (MobiusHeisenberg.Nilmanifold.HeisenbergModel.model_z.quotient_distance p q) := by
      change (3 : ℝ≥0∞) * ENNReal.ofReal (⨅ r : I, (r : ℝ)) =
        (3 : ℝ≥0) * ENNReal.ofReal (sInf S)
      rw [sInf_eq_iInf']
      rfl

end MobiusHeisenberg.Nilmanifold.HeisenbergModel.Metric
