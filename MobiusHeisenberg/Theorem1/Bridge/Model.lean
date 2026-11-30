import MobiusHeisenberg.Defs

open Matrix

namespace MobiusHeisenberg

namespace Nilmanifold.HeisenbergModel

theorem exp_of_sq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A * A = 0) :
    NormedSpace.exp A = 1 + A := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ]
  · intro n hn
    have hn2 : 2 ≤ n := Nat.le_of_not_gt (Finset.mem_range.not.mp hn)
    have hz : A ^ 2 = 0 := by simpa [pow_two] using h
    rw [pow_eq_zero_of_le hn2 hz]
    simp

/-- The unipotent matrix with Heisenberg block `g` and central coordinates `s,t`. -/
def mat (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, g.x, g.z, s, t;
     0, 1, g.y, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

theorem mat_mul (s t s' t' : ℝ) (g g' : MobiusHeisenberg.Heisenberg.Group) :
    mat s t g * mat s' t' g' = mat (s + s') (t + t') (g * g') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem mat_one : mat 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_injective {s t s' t' : ℝ} {g g' : MobiusHeisenberg.Heisenberg.Group} (h : mat s t g = mat s' t' g') :
    s = s' ∧ t = t' ∧ g = g' := by
  have h03 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 3) h
  have h04 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 4) h
  have h01 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 1) h
  have h12 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 1 2) h
  have h02 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 2) h
  simp only [mat  ] at h03 h04 h01 h12 h02
  exact ⟨h03, h04, MobiusHeisenberg.Heisenberg.Group.ext h01 h12 h02⟩

/-- Mal′cev basis: two torus matrix units followed by the three Heisenberg matrix units. -/
def basis_x : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ :=
  ![Matrix.single 0 3 1, Matrix.single 0 4 1, Matrix.single 0 1 1, Matrix.single 1 2 1,
    Matrix.single 0 2 1]

theorem basis_x_sq (i : Fin 5) : basis_x i * basis_x i = 0 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [basis_x, Matrix.mul_apply, Matrix.single_apply ]

theorem exp_smul_basis_x (i : Fin 5) (τ : ℝ) :
    NormedSpace.exp (τ • basis_x i) = 1 + τ • basis_x i := by
  apply exp_of_sq_zero
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, basis_x_sq, smul_zero]

theorem one_add_smul_basis_x_0 (τ : ℝ) : 1 + τ • basis_x 0 = mat τ 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis_x, mat ]

theorem one_add_smul_basis_x_1 (τ : ℝ) : 1 + τ • basis_x 1 = mat 0 τ 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis_x, mat ]

theorem one_add_smul_basis_x_2 (τ : ℝ) : 1 + τ • basis_x 2 = mat 0 0 ⟨τ, 0, 0⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis_x, mat ]

theorem one_add_smul_basis_x_3 (τ : ℝ) : 1 + τ • basis_x 3 = mat 0 0 ⟨0, τ, 0⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis_x, mat ]

theorem one_add_smul_basis_x_4 (τ : ℝ) : 1 + τ • basis_x 4 = mat 0 0 ⟨0, 0, τ⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis_x, mat ]

theorem malcev_prod_five {n : ℕ} (X : Fin 5 → Matrix (Fin n) (Fin n) ℝ) (t : Fin 5 → ℝ) :
    MobiusHeisenberg.Nilmanifold.malcev_product X t = NormedSpace.exp (t 0 • X 0) * (NormedSpace.exp (t 1 • X 1) *
      (NormedSpace.exp (t 2 • X 2) * (NormedSpace.exp (t 3 • X 3) *
        NormedSpace.exp (t 4 • X 4)))) := by
  simp [MobiusHeisenberg.Nilmanifold.malcev_product,  List.prod_cons, List.prod_nil]

/-- Convert Mal′cev coordinates `(t₂,t₃,t₄)` to `(t₂,t₃,t₄+t₂t₃)`. -/
def heis_of (t : Fin 5 → ℝ) : MobiusHeisenberg.Heisenberg.Group := ⟨t 2, t 3, t 4 + t 2 * t 3⟩

theorem malcev_prod_basis_x (t : Fin 5 → ℝ) :
    MobiusHeisenberg.Nilmanifold.malcev_product basis_x t = mat (t 0) (t 1) (heis_of t) := by
  rw [malcev_prod_five]
  rw [exp_smul_basis_x, exp_smul_basis_x, exp_smul_basis_x, exp_smul_basis_x,
    exp_smul_basis_x]
  rw [one_add_smul_basis_x_0, one_add_smul_basis_x_1, one_add_smul_basis_x_2,
    one_add_smul_basis_x_3, one_add_smul_basis_x_4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, heis_of, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Mal′cev coordinates of `mat s t g`. -/
def coords_of (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : Fin 5 → ℝ := ![s, t, g.x, g.y, g.z - g.x * g.y]

/-- The only nonzero brackets are `[X₂,X₃]=X₄` and `[X₃,X₂]=-X₄`. -/
def struct_c (i j k : Fin 5) : ℚ :=
  if i = 2 ∧ j = 3 ∧ k = 4 then 1 else if i = 3 ∧ j = 2 ∧ k = 4 then -1 else 0

/-- Filtration dimensions `5,5,1,0,…` for the `Y × 𝕋²` model. -/
def filt_m (i : ℕ) : ℕ := if i ≤ 1 then 5 else if i = 2 then 1 else 0

theorem basis_x_upper (i a b : Fin 5) (hab : b ≤ a) : basis_x i a b = 0 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp_all [basis_x ]

theorem basis_x_lin_ind : LinearIndependent ℝ basis_x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h01 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 1) hg
  have h12 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 1 2) hg
  have h02 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 2) hg
  have h03 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 3) hg
  have h04 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 4) hg
  simp [ basis_x, Fin.sum_univ_succ] at h01 h12 h02 h03 h04
  fin_cases i
  · exact h03
  · exact h04
  · exact h01
  · exact h12
  · exact h02

theorem basis_x_bracket (i j : Fin 5) :
    basis_x i * basis_x j - basis_x j * basis_x i = ∑ k, (struct_c i j k : ℝ) • basis_x k := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [basis_x, struct_c,  Fin.sum_univ_succ,
      Matrix.sum_apply]

theorem struct_c_nest (i j k : Fin 5) (h : k ≤ i ∨ k ≤ j) : struct_c i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [struct_c]

theorem filt_m_anti : Antitone filt_m := by
  intro a b hab
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | ha
  all_goals
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | rfl | hb
    all_goals simp_all [filt_m] <;> split_ifs <;> omega

theorem struct_c_filt (a b : ℕ) (i j k : Fin 5) (hi : 5 - filt_m a ≤ (i : ℕ))
    (hj : 5 - filt_m b ≤ (j : ℕ)) (hk : (k : ℕ) < 5 - filt_m (a + b)) : struct_c i j k = 0 := by
  unfold filt_m at hi hj hk
  unfold struct_c
  split_ifs with h₁ h₂
  · rcases h₁ with ⟨rfl, rfl, rfl⟩
    have ha : a < 3 := by
      by_contra hn
      norm_num [filt_m, show ¬a ≤ 1 by omega, show a ≠ 2 by omega] at hi
    have hb : b < 3 := by
      by_contra hn
      norm_num [filt_m, show ¬b ≤ 1 by omega, show b ≠ 2 by omega] at hj
    interval_cases a <;> interval_cases b <;> norm_num [filt_m] at *
  · rcases h₂ with ⟨rfl, rfl, rfl⟩
    have ha : a < 3 := by
      by_contra hn
      norm_num [filt_m, show ¬a ≤ 1 by omega, show a ≠ 2 by omega] at hi
    have hb : b < 3 := by
      by_contra hn
      norm_num [filt_m, show ¬b ≤ 1 by omega, show b ≠ 2 by omega] at hj
    interval_cases a <;> interval_cases b <;> norm_num [filt_m] at *
  · rfl

theorem mat_inv (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : (mat s t g)⁻¹ = mat (-s) (-t) g⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,  Matrix.mul_apply, Fin.sum_univ_succ] ; ring

theorem mat_mul_inv (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : mat s t g * mat (-s) (-t) g⁻¹ = 1 := by
  rw [mat_mul, add_neg_cancel, add_neg_cancel, mul_inv_cancel]
  exact mat_one

theorem mat_inv_mul (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : mat (-s) (-t) g⁻¹ * mat s t g = 1 := by
  rw [mat_mul, neg_add_cancel, neg_add_cancel, inv_mul_cancel]
  exact mat_one

theorem basis_x_lattice (a b : Fin 5 → ℤ) : ∃ e : Fin 5 → ℤ,
    MobiusHeisenberg.Nilmanifold.malcev_product basis_x (fun i => (a i : ℝ)) * (MobiusHeisenberg.Nilmanifold.malcev_product basis_x (fun i => (b i : ℝ)))⁻¹ =
      MobiusHeisenberg.Nilmanifold.malcev_product basis_x (fun i => (e i : ℝ)) := by
  refine ⟨fun i => if i = 0 then a 0 - b 0 else if i = 1 then a 1 - b 1
    else if i = 2 then a 2 - b 2 else if i = 3 then a 3 - b 3 else a 4 - b 4 + b 2 * a 3 - b 2 * b 3, ?_⟩
  rw [malcev_prod_basis_x, malcev_prod_basis_x, mat_inv, mat_mul, malcev_prod_basis_x]
  have hs : ((if 0 = 0 then a 0 - b 0 else if 0 = 1 then a 1 - b 1
      else if 0 = 2 then a 2 - b 2 else if 0 = 3 then a 3 - b 3
      else a 4 - b 4 + b 2 * a 3 - b 2 * b 3 : ℤ) : ℝ) = (a 0 : ℝ) + -(b 0 : ℝ) := by
    push_cast
    ring
  have ht : ((if 1 = 0 then a 0 - b 0 else if 1 = 1 then a 1 - b 1
      else if 1 = 2 then a 2 - b 2 else if 1 = 3 then a 3 - b 3
      else a 4 - b 4 + b 2 * a 3 - b 2 * b 3 : ℤ) : ℝ) = (a 1 : ℝ) + -(b 1 : ℝ) := by
    push_cast
    ring
  have hg : (heis_of fun i => (a i : ℝ)) * (heis_of fun i => (b i : ℝ))⁻¹ =
      heis_of fun i => ((if i = 0 then a 0 - b 0 else if i = 1 then a 1 - b 1
        else if i = 2 then a 2 - b 2 else if i = 3 then a 3 - b 3
        else a 4 - b 4 + b 2 * a 3 - b 2 * b 3 : ℤ) : ℝ) := by
    ext <;> simp [heis_of] <;> ring
  dsimp only
  norm_num [hg]
  simp only [sub_eq_add_neg]

/-- The filtered nilmanifold `(G × ℝ²)/(Γ × ℤ²)`, of dimension five and degree two. -/
@[reducible] noncomputable def model_z : MobiusHeisenberg.Nilmanifold.Filtered where
  n := 5
  D := 5
  d := 2
  X := basis_x
  c := struct_c
  m := filt_m
  upper := basis_x_upper
  linInd := basis_x_lin_ind
  bracket := basis_x_bracket
  nest := struct_c_nest
  m_zero := rfl
  m_one := rfl
  m_anti := filt_m_anti
  m_deg := rfl
  filt := struct_c_filt
  lattice := basis_x_lattice

@[simp] theorem model_z_n : model_z.n = 5 := rfl

@[simp] theorem model_z_dimension : model_z.D = 5 := rfl

@[simp] theorem model_z_degree : model_z.d = 2 := rfl

@[simp] theorem model_z_x : model_z.X = basis_x := rfl

@[simp] theorem model_z_m : model_z.m = filt_m := rfl

noncomputable def mat_u (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : (Matrix (Fin 5) (Fin 5) ℝ)ˣ :=
  ⟨mat s t g, mat (-s) (-t) g⁻¹, mat_mul_inv s t g, mat_inv_mul s t g⟩

@[simp] theorem coe_mat_u (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    ((mat_u s t g : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) : Matrix (Fin 5) (Fin 5) ℝ) = mat s t g := rfl

theorem mat_u_mul (s t s' t' : ℝ) (g g' : MobiusHeisenberg.Heisenberg.Group) :
    mat_u s t g * mat_u s' t' g' = mat_u (s + s') (t + t') (g * g') := by
  apply Units.ext
  exact mat_mul s t s' t' g g'

theorem mat_u_one : mat_u 0 0 1 = 1 := by
  apply Units.ext
  exact mat_one

theorem mat_u_inv (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : (mat_u s t g)⁻¹ = mat_u (-s) (-t) g⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  exact mat_mul_inv s t g

noncomputable def mat_subgroup : Subgroup (Matrix (Fin 5) (Fin 5) ℝ)ˣ where
  carrier := {u | ∃ s t g, u = mat_u s t g}
  mul_mem' := by
    rintro _ _ ⟨s, t, g, rfl⟩ ⟨s', t', g', rfl⟩
    exact ⟨s + s', t + t', g * g', mat_u_mul s t s' t' g g'⟩
  one_mem' := by
    exact ⟨0, 0, 1, by simpa using mat_u_one.symm⟩
  inv_mem' := by
    rintro _ ⟨s, t, g, rfl⟩
    exact ⟨-s, -t, g⁻¹, mat_u_inv s t g⟩

theorem mem_model_z_g_iff (u : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) :
    u ∈ model_z.group ↔ ∃ s t g, u = mat_u s t g := by
  constructor
  · intro hu
    apply (Subgroup.mem_closure).mp hu (mat_subgroup)
    rintro v ⟨i, τ, hv⟩
    let t : Fin 5 → ℝ := fun j => if j = i then τ else 0
    refine ⟨t 0, t 1, heis_of t, ?_⟩
    apply Units.ext
    rw [hv]
    have hm := malcev_prod_basis_x t
    fin_cases i <;>
      simpa [t, malcev_prod_five, Fin.prod_univ_succ, heis_of] using hm
  · rintro ⟨s, t, g, rfl⟩
    change mat_u s t g ∈ Subgroup.closure {u : (Matrix (Fin 5) (Fin 5) ℝ)ˣ |
      ∃ (i : Fin 5) (τ : ℝ), (u : Matrix (Fin 5) (Fin 5) ℝ) =
        NormedSpace.exp (τ • basis_x i)}
    have hm : (mat_u s t g : Matrix (Fin 5) (Fin 5) ℝ) =
        MobiusHeisenberg.Nilmanifold.malcev_product basis_x (coords_of s t g) := by
      rw [coe_mat_u]
      symm
      rw [malcev_prod_basis_x]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mat, coords_of, heis_of]
    have hmul (i : Fin 5) (τ : ℝ) :
        (1 + τ • basis_x i) * (1 - τ • basis_x i) = 1 := by
      calc
        (1 + τ • basis_x i) * (1 - τ • basis_x i) =
            1 - (τ * τ) • (basis_x i * basis_x i) := by
          simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
             smul_smul, smul_add ]
          abel
        _ = 1 := by rw [basis_x_sq, smul_zero, sub_zero]
    let v : Fin 5 → (Matrix (Fin 5) (Fin 5) ℝ)ˣ := fun i =>
      ⟨NormedSpace.exp (coords_of s t g i • basis_x i), 1 - coords_of s t g i • basis_x i,
        by rw [exp_smul_basis_x]; exact hmul i _,
        by rw [exp_smul_basis_x]; simpa only [neg_smul, sub_eq_add_neg, neg_neg] using
          hmul i (-coords_of s t g i)⟩
    have hv : ∀ i, v i ∈ Subgroup.closure {u : (Matrix (Fin 5) (Fin 5) ℝ)ˣ |
        ∃ (j : Fin 5) (τ : ℝ), (u : Matrix (Fin 5) (Fin 5) ℝ) =
          NormedSpace.exp (τ • basis_x j)} := by
      intro i
      apply Subgroup.subset_closure
      exact ⟨i, coords_of s t g i, rfl⟩
    have hp : (List.ofFn v).prod = mat_u s t g := by
      apply Units.ext
      change (List.ofFn fun i => (v i : Matrix (Fin 5) (Fin 5) ℝ)).prod = mat s t g
      simp only [List.ofFn_succ, List.prod_cons ]
      change MobiusHeisenberg.Nilmanifold.malcev_product basis_x (coords_of s t g) = mat s t g
      exact hm.symm
    rw [← hp]
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hv i

noncomputable def mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) : model_z.group :=
  ⟨mat_u s t g, (mem_model_z_g_iff _).2 ⟨s, t, g, rfl⟩⟩

@[simp] theorem coe_mat_g (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    ((mat_g s t g : model_z.group) : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) = mat_u s t g := rfl

theorem exists_eq_mat_g (u : model_z.group) : ∃ s t g, u = mat_g s t g := by
  obtain ⟨s, t, g, h⟩ := (mem_model_z_g_iff u).mp u.property
  exact ⟨s, t, g, Subtype.ext h⟩

theorem mat_g_mul (s t s' t' : ℝ) (g g' : MobiusHeisenberg.Heisenberg.Group) :
    mat_g s t g * mat_g s' t' g' = mat_g (s + s') (t + t') (g * g') := by
  apply Subtype.ext
  exact mat_u_mul s t s' t' g g'

/-- The model lattice consists of integer torus coordinates and integral Heisenberg coordinates. -/
theorem mat_g_mem_upper_bracket_iff (s t : ℝ) (g : MobiusHeisenberg.Heisenberg.Group) :
    mat_g s t g ∈ model_z.lattice_group ↔ (∃ a : ℤ, s = a) ∧ (∃ b : ℤ, t = b) ∧ g ∈ MobiusHeisenberg.Heisenberg.lattice := by
  constructor
  · rintro ⟨a, ha⟩
    rw [coe_mat_g, coe_mat_u] at ha
    rw [malcev_prod_basis_x] at ha
    obtain ⟨h0, h1, hg⟩ := mat_injective ha
    have hx := congrArg MobiusHeisenberg.Heisenberg.Group.x hg
    have hy := congrArg MobiusHeisenberg.Heisenberg.Group.y hg
    have hz := congrArg MobiusHeisenberg.Heisenberg.Group.z hg
    simp only [heis_of] at hx hy hz
    refine ⟨⟨a 0, h0⟩, ⟨a 1, h1⟩, ?_⟩
    refine ⟨a 2, a 3, a 4 + a 2 * a 3, ?_⟩
    rcases g with ⟨gx, gy, gz⟩
    simp only [] at hx hy hz ⊢
    rw [hx, hy, hz]
    norm_num
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, c, d, e, rfl⟩
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
      else if i = 3 then d else e - c * d, ?_⟩
    rw [coe_mat_g, coe_mat_u, malcev_prod_basis_x]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mat, heis_of]

end Nilmanifold.HeisenbergModel

end MobiusHeisenberg
