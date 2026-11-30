import Mathlib


/-! Shared definitions: the Heisenberg dynamics, periodic character models, metrics, and filtered nilmanifold data used by the numbered statements. -/

open scoped ENNReal NNReal ArithmeticFunction.Moebius Manifold ContDiff
open Bundle

namespace MobiusHeisenberg


/-- The Heisenberg group in coordinates: `(x,y,z)` represents `!![1,x,z;0,1,y;0,0,1]`. -/
@[ext] structure Heisenberg.Group where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Heisenberg.Group

instance : Mul Group := ⟨fun g h => ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩⟩
instance : One Group := ⟨⟨0, 0, 0⟩⟩
instance : Inv Group := ⟨fun g => ⟨-g.x, -g.y, g.x * g.y - g.z⟩⟩

@[simp] theorem mul_x (g h : Group) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : Group) : (g * h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : Group) : (g * h).z = g.z + h.z + g.x * h.y := rfl
@[simp] theorem one_x : (1 : Group).x = 0 := rfl
@[simp] theorem one_y : (1 : Group).y = 0 := rfl
@[simp] theorem one_z : (1 : Group).z = 0 := rfl
@[simp] theorem inv_x (g : Group) : (g⁻¹).x = -g.x := rfl
@[simp] theorem inv_y (g : Group) : (g⁻¹).y = -g.y := rfl
@[simp] theorem inv_z (g : Group) : (g⁻¹).z = g.x * g.y - g.z := rfl

instance : _root_.Group Group :=
  _root_.Group.ofLeftAxioms
    (fun a b c => by
      ext <;> simp only [mul_x, mul_y, mul_z] <;> ring)
    (fun a =>
      Heisenberg.Group.ext (by simp) (by simp)
        (by change (0 : ℝ) + a.z + 0 * a.y = a.z; ring))
    (fun a =>
      Heisenberg.Group.ext (by simp) (by simp)
        (by change a.x * a.y - a.z + a.z + -a.x * a.y = 0; ring))

instance : TopologicalSpace Group :=
  TopologicalSpace.induced (fun g : Group => (g.x, g.y, g.z)) inferInstance

end Heisenberg.Group

def Heisenberg.lattice : Subgroup Heisenberg.Group where
  carrier := {g | ∃ a b c : ℤ, g = ⟨a, b, c⟩}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    use a + a', b + b', c + c' + a * b'
    apply Heisenberg.Group.ext <;> simp
  one_mem' := by
    refine ⟨0, 0, 0, ?_⟩
    apply Heisenberg.Group.ext <;> simp
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    use -a, -b, a * b - c
    apply Heisenberg.Group.ext <;> simp

/-- The quotient `Y = Γ\G` of right cosets of the integer Heisenberg group. -/
def Heisenberg.Nilmanifold : Type := Quotient (QuotientGroup.rightRel Heisenberg.lattice)

namespace Heisenberg.Nilmanifold

/-- The coset represented by `g`. -/
def mk (g : MobiusHeisenberg.Heisenberg.Group) : MobiusHeisenberg.Heisenberg.Nilmanifold := Quotient.mk (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) g

instance : TopologicalSpace MobiusHeisenberg.Heisenberg.Nilmanifold :=
  inferInstanceAs (TopologicalSpace (Quotient (QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice)))

def rmul (y : MobiusHeisenberg.Heisenberg.Nilmanifold) (h : MobiusHeisenberg.Heisenberg.Group) : MobiusHeisenberg.Heisenberg.Nilmanifold :=
  Quotient.map' (s₁ := QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) (s₂ := QuotientGroup.rightRel MobiusHeisenberg.Heisenberg.lattice) (· * h)
    (by
      intro g₁ g₂ hg
      rw [QuotientGroup.rightRel_apply] at hg ⊢
      convert hg using 1
      group) y

end Heisenberg.Nilmanifold

/-- The Heisenberg-valued cocycle with coordinates `(a t,b t,c t)`. -/
def Heisenberg.Cocycle.of_components (a b c : UnitAddCircle → ℝ) (t : UnitAddCircle) : Heisenberg.Group := ⟨a t, b t, c t⟩

/-- Rotation by `α` on `𝕋`, with the cocycle acting by right translation on `Y`. -/
def Heisenberg.Skew.skew_product (φ : UnitAddCircle → Heisenberg.Group) (α : ℝ) (p : UnitAddCircle × Heisenberg.Nilmanifold) :
    UnitAddCircle × Heisenberg.Nilmanifold :=
  (p.1 + (α : UnitAddCircle), p.2.rmul (φ p.1))


/-- The coefficient in (3), with `q_d = q/d` and the coprimality factor `1_{(m,d)=1}`. -/
noncomputable def PeriodicModel.coefficient (N q d : ℕ) (χ : DirichletCharacter ℝ (q / d)) : ℝ :=
  ((q / d : ℕ) : ℝ) / (Nat.totient (q / d) : ℝ) * ((d : ℝ) / (3 * (N : ℝ))) *
    ∑ m ∈ Finset.Icc 1 (3 * N / d),
      if Nat.Coprime m d then ((μ m : ℤ) : ℝ) * χ ((m : ℕ) : ZMod (q / d)) else 0

/-- The models (4): squarefree gcd contributions `μ(d) κ_d χ_d(n/d)`, with all nonsquarefree contributions set to zero. -/
def PeriodicModel.theta_class (N q : ℕ) : Set (ℕ → ℝ) :=
  {θ | ∃ (χ : (d : ℕ) → DirichletCharacter ℝ (q / d)) (κ : ℕ → ℝ),
      (∀ d : ℕ, d ∣ q → Squarefree d → κ d = PeriodicModel.coefficient N q d (χ d) ∨ κ d = 0) ∧
      ∀ n : ℕ, θ n =
        if Squarefree (Nat.gcd n q) then
          ((μ (Nat.gcd n q) : ℤ) : ℝ) * κ (Nat.gcd n q) *
            χ (Nat.gcd n q) ((n / Nat.gcd n q : ℕ) : ZMod (q / Nat.gcd n q))
        else 0}


/-- The left-trivialized velocity of a path, whose central coordinate is `ż - xẏ` (17). -/
noncomputable def Heisenberg.Group.velocity (γ : ℝ → Heisenberg.Group) (t : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun s => (γ s).x) t, deriv (fun s => (γ s).y) t,
    deriv (fun s => (γ s).z) t - (γ t).x * deriv (fun s => (γ s).y) t]

/-- Length of `γ` on `[0,1]` for the metric with Gram matrix `B`. -/
noncomputable def Heisenberg.Group.path_length (B : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ → Heisenberg.Group) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (Heisenberg.Group.velocity γ t ⬝ᵥ B.mulVec (Heisenberg.Group.velocity γ t))

/-- Infimum of the lengths of coordinatewise `C¹` paths from `g` to `h`. -/
noncomputable def Heisenberg.Group.riemannian_distance (B : Matrix (Fin 3) (Fin 3) ℝ) (g h : Heisenberg.Group) : ℝ :=
  sInf {r : ℝ | ∃ γ : ℝ → Heisenberg.Group, ContDiff ℝ 1 (fun s => (γ s).x) ∧ ContDiff ℝ 1 (fun s => (γ s).y) ∧
    ContDiff ℝ 1 (fun s => (γ s).z) ∧ γ 0 = g ∧ γ 1 = h ∧ r = Heisenberg.Group.path_length B γ}

/-- Quotient distance: the infimum over choices of representatives of the two cosets. -/
noncomputable def Heisenberg.Nilmanifold.riemannian_distance (B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Heisenberg.Nilmanifold) : ℝ :=
  sInf {r : ℝ | ∃ g h : Heisenberg.Group, Heisenberg.Nilmanifold.mk g = p ∧ Heisenberg.Nilmanifold.mk h = q ∧ r = Heisenberg.Group.riemannian_distance B g h}

/-- Maximum metric on `𝕋 × Y`. -/
noncomputable def Heisenberg.Metric.circle_nilmanifold_distance (B : Matrix (Fin 3) (Fin 3) ℝ) (p q : UnitAddCircle × Heisenberg.Nilmanifold) : ℝ :=
  max (dist p.1 q.1) (Heisenberg.Nilmanifold.riemannian_distance B p.2 q.2)

/-- Maximum metric on `Y × 𝕋 × 𝕋`. -/
noncomputable def Heisenberg.Metric.nilmanifold_circle_sq_distance (B : Matrix (Fin 3) (Fin 3) ℝ)
    (p q : Heisenberg.Nilmanifold × UnitAddCircle × UnitAddCircle) : ℝ :=
  max (Heisenberg.Nilmanifold.riemannian_distance B p.1 q.1) (max (dist p.2.1 q.2.1) (dist p.2.2 q.2.2))

/-- Bounds the sup norm by `B`, the Lipschitz constant by `L`, and `B + L` by `K`. -/
def Heisenberg.lip_norm_le {X : Type*} (d : X → X → ℝ) (F : X → ℂ) (K : ℝ) : Prop :=
  ∃ B L : ℝ, 0 ≤ L ∧ (∀ p, ‖F p‖ ≤ B) ∧ (∀ p q, ‖F p - F q‖ ≤ L * d p q) ∧ B + L ≤ K


/-- Real part of the Fourier sum over frequencies `|k| ≤ K`. -/
noncomputable def Heisenberg.Fourier.truncation (K : ℕ) (f : UnitAddCircle → ℝ) (t : UnitAddCircle) : ℝ :=
  (∑ k ∈ Finset.Icc (-(K : ℤ)) K, fourierCoeff (fun s => (f s : ℂ)) k * fourier k t).re

/-- A real-valued circle function whose complexification lies in the Fourier subalgebra of `C(𝕋,ℂ)`. -/
def Heisenberg.Fourier.IsTrigonometricPolynomial (f : UnitAddCircle → ℝ) : Prop :=
  ∃ p ∈ (fourierSubalgebra : StarSubalgebra ℂ C(UnitAddCircle, ℂ)), ∀ t, (f t : ℂ) = p t


/-- The ordered Mal′cev product `∏ᵢ exp(tᵢXᵢ)`. -/
noncomputable def Nilmanifold.malcev_product {n D : ℕ} (X : Fin D → Matrix (Fin n) (Fin n) ℝ) (t : Fin D → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn fun i => NormedSpace.exp (t i • X i)).prod

/-- Matrix data for a filtered nilmanifold: a Mal′cev basis, its rational structure constants and filtration, and an integral lattice condition. -/
structure Nilmanifold.Filtered where
  n : ℕ
  D : ℕ
  d : ℕ
  X : Fin D → Matrix (Fin n) (Fin n) ℝ
  c : Fin D → Fin D → Fin D → ℚ
  m : ℕ → ℕ
  upper : ∀ i a b, b ≤ a → X i a b = 0
  linInd : LinearIndependent ℝ X
  bracket : ∀ i j, X i * X j - X j * X i = ∑ k, (c i j k : ℝ) • X k
  nest : ∀ i j k, k ≤ i ∨ k ≤ j → c i j k = 0
  m_zero : m 0 = D
  m_one : m 1 = D
  m_anti : Antitone m
  m_deg : m (d + 1) = 0
  filt : ∀ (a b : ℕ) (i j k : Fin D), D - m a ≤ (i : ℕ) → D - m b ≤ (j : ℕ) →
    (k : ℕ) < D - m (a + b) → c i j k = 0
  lattice : ∀ a b : Fin D → ℤ, ∃ e : Fin D → ℤ,
    Nilmanifold.malcev_product X (fun i => (a i : ℝ)) * (Nilmanifold.malcev_product X (fun i => (b i : ℝ)))⁻¹ =
      Nilmanifold.malcev_product X (fun i => (e i : ℝ))

namespace Nilmanifold.Filtered

variable (Z : Filtered)

/-- The subgroup generated by the one-parameter subgroups `t ↦ exp(t Xᵢ)`. -/
def group : Subgroup (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ :=
  Subgroup.closure {u | ∃ (i : Fin Z.D) (t : ℝ),
    (u : Matrix (Fin Z.n) (Fin Z.n) ℝ) = NormedSpace.exp (t • Z.X i)}

/-- The subgroup represented by integer Mal′cev products. -/
def lattice_group : Subgroup Z.group where
  carrier := {g | ∃ a : Fin Z.D → ℤ,
    ((g : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) : Matrix (Fin Z.n) (Fin Z.n) ℝ) =
      MobiusHeisenberg.Nilmanifold.malcev_product Z.X (fun i => (a i : ℝ))}
  one_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    simp [MobiusHeisenberg.Nilmanifold.malcev_product]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    obtain ⟨e, he⟩ := Z.lattice (fun _ => 0) a
    refine ⟨e, ?_⟩
    calc
      (((g⁻¹ : Z.group) : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) :
          Matrix (Fin Z.n) (Fin Z.n) ℝ) =
        1 * (((g⁻¹ : Z.group) : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) :
          Matrix (Fin Z.n) (Fin Z.n) ℝ) := (one_mul _).symm
      _ = MobiusHeisenberg.Nilmanifold.malcev_product Z.X (fun i => (e i : ℝ)) := by
        rw [← he, ← ha]
        simp [MobiusHeisenberg.Nilmanifold.malcev_product]
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨e, he⟩ := Z.lattice (fun _ => 0) b
    obtain ⟨f, hf⟩ := Z.lattice a e
    refine ⟨f, ?_⟩
    calc
      (((g * h : Z.group) : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) :
          Matrix (Fin Z.n) (Fin Z.n) ℝ) =
        (((g : Z.group) : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) :
          Matrix (Fin Z.n) (Fin Z.n) ℝ) *
        (((h : Z.group) : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) :
          Matrix (Fin Z.n) (Fin Z.n) ℝ) := rfl
      _ = MobiusHeisenberg.Nilmanifold.malcev_product Z.X (fun i => (a i : ℝ)) *
          MobiusHeisenberg.Nilmanifold.malcev_product Z.X (fun i => (b i : ℝ)) := by rw [ha, hb]
      _ = MobiusHeisenberg.Nilmanifold.malcev_product Z.X (fun i => (f i : ℝ)) := by
        rw [← hf, ← he, ← ha, ← hb]
        simp [MobiusHeisenberg.Nilmanifold.malcev_product]

/-- Inverse of `t ↦ ∏ᵢ exp(tᵢXᵢ)` on the model group. -/
noncomputable def coordinates (g : Z.group) : Fin Z.D → ℝ :=
  Function.invFun (MobiusHeisenberg.Nilmanifold.malcev_product Z.X)
    ((g : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) : Matrix (Fin Z.n) (Fin Z.n) ℝ)

/-- The smaller of the sup-norm Mal′cev sizes of `g` and `g⁻¹`. -/
noncomputable def gauge (g : Z.group) : ℝ := min ‖Z.coordinates g‖ ‖Z.coordinates g⁻¹‖

/-- Chain infimum using the gauge `g ↦ min ‖coordinates g‖ ‖coordinates g⁻¹‖`. -/
noncomputable def group_distance (x y : Z.group) : ℝ :=
  ⨅ l : List Z.group, (List.zipWith (fun a b => Z.gauge (a * b⁻¹)) (x :: l) (l ++ [y])).sum

/-- Infimum of `group_distance` over representatives of the two cosets. -/
noncomputable def quotient_distance (p q : Z.group ⧸ Z.lattice_group) : ℝ :=
  sInf {r : ℝ | ∃ g h : Z.group, (g : Z.group ⧸ Z.lattice_group) = p ∧ (h : Z.group ⧸ Z.lattice_group) = q ∧ r = Z.group_distance g h}

/-- Mal′cev products whose first `D - m i` coordinates vanish. -/
def filtration_group (i : ℕ) : Set Z.group :=
  {g | ∃ t : Fin Z.D → ℝ, (∀ j : Fin Z.D, (j : ℕ) < Z.D - Z.m i → t j = 0) ∧
    ((g : (Matrix (Fin Z.n) (Fin Z.n) ℝ)ˣ) : Matrix (Fin Z.n) (Fin Z.n) ℝ) = MobiusHeisenberg.Nilmanifold.malcev_product Z.X t}

/-- Adaptation to the filtration in binomial-coordinate form, with the `i`-th factor in `Gᵢ`. -/
def IsPolynomial (g : ℤ → Z.group) : Prop :=
  ∃ a : ℕ → Z.group, (∀ i, a i ∈ Z.filtration_group i) ∧
    ∀ n : ℤ, g n = ((List.range (Z.d + 1)).map fun i => a i ^ Ring.choose n i).prod

end Nilmanifold.Filtered

end MobiusHeisenberg
