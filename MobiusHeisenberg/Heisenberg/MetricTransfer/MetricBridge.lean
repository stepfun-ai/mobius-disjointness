import MobiusHeisenberg.Defs
import MobiusHeisenberg.Heisenberg.RiemannianComparison
import MobiusHeisenberg.Lemma5.Proof
import MobiusHeisenberg.Heisenberg.ProductEstimates
import MobiusHeisenberg.Lemma6.Proof

open scoped NNReal MobiusHeisenberg.Heisenberg.Metric

namespace MobiusHeisenberg.Heisenberg.MetricTransfer

lemma one_le_dens {α : ℝ} (n : ℕ) : 1 ≤ (GenContFract.of α).dens n := by
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans GenContFract.of_den_mono

lemma lip_with_of_lip_norm_ty {B : Matrix (Fin 3) (Fin 3) ℝ} {κ M : ℝ}
    (hB : MobiusHeisenberg.Heisenberg.Group.MetricBounds B κ M) {F : UnitAddCircle × MobiusHeisenberg.Heisenberg.Nilmanifold → ℂ} {L : ℝ}
    (h : MobiusHeisenberg.Heisenberg.lip_norm_le (MobiusHeisenberg.Heisenberg.Metric.circle_nilmanifold_distance B) F L) :
    ∃ l : ℝ≥0, LipschitzWith l F ∧
      (l : ℝ) = 2 * (L * max 1 M) := by
  rcases h with ⟨Fb, Lf, hLf, hbound, hlip, hFL⟩
  have hFb0 : 0 ≤ Fb := (norm_nonneg (F (0, MobiusHeisenberg.Heisenberg.Nilmanifold.mk 1))).trans (hbound _)
  have hLfL : Lf ≤ L := by linarith
  have hL0 : 0 ≤ L := hLf.trans hLfL
  let l : ℝ≥0 := ⟨2 * (L * max 1 M), by positivity⟩
  refine ⟨l, LipschitzWith.of_dist_le_mul ?_, rfl⟩
  intro p q
  calc
    dist (F p) (F q) ≤ 2 * (Lf * max 1 M) * dist p q :=
      MobiusHeisenberg.Heisenberg.Metric.dist_le_of_dist_ty hB hLf
        (fun x y => by simpa only [dist_eq_norm] using hlip x y) p q
    _ ≤ (2 * (L * max 1 M)) * dist p q := by
      gcongr

lemma trig_poly_of_finite_sum {f : UnitAddCircle → ℝ} {S : Finset ℤ} {c : ℤ → ℂ}
    (h : ∀ t, (f t : ℂ) = ∑ k ∈ S, c k * fourier k t) :
    MobiusHeisenberg.Heisenberg.Fourier.IsTrigonometricPolynomial f := by
  let p : C(UnitAddCircle, ℂ) := ∑ k ∈ S, c k • (fourier k : C(UnitAddCircle, ℂ))
  let A := (fourierSubalgebra : StarSubalgebra ℂ C(UnitAddCircle, ℂ)).toSubalgebra
  refine ⟨p, ?_, ?_⟩
  · change (∑ k ∈ S, c k • (fourier k : C(UnitAddCircle, ℂ))) ∈ A
    apply Subalgebra.sum_mem
    intro k hk
    have hk' : (fourier k : C(UnitAddCircle, ℂ)) ∈ A :=
      Algebra.subset_adjoin ⟨k, rfl⟩
    exact Subalgebra.smul_mem A hk' (c k)
  · intro t
    simpa [p, ContinuousMap.sum_apply, mul_comm] using h t

lemma trig_poly_of_lemma5 {f : UnitAddCircle → ℝ} (h : MobiusHeisenberg.Heisenberg.Fourier.IsFiniteFourierTrigonometricPolynomial f) :
    MobiusHeisenberg.Heisenberg.Fourier.IsTrigonometricPolynomial f := by
  rcases h with ⟨S, c, h⟩
  exact trig_poly_of_finite_sum h

lemma circle_nsmul_coe (j : ℕ) (r : ℝ) :
    (((j : ℝ) * r : ℝ) : UnitAddCircle) = j • ((r : ℝ) : UnitAddCircle) := by
  calc
    (((j : ℝ) * r : ℝ) : UnitAddCircle) = ((j • r : ℝ) : UnitAddCircle) := by
      congr 1
      exact (nsmul_eq_mul j r).symm
    _ = j • ((r : ℝ) : UnitAddCircle) := AddCircle.coe_nsmul (1 : ℝ)

end MobiusHeisenberg.Heisenberg.MetricTransfer
