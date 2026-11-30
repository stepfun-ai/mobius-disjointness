import Mathlib

open GenContFract Int

open GenContFract (of)

namespace MobiusHeisenberg

namespace Heisenberg.ContinuedFraction

theorem exists_int_conts_aux (v : ℝ) (n : ℕ) :
    ∃ p q : ℤ, (of v).contsAux n = ⟨(p : ℝ), (q : ℝ)⟩ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨1, 0, by simp [contsAux]⟩
    · refine ⟨⌊v⌋, 1, ?_⟩
      simp [contsAux, of_h_eq_floor]
    · obtain ⟨p₁, q₁, e₁⟩ := ih (n + 1) (by omega)
      obtain ⟨p₀, q₀, e₀⟩ := ih n (by omega)
      rcases hs : (of v).s.get? n with _ | gp
      · exact ⟨p₁, q₁, by rw [contsAux, hs, e₁]⟩
      · obtain ⟨ha, z, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨z * p₁ + p₀, z * q₁ + q₀, ?_⟩
        rw [contsAux, hs]
        simp only [nextConts, nextNum, nextDen, ha, hb, e₀, e₁, one_mul, Pair.mk.injEq]
        constructor <;> push_cast <;> ring

/-- Integer numerator of the `n`-th convergent. -/
noncomputable def num (v : ℝ) (n : ℕ) : ℤ := (exists_int_conts_aux v (n + 1)).choose

noncomputable def den_z (v : ℝ) (n : ℕ) : ℤ := (exists_int_conts_aux v (n + 1)).choose_spec.choose

/-- Natural denominator of the `n`-th convergent. -/
noncomputable def den (v : ℝ) (n : ℕ) : ℕ := (den_z v n).toNat

end Heisenberg.ContinuedFraction

end MobiusHeisenberg
