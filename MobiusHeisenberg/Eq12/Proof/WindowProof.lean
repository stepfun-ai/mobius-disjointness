import MobiusHeisenberg.Eq12.Window

open Finset MeasureTheory

namespace MobiusHeisenberg.ModelComparison

lemma win_count_eq_floor {k a : ℕ} (hk : 0 < k) (ha : a < k) {x h : ℝ}
    (hx : 0 ≤ x) :
    (window_count k a x h : ℝ) =
      ((max (⌊(((⌊x + h⌋₊ : ℕ) : ℤ) - (a : ℤ)) / (k : ℚ)⌋ -
        ⌊(((⌊x⌋₊ : ℕ) : ℤ) - (a : ℤ)) / (k : ℚ)⌋) (0 : ℤ) : ℤ) : ℝ) := by
  have hmod : ∀ n : ℕ, n % k = a ↔ n ≡ a [MOD k] := by
    intro n
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha]
  have hc := Nat.Ioc_filter_modEq_card ⌊x⌋₊ ⌊x + h⌋₊ hk a
  have hc0 : (window_count k a x h : ℤ) =
      max (⌊(((⌊x + h⌋₊ : ℕ) : ℤ) - (a : ℤ)) / (k : ℚ)⌋ -
        ⌊(((⌊x⌋₊ : ℕ) : ℤ) - (a : ℤ)) / (k : ℚ)⌋) (0 : ℤ) := by
    unfold window_count
    push_cast
    simpa only [hmod] using hc
  have hc1 := congrArg (fun z : ℤ => (z : ℝ)) hc0
  push_cast at hc1 ⊢
  exact hc1

lemma abs_floor_shift_sub (u t : ℝ) :
    |(⌊u + t⌋ : ℝ) - (⌊u⌋ : ℝ) - t| ≤ 1 := by
  have h₁ := Int.floor_le (u + t)
  have h₂ := Int.lt_floor_add_one (u + t)
  have h₃ := Int.floor_le u
  have h₄ := Int.lt_floor_add_one u
  norm_cast at h₁ h₂ h₃ h₄ ⊢
  push_cast at h₂ h₄ ⊢
  rw [abs_le]
  constructor <;> linarith

lemma abs_win_count_sub_le_aux {k a : ℕ} (hk : 0 < k) (ha : a < k) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 ≤ h) : |(window_count k a x h : ℝ) - h / k| ≤ 2 := by
  let L : ℕ := ⌊x⌋₊
  let U : ℕ := ⌊x + h⌋₊
  have hLU : L ≤ U := by
    exact Nat.floor_mono (by linarith)
  let n : ℕ := U - L
  have hn : L + n = U := by simpa [n, Nat.add_comm] using Nat.sub_add_cancel hLU
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : (0 : ℚ) ≤ (n : ℚ) / k := by positivity
  have hfloors :
      (⌊(((U : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) -
        (⌊(((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) -
        (n : ℝ) / k =
      (⌊(((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ) + (n : ℝ) / k⌋ : ℝ) -
        (⌊(((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) - (n : ℝ) / k := by
    have hUL : (U : ℤ) = (L : ℤ) + (n : ℤ) := by exact_mod_cast hn.symm
    rw [hUL]
    push_cast
    have heq : ((L : ℝ) + (n : ℝ) - (a : ℝ)) / (k : ℝ) =
        ((L : ℝ) - (a : ℝ)) / (k : ℝ) + (n : ℝ) / k := by
      rw [show (L : ℝ) + (n : ℝ) - (a : ℝ) =
        ((L : ℝ) - (a : ℝ)) + (n : ℝ) by ring, add_div]
    rw [heq]
  have herr :
      |(⌊(((U : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) -
        (⌊(((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) - (n : ℝ) / k| ≤ 1 := by
    have hh' := abs_floor_shift_sub ((((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ))
      ((n : ℝ) / k)
    rw [hfloors]
    exact hh'
  have hc := win_count_eq_floor hk ha hx (h := h)
  rw [← Rat.floor_cast (α := ℝ), ← Rat.floor_cast (α := ℝ)] at hc
  push_cast at hc
  change (window_count k a x h : ℝ) =
    max ((⌊(((U : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) -
      (⌊(((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ)) 0 at hc
  have hcn : |(window_count k a x h : ℝ) - (n : ℝ) / k| ≤ 1 := by
    rw [hc]
    have hm := abs_max_sub_max_le_abs
      ((⌊(((U : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ) -
        (⌊(((L : ℕ) : ℤ) - (a : ℤ)) / (k : ℝ)⌋ : ℝ))
      ((n : ℝ) / k) 0
    rw [max_eq_left (div_nonneg (Nat.cast_nonneg n) hkR.le)] at hm
    exact hm.trans herr
  have hL₁ : x < (L : ℝ) + 1 := Nat.lt_floor_add_one x
  have hL₂ : (L : ℝ) ≤ x := Nat.floor_le hx
  have hU₁ : x + h < (U : ℝ) + 1 := Nat.lt_floor_add_one (x + h)
  have hU₂ : (U : ℝ) ≤ x + h := Nat.floor_le (by linarith)
  have hdecomp : (n : ℝ) = (U : ℝ) - (L : ℝ) := by
    dsimp [n]
    rw [Nat.cast_sub hLU]
  have hnh : |(n : ℝ) - h| ≤ 2 := by
    rw [abs_le, hdecomp]
    constructor <;> linarith
  by_cases hk1 : k = 1
  · have ha0 : a = 0 := by omega
    rw [hk1, ha0] at hc ⊢
    norm_num at hc
    rw [hc, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hLU))]
    simpa [hdecomp] using hnh
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    calc
      |(window_count k a x h : ℝ) - h / k|
          ≤ |(window_count k a x h : ℝ) - (n : ℝ) / k| + |(n : ℝ) / k - h / k| :=
            abs_sub_le _ _ _
      _ ≤ 1 + |(n : ℝ) - h| / k := by
        have heq : |(n : ℝ) / k - h / k| = |(n : ℝ) - h| / k := by
          rw [← sub_div, abs_div, abs_of_pos hkR]
        rw [heq]
        exact add_le_add hcn le_rfl
      _ ≤ 1 + 2 / k := by gcongr
      _ ≤ 2 := by
        have : (2 : ℝ) / k ≤ 1 := (div_le_one hkR).mpr hk2
        linarith

end MobiusHeisenberg.ModelComparison
