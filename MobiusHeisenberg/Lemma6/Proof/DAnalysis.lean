import MobiusHeisenberg.Lemma6.Proof.Analytic
import MobiusHeisenberg.Lemma6.Main

namespace MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

open MobiusHeisenberg
open MobiusHeisenberg.Heisenberg.RationalPeriod.Construction

@[simp] lemma rpow_zero (g : MobiusHeisenberg.Heisenberg.Group) : rpow g 0 = 1 := by
  ext <;> simp [rpow]

@[simp] lemma rpow_one (g : MobiusHeisenberg.Heisenberg.Group) : rpow g 1 = g := by
  ext <;> simp [rpow]

lemma rpow_add (g : MobiusHeisenberg.Heisenberg.Group) (s t : ℝ) : rpow g (s + t) = rpow g s * rpow g t := by
  ext <;> simp [rpow] <;> ring

lemma rpow_neg (g : MobiusHeisenberg.Heisenberg.Group) (s : ℝ) : rpow g (-s) = (rpow g s)⁻¹ := by
  ext <;> simp [rpow] ; ring

lemma rpow_neg_one (g : MobiusHeisenberg.Heisenberg.Group) : rpow g (-1) = g⁻¹ := by
  rw [rpow_neg, rpow_one]

lemma rpow_nat_cast (g : MobiusHeisenberg.Heisenberg.Group) (n : ℕ) : rpow g (n : ℝ) = g ^ n := by
  ext <;> simp [rpow, heis_pow_x, heis_pow_y, heis_pow_z]

lemma rpow_rpow (g : MobiusHeisenberg.Heisenberg.Group) (a b : ℝ) : rpow (rpow g a) b = rpow g (b * a) := by
  ext <;> simp [rpow] <;> ring

lemma pow_rpow_root (g : MobiusHeisenberg.Heisenberg.Group) (Q h : ℕ) (hQ : Q ≠ 0) :
    (rpow g (1 / Q)) ^ h = rpow g ((h : ℝ) / Q) := by
  rw [← rpow_nat_cast, rpow_rpow]
  congr 1
  field_simp

lemma lifted_product_add (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (m n : ℕ) (t : ℝ) :
    lifted_product φ α (m + n) t = lifted_product φ α m t * lifted_product φ α n (t + m * α) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, lifted_product_succ, ih, lifted_product_succ]
      have hphase : t + ((m + n : ℕ) : ℝ) * α = t + (m : ℝ) * α + (n : ℝ) * α := by
        push_cast
        ring
      rw [hphase]
      simp [mul_assoc]

lemma lifted_product_add_period_shift {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hφ : ∀ t, φ (t + 1) = φ t)
    (α : ℝ) (k n : ℕ) (t : ℝ) : lifted_product φ α n (t + k) = lifted_product φ α n t := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, lifted_product_add_one φ hφ, ih]

lemma lifted_product_add_period_nat {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} (hφ : ∀ t, φ (t + 1) = φ t)
    (α : ℝ) (n : ℕ) (t : ℝ) : lifted_product φ α n (t + n) = lifted_product φ α n t := by
  exact lifted_product_add_period_shift hφ α n n t

lemma lift_add_nat (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (n : ℕ) (t : ℝ) :
    lift φ (t + n) = lift φ t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, lift_add_one, ih]

lemma lifted_product_mul_q_lift (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q n : ℕ) (t : ℝ) :
    lifted_product (lift φ) ((P : ℝ) / Q) (n * Q) t = (period_product φ P Q t) ^ n := by
  by_cases hQ : Q = 0
  · simp [hQ, period_product]
  have hQa : (Q : ℝ) * ((P : ℝ) / Q) = (P : ℝ) := by field_simp
  induction n with
  | zero => simp [period_product]
  | succ n ih =>
      rw [Nat.succ_mul, lifted_product_add, ih]
      have hshift : lifted_product (lift φ) ((P : ℝ) / Q) Q
          (t + ((n * Q : ℕ) : ℝ) * ((P : ℝ) / Q)) = period_product φ P Q t := by
        have heq : ((n * Q : ℕ) : ℝ) * ((P : ℝ) / Q) = ((n * P : ℕ) : ℝ) := by
          push_cast
          rw [mul_assoc, hQa]
        rw [heq]
        exact lifted_product_add_period_shift (lift_add_one φ) _ _ _ _
      rw [hshift, pow_succ]

lemma interp_add_q_lift (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (hQ : Q ≠ 0)
    (t u : ℝ) (hu0 : 0 ≤ u) :
    interpolation (lift φ) ((P : ℝ) / Q) t (u + Q) =
      period_product φ P Q t * interpolation (lift φ) ((P : ℝ) / Q) t u := by
  let r : ℕ := ⌊u⌋₊
  have hQa : (Q : ℝ) * ((P : ℝ) / Q) = (P : ℝ) := by field_simp
  have hfloor : ⌊u + (Q : ℝ)⌋₊ = r + Q := by
    dsimp [r]
    rw [Nat.floor_add_natCast hu0]
  have hcprod : lifted_product (lift φ) ((P : ℝ) / Q) (r + Q) t =
      period_product φ P Q t * lifted_product (lift φ) ((P : ℝ) / Q) r t := by
    rw [Nat.add_comm r Q, lifted_product_add]
    have hshift : lifted_product (lift φ) ((P : ℝ) / Q) r (t + (Q : ℝ) * ((P : ℝ) / Q)) =
        lifted_product (lift φ) ((P : ℝ) / Q) r t := by
      rw [hQa]
      exact lifted_product_add_period_shift (lift_add_one φ) _ P r t
    rw [hshift]
    rfl
  have hphase : t + ((r + Q : ℕ) : ℝ) * ((P : ℝ) / Q) =
      t + (P : ℝ) + (r : ℝ) * ((P : ℝ) / Q) := by
    push_cast
    rw [add_mul, hQa]
    ring
  simp only [interpolation, hfloor]
  rw [hcprod, hphase]
  rw [show t + (P : ℝ) + (r : ℝ) * ((P : ℝ) / Q) =
      (t + (r : ℝ) * ((P : ℝ) / Q)) + P by ring, lift_add_nat φ P]
  have hexp : u + (Q : ℝ) - ((r + Q : ℕ) : ℝ) = u - (r : ℝ) := by
    push_cast
    ring
  dsimp [r] at hexp ⊢
  rw [hexp]
  simp only [mul_assoc]

lemma dhat_add_one_nonneg (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (hQ : Q ≠ 0)
    (t s : ℝ) (hs0 : 0 ≤ s) :
    interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (s + 1) =
      interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s := by
  have hQs0 : 0 ≤ (Q : ℝ) * s := mul_nonneg (Nat.cast_nonneg Q) hs0
  rw [interpolated_correction, interpolated_correction, show (Q : ℝ) * (s + 1) = (Q : ℝ) * s + Q by ring,
    interp_add_q_lift φ P Q hQ t ((Q : ℝ) * s) hQs0,
    show -(s + 1) = -s + -1 by ring, rpow_add, rpow_neg_one]
  simp [period_product, mul_assoc]

lemma interp_eq_cell_of_mem {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} (α : ℝ) (r : ℕ) (t u : ℝ)
    (hu0 : 0 ≤ u) (hlo : (r : ℝ) ≤ u) (hhi : u ≤ (r : ℝ) + 1) :
    interpolation φ α t u = lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 (u - r)) := by
  by_cases hlast : u = (r : ℝ) + 1
  · subst u
    have hfloor : ⌊((r : ℝ) + 1)⌋₊ = r + 1 := by
      rw [show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
    simp [interpolation, hfloor, lifted_product_succ, clamp1]
  · have hfloor : ⌊u⌋₊ = r := by
      apply (Nat.floor_eq_iff hu0).mpr
      exact ⟨hlo, lt_of_le_of_ne hhi hlast⟩
    exact interp_eq_cell α r t u hu0 hfloor

lemma dhat_eq_cell_of_mem {φ : ℝ → MobiusHeisenberg.Heisenberg.Group} (α : ℝ) (Q : ℕ) (r : ℕ) (t s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQs0 : 0 ≤ (Q : ℝ) * s)
    (hlo : (r : ℝ) ≤ (Q : ℝ) * s) (hhi : (Q : ℝ) * s ≤ (r : ℝ) + 1) :
    interpolated_correction φ α Q t s = rpow (lifted_product φ α Q t) (-clamp1 s) *
      (lifted_product φ α r t * rpow (φ (t + (r : ℝ) * α)) (clamp1 ((Q : ℝ) * s - r))) := by
  have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
  rw [interpolated_correction, interp_eq_cell_of_mem α r t ((Q : ℝ) * s) hQs0 hlo hhi, clamp1_eq_self hsabs]

lemma lip_on_icc_glue (f : ℝ → ℝ) (K a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Icc 0 a, ∀ y ∈ Set.Icc 0 a, |f x - f y| ≤ K * |x - y|)
    (hright : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y|) :
    ∀ x ∈ Set.Icc 0 b, ∀ y ∈ Set.Icc 0 b, |f x - f y| ≤ K * |x - y| := by
  intro x hx y hy
  by_cases hxa : x ≤ a
  · by_cases hya : y ≤ a
    · exact hleft x ⟨hx.1, hxa⟩ y ⟨hy.1, hya⟩
    · have hay : a ≤ y := le_of_not_ge hya
      calc
        |f x - f y| ≤ |f x - f a| + |f a - f y| := abs_sub_le _ _ _
        _ ≤ K * |x - a| + K * |y - a| :=
          add_le_add (hleft x ⟨hx.1, hxa⟩ a ⟨ha0, le_rfl⟩)
            (by have hh := hright a ⟨le_rfl, hab⟩ y ⟨hay, hy.2⟩; convert hh using 1 ; rw [abs_sub_comm a y])
        _ = K * |x - y| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxa), abs_of_nonneg (sub_nonneg.mpr hay),
            abs_of_nonpos (sub_nonpos.mpr (hxa.trans hay))]
          ring
  · have hax : a ≤ x := le_of_not_ge hxa
    by_cases hya : y ≤ a
    · calc
        |f x - f y| ≤ |f x - f a| + |f a - f y| := abs_sub_le _ _ _
        _ ≤ K * |x - a| + K * |y - a| :=
          add_le_add (hright x ⟨hax, hx.2⟩ a ⟨le_rfl, hab⟩)
            (by have hh := hleft a ⟨ha0, le_rfl⟩ y ⟨hy.1, hya⟩; convert hh using 1 ; rw [abs_sub_comm a y])
        _ = K * |x - y| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hax), abs_of_nonpos (sub_nonpos.mpr hya),
            abs_of_nonneg (sub_nonneg.mpr (hya.trans hax))]
          ring
    · have hay : a ≤ y := le_of_not_ge hya
      exact hright x ⟨hax, hx.2⟩ y ⟨hay, hy.2⟩

lemma lip_on_icc_grid (f : ℝ → ℝ) (Q : ℕ) (hQ : Q ≠ 0) (K : ℝ)
    (hcell : ∀ k < Q, ∀ x ∈ Set.Icc ((k : ℝ) / Q) (((k + 1 : ℕ) : ℝ) / Q),
      ∀ y ∈ Set.Icc ((k : ℝ) / Q) (((k + 1 : ℕ) : ℝ) / Q), |f x - f y| ≤ K * |x - y|) :
    ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, |f x - f y| ≤ K * |x - y| := by
  have H : ∀ m ≤ Q, ∀ x ∈ Set.Icc 0 ((m : ℝ) / Q), ∀ y ∈ Set.Icc 0 ((m : ℝ) / Q),
      |f x - f y| ≤ K * |x - y| := by
    intro m
    induction m with
    | zero =>
        intro hm x hx y hy
        simp only [Nat.cast_zero, zero_div] at hx hy
        have hx0 : x = 0 := le_antisymm hx.2 hx.1
        have hy0 : y = 0 := le_antisymm hy.2 hy.1
        simp [hx0, hy0]
    | succ m ih =>
        intro hm
        apply lip_on_icc_glue f K ((m : ℝ) / Q) (((m + 1 : ℕ) : ℝ) / Q)
        · positivity
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
          exact_mod_cast Nat.le_succ m
        · exact ih (Nat.le_of_succ_le hm)
        · intro x hx y hy
          exact hcell m (Nat.lt_of_succ_le hm) x hx y hy
  have h := H Q le_rfl
  have hdiv : (Q : ℝ) / Q = 1 := by field_simp
  simpa only [hdiv] using h

lemma periodic_lipschitz_nonneg (f : ℝ → ℝ) (B K : ℝ)
    (hper : ∀ s, 0 ≤ s → f (s + 1) = f s)
    (hbase : ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, |f x - f y| ≤ K * |x - y|)
    (hbound : ∀ s ∈ Set.Icc 0 1, |f s| ≤ B) (hK : 0 ≤ K) (h2B : 2 * B ≤ K) :
    ∀ s s', 0 ≤ s → 0 ≤ s' → |f s - f s'| ≤ K * |s - s'| := by
  have hshift : ∀ n : ℕ, ∀ s, 0 ≤ s → f (s + n) = f s := by
    intro n
    induction n with
    | zero => intro s hs; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, ← add_assoc, hper (s + n) (add_nonneg hs (Nat.cast_nonneg n)), ih s hs]
  have hred : ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc (0 : ℝ) 1, f t = f u ∧ t = u + ⌊t⌋₊ ∧ u < 1 := by
    intro t ht
    let u : ℝ := t - ⌊t⌋₊
    have hu0 : 0 ≤ u := by dsimp [u]; exact Nat.zero_le_self_sub_floor ht
    have hu1 : u < 1 := by dsimp [u]; exact Nat.self_sub_floor_lt_one t
    refine ⟨u, ⟨hu0, le_of_lt hu1⟩, ?_, ?_, hu1⟩
    · have heq : u + (⌊t⌋₊ : ℝ) = t := by dsimp [u]; ring
      rw [← heq, hshift ⌊t⌋₊ u hu0]
    · dsimp [u]
      ring
  have hbnd : ∀ t, 0 ≤ t → |f t| ≤ B := by
    intro t ht
    obtain ⟨u, hu, hfu, _⟩ := hred t ht
    rw [hfu]
    exact hbound u hu
  suffices H : ∀ x y, 0 ≤ x → 0 ≤ y → x ≤ y → |f x - f y| ≤ K * |x - y| by
    intro x y hx hy
    by_cases hxy : x ≤ y
    · exact H x y hx hy hxy
    · have h := H y x hy hx (le_of_not_ge hxy)
      calc
        |f x - f y| = |f y - f x| := abs_sub_comm _ _
        _ ≤ K * |y - x| := h
        _ = K * |x - y| := by rw [abs_sub_comm y x]
  intro x y hx hy hxy
  obtain ⟨u, hu, hfx, hxeq, hu1⟩ := hred x hx
  obtain ⟨v, hv, hfy, hyeq, hv1⟩ := hred y hy
  have hkkl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hkreal : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) - ⌊x⌋₊ :=
    sub_nonneg.mpr (by exact_mod_cast hkkl)
  have hsum : ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) + (v - u) = y - x := by
    nlinarith [hxeq, hyeq]
  have hduv : v - u ≤ y - x := by linarith
  by_cases hd : y - x ≤ 1
  · by_cases huv : u ≤ v
    · calc
        |f x - f y| = |f u - f v| := by rw [hfx, hfy]
        _ ≤ K * |u - v| := hbase u hu v hv
        _ = K * (v - u) := by rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring
        _ ≤ K * |x - y| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
          simpa only [neg_sub] using mul_le_mul_of_nonneg_left hduv hK
    · have hvule : v < u := lt_of_not_ge huv
      let d0 : ℕ := ⌊y⌋₊ - ⌊x⌋₊
      have hd0cast : (d0 : ℝ) = (⌊y⌋₊ : ℝ) - ⌊x⌋₊ := Nat.cast_sub hkkl
      have hd0 : d0 = 1 := by
        by_contra hne
        have hd0pos : 1 ≤ d0 := by
          by_contra hnot
          have hz : d0 = 0 := by dsimp [d0]; omega
          rw [hz] at hd0cast
          norm_num at hd0cast
          linarith
        have hd0two : (2 : ℝ) ≤ (d0 : ℝ) := by
          have : 2 ≤ d0 := by omega
          exact_mod_cast this
        have hvum1 : -1 < v - u := by
          have h1 : -(u : ℝ) ≤ v - u := by
            simpa using sub_le_sub_right hv.1 u
          have h2 : (-1 : ℝ) < -(u : ℝ) := by linarith
          exact h2.trans_le h1
        rw [hd0cast] at hd0two
        nlinarith
      have hd_eq : y - x = 1 - u + v := by
        dsimp [d0] at hd0
        have hcast : ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) = 1 := by rw [hd0]; norm_num
        rw [Nat.cast_sub hkkl] at hcast
        have hs : (1 : ℝ) + (v - u) = y - x := by rw [← hcast]; exact hsum
        linarith
      have hf10 : f 1 = f 0 := by simpa using hper 0 (by norm_num)
      calc
        |f x - f y| = |f u - f v| := by rw [hfx, hfy]
        _ ≤ |f u - f 1| + |f 1 - f v| := abs_sub_le _ _ _
        _ ≤ K * (1 - u) + K * v := by
          rw [hf10]
          have h1 := hbase u hu 1 ⟨by norm_num, le_rfl⟩
          have h2 := hbase 0 ⟨by norm_num, by norm_num⟩ v hv
          have h1' : |f u - f 1| ≤ K * (1 - u) := by
            simpa [abs_of_nonpos (sub_nonpos.mpr hu.2)] using h1
          have h2' : |f 0 - f v| ≤ K * v := by
            simpa [abs_of_nonpos (sub_nonpos.mpr hv.1), abs_of_nonneg hv.1] using h2
          rw [hf10] at h1'
          exact add_le_add h1' h2'
        _ = K * (y - x) := by rw [hd_eq]; ring
        _ = K * |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · have hd' : 1 ≤ y - x := le_of_not_ge hd
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hbnd x hx, hbnd y hy]
      _ ≤ K := h2B
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (y - x) := mul_le_mul_of_nonneg_left hd' hK
      _ = K * |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring

lemma dhat_add_nat_nonneg (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (hQ : Q ≠ 0)
    (n : ℕ) (t s : ℝ) (hs0 : 0 ≤ s) :
    interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (s + n) = interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, dhat_add_one_nonneg φ P Q hQ t (s + n)
        (add_nonneg hs0 (Nat.cast_nonneg n)), ih]

lemma dhat_global_of_coord {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (c : MobiusHeisenberg.Heisenberg.Group → ℝ)
    (B C K : ℝ) (hK : 0 ≤ K) (hC : C ≤ K) (h2B : 2 * B ≤ K)
    (hpoint : ∀ t s, 0 ≤ s → s ≤ 1 → |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s)| ≤ B)
    (hcellT : ∀ (t t' s : ℝ) (r : ℕ), (r : ℝ) ≤ Q → 0 ≤ s → s ≤ 1 → 0 ≤ (Q : ℝ) * s →
      (r : ℝ) ≤ (Q : ℝ) * s → (Q : ℝ) * s ≤ (r : ℝ) + 1 →
      |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s)| ≤ C * |t - t'|)
    (hcellU : ∀ (t s s' : ℝ) (r : ℕ), (r : ℝ) ≤ Q → 0 ≤ s → s ≤ 1 → 0 ≤ (Q : ℝ) * s →
      (r : ℝ) ≤ (Q : ℝ) * s → (Q : ℝ) * s ≤ (r : ℝ) + 1 →
      0 ≤ s' → s' ≤ 1 → 0 ≤ (Q : ℝ) * s' →
      (r : ℝ) ≤ (Q : ℝ) * s' → (Q : ℝ) * s' ≤ (r : ℝ) + 1 →
      |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s')| ≤ C * |s - s'|) :
    ∀ t t' s s', 0 ≤ s → 0 ≤ s' →
      |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s')| ≤ K * (|t - t'| + |s - s'|) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQne : Q ≠ 0 := by
    have hQnat : 1 ≤ Q := by exact_mod_cast hQ
    omega
  have hbase : ∀ t, ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1,
      |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t x) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t y)| ≤ K * |x - y| := by
    intro t
    apply lip_on_icc_grid (fun s => c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s)) Q hQne K
    intro k hk x hx y hy
    have hkQ : (k : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_lt hk
    have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg k) (le_of_lt hQ0)) hx.1
    have hx1 : x ≤ 1 := hx.2.trans ((div_le_one hQ0).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))
    have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg k) (le_of_lt hQ0)) hy.1
    have hy1 : y ≤ 1 := hy.2.trans ((div_le_one hQ0).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))
    have hxl : (k : ℝ) ≤ (Q : ℝ) * x := by
      simpa [mul_comm] using (div_le_iff₀ hQ0).mp hx.1
    have hxu : (Q : ℝ) * x ≤ (k : ℝ) + 1 := by
      simpa [mul_comm, Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hQ0).mp hx.2
    have hyl : (k : ℝ) ≤ (Q : ℝ) * y := by
      simpa [mul_comm] using (div_le_iff₀ hQ0).mp hy.1
    have hyu : (Q : ℝ) * y ≤ (k : ℝ) + 1 := by
      simpa [mul_comm, Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hQ0).mp hy.2
    exact (hcellU t x y k hkQ hx0 hx1 (by positivity) hxl hxu hy0 hy1 (by positivity) hyl hyu).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  have hper : ∀ t s, 0 ≤ s → c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (s + 1)) = c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) := by
    intro t s hs
    rw [dhat_add_one_nonneg φ P Q hQne]
    exact hs
  have hU : ∀ t s s', 0 ≤ s → 0 ≤ s' →
      |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s')| ≤
        K * |s - s'| := by
    intro t
    exact periodic_lipschitz_nonneg (fun s => c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s)) B K (hper t) (hbase t)
      (fun s hs => hpoint t s hs.1 hs.2) hK h2B
  have hT : ∀ t t' s, 0 ≤ s →
      |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s)| ≤ K * |t - t'| := by
    intro t t' s hs
    let k : ℕ := ⌊s⌋₊
    let u : ℝ := s - k
    have hu0 : 0 ≤ u := Nat.zero_le_self_sub_floor hs
    have hu1 : u < 1 := Nat.self_sub_floor_lt_one s
    have heq : u + (k : ℝ) = s := by dsimp [u, k]; ring
    have hperInt : interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s = interpolated_correction (lift φ) ((P : ℝ) / Q) Q t u := by
      rw [← heq, dhat_add_nat_nonneg φ P Q hQne]
      exact hu0
    have hperInt' : interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s = interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' u := by
      rw [← heq, dhat_add_nat_nonneg φ P Q hQne]
      exact hu0
    rw [hperInt, hperInt']
    let r : ℕ := ⌊(Q : ℝ) * u⌋₊
    have hQu0 : 0 ≤ (Q : ℝ) * u := mul_nonneg (le_of_lt hQ0) hu0
    have hrQ : (r : ℝ) ≤ Q := by
      have hle : (r : ℝ) ≤ (Q : ℝ) * u := Nat.floor_le hQu0
      have hQu : (Q : ℝ) * u ≤ Q := by nlinarith
      exact hle.trans hQu
    have hrl : (r : ℝ) ≤ (Q : ℝ) * u := Nat.floor_le hQu0
    have hru : (Q : ℝ) * u ≤ (r : ℝ) + 1 := by
      exact le_of_lt (Nat.lt_floor_add_one ((Q : ℝ) * u))
    exact (hcellT t t' u r hrQ hu0 (le_of_lt hu1) hQu0 hrl hru).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  intro t t' s s' hs hs'
  calc
    |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s')| ≤
        |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s)| +
          |c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s) - c (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s')| := abs_sub_le _ _ _
    _ ≤ K * |t - t'| + K * |s - s'| := add_le_add (hT t t' s hs) (hU t' (s := s) (s' := s') hs hs')
    _ = K * (|t - t'| + |s - s'|) := by ring

lemma dhat_base_bdx {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).x| ≤ 4 * Q * M := by
  let r : ℕ := ⌊(Q : ℝ) * s⌋₊
  have hQs0 : 0 ≤ (Q : ℝ) * s := mul_nonneg (by linarith) hs0
  have hr : (r : ℝ) ≤ Q := by
    have h := Nat.floor_le hQs0
    have hQs : (Q : ℝ) * s ≤ Q := by nlinarith
    exact h.trans hQs
  exact dhat_cell_bdx hφ hM Q hQ ((P : ℝ) / Q) r hr t s hs0 hs1 hQs0 rfl

lemma dhat_base_bdy {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).y| ≤ 4 * Q * M := by
  let r : ℕ := ⌊(Q : ℝ) * s⌋₊
  have hQs0 : 0 ≤ (Q : ℝ) * s := mul_nonneg (by linarith) hs0
  have hr : (r : ℝ) ≤ Q := by
    have h := Nat.floor_le hQs0
    have hQs : (Q : ℝ) * s ≤ Q := by nlinarith
    exact h.trans hQs
  exact dhat_cell_bdy hφ hM Q hQ ((P : ℝ) / Q) r hr t s hs0 hs1 hQs0 rfl

lemma dhat_base_bdz {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).z| ≤ 16 * Q ^ 2 * M ^ 2 := by
  let r : ℕ := ⌊(Q : ℝ) * s⌋₊
  have hQs0 : 0 ≤ (Q : ℝ) * s := mul_nonneg (by linarith) hs0
  have hr : (r : ℝ) ≤ Q := by
    have h := Nat.floor_le hQs0
    have hQs : (Q : ℝ) * s ≤ Q := by nlinarith
    exact h.trans hQs
  exact dhat_cell_bdz hφ hM Q hQ ((P : ℝ) / Q) r hr t s hs0 hs1 hQs0 rfl

lemma dhat_lipx_nonneg {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t t' s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).x - (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').x| ≤
      16 * Q * M * (|t - t'| + |s - s'|) := by
  apply dhat_global_of_coord hφ hM P Q hQ MobiusHeisenberg.Heisenberg.Group.x (4 * Q * M) (4 * Q * M) (16 * Q * M)
  · positivity
  · nlinarith
  · nlinarith
  · exact dhat_base_bdx hφ hM P Q hQ
  · intro t t' s r hr hs0 hs1 hQs0 hlo hhi
    rw [dhat_eq_cell_of_mem _ Q r t s hs0 hs1 hQs0 hlo hhi,
      dhat_eq_cell_of_mem _ Q r t' s hs0 hs1 hQs0 hlo hhi]
    exact (dhat_cell_hbl2 hφ hM Q hQ _ r hr).lipxt t t' s
  · intro t s s' r hr hs0 hs1 hQs0 hlo hhi hs'0 hs'1 hQs'0 hlo' hhi'
    rw [dhat_eq_cell_of_mem _ Q r t s hs0 hs1 hQs0 hlo hhi,
      dhat_eq_cell_of_mem _ Q r t s' hs'0 hs'1 hQs'0 hlo' hhi']
    exact (dhat_cell_hbl2 hφ hM Q hQ _ r hr).lipxu t s s'
  · exact hs
  · exact hs'

lemma dhat_lipy_nonneg {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t t' s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).y - (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').y| ≤
      16 * Q * M * (|t - t'| + |s - s'|) := by
  apply dhat_global_of_coord hφ hM P Q hQ MobiusHeisenberg.Heisenberg.Group.y (4 * Q * M) (4 * Q * M) (16 * Q * M)
  · positivity
  · nlinarith
  · nlinarith
  · exact dhat_base_bdy hφ hM P Q hQ
  · intro t t' s r hr hs0 hs1 hQs0 hlo hhi
    rw [dhat_eq_cell_of_mem _ Q r t s hs0 hs1 hQs0 hlo hhi,
      dhat_eq_cell_of_mem _ Q r t' s hs0 hs1 hQs0 hlo hhi]
    exact (dhat_cell_hbl2 hφ hM Q hQ _ r hr).lipyt t t' s
  · intro t s s' r hr hs0 hs1 hQs0 hlo hhi hs'0 hs'1 hQs'0 hlo' hhi'
    rw [dhat_eq_cell_of_mem _ Q r t s hs0 hs1 hQs0 hlo hhi,
      dhat_eq_cell_of_mem _ Q r t s' hs'0 hs'1 hQs'0 hlo' hhi']
    exact (dhat_cell_hbl2 hφ hM Q hQ _ r hr).lipyu t s s'
  · exact hs
  · exact hs'

lemma dhat_lipz_nonneg {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t t' s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).z - (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').z| ≤
      32 * Q ^ 2 * M ^ 2 * (|t - t'| + |s - s'|) := by
  apply dhat_global_of_coord hφ hM P Q hQ MobiusHeisenberg.Heisenberg.Group.z (16 * Q ^ 2 * M ^ 2) (16 * Q ^ 2 * M ^ 2)
    (32 * Q ^ 2 * M ^ 2)
  · positivity
  · nlinarith
  · nlinarith
  · exact dhat_base_bdz hφ hM P Q hQ
  · intro t t' s r hr hs0 hs1 hQs0 hlo hhi
    rw [dhat_eq_cell_of_mem _ Q r t s hs0 hs1 hQs0 hlo hhi,
      dhat_eq_cell_of_mem _ Q r t' s hs0 hs1 hQs0 hlo hhi]
    exact (dhat_cell_hbl2 hφ hM Q hQ _ r hr).lipzt t t' s
  · intro t s s' r hr hs0 hs1 hQs0 hlo hhi hs'0 hs'1 hQs'0 hlo' hhi'
    rw [dhat_eq_cell_of_mem _ Q r t s hs0 hs1 hQs0 hlo hhi,
      dhat_eq_cell_of_mem _ Q r t s' hs'0 hs'1 hQs'0 hlo' hhi']
    exact (dhat_cell_hbl2 hφ hM Q hQ _ r hr).lipzu t s s'
  · exact hs
  · exact hs'

lemma dhat_nrm_inc_nonneg {φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group} {M : ℝ} (hφ : HorizontalBoundedLipschitz (lift φ) M M M M)
    (hM : 1 ≤ M) (P Q : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t t' s s' : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    group_norm ((interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s)⁻¹ * interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s') ≤
      128 * Q ^ 2 * M ^ 2 * (|t - t'| + |s - s'|) := by
  let d := interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s
  let e := interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s'
  have hx := dhat_lipx_nonneg hφ hM P Q hQ t t' s s' hs hs'
  have hy := dhat_lipy_nonneg hφ hM P Q hQ t t' s s' hs hs'
  have hz := dhat_lipz_nonneg hφ hM P Q hQ t t' s s' hs hs'
  have hsbase : 0 ≤ s - ⌊s⌋₊ := Nat.zero_le_self_sub_floor hs
  have hslt : s - ⌊s⌋₊ < 1 := Nat.self_sub_floor_lt_one s
  have hQne : Q ≠ 0 := by
    have hQnat : 1 ≤ Q := by exact_mod_cast hQ
    omega
  have hper : d = interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (s - ⌊s⌋₊) := by
    dsimp [d]
    have heq : (s - ⌊s⌋₊) + ⌊s⌋₊ = s := by ring
    have hEq : interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s =
        interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((s - ⌊s⌋₊) + ⌊s⌋₊) :=
      congrArg (fun x => interpolated_correction (lift φ) ((P : ℝ) / Q) Q t x) heq.symm
    rw [hEq, dhat_add_nat_nonneg φ P Q hQne]
    exact hsbase
  have hxb : |d.x| ≤ 4 * Q * M := by
    rw [hper]
    exact dhat_base_bdx hφ hM P Q hQ t _ hsbase (le_of_lt hslt)
  have hz' : |(d⁻¹ * e).z| ≤ (32 * Q ^ 2 * M ^ 2 + 4 * Q * M * (16 * Q * M)) *
      (|t - t'| + |s - s'|) := by
    have heq : (d⁻¹ * e).z = (e.z - d.z) + d.x * (d.y - e.y) := by
      simp [d, e]
      ring
    rw [heq]
    calc
      |(e.z - d.z) + d.x * (d.y - e.y)| ≤ |e.z - d.z| + |d.x * (d.y - e.y)| := abs_add_le _ _
      _ = |d.z - e.z| + |d.x| * |d.y - e.y| := by rw [abs_sub_comm, abs_mul]
      _ ≤ 32 * Q ^ 2 * M ^ 2 * (|t - t'| + |s - s'|) +
          (4 * Q * M) * (16 * Q * M * (|t - t'| + |s - s'|)) :=
        add_le_add (by simpa [abs_sub_comm] using hz)
          (mul_le_mul hxb hy (abs_nonneg _) (by positivity))
      _ = _ := by ring
  unfold group_norm
  simp only [MobiusHeisenberg.Heisenberg.Group.mul_x, MobiusHeisenberg.Heisenberg.Group.mul_y, MobiusHeisenberg.Heisenberg.Group.inv_x, MobiusHeisenberg.Heisenberg.Group.inv_y]
  change |-(d.x) + e.x| + |-(d.y) + e.y| + |(d⁻¹ * e).z| ≤ _
  have hx' : |-(d.x) + e.x| ≤ 16 * Q * M * (|t - t'| + |s - s'|) := by
    change |-(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).x + (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').x| ≤ _
    rw [show -(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).x +
        (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').x =
      (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').x - (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).x by ring,
      abs_sub_comm]
    exact hx
  have hy' : |-(d.y) + e.y| ≤ 16 * Q * M * (|t - t'| + |s - s'|) := by
    change |-(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).y + (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').y| ≤ _
    rw [show -(interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).y +
        (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').y =
      (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t' s').y - (interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s).y by ring,
      abs_sub_comm]
    exact hy
  have hS : 0 ≤ |t - t'| + |s - s'| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hQm : (Q : ℝ) * M ≤ (Q : ℝ) ^ 2 * M ^ 2 := by
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have hM0 : (0 : ℝ) ≤ M := by linarith
    have hq2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc
      (Q : ℝ) * M ≤ (Q : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_right hq2 hM0
      _ ≤ (Q : ℝ) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg (Q : ℝ))
  have h1 := mul_le_mul_of_nonneg_right hQm hS
  ring_nf at h1 hz' ⊢
  linarith

lemma d_eq_dhat_nonneg (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q : ℕ) (hQ : Q ≠ 0)
    (t s : ℝ) (hs : 0 ≤ s) :
    d (lift φ) ((P : ℝ) / Q) Q t s = interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s := by
  have hk : (⌊s⌋ : ℤ) = (⌊s⌋₊ : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast Nat.floor_le hs
    · exact_mod_cast Nat.lt_floor_add_one s
  have hsbase : 0 ≤ s - ⌊s⌋₊ := Nat.zero_le_self_sub_floor hs
  have heq : (s - ⌊s⌋₊) + ⌊s⌋₊ = s := by ring
  unfold d
  rw [Int.fract, hk]
  have hper := dhat_add_nat_nonneg φ P Q hQ ⌊s⌋₊ t (s - ⌊s⌋₊) hsbase
  calc
    interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (s - ⌊s⌋₊) =
        interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((s - ⌊s⌋₊) + ⌊s⌋₊) := hper.symm
    _ = interpolated_correction (lift φ) ((P : ℝ) / Q) Q t s := by rw [heq]

lemma interp_succ_nat (φ : ℝ → MobiusHeisenberg.Heisenberg.Group) (α : ℝ) (t : ℝ) (h : ℕ) :
    interpolation φ α t ((h + 1 : ℕ) : ℝ) = interpolation φ α t h * φ (t + h * α) := by
  have hfloor : ⌊(h : ℝ) + 1⌋₊ = h + 1 := by
    simpa using Nat.floor_natCast (R := ℝ) (h + 1)
  simp [interpolation, hfloor, lifted_product_succ]

lemma root_mul_dhat_step (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q h : ℕ) (hQ : Q ≠ 0) (t : ℝ) :
    rpow (lifted_product (lift φ) ((P : ℝ) / Q) Q t) (1 / Q) *
        interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (((h + 1 : ℕ) : ℝ) / Q) =
      interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) * (lift φ) (t + h * ((P : ℝ) / Q)) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
  have hscalar : (1 : ℝ) / Q + (-(((h + 1 : ℕ) : ℝ) / Q)) = -((h : ℝ) / Q) := by
    push_cast
    field_simp
    ring
  rw [interpolated_correction, interpolated_correction]
  have hQs1 : (Q : ℝ) * (((h + 1 : ℕ) : ℝ) / Q) = (h + 1 : ℕ) := by field_simp
  have hQs : (Q : ℝ) * ((h : ℝ) / Q) = (h : ℝ) := by field_simp
  rw [hQs1, hQs, interp_succ_nat]
  rw [← mul_assoc, ← rpow_add, hscalar]
  simp only [mul_assoc]

lemma root_pow_mul_d_eq_lifted_product (φ : UnitAddCircle → MobiusHeisenberg.Heisenberg.Group) (P Q h : ℕ) (hQ : 1 ≤ (Q : ℝ)) (t : ℝ) :
    (rpow (period_product φ P Q t) (1 / Q)) ^ h * d (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) =
      lifted_product (lift φ) ((P : ℝ) / Q) h t := by
  have hQne : Q ≠ 0 := by
    have hh : 1 ≤ Q := by exact_mod_cast hQ
    omega
  have hbase : (rpow (period_product φ P Q t) (1 / Q)) ^ 0 *
      d (lift φ) ((P : ℝ) / Q) Q t ((0 : ℝ) / Q) = lifted_product (lift φ) ((P : ℝ) / Q) 0 t := by
    norm_num only [Nat.cast_zero, zero_div, pow_zero, one_mul]
    rw [d_eq_dhat_nonneg φ P Q hQne t 0 (by norm_num)]
    simp [interpolated_correction, interpolation]
  induction h with
  | zero => simpa using hbase
  | succ h ih =>
      rw [pow_succ]
      have hstep : rpow (period_product φ P Q t) (1 / Q) *
          interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (((h + 1 : ℕ) : ℝ) / Q) =
        interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) * (lift φ) (t + h * ((P : ℝ) / Q)) := by
        simpa only [period_product] using root_mul_dhat_step φ P Q h hQne t
      have hD : d (lift φ) ((P : ℝ) / Q) Q t (((h + 1 : ℕ) : ℝ) / Q) =
          interpolated_correction (lift φ) ((P : ℝ) / Q) Q t (((h + 1 : ℕ) : ℝ) / Q) :=
        d_eq_dhat_nonneg φ P Q hQne t _ (by positivity)
      have hDprev : d (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) =
          interpolated_correction (lift φ) ((P : ℝ) / Q) Q t ((h : ℝ) / Q) :=
        d_eq_dhat_nonneg φ P Q hQne t _ (by positivity)
      rw [mul_assoc, hD, hstep, ← hDprev, ← mul_assoc, ih, lifted_product_succ]

end MobiusHeisenberg.Heisenberg.RationalPeriod.Construction
