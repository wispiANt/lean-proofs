module

public import OddHulls.C.Sine
public import Mathlib.Data.ZMod.ValMinAbs

/-! Tents on the cyclic lines and the bound for a hub with two marked groups (the
part about sums of sines). The value of `TᵀMT` is bounded with the peak only, which gives one formula for all widths. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
variable {k : ℕ} [NeZero k]

/-- `2 sin t` times the matrix `M` of (S). -/
def mop (y : ZMod k → ℝ) (i : ZMod k) : ℝ := 2 * cos (ang k) * y i - y (i + 1) - y (i - 1)

theorem mop_symm (x y : ZMod k → ℝ) : ∑ i, x i * mop y i = ∑ i, y i * mop x i := by
  have h1 : ∑ i, x i * y (i + 1) = ∑ i, y i * x (i - 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) fun i => y i * x (i - 1)]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have h2 : ∑ i, x i * y (i - 1) = ∑ i, y i * x (i + 1) := by
    rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod k)) fun i => y i * x (i + 1)]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [mop, mul_sub, sum_sub_distrib]
  rw [h1, h2]
  have : ∑ i, x i * (2 * cos (ang k) * y i) = ∑ i, y i * (2 * cos (ang k) * x i) := sum_congr rfl fun i _ => by ring
  linarith

def dist (i j : ZMod k) : ℕ := (j - i).valMinAbs.natAbs
def tent (l : ℕ) (i j : ZMod k) : ℝ := max 0 (1 - dist i j / l)

omit [NeZero k] in
theorem tent_nonneg (l : ℕ) (i j : ZMod k) : 0 ≤ tent l i j := le_max_left _ _
omit [NeZero k] in
theorem tent_self (l : ℕ) (i : ZMod k) : tent l i i = 1 := by simp [tent, dist]

theorem dist_near {i j : ZMod k} (h : j ≠ i) :
    (dist i (j + 1) + 1 ≤ dist i j ∧ dist i (j - 1) ≤ dist i j + 1) ∨
      (dist i (j - 1) + 1 ≤ dist i j ∧ dist i (j + 1) ≤ dist i j + 1) := by
  unfold dist
  set x := j - i with hx
  have hx0 : x.valMinAbs ≠ 0 := by rw [Ne, ZMod.valMinAbs_eq_zero, hx, sub_eq_zero]; exact h
  have key : ∀ z : ℤ, (x + (z : ZMod k)).valMinAbs.natAbs ≤ (x.valMinAbs + z).natAbs := fun z => by
    apply ZMod.natAbs_min_of_le_div_two k _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
    simp
  have h1 := key 1; have h2 := key (-1)
  rw [show j + 1 - i = x + ((1 : ℤ) : ZMod k) by rw [hx]; push_cast; ring,
    show j - 1 - i = x + ((-1 : ℤ) : ZMod k) by rw [hx]; push_cast; ring]
  omega

theorem tent_mop {l : ℕ} (hl : 1 ≤ l) (i j : ZMod k) :
    mop (tent l i) j ≤ if j = i then 2 / (l : ℝ) - 2 * (1 - cos (ang k)) else 0 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : ∀ x, 1 - (dist i x : ℝ) / l ≤ tent l i x := fun x => le_max_right _ _
  have hc := cos_le_one (ang k)
  unfold mop
  split_ifs with h
  · subst h
    have near : ∀ z : ℤ, (z = 1 ∨ z = -1) → dist j (j + (z : ZMod k)) ≤ 1 := fun z hz => by
      unfold dist
      have := ZMod.natAbs_min_of_le_div_two k (j + (z : ZMod k) - j).valMinAbs z (by simp) (ZMod.natAbs_valMinAbs_le _)
      omega
    have e : ∀ x, dist j x ≤ 1 → 1 - 1 / (l : ℝ) ≤ tent l j x := fun x hx => by
      refine le_trans ?_ (h1 x)
      have : (dist j x : ℝ) / l ≤ 1 / l := by gcongr; exact_mod_cast hx
      linarith
    have a1 := e _ (near 1 (.inl rfl)); have a2 := e _ (near (-1) (.inr rfl))
    rw [tent_self]
    push_cast at a1 a2; rw [← sub_eq_add_neg] at a2
    have : 2 / (l : ℝ) = 1 / l + 1 / l := by ring
    linarith
  · have hn := tent_nonneg l i j; have n1 := tent_nonneg l i (j + 1); have n2 := tent_nonneg l i (j - 1)
    have hh : 2 * cos (ang k) * tent l i j ≤ 2 * tent l i j := by nlinarith
    rcases max_cases (0 : ℝ) (1 - (dist i j : ℝ) / l) with ⟨h3, _⟩ | ⟨h3, _⟩
    · have : tent l i j = 0 := h3
      rw [this]; linarith
    · have h4 : tent l i j = 1 - (dist i j : ℝ) / l := h3
      have a1 := h1 (j + 1); have a2 := h1 (j - 1)
      have : (dist i (j + 1) : ℝ) / l + dist i (j - 1) / l ≤ dist i j / l + dist i j / l := by
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hl0.le
        have := dist_near h
        exact_mod_cast (show dist i (j + 1) + dist i (j - 1) ≤ dist i j + dist i j by omega)
      linarith

theorem tent_sum {l : ℕ} (hl : 1 ≤ l) (i : ZMod k) : ∑ j, tent l i j ≤ l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have e : ∑ j, tent l i j = ∑ x : ZMod k, max 0 (1 - (x.valMinAbs.natAbs : ℝ) / l) :=
    Equiv.sum_comp (Equiv.subRight i) fun x : ZMod k => max (0 : ℝ) (1 - (x.valMinAbs.natAbs : ℝ) / l)
  have card : ∀ r : ℕ, ((univ : Finset (ZMod k)).filter fun x => x.valMinAbs.natAbs ≤ r).card ≤ 2 * r + 1 := fun r => by
    calc _ ≤ ((Icc (-(r : ℤ)) r).image fun z : ℤ => (z : ZMod k)).card := card_le_card fun x hx => by
          rw [mem_filter] at hx
          exact mem_image.2 ⟨x.valMinAbs, by rw [mem_Icc]; omega, ZMod.coe_valMinAbs x⟩
      _ ≤ _ := card_image_le
      _ = _ := by simp; omega
  have h : ∀ x : ZMod k, max 0 (1 - (x.valMinAbs.natAbs : ℝ) / l) =
      (∑ r ∈ range l, if x.valMinAbs.natAbs ≤ r then (1 : ℝ) else 0) / l := fun x => by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have : (range l).filter (fun r => x.valMinAbs.natAbs ≤ r) = Ico x.valMinAbs.natAbs l := by
      ext; simp [and_comm]
    rw [this, Nat.card_Ico, eq_div_iff hl0.ne', max_mul_of_nonneg _ _ hl0.le, sub_mul, div_mul_cancel₀ _ hl0.ne']
    rcases le_total x.valMinAbs.natAbs l with h | h
    · rw [Nat.cast_sub h, max_eq_right]; · ring
      have : (x.valMinAbs.natAbs : ℝ) ≤ l := by exact_mod_cast h
      linarith
    · rw [Nat.sub_eq_zero_of_le h, max_eq_left]; · simp
      have : (l : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast h
      linarith
  rw [e, sum_congr rfl fun x _ => h x, ← sum_div, sum_comm, div_le_iff₀ hl0]
  calc _ ≤ ∑ r ∈ range l, (2 * (r : ℝ) + 1) := sum_le_sum fun r _ => by
        rw [sum_boole]; exact_mod_cast card r
    _ = _ := by
        clear e card h hl hl0
        induction l with
        | zero => simp
        | succ l ih => rw [sum_range_succ, ih]; push_cast; ring

/-- What a group pays for the tent of width `l` and height `x`: `y = q + kτ b₀`. -/
def cost (k : ℕ) (y x : ℝ) (l : ℕ) : ℝ :=
  x * y * l / k + k * tan (ang k / 2) * (x * l / k) ^ 2 + x ^ 2 / 2 * ((1 / l - (1 - cos (ang k))) / sin (ang k))

/-- Two groups `a` on line `i` and `b` on line `j`, prices `A` with `MA ≤ 0`. -/
theorem two_groups (hk : 5 ≤ k) {W A : ZMod k → ℝ} (hW : ∀ i, 0 ≤ W i) (hA : ∀ i, 0 ≤ A i) (hM : ∀ i, mop A i ≤ 0)
    {b₀ : ℝ} (hb₀ : ∑ i, A i ≤ k * b₀) {a b x₁ x₂ : ℝ} {i j : ZMod k} {l₁ l₂ : ℕ}
    (ha : a ≤ W i) (hb : b ≤ W j) (hij : i = j → a + b ≤ W i) (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hb2 : x₂ ≤ b * l₂ * sin (ang k)) :
    let q := ∑ i, W i; let y := q + k * tan (ang k / 2) * b₀
    (∑ i, ∑ j, W i * W j * ker k (i - j)) / 2 + ∑ i, A i * W i ≤
      alpha k * q ^ 2 + q * b₀ + k * tan (ang k / 2) * b₀ ^ 2 / 2 + (cost k y x₁ l₁ - x₁ * a) +
        (cost k y x₂ l₂ - x₂ * b) := by
  intro q y
  have hs := si_pos hk; have hc := co_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have hk0 : (0 : ℝ) < k := by have : 0 < k := by omega
                               exact_mod_cast this
  have hl1 : (0 : ℝ) < l₁ := by exact_mod_cast h1
  have hl2 : (0 : ℝ) < l₂ := by exact_mod_cast h2
  have htan : 0 ≤ k * tan (ang k / 2) := by
    rw [tan_eq_sin_div_cos]; exact mul_nonneg hk0.le (div_nonneg hs.le hc.le)
  set T₁ := tent l₁ i; set T₂ := tent l₂ j
  set S : ZMod k → ℝ := fun p => x₁ * T₁ p + x₂ * T₂ p with hS
  have hS0 : ∀ p, 0 ≤ S p := fun p =>
    add_nonneg (mul_nonneg hx₁ (tent_nonneg _ _ _)) (mul_nonneg hx₂ (tent_nonneg _ _ _))
  have hq0 : 0 ≤ q := sum_nonneg fun p _ => hW p
  have main := sine_zmod hk W fun p => A p + S p
  -- the mass on the tents
  have m1 : a + T₁ j * b ≤ ∑ p, T₁ p * W p := by
    by_cases h : i = j
    · subst h
      calc _ = 1 * (a + b) := by simp only [T₁, tent_self]; ring
        _ ≤ T₁ i * W i := by simp only [T₁, tent_self]; linarith [hij rfl]
        _ ≤ _ := single_le_sum (f := fun p => T₁ p * W p) (fun p _ => mul_nonneg (tent_nonneg _ _ _) (hW p)) (mem_univ i)
    · calc _ ≤ T₁ i * W i + T₁ j * W j := by
            have := mul_le_mul_of_nonneg_left hb (tent_nonneg l₁ i j)
            simp only [T₁, tent_self] at this ⊢; linarith
        _ = ∑ p ∈ {i, j}, T₁ p * W p := (sum_pair (f := fun p => T₁ p * W p) h).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => mul_nonneg (tent_nonneg _ _ _) (hW p)
  have m2 : b ≤ ∑ p, T₂ p * W p :=
    calc b ≤ T₂ j * W j := by simp only [T₂, tent_self]; linarith
      _ ≤ _ := single_le_sum (f := fun p => T₂ p * W p) (fun p _ => mul_nonneg (tent_nonneg _ _ _) (hW p)) (mem_univ j)
  -- the quadratic part
  have peak : ∀ (l : ℕ) (hl : 1 ≤ l) (p : ZMod k) (f : ZMod k → ℝ), (∀ r, 0 ≤ f r) →
      ∑ r, f r * mop (tent l p) r ≤ f p * (2 / l - 2 * (1 - cos (ang k))) := fun l hl p f hf => by
    calc _ ≤ ∑ r, f r * (if r = p then 2 / (l : ℝ) - 2 * (1 - cos (ang k)) else 0) :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (tent_mop hl p r) (hf r)
      _ = _ := by simp
  have hSm : ∀ p, mop S p = x₁ * mop T₁ p + x₂ * mop T₂ p := fun p => by simp only [mop, hS]; ring
  have q1 := peak l₁ h1 i T₁ (tent_nonneg _ _)
  have q2 := peak l₂ h2 j T₂ (tent_nonneg _ _)
  have q12 := peak l₂ h2 j T₁ (tent_nonneg _ _)
  have q21 := mop_symm T₂ T₁
  have quad : ∑ p, (A p + S p) * (2 * cos (ang k) * (A p + S p) - (A (p + 1) + S (p + 1)) - (A (p - 1) + S (p - 1))) ≤
      x₁ ^ 2 * (2 / l₁ - 2 * (1 - cos (ang k))) + x₂ ^ 2 * (2 / l₂ - 2 * (1 - cos (ang k))) +
        2 * (x₁ * x₂) * (T₁ j * (2 / l₂)) := by
    have e : ∀ p, (A p + S p) * (2 * cos (ang k) * (A p + S p) - (A (p + 1) + S (p + 1)) - (A (p - 1) + S (p - 1))) =
        (A p + S p) * mop A p + A p * mop S p + S p * mop S p := fun p => by simp only [mop]; ring
    simp only [e, sum_add_distrib]
    have e1 : ∑ p, (A p + S p) * mop A p ≤ 0 :=
      sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hA p) (hS0 p)) (hM p)
    have e2 : ∑ p, A p * mop S p ≤ 0 := by
      rw [mop_symm]; exact sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (hS0 p) (hM p)
    have e3 : ∑ p, S p * mop S p = x₁ ^ 2 * ∑ p, T₁ p * mop T₁ p + x₁ * x₂ * ∑ p, T₁ p * mop T₂ p +
        x₁ * x₂ * ∑ p, T₂ p * mop T₁ p + x₂ ^ 2 * ∑ p, T₂ p * mop T₂ p := by
      simp only [hSm, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by simp only [hS]; ring
    rw [e3, q21]
    have t1 : T₁ i = 1 := tent_self _ _
    have t2 : T₂ j = 1 := tent_self _ _
    rw [t1] at q1; rw [t2] at q2
    have f1 := mul_le_mul_of_nonneg_left q1 (sq_nonneg x₁)
    have f2 := mul_le_mul_of_nonneg_left q2 (sq_nonneg x₂)
    have f3 := mul_le_mul_of_nonneg_left q12 (mul_nonneg hx₁ hx₂)
    have f4 : x₁ * x₂ * (T₁ j * (2 / l₂ - 2 * (1 - cos (ang k)))) ≤ x₁ * x₂ * (T₁ j * (2 / l₂)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (tent_nonneg _ _ _)) (mul_nonneg hx₁ hx₂)
      linarith [cos_le_one (ang k)]
    linarith
  -- the mean
  set v := (∑ p, (A p + S p)) / k with hv
  have hv0 : 0 ≤ v := div_nonneg (sum_nonneg fun p _ => add_nonneg (hA p) (hS0 p)) hk0.le
  set y₁ := x₁ * l₁ / k; set y₂ := x₂ * l₂ / k
  have hv1 : v ≤ b₀ + y₁ + y₂ := by
    rw [hv, div_le_iff₀ hk0]
    have s1 := mul_le_mul_of_nonneg_left (tent_sum h1 i) hx₁
    have s2 := mul_le_mul_of_nonneg_left (tent_sum h2 j) hx₂
    have : ∑ p, (A p + S p) = ∑ p, A p + x₁ * ∑ p, T₁ p + x₂ * ∑ p, T₂ p := by
      simp only [hS, sum_add_distrib, mul_sum]; ring
    rw [this]
    have : (b₀ + y₁ + y₂) * k = k * b₀ + x₁ * l₁ + x₂ * l₂ := by simp only [y₁, y₂]; field_simp
    rw [this]; linarith
  have hv2 : v ^ 2 ≤ b₀ ^ 2 + 2 * b₀ * (y₁ + y₂) + 2 * y₁ ^ 2 + 2 * y₂ ^ 2 :=
    (pow_le_pow_left₀ hv0 hv1 2).trans (by nlinarith [sq_nonneg (y₁ - y₂)])
  have l1 : ∑ p, (A p + S p) * W p = ∑ p, A p * W p + x₁ * ∑ p, T₁ p * W p + x₂ * ∑ p, T₂ p * W p := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun p _ => by simp only [hS]; ring
  rw [l1] at main
  have mix : x₁ * x₂ * (T₁ j * (2 / l₂)) / (2 * sin (ang k)) ≤ x₁ * (T₁ j * b) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ = x₁ * T₁ j * (2 / l₂) * x₂ := by ring
      _ ≤ x₁ * T₁ j * (2 / l₂) * (b * l₂ * sin (ang k)) :=
          mul_le_mul_of_nonneg_left hb2 (mul_nonneg (mul_nonneg hx₁ (tent_nonneg _ _ _)) (by positivity))
      _ = _ := by field_simp
  have quad' := div_le_div_of_nonneg_right quad (show 0 ≤ 2 * sin (ang k) by positivity)
  have e5 : (x₁ ^ 2 * (2 / l₁ - 2 * (1 - cos (ang k))) + x₂ ^ 2 * (2 / l₂ - 2 * (1 - cos (ang k))) +
      2 * (x₁ * x₂) * (T₁ j * (2 / l₂))) / (2 * sin (ang k)) =
      x₁ ^ 2 * ((1 / l₁ - (1 - cos (ang k))) / sin (ang k)) + x₂ ^ 2 * ((1 / l₂ - (1 - cos (ang k))) / sin (ang k)) +
        2 * (x₁ * x₂ * (T₁ j * (2 / l₂)) / (2 * sin (ang k))) := by field_simp
  rw [e5] at quad'
  have m1' := mul_le_mul_of_nonneg_left m1 hx₁
  have m2' := mul_le_mul_of_nonneg_left m2 hx₂
  have p1 := mul_le_mul_of_nonneg_left hv1 hq0
  have p2 := mul_le_mul_of_nonneg_left hv2 htan
  have c1 : cost k y x₁ l₁ = y * y₁ + k * tan (ang k / 2) * y₁ ^ 2 +
    x₁ ^ 2 / 2 * ((1 / l₁ - (1 - cos (ang k))) / sin (ang k)) := by simp only [cost, y₁]; ring
  have c2 : cost k y x₂ l₂ = y * y₂ + k * tan (ang k / 2) * y₂ ^ 2 +
    x₂ ^ 2 / 2 * ((1 / l₂ - (1 - cos (ang k))) / sin (ang k)) := by simp only [cost, y₂]; ring
  rw [c1, c2]
  simp only [y]
  simp only [q] at *
  linarith

end OddHulls.C
