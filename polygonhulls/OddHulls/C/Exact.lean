module

public import OddHulls.C.StarBound

/-! Stars and triangles whose mass lies on few lines, for the weighted norm: exact values, bounded direction by
direction. `RowLe a b d u`: two segments of lengths `a`, `b` at angle `d t` cost at most `u`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
open EvenHulls (det dot)
variable {k : ℕ} {A B : ℝ}

def RowLe (k : ℕ) (A B a b : ℝ) (d : ℤ) (u : ℝ) : Prop := ∀ y : ℤ,
  a * b * |sin (d * ang k)| + wt A B y * (a * |cos (y * (ang k / 2))| + b * |cos (d * ang k + y * (ang k / 2))|) ≤ u

theorem RowLe.mod (hk : 5 ≤ k) {a b u : ℝ} {d d' : ℤ} (h : RowLe k A B a b d u) (hd : (d' - d) % k = 0) :
    RowLe k A B a b d' u := fun y => by
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero hd
  have e : (d' : ℝ) * ang k = d * ang k + n * π := by
    have : (d' : ℝ) = d + k * n := by exact_mod_cast (by linarith : d' = d + k * n)
    rw [this, ← mul_ang hk]; ring
  have := h y
  rw [e, abs_sin_int_mul_pi, show (d : ℝ) * ang k + n * π + y * (ang k / 2) = d * ang k + y * (ang k / 2) + n * π by ring,
    abs_cos_int_mul_pi]
  exact this

theorem wt_congr {y y' : ℤ} (h : y % 2 = 1 ↔ y' % 2 = 1) : wt A B y = wt A B y' := by simp only [wt, h]
theorem wt_neg (y : ℤ) : wt A B (-y) = wt A B y := wt_congr (by omega)
theorem wt_shift (y i : ℤ) : wt A B (2 * i - y) = wt A B y := wt_congr (by omega)

theorem RowLe.neg {a b u : ℝ} {d : ℤ} (h : RowLe k A B a b d u) : RowLe k A B a b (-d) u := fun y => by
  have := h (-y)
  rw [wt_neg] at this; push_cast at this ⊢
  rwa [neg_mul, sin_neg, abs_neg, show -((d : ℝ) * ang k) + y * (ang k / 2) = -(d * ang k + -y * (ang k / 2)) by ring,
    cos_neg, ← cos_neg ((y : ℝ) * (ang k / 2)), ← neg_mul]

theorem RowLe.swap {a b u : ℝ} {d : ℤ} (h : RowLe k A B a b d u) : RowLe k A B b a (-d) u := fun y => by
  have := h (y - 2 * d)
  rw [show wt A B (y - 2 * d) = wt A B y from wt_congr (by omega)] at this; push_cast at this ⊢
  rw [neg_mul, sin_neg, abs_neg, show -((d : ℝ) * ang k) + y * (ang k / 2) = (y - 2 * d) * (ang k / 2) by ring]
  rw [show (d : ℝ) * ang k + (y - 2 * d) * (ang k / 2) = y * (ang k / 2) by ring] at this
  linarith

/-- The same with the first line at `i`. -/
theorem RowLe.turn {a b u : ℝ} {i j : ℤ} (h : RowLe k A B a b (j - i) u) (y : ℤ) :
    a * b * |sin ((j - i : ℤ) * ang k)| + wt A B y * (a * |cos (i * ang k + y * (ang k / 2))| + b * |cos (j * ang k + y * (ang k / 2))|) ≤ u := by
  have := h (y + 2 * i)
  rw [show wt A B (y + 2 * i) = wt A B y from wt_congr (by omega)] at this; push_cast at this ⊢
  rwa [show ((y : ℝ) + 2 * i) * (ang k / 2) = i * ang k + y * (ang k / 2) by ring,
    show ((j : ℝ) - i) * ang k + (i * ang k + y * (ang k / 2)) = j * ang k + y * (ang k / 2) by ring] at this

theorem le_abs_sign {ε x : ℝ} (h : ε = 1 ∨ ε = -1) : ε * x ≤ |x| := by
  rcases h with rfl | rfl
  · rw [one_mul]; exact le_abs_self x
  · rw [neg_one_mul]; exact neg_le_abs x

theorem dot_line (z : ℝ) (i y : ℤ) :
    dot (z • ray k 0 i) (unit (y * (ang k / 2))) ≤ |z| * |cos (((2 * i - y : ℤ) : ℝ) * (ang k / 2))| := by
  rw [dot_smul_left, dot_ray, ← abs_mul]
  refine (le_abs_self _).trans (le_of_eq ?_)
  congr 3; push_cast; ring

/-- Determinant and length of a side, for both signs. -/
theorem side_le (hk : 5 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {i j : ℤ}
    (h : RowLe k A B a b (j - i) u) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    |det (a • ray k 0 i) (b • ray k 0 j)| + wnorm k A B (a • ray k 0 i + ε • b • ray k 0 j) ≤ u := by
  rw [← le_sub_iff_add_le']
  refine wnorm_le hk fun y => ?_
  have h1 := h (2 * i - y)
  have h2 : |det (a • ray k 0 i) (b • ray k 0 j)| = a * b * |sin ((j - i : ℤ) * ang k)| := by
    rw [det_smul, abs_mul, abs_det_ray, abs_of_nonneg (mul_nonneg ha hb), ← abs_neg, ← sin_neg]
    congr 3; push_cast; ring
  have h3 : ((j - i : ℤ) : ℝ) * ang k + ((2 * i - y : ℤ) : ℝ) * (ang k / 2) = ((2 * j - y : ℤ) : ℝ) * (ang k / 2) := by
    push_cast; ring
  rw [wt_shift, h3] at h1
  rw [h2, le_sub_iff_add_le']
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (wt_nonneg hA hB y))) h1
  rw [dot_add_left, smul_smul]
  refine add_le_add ((dot_line a i y).trans (by rw [abs_of_nonneg ha])) ((dot_line (ε * b) j y).trans (le_of_eq ?_))
  rw [abs_mul, abs_of_nonneg hb]
  rcases hε with rfl | rfl <;> simp

theorem corr_le (hk : 5 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) {a u : ℝ} (ha : 0 ≤ a) {i p : ℤ}
    (h : RowLe k A B a 1 (p - i) u) : corr (wnorm k A B) a (ray k 0 i) (ray k 0 p) ≤ u - a * B := by
  have h1 := side_le hk hA hB ha zero_le_one h (.inl rfl)
  have h2 := side_le hk hA hB ha zero_le_one h (.inr rfl)
  rw [one_smul] at h1 h2
  rw [one_smul] at h1
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  rw [corr, wnorm_ray hk hA hB hAB]
  have := max_le (le_sub_iff_add_le'.2 h1) (le_sub_iff_add_le'.2 h2)
  linarith

theorem triangle_le (hk : 5 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) {a b c u₁ u₂ u₃ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {i j l : ℤ} (h1 : RowLe k A B a b (j - i) u₁) (h2 : RowLe k A B b c (l - j) u₂) (h3 : RowLe k A B c a (i - l) u₃) :
    let x := a • ray k 0 i; let y := b • ray k 0 j; let z := c • ray k 0 l
    |det (x - y) (y - z)| + wnorm k A B (x - y) + wnorm k A B (y - z) + wnorm k A B (z - x) ≤ u₁ + u₂ + u₃ := by
  intro x y z
  have e1 := side_le hk hA hB ha hb h1 (.inr rfl)
  have e2 := side_le hk hA hB hb hc h2 (.inr rfl)
  have e3 := side_le hk hA hB hc ha h3 (.inr rfl)
  rw [neg_one_smul, ← sub_eq_add_neg] at e1 e2 e3
  have : det (x - y) (y - z) = det x y + det y z + det z x := by simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  rw [this]
  have := abs_add_three (det x y) (det y z) (det z x)
  linarith

theorem sum_lines_three {k : ℕ} (i j l : Fin k) (a b c : ℝ) (g : Fin k → ℝ) :
    ∑ p, ((if p = i then a else 0) + (if p = j then b else 0) + if p = l then c else 0) * g p =
      a * g i + b * g j + c * g l := by
  simp [add_mul, sum_add_distrib]

/-- A star with whole masses, all of the hub on the lines `i`, `j` or one more unit on a line `l`. -/
theorem Data.exact [NeZero k] (hk : 5 ≤ k) (ho : Odd k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * co k ≤ B) {q extra X : ℝ} {p : ℤ}
    {one : Prop} {W z : Fin k → ℝ} {i j : Fin k} {a b : ℝ}
    (hS : Data k 0 (wnorm k A B) (AddSubgroup.zmultiples 1) q extra (ray k 0 p) one X W z i j a b) {ρ : ℕ} (hρ : ρ ≤ 1)
    (hq : q - a - b = ρ) : ∃ l : ℤ, ∀ C u u' : ℝ,
      (∀ y : ℤ, a * b * |sin ((j.val - i.val : ℤ) * ang k)| +
        ρ * (a * |sin ((l - i.val : ℤ) * ang k)| + b * |sin ((l - j.val : ℤ) * ang k)|) +
        wt A B y * (a * |cos (i.val * ang k + y * (ang k / 2))| + b * |cos (j.val * ang k + y * (ang k / 2))| +
          ρ * |cos (l * ang k + y * (ang k / 2))|) ≤ C) →
      RowLe k A B a 1 (p - i.val) u → RowLe k A B b 1 (p - j.val) u' → X ≤ extra + C + ρ * B + u + u' := by
  classical
  -- the rest of the hub
  set R : Fin k → ℝ := fun l => W l - (if l = i then a else 0) - if l = j then b else 0 with hR
  have hR0 : ∀ l, 0 ≤ R l := fun l => by
    simp only [hR]
    by_cases h1 : l = i <;> by_cases h2 : l = j
    · subst h1; subst h2; simp only [ite_true]; linarith [hS.hij rfl]
    · subst h1; rw [ite_eq_left rfl, ite_eq_right h2]; linarith [hS.ha]
    · subst h2; rw [ite_eq_left rfl, ite_eq_right h1]; linarith [hS.hb]
    · rw [ite_eq_right h1, ite_eq_right h2]; linarith [hS.nonneg l]
  have hRs : ∑ l, R l = ρ := by simp [hR, sum_sub_distrib, hS.sum, hq]
  have hRint : ∀ l, ∃ n : ℕ, R l = n := fun l => by
    obtain ⟨⟨mW, ma, mb⟩⟩ := hS
    have : R l ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      refine sub_mem (sub_mem (mW l) ?_) ?_ <;> split_ifs <;> first | assumption | exact zero_mem _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have h0 := hR0 l
    rw [← hn, zsmul_one] at h0 ⊢
    exact ⟨n.toNat, by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm⟩
  obtain ⟨l, hl⟩ : ∃ l, ∀ p, R p = if p = l then (ρ : ℝ) else 0 := by
    choose n hn using hRint
    have hns : ∑ l, n l = ρ := by simp only [hn] at hRs; exact_mod_cast hRs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hρ with h | h
    · refine ⟨i, fun p => ?_⟩
      rw [h] at hns ⊢
      rw [hn, (sum_eq_zero_iff.1 hns) p (mem_univ p)]; simp
    · rw [h] at hns ⊢
      obtain ⟨l, hl⟩ : ∃ l, n l ≠ 0 := by
        by_contra! hc; simp [hc] at hns
      refine ⟨l, fun p => ?_⟩
      have h1 := add_sum_erase univ n (mem_univ l)
      have h2 : ∑ p ∈ univ.erase l, n p = 0 := by omega
      by_cases hp : p = l
      · subst hp; rw [hn, ite_eq_left rfl]
        have : n p = 1 := by omega
        rw [this]
      · rw [hn, ite_eq_right hp, (sum_eq_zero_iff.1 h2) p (mem_erase.2 ⟨hp, mem_univ p⟩)]; simp
  have hW : ∀ p, W p = (if p = i then a else 0) + (if p = j then b else 0) + if p = l then (ρ : ℝ) else 0 := fun p => by
    rw [← hl p]; simp only [hR]; ring
  refine ⟨l.val, fun C u u' hC hu hu' => hS.le.trans ?_⟩
  have H := hub_wnorm (k := k) hk ho hA hB hAB
  rw [hS.rays H]
  have c1 := corr_le hk hA hB hAB hS.a0 hu
  have c2 := corr_le hk hA hB hAB hS.b0 hu'
  have K : ∀ (x y : Fin k), |sin (((x.val : ℝ) - y.val) * ang k)| = |sin (((y.val - x.val : ℤ) : ℝ) * ang k)| := fun x y => by
    rw [← abs_neg, ← sin_neg]; congr 2; push_cast; ring
  have e1 : (∑ x, ∑ y, W x * W y * |sin (((x.val : ℝ) - y.val) * ang k)|) / 2 =
      a * b * |sin ((j.val - i.val : ℤ) * ang k)| +
        ρ * (a * |sin ((l.val - i.val : ℤ) * ang k)| + b * |sin ((l.val - j.val : ℤ) * ang k)|) := by
    have s : ∀ x : Fin k, ∑ y, W x * W y * |sin (((x.val : ℝ) - y.val) * ang k)| =
        W x * (a * |sin (((x.val : ℝ) - i.val) * ang k)| + b * |sin (((x.val : ℝ) - j.val) * ang k)| +
          ρ * |sin (((x.val : ℝ) - l.val) * ang k)|) := fun x => by
      rw [← sum_lines_three i j l a b (ρ : ℝ) fun y : Fin k => |sin (((x.val : ℝ) - y.val) * ang k)|, mul_sum]
      exact sum_congr rfl fun y _ => by rw [hW y]; ring
    simp only [s]
    have := sum_lines_three i j l a b (ρ : ℝ) fun x => a * |sin (((x.val : ℝ) - i.val) * ang k)| +
      b * |sin (((x.val : ℝ) - j.val) * ang k)| + ρ * |sin (((x.val : ℝ) - l.val) * ang k)|
    simp only [← hW] at this
    rw [this, K i j, K i l, K j l]
    simp only [sub_self, zero_mul, sin_zero, abs_zero]
    push_cast; ring
  have e2 : wnorm k A B (∑ p, z p • ray k 0 p.val) ≤ C - (a * b * |sin ((j.val - i.val : ℤ) * ang k)| +
        ρ * (a * |sin ((l.val - i.val : ℤ) * ang k)| + b * |sin ((l.val - j.val : ℤ) * ang k)|)) := by
    refine wnorm_le hk fun y => ?_
    have h1 := hC (-y)
    rw [wt_neg] at h1
    rw [le_sub_iff_add_le']
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (wt_nonneg hA hB y))) h1
    rw [dot_sum]
    have h2 := sum_lines_three i j l a b (ρ : ℝ) fun x => |cos ((x.val : ℝ) * ang k + ((-y : ℤ) : ℝ) * (ang k / 2))|
    simp only [← hW] at h2
    refine le_trans (sum_le_sum fun p _ => ?_) (le_of_eq h2)
    have h3 := dot_ray (k := k) 0 p.val (y * (ang k / 2))
    rw [h3, show (((p.val : ℤ) : ℝ) * ang k + (0 * ang k - y * (ang k / 2))) =
      (p.val : ℝ) * ang k + ((-y : ℤ) : ℝ) * (ang k / 2) by push_cast; ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS.abs p) (abs_nonneg _)
  rw [e1]
  have : B * q = B * a + B * b + ρ * B := by linear_combination B * hq
  linarith

end OddHulls.C
