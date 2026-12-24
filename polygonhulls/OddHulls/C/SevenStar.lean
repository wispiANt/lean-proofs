module

public import OddHulls.C.Large
public import OddHulls.C.DataSeven

/-! `k = 7`, `n ≥ 22`, part 1: a sharper price of a group, and the star with moved nodes in numbers. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open EvenHulls (det dot)
open Check (cos_ang_pos)

section
variable {k : ℕ} {κ ν η : ℝ} {p : ℤ}

/-- Change of the price of a group with its mass: at most `ηc` per unit, and convex. -/
theorem corr_grow (hk : 5 ≤ k) (ho : Odd k) (hν : 0 ≤ ν) (hη : 0 ≤ η) {a A : ℝ} (hA : 0 ≤ A) (h : A ≤ a) (i : ℤ) :
    corr (fun z => ν * len z) a (ray k κ i) (η • ray k κ p) ≤ corr (fun z => ν * len z) A (ray k κ i) (η • ray k κ p) + (a - A) * (η * co k) := by
  have lr : ∀ j : ℤ, len (ray k κ j) = 1 := fun j => by rw [ray, len_unit]
  have d : ∀ x : ℝ, 0 ≤ x → |det (x • ray k κ i) (η • ray k κ p)| = x * (η * |sin (((i : ℝ) - p) * ang k)|) := fun x hx => by
    rw [det_smul, abs_mul, abs_det_ray, abs_of_nonneg (mul_nonneg hx hη), mul_assoc]
  have hs : |sin (((i : ℝ) - p) * ang k)| ≤ co k := by exact_mod_cast abs_sin_le_co hk ho (i - p)
  have n : ∀ v : Point, ν * len (a • ray k κ i + v) ≤ ν * len (A • ray k κ i + v) + (a - A) * ν := fun v => by
    have := len_add (A • ray k κ i + v) ((a - A) • ray k κ i)
    rw [len_smul, lr, abs_of_nonneg (by linarith), show A • ray k κ i + v + (a - A) • ray k κ i = a • ray k κ i + v by rw [sub_smul]; abel] at this
    linarith [mul_le_mul_of_nonneg_left this hν]
  have n1 := n (η • ray k κ p); have n2 := n (-(η • ray k κ p))
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at n2
  unfold corr
  beta_reduce
  rw [d a (hA.trans h), d A hA, lr]
  have m := max_le (n1.trans (add_le_add (le_max_left _ (ν * len (A • ray k κ i - η • ray k κ p))) le_rfl))
    (n2.trans (add_le_add (le_max_right (ν * len (A • ray k κ i + η • ray k κ p)) _) le_rfl))
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hη) (by linarith : 0 ≤ a - A)
  linarith

theorem corr_convex (hν : 0 ≤ ν) (hη : 0 ≤ η) {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hA : 0 ≤ A) (i : ℤ) :
    corr (fun z => ν * len z) (θ * A) (ray k κ i) (η • ray k κ p) ≤ θ * corr (fun z => ν * len z) A (ray k κ i) (η • ray k κ p) + (1 - θ) * (ν * η) := by
  have lr : ∀ j : ℤ, len (ray k κ j) = 1 := fun j => by rw [ray, len_unit]
  have d : |det ((θ * A) • ray k κ i) (η • ray k κ p)| = θ * |det (A • ray k κ i) (η • ray k κ p)| := by
    have := det_smul θ 1 (A • ray k κ i) (η • ray k κ p)
    rw [one_smul, mul_one] at this; rw [mul_smul, this, abs_mul, abs_of_nonneg h0]
  have n : ∀ v : Point, len v = η → ν * len ((θ * A) • ray k κ i + v) ≤ θ * (ν * len (A • ray k κ i + v)) + (1 - θ) * (ν * η) := fun v hv => by
    have := len_add (θ • (A • ray k κ i + v)) ((1 - θ) • v)
    rw [len_smul, len_smul, hv, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - θ),
      show θ • (A • ray k κ i + v) + (1 - θ) • v = (θ * A) • ray k κ i + v by rw [sub_smul, one_smul, smul_add, mul_smul]; abel] at this
    linarith [mul_le_mul_of_nonneg_left this hν]
  have lf : len (η • ray k κ p) = η := by rw [len_smul, lr, abs_of_nonneg hη, mul_one]
  have n1 := n _ lf; have n2 := n (-(η • ray k κ p)) (by rw [len_neg, lf])
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at n2
  unfold corr
  beta_reduce
  rw [d, lr]
  have m := max_le (n1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ (ν * len (A • ray k κ i - η • ray k κ p))) h0) le_rfl))
    (n2.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right (ν * len (A • ray k κ i + η • ray k κ p)) _) h0) le_rfl))
  linarith

/-- The price at any mass from the price at one mass `A`, if `y` is large. -/
theorem pays_at (hk : 5 ≤ k) (ho : Odd k) (hν : 0 ≤ ν) (hη : 0 ≤ η) {y a A G : ℝ} (ha : 0 ≤ a) {l : ℕ} (hl : 1 ≤ l) (hA : 0 < A)
    (hA' : η * co k ≤ A * l * sin (ang k)) (hG : ∀ i : ℤ, corr (fun z => ν * len z) A (ray k κ i) (η • ray k κ p) ≤ G)
    (hy : 2 * (A * (η * co k) - (cost k y (η * co k) l - η * co k * (y * l / k))) ≤ G - ν * η + η * co k * (y * l / k))
    (hy' : 0 ≤ A * (η * co k) - (cost k y (η * co k) l - η * co k * (y * l / k))) :
    Pays k κ (fun z => ν * len z) (η • ray k κ p) y a (G - A * (η * co k) + cost k y (η * co k) l) := by
  have hc := co_pos hk; have hs := si_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hx : 0 ≤ η * co k := by positivity
  rcases le_total A a with h | h
  · refine ⟨l, η * co k, hl, hx, hA'.trans (by gcongr), fun i => ?_⟩
    have := corr_grow (κ := κ) (p := p) hk ho hν hη hA.le h i
    linarith [hG i]
  · set θ := a / A with hθ
    have t0 : 0 ≤ θ := by positivity
    have t1 : θ ≤ 1 := by rw [hθ, div_le_one hA]; exact h
    have ea : a = θ * A := by rw [hθ]; field_simp
    refine ⟨l, θ * (η * co k), hl, by positivity, ?_, fun i => ?_⟩
    · calc θ * (η * co k) ≤ θ * (A * l * sin (ang k)) := mul_le_mul_of_nonneg_left hA' t0
        _ = a * l * sin (ang k) := by rw [ea]; ring
    · have h1 := corr_convex (k := k) (κ := κ) (p := p) hν hη t0 t1 hA.le i
      have h2 := mul_le_mul_of_nonneg_left (hG i) t0
      have e : ∀ x : ℝ, cost k y (θ * x) l = θ * (x * (y * l / k)) + θ ^ 2 * (cost k y x l - x * (y * l / k)) := fun x => by unfold cost; ring
      rw [e, ea]
      set F := cost k y (η * co k) l - η * co k * (y * l / k)
      have h3 : 0 ≤ (1 - θ) * (G - ν * η + η * co k * (y * l / k) - (1 + θ) * (A * (η * co k) - F)) :=
        mul_nonneg (by linarith) (by nlinarith only [mul_nonneg (sub_nonneg.2 t1) hy', hy])
      have h4 : cost k y (η * co k) l = F + η * co k * (y * l / k) := by simp only [F]; ring
      rw [h4]
      linarith
end

/-- The constants for `k = 7` in five digits. -/
structure Digits (s c w ν h η α b T e B : ℝ) : Prop where
  s : 22252 / 100000 ≤ s ∧ s ≤ 222522 / 1000000
  c : 974927 / 1000000 ≤ c ∧ c ≤ 974929 / 1000000
  w : 110991 / 100000 ≤ w ∧ w ≤ 110992 / 100000
  ν : 133243 / 100000 ≤ ν ∧ ν ≤ 133245 / 100000
  h : 86398 / 100000 ≤ h ∧ h ≤ 863983 / 1000000
  η : 88619 / 100000 ≤ η ∧ η ≤ 88621 / 100000
  α : 31294 / 100000 ≤ α ∧ α ≤ 31296 / 100000
  b : 8554 / 10000 ≤ b ∧ b ≤ 85543 / 100000
  T : 15976 / 10000 ≤ T ∧ T ≤ 159772 / 100000
  e : 106364 / 100000 ≤ e ∧ e ≤ 106367 / 100000
  B : 107 / 100 ≤ B ∧ B ≤ 107089 / 100000

/-- `h² B` is the quadratic part of the price of a tent of width 1. -/
def cot7 : ℝ := cos (ang 7) / sin (ang 7) / 2 + 7 * tan (ang 7 / 2) / 49

theorem digits : Digits (si 7) (co 7) (2 * rad 7) (nu 7) (eta 7 * co 7) (eta 7) (alpha 7) (nu 7 / ((7 : ℕ) * si 7)) ((7 : ℕ) * tan (ang 7 / 2))
    (si 7 * (1 - si 7) / co 7 + eta 7) cot7 := by
  have hk5 : 5 ≤ 7 := by norm_num
  have hs := si_pos hk5; have hc := co_pos hk5
  have h7 := Check.h7
  have s1 : 22252 / 100000 ≤ si 7 ∧ si 7 ≤ 222522 / 1000000 := by
    have h := h7 2 (by norm_num)
    rw [← Check.si_eq, show Check.H7.getD 2 0 = 222520 by decide +kernel] at h
    push_cast at h; constructor <;> linarith [h.1, h.2]
  have h2 : si 7 ^ 2 + co 7 ^ 2 = 1 := si_co
  have c1 : 974927 / 1000000 ≤ co 7 ∧ co 7 ≤ 974929 / 1000000 := by constructor <;> nlinarith only [h2, s1.1, s1.2, hc]
  have hC : cos (ang 7) = 1 - 2 * si 7 ^ 2 := by
    rw [show ang 7 = 2 * (ang 7 / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
  have s2 : 495151 / 10000000 ≤ si 7 ^ 2 ∧ si 7 ^ 2 ≤ 495161 / 10000000 := by constructor <;> nlinarith only [s1.1, s1.2]
  have hr : 2 * rad 7 = 1 / (1 - 2 * si 7 ^ 2) := by
    rw [← hC]; have := (cos_ang_pos hk5).ne'; unfold rad; field_simp
  have w1 : 110991 / 100000 ≤ 2 * rad 7 ∧ 2 * rad 7 ≤ 110992 / 100000 := by
    rw [hr]; constructor
    · rw [le_div_iff₀ (by linarith [s2.2])]; linarith [s2.1]
    · rw [div_le_iff₀ (by linarith [s2.2])]; linarith [s2.2]
  have ν1 : 133243 / 100000 ≤ nu 7 ∧ nu 7 ≤ 133245 / 100000 := by unfold nu; constructor <;> linarith [w1.1, w1.2, s1.1, s1.2]
  have hη1 : eta 7 * co 7 = 1 - si 7 / 2 - si 7 ^ 2 / 2 := by
    unfold eta leafMass; rw [show ((1 - si 7) / (2 * co 7) + co 7 / 2) * co 7 = (1 - si 7) / 2 + co 7 ^ 2 / 2 by field_simp]; linarith
  have h1 : 86398 / 100000 ≤ eta 7 * co 7 ∧ eta 7 * co 7 ≤ 863983 / 1000000 := by
    rw [hη1]; constructor <;> linarith [s1.1, s1.2, s2.1, s2.2]
  have η1 : 88619 / 100000 ≤ eta 7 ∧ eta 7 ≤ 88621 / 100000 := by constructor <;> nlinarith only [h1.1, h1.2, c1.1, c1.2]
  have hT : ((7 : ℕ) : ℝ) * tan (ang 7 / 2) = 7 * si 7 / co 7 := by rw [tan_eq_sin_div_cos]; push_cast; rw [mul_div_assoc]; rfl
  have T1 : 15976 / 10000 ≤ ((7 : ℕ) : ℝ) * tan (ang 7 / 2) ∧ ((7 : ℕ) : ℝ) * tan (ang 7 / 2) ≤ 159772 / 100000 := by
    rw [hT, le_div_iff₀ hc, div_le_iff₀ hc]; constructor <;> linarith [s1.1, s1.2, c1.1, c1.2]
  refine ⟨s1, c1, w1, ν1, h1, η1, ?_, ?_, T1, ?_, ?_⟩
  · have : alpha 7 = co 7 / (14 * si 7) := by unfold alpha; push_cast; field_simp; norm_num
    rw [this, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; constructor <;> linarith [s1.1, s1.2, c1.1, c1.2]
  · push_cast; rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; constructor <;> linarith [s1.1, s1.2, ν1.1, ν1.2]
  · have t1 : 177451 / 1000000 ≤ si 7 * (1 - si 7) / co 7 ∧ si 7 * (1 - si 7) / co 7 ≤ 17746 / 100000 := by
      rw [le_div_iff₀ hc, div_le_iff₀ hc]; constructor <;> linarith [s1.1, s1.2, c1.1, c1.2, s2.1, s2.2]
    constructor <;> linarith [t1.1, t1.2, η1.1, η1.2]
  · have e1 : cos (ang 7) / sin (ang 7) = (1 - 2 * si 7 ^ 2) / (2 * si 7 * co 7) := by rw [hC, sin_ang]
    have p1 : 216940 / 1000000 ≤ si 7 * co 7 ∧ si 7 * co 7 ≤ 216945 / 1000000 := by
      constructor
      · linarith [mul_le_mul s1.1 c1.1 (by norm_num) hs.le]
      · linarith [mul_le_mul s1.2 c1.2 hc.le (by norm_num)]
    have t1 : 2076 / 1000 ≤ cos (ang 7) / sin (ang 7) ∧ cos (ang 7) / sin (ang 7) ≤ 207656 / 100000 := by
      rw [e1, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> linarith [s2.1, s2.2, p1.1, p1.2]
    push_cast at T1
    unfold cot7; constructor <;> linarith [t1.1, t1.2, T1.1, T1.2]

/-- Price of a group of mass 3: a tangent to the length and Cauchy's inequality, for any direction. -/
theorem price_three {κ : ℝ} (i p : ℤ) : corr (fun z => nu 7 * len z) 3 (ray 7 κ i) (eta 7 • ray 7 κ p) ≤ 3041 / 1000 := by
  have d := digits
  set η := eta 7; set ν := nu 7
  have hη : 0 ≤ η := by linarith [d.η.1]
  have hν : 0 ≤ ν := by linarith [d.ν.1]
  set u := ray 7 κ i; set v := ray 7 κ p
  have lu : u.1 ^ 2 + u.2 ^ 2 = 1 := by simp only [u, ray, unit]; exact cos_sq_add_sin_sq _
  have lv : v.1 ^ 2 + v.2 ^ 2 = 1 := by simp only [v, ray, unit]; exact cos_sq_add_sin_sq _
  set S := |det u v|; set C := |dot u v|
  have SC : S ^ 2 + C ^ 2 = 1 := by
    simp only [S, C, sq_abs, det, dot]
    have : (u.1 * v.2 - u.2 * v.1) ^ 2 + (u.1 * v.1 + u.2 * v.2) ^ 2 = (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
    rw [this, lu, lv, one_mul]
  have tangent : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → len ((3 : ℝ) • u + ε • η • v) ≤ (9 + η ^ 2 + 6 * η * C + (343 / 100) ^ 2) / (686 / 100) := fun ε hε => by
    set L := len ((3 : ℝ) • u + ε • η • v) with hL
    have h1 : L ^ 2 = 9 + η ^ 2 + 6 * η * (ε * dot u v) := by
      rw [hL, len_sq]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot]
      have h2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      linear_combination 9 * lu + ε ^ 2 * η ^ 2 * lv + η ^ 2 * h2
    have h3 := le_abs_sign (x := dot u v) hε
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 6 * η)
    rw [le_div_iff₀ (by norm_num)]
    linarith [sq_nonneg (L - 343 / 100)]
  have m1 := tangent 1 (.inl rfl); have m2 := tangent (-1) (.inr rfl)
  rw [one_smul] at m1
  rw [neg_one_smul, ← sub_eq_add_neg] at m2
  have hd : |det ((3 : ℝ) • u) (η • v)| = 3 * η * S := by rw [det_smul, abs_mul, abs_of_nonneg (by linarith)]
  have hl : len u = 1 := by simp only [u, ray, len_unit]
  unfold corr
  beta_reduce
  rw [hd, hl]
  have m := max_le (mul_le_mul_of_nonneg_left m1 hν) (mul_le_mul_of_nonneg_left m2 hν)
  -- numbers
  have C0 : 0 ≤ C := abs_nonneg _
  have S0 : 0 ≤ S := abs_nonneg _
  have n1 : 3 * η * S ≤ 265863 / 100000 * S := mul_le_mul_of_nonneg_right (by linarith [d.η.2]) S0
  have η2 : η ^ 2 ≤ 78537 / 100000 := by nlinarith only [d.η.2, hη]
  have n2 : ν * ((9 + η ^ 2 + 6 * η * C + (343 / 100) ^ 2) / (686 / 100)) ≤ 133245 / 100000 * ((9 + 78537 / 100000 + 531726 / 100000 * C + (343 / 100) ^ 2) / (686 / 100)) := by
    refine mul_le_mul d.ν.2 ?_ (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right d.η.2 C0
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    linarith
  have c1 := sq_nonneg (265863 / 100000 - 2852 / 1000 * S)
  have c2 := sq_nonneg (10328 / 10000 - 2852 / 1000 * C)
  have ν1 := d.ν.1
  nlinarith only [m, n1, n2, c1, c2, SC, ν1, C0]

/-- Doubled hull area for `k = 7` from the star, with the exact quadratic term. -/
theorem seven_upper {m : ℝ} (hm : 0 ≤ m) {q : ℝ} (hq : q = co 7 * m - (si 7 * (1 - si 7) / co 7 + eta 7)) :
    discConst 7 (si 7 / 2) + alpha 7 * eta 7 ^ 2 + base 7 (nu 7) (nu 7 / ((7 : ℕ) * si 7)) q +
      2 * (3041 / 1000 - 3 * (eta 7 * co 7) + cost 7 (lift 7 (nu 7 / ((7 : ℕ) * si 7)) q) (eta 7 * co 7) 1) ≤
    415 / 100 + 1725 / 1000 * m + alpha 7 * co 7 ^ 2 * m ^ 2 := by
  have d := digits
  have hc : cost 7 (lift 7 (nu 7 / ((7 : ℕ) * si 7)) q) (eta 7 * co 7) 1 =
      eta 7 * co 7 * (q + (7 : ℕ) * tan (ang 7 / 2) * (nu 7 / ((7 : ℕ) * si 7))) / 7 + (eta 7 * co 7) ^ 2 * cot7 := by
    unfold cost lift cot7; push_cast; ring
  have hd : discConst 7 (si 7 / 2) = 7 * (si 7 * co 7) * ((2 * rad 7) ^ 2 + si 7 ^ 2) + 14 * si 7 ^ 2 * (2 * rad 7) := by
    unfold discConst; rw [sin_ang]; push_cast; ring
  rw [hc, hd, base, hq]
  obtain ⟨s1, c1, w1, ν1, h1, η1, α1, b1, T1, e1, B1⟩ := d
  generalize si 7 * (1 - si 7) / co 7 + eta 7 = e at *
  generalize nu 7 / ((7 : ℕ) * si 7) = b at *
  generalize ((7 : ℕ) : ℝ) * tan (ang 7 / 2) = T at *
  generalize eta 7 * co 7 = h at *
  generalize si 7 = s at *; generalize co 7 = c at *; generalize 2 * rad 7 = w at *; generalize nu 7 = ν at *
  generalize eta 7 = η at *; generalize alpha 7 = α at *; generalize cot7 = B at *
  have αe : 33285 / 100000 ≤ α * e := by linarith [mul_le_mul α1.1 e1.1 (by norm_num) (by linarith [α1.1])]
  have αe' : α * e ≤ 3329 / 10000 := by linarith [mul_le_mul α1.2 e1.2 (by linarith [e1.1]) (by norm_num)]
  have lin : c * (ν + b - 2 * (α * e) + 2 * h / 7) ≤ 1725 / 1000 := by
    have := mul_le_mul c1.2 (show ν + b - 2 * (α * e) + 2 * h / 7 ≤ 17691 / 10000 by linarith [ν1.2, b1.2, h1.2]) (by linarith [ν1.1, b1.1, h1.1]) (by norm_num)
    linarith
  have sc : s * c ≤ 216945 / 1000000 := by linarith [mul_le_mul s1.2 c1.2 (by linarith [c1.1]) (by norm_num)]
  have ss : s ^ 2 ≤ 495161 / 10000000 := by nlinarith only [s1.1, s1.2]
  have ww : w ^ 2 ≤ 123193 / 100000 := by nlinarith only [w1.1, w1.2]
  have p1 : 7 * (s * c) * (w ^ 2 + s ^ 2) ≤ 7 * (216945 / 1000000) * (123193 / 100000 + 495161 / 10000000) :=
    mul_le_mul (by linarith) (add_le_add ww ss) (by positivity) (by norm_num)
  have p2 : 14 * s ^ 2 * w ≤ 14 * (495161 / 10000000) * (110992 / 100000) := mul_le_mul (by linarith) w1.2 (by linarith [w1.1]) (by norm_num)
  have p3 : α * η ^ 2 ≤ 31296 / 100000 * (88621 / 100000) ^ 2 :=
    mul_le_mul α1.2 (pow_le_pow_left₀ (by linarith [η1.1]) η1.2 2) (sq_nonneg η) (by norm_num)
  have p4 : 133243 / 100000 * (106364 / 100000) ≤ ν * e := mul_le_mul ν1.1 e1.1 (by norm_num) (by linarith [ν1.1])
  have p5 : α * e * e ≤ 3329 / 10000 * (106367 / 100000) := mul_le_mul αe' e1.2 (by linarith [e1.1]) (by norm_num)
  have p6 : 8554 / 10000 * (106364 / 100000) ≤ b * e := mul_le_mul b1.1 e1.1 (by norm_num) (by linarith [b1.1])
  have Tb : T * b ≤ 159772 / 100000 * (85543 / 100000) := mul_le_mul T1.2 b1.2 (by linarith [b1.1]) (by norm_num)
  have p7 : T * b * b ≤ 159772 / 100000 * (85543 / 100000) * (85543 / 100000) := mul_le_mul Tb b1.2 (by linarith [b1.1]) (by norm_num)
  have p8 : h * (T * b - e) ≤ 863983 / 1000000 * (304 / 1000) := by
    have : T * b - e ≤ 304 / 1000 := by linarith [e1.1]
    nlinarith only [this, h1.1, h1.2]
  have p9 : h ^ 2 * B ≤ (863983 / 1000000) ^ 2 * (107089 / 100000) :=
    mul_le_mul (pow_le_pow_left₀ (by linarith [h1.1]) h1.2 2) B1.2 (by linarith [B1.1]) (by norm_num)
  have linm := mul_le_mul_of_nonneg_right lin hm
  have h2 := h1.1
  norm_num at p1 p2 p3 p4 p5 p6 p7 p8 p9
  linarith

end OddHulls.C
