module

public import FixedProof.Ma.Models
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 2.1 and (2.4): the sizes of the models first increase and then decrease. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- the ratio of two binomial coefficients in one row -/
def rt (q e u : ℕ) : ℚ := ∏ a ∈ range u, ((e - a : ℕ) : ℚ) / ((q - e + a + 1 : ℕ) : ℚ)

theorem rt_nonneg (q e u : ℕ) : 0 ≤ rt q e u := prod_nonneg fun _ _ => by positivity

theorem rt_eq {q e : ℕ} (h : e ≤ q) (u : ℕ) :
    ((if u ≤ e then q.choose (e - u) else 0 : ℕ) : ℚ) = (q.choose e : ℚ) * rt q e u := by
  induction u with
  | zero => simp [rt]
  | succ u ih =>
    rw [rt, prod_range_succ, ← rt, ← mul_assoc, ← ih]
    by_cases h1 : u + 1 ≤ e
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      have h2 := Nat.choose_succ_right_eq q (e - (u + 1))
      rw [show e - (u + 1) + 1 = e - u by omega, show q - (e - (u + 1)) = q - e + u + 1 by omega] at h2
      have h3 : ((q.choose (e - u) : ℕ) : ℚ) * ((e - u : ℕ) : ℚ) = (q.choose (e - (u + 1)) : ℕ) * ((q - e + u + 1 : ℕ) : ℚ) := by
        exact_mod_cast h2
      rw [← mul_div_assoc, h3]
      have : ((q - e + u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    · rw [ite_eq_right h1, show e - u = 0 by omega]; simp

theorem rt_mono {q e q' e' u : ℕ} (h : ∀ a < u, (e - a) * (q' - e' + a + 1) ≤ (e' - a) * (q - e + a + 1)) :
    rt q e u ≤ rt q' e' u := by
  refine prod_le_prod₀ (fun _ _ => by positivity) fun a ha => ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h a (mem_range.mp ha)

theorem wt_pos_iff {a : ℕ} : 0 < wt n d m a ↔ a ≤ d ∧ d - a ≤ n - m := by
  unfold wt; split_ifs with h
  · rw [Nat.pos_iff_ne_zero, Nat.choose_ne_zero_iff]; tauto
  · exact iff_of_false (lt_irrefl 0) fun h' => h h'.1

/-- basic size facts at an index -/
theorem Par.arith (h : Par r t n d) (hm : t + r * s ≤ n) : s < d := by
  have h1 := h.hnd; have := h.ht
  by_contra hd
  have := Nat.mul_le_mul_left r (not_lt.mp hd)
  omega

theorem choose_mono_half {q a c : ℕ} (hac : a ≤ c) (hc : 2 * c ≤ q) : q.choose a ≤ q.choose c := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc' ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_mid {q a c : ℕ} (hac : a ≤ c) (hc : c + a ≤ q) : q.choose a ≤ q.choose c := by
  by_cases h : 2 * c ≤ q
  · exact choose_mono_half hac h
  · rw [← Nat.choose_symm (show c ≤ q by omega)]; exact choose_mono_half (by omega) (by omega)

/-- Ma, after (2.2): `w_{s+u} ≥ w_s` for `u = 1`, and for `u ≤ r - 1` if `s ≥ 2`. -/
theorem Par.wt_le (h : Par r t n d) (hm : t + r * s ≤ n) {u : ℕ} (hu : 1 ≤ u) (hu' : u ≤ 1 + (r - 2) * (s - 1)) (hs : 1 ≤ s) :
    wt n d (t + r * s) s ≤ wt n d (t + r * s) (s + u) := by
  have h1 := h.arith hm; have h2 := h.h2; have h3 := h.hr
  by_cases hf : 0 < wt n d (t + r * s) s
  swap
  · omega
  obtain ⟨f1, f2⟩ := wt_pos_iff.mp hf
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 2 := ⟨r - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hu'
  have e1 : (c + 2) * (s + 1) = c * s + c + 2 * s + 2 := by ring
  rw [e1] at hm f2
  have key : n - (t + (c * s + c + 2 * s + 2)) + u ≤ 2 * (d - (s + 1)) := by omega
  unfold wt
  rw [ite_eq_left f1, ite_eq_left (by omega), e1, ← Nat.choose_symm f2]
  exact choose_mid (by omega) (by omega)

/-- the gain in the step to `s` -/
def gain (r t n d s : ℕ) : ℕ := wt n d (t + r * s) s * (t + r * (s - 1)).choose s
abbrev lossAt (r t n d s : ℕ) : ℕ := loss r (t + r * (s - 1)) (wt n d (t + r * s)) s

/-- Ma's `γ`, by ratios -/
def gam (r t n d s : ℕ) : ℚ := ∑ j ∈ Icc 1 (r - 1), ∑ l ∈ Icc (j + 1) r,
  r.choose l * rt (n - (t + r * s)) (d - s) (l - j) * rt (t + r * (s - 1)) s j

theorem Par.le_p (h : Par r t n d) (hs : 1 ≤ s) : s ≤ t + r * (s - 1) := by
  have := h.ht
  have := Nat.le_mul_of_pos_left (s - 1) (show 0 < r by have := h.hr; omega)
  omega

theorem Par.loss_gam (h : Par r t n d) (hs : 1 ≤ s) (hf : 0 < wt n d (t + r * s) s) :
    ((lossAt r t n d s : ℕ) : ℚ) = (gain r t n d s : ℕ) * gam r t n d s := by
  obtain ⟨f1, f2⟩ := wt_pos_iff.mp hf
  rw [lossAt, loss_eq, Nat.cast_sum, gam, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_mul, rt_eq (h.le_p hs) j, cc, Nat.cast_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_Icc.mp hl
  have h1 : ((wt n d (t + r * s) (s + l - j) : ℕ) : ℚ) = (wt n d (t + r * s) s : ℕ) * rt (n - (t + r * s)) (d - s) (l - j) := by
    rw [wt, wt, ite_eq_left f1, ← rt_eq f2 (l - j)]
    by_cases h2 : s + l - j ≤ d
    · rw [ite_eq_left h2, ite_eq_left (by omega), show d - (s + l - j) = d - s - (l - j) by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  rw [Nat.cast_mul, h1, gain, Nat.cast_mul]; ring

/-- the numerical fact behind monotonicity in Lemma 2.1 -/
theorem Par.num (h : Par r t n d) (hf : t + r * (s + 1) ≤ n) (hf2 : d - (s + 1) ≤ n - (t + r * (s + 1))) (hs : 1 ≤ s) :
    r - 1 ≤ d - (s + 1) ∧ n - (t + r * (s + 1)) = n - (t + r * s) - r ∧ s + 1 ≤ d ∧
    ∀ a ≤ r - 2, n - (t + r * s) - (d - s) + a + 1 ≤ (r - 1) * (d - s - a) := by
  have h1 := h.arith hf; have h2 := h.h2; have h3 := h.hr
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 2 := ⟨r - 2, by omega⟩
  have e1 : (b + 2) * (s + 1) = (b + 2) * s + b + 2 := by ring
  have e2 : (b + 2) * s = b * s + 2 * s := by ring
  have bs : b ≤ b * s := Nat.le_mul_of_pos_right _ (by omega)
  have hd1 : b + 1 ≤ d - (s + 1) := by omega
  refine ⟨by omega, by omega, by omega, fun a ha => ?_⟩
  simp only [show b + 2 - 1 = b + 1 by omega, show b + 2 - 2 = b by omega] at ha ⊢
  obtain ⟨g, rfl⟩ : ∃ g, d = s + 1 + b + 1 + g := ⟨d - (s + 1 + b + 1), by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', b = a + a' := ⟨b - a, by omega⟩
  rw [show s + 1 + (a + a') + 1 + g - s - a = a' + 2 + g by omega]
  have hb : 1 ≤ a + a' := by omega
  have e3 : (a + a' + 1) * (a' + 2 + g) = (a + a') * a' + (a + a') * g + 2 * (a + a') + a' + 2 + g := by ring
  have e4 := Nat.le_mul_of_pos_left g hb
  rw [e1, e2] at hf hf2
  have h22 : n + 3 ≤ 2 * (s + 1 + (a + a') + 1 + g) + t + (a + a' + 2) := h2
  have e6 := Nat.le_mul_of_pos_left s hb
  omega

theorem Par.gam_lt (h : Par r t n d) (ht : r ≤ t) (hm : t + r * (s + 1) ≤ n) (hs : 1 ≤ s)
    (hf : 0 < wt n d (t + r * (s + 1)) (s + 1)) : gam r t n d s < gam r t n d (s + 1) := by
  obtain ⟨f1, f2⟩ := wt_pos_iff.mp hf
  obtain ⟨n1, n2, n3, n4⟩ := h.num hm f2 hs
  have h3 := h.hr
  have r1 : ∀ u ≤ r - 1, rt (n - (t + r * s)) (d - s) u ≤ rt (n - (t + r * (s + 1))) (d - (s + 1)) u := by
    intro u hu
    refine rt_mono fun a ha => ?_
    have h4 := n4 a (by omega)
    obtain ⟨x, hx⟩ : ∃ x, d - (s + 1) - a = x := ⟨_, rfl⟩
    have hx1 : d - s - a = x + 1 := by omega
    obtain ⟨y, hy⟩ : ∃ y, n - (t + r * (s + 1)) - (d - (s + 1)) + a + 1 = y := ⟨_, rfl⟩
    have hy1 : n - (t + r * s) - (d - s) + a + 1 = y + (r - 1) := by omega
    rw [hx, hx1, hy, hy1]; rw [hx1, hy1] at h4
    nlinarith
  have e0 : t + r * (s + 1 - 1) = t + r * (s - 1) + r := by
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have p1 := h.le_p hs
  have p2 := h.le_p (show 1 ≤ s + 1 by omega)
  have aux : ∀ a < s + 1, (s - a) * (t + r * (s + 1 - 1) - (s + 1) + a + 1) < (s + 1 - a) * (t + r * (s - 1) - s + a + 1) := by
    intro a ha
    obtain ⟨x, rfl⟩ : ∃ x, s = a + x := ⟨s - a, by omega⟩
    rw [e0, show a + x - a = x by omega, show a + x + 1 - a = x + 1 by omega]
    obtain ⟨y, hy⟩ : ∃ y, t + r * (a + x - 1) - (a + x) + a + 1 = y := ⟨_, rfl⟩
    rw [show t + r * (a + x - 1) + r - (a + x + 1) + a + 1 = y + (r - 1) by omega, hy]
    have : x * (r - 1) < y := by
      obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      obtain ⟨z, hz⟩ : ∃ z, a + x = z + 1 := ⟨a + x - 1, by omega⟩
      rw [hz, Nat.add_sub_cancel] at hy
      have e1 : (b + 1) * z = b * z + z := by ring
      have e2 : x * b ≤ (z + 1) * b := Nat.mul_le_mul_right _ (by omega)
      have e3 : (z + 1) * b = b * z + b := by ring
      omega
    nlinarith
  have r2 : ∀ u, rt (t + r * (s - 1)) s u ≤ rt (t + r * (s + 1 - 1)) (s + 1) u := by
    intro u
    refine rt_mono fun a _ => ?_
    by_cases ha : a < s + 1
    · exact (aux a ha).le
    · rw [show s - a = 0 by omega, zero_mul]; exact Nat.zero_le _
  have r3 : rt (t + r * (s - 1)) s 1 < rt (t + r * (s + 1 - 1)) (s + 1) 1 := by
    simp only [rt, prod_range_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast aux 0 (by omega)
  have r4 : 0 < rt (n - (t + r * (s + 1))) (d - (s + 1)) 1 := by
    simp only [rt, prod_range_one]
    exact div_pos (by exact_mod_cast (show 0 < d - (s + 1) - 0 by omega)) (by positivity)
  have term : ∀ j ∈ Icc 1 (r - 1), ∀ l ∈ Icc (j + 1) r,
      r.choose l * rt (n - (t + r * s)) (d - s) (l - j) * rt (t + r * (s - 1)) s j ≤
      r.choose l * rt (n - (t + r * (s + 1))) (d - (s + 1)) (l - j) * rt (t + r * (s + 1 - 1)) (s + 1) j := by
    intro j hj l hl
    simp only [mem_Icc] at hj hl
    have := rt_nonneg (n - (t + r * (s + 1))) (d - (s + 1)) (l - j)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (r1 _ (by omega)) (by positivity)) (r2 j) (rt_nonneg _ _ _) (by positivity)
  refine sum_lt_sum (fun j hj => sum_le_sum (term j hj)) ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  refine sum_lt_sum (term 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)) ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h5 : (0 : ℚ) < r.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have h6 := r1 1 (by omega)
  have h7 := rt_nonneg (t + r * (s - 1)) s 1
  simp only [show 2 - 1 = 1 from rfl]
  calc _ ≤ (r.choose 2 : ℚ) * rt (n - (t + r * (s + 1))) (d - (s + 1)) 1 * rt (t + r * (s - 1)) s 1 := by
        gcongr
    _ < _ := by gcongr

end Ma
