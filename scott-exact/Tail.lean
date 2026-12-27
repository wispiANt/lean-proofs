module

public import Variance

@[expose] public section

noncomputable section
open Finset TwoColours Function
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

theorem count_grad (b : Bool) (i : I) (x : Cube I) :
    |grad i (fun y => (count r H b y : ℝ)) x| ≤ 2^r * deg H i := by
  unfold grad count deg
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← sum_boole,← mul_sub,
    ← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  by_cases hi : i ∈ e
  · rw [ite_eq_left hi]
    split <;> split <;> norm_num
  · have h (c : Bool) : (∀ j ∈ e, update x i c j = b) ↔ ∀ j ∈ e, x j = b := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp [h,hi]

theorem odd_grad (i : I) (x : Cube I) :
    |grad i (oddPart r H) x| ≤ 2^r * deg H i := by
  have a := abs_le.mp (count_grad r H true i x)
  have b := abs_le.mp (count_grad r H false i x)
  unfold oddPart grad at *
  rw [abs_le]
  constructor <;> linarith

theorem central (t : ℝ) (ht : |t| ≤ 1) :
    common t (fun x => (oddPart r H x - common t (oddPart r H))^8) ≤
      786 * (((2:ℝ)^r)^2 * Dsq H)^4 := by
  let f := fun x => oddPart r H x - common t (oddPart r H)
  have hb (i : I) (x : Cube I) : |grad i f x| ≤ 2^r * deg H i := by
    simpa [grad,f] using odd_grad r H i x
  have hf : expect (fun _ : I => t) f = 0 := by
    unfold f common
    rw [exp_sub,exp_const,sub_self]
  simpa only [mul_pow,← mul_sum,Dsq,common,f] using
    eighth (a := fun _ : I => t) (fun _ => ht) f _ hb hf

lemma growth {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    2*u ≤ (1+u)^n - (1-u)^n := by
  have h₁ : 1+u ≤ (1+u)^n := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 1+u by linarith) (show 1 ≤ n from hn)
  have h₂ : (1-u)^n ≤ 1-u := by
    simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hu') (show 1-u ≤ 1 by linarith)
      (show 1 ≤ n from hn)
  linarith

def mismatch (s : ℝ) (x : Cube I) := sign (oddPart r H x) - s

theorem discrepancy (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (s t : ℝ)
    (hs : s = -1 ∨ s = 1) (hst : 0 ≤ s*t) (ht : |t| ≤ 1)
    (x : Cube I) (hx : mismatch r H s x ≠ 0) :
    H.card * |t| ≤ |oddPart r H x - common t (oddPart r H)| := by
  rw [common_odd r H hu]
  unfold mismatch sign at hx
  rcases hs with rfl|rfl
  · have h : t ≤ 0 := by linarith
    have hv : 0 ≤ oddPart r H x := by
      by_contra! h'
      simp [h'.not_ge] at hx
    rw [abs_of_nonpos h] at ht ⊢
    have hh := growth (show 0 < r by omega) (neg_nonneg.mpr h) ht
    rw [sub_neg_eq_add,← sub_eq_add_neg] at hh
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) H.card)]
  · have h : 0 ≤ t := by linarith
    have hv : oddPart r H x < 0 := by
      by_contra! h'
      simp [h'] at hx
    rw [abs_of_nonneg h] at ht ⊢
    have hh := growth (show 0 < r by omega) h ht
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) H.card)]

def tailConstant : ℝ := 1024 * (1 + 786 * ((2:ℝ)^r)^8)

lemma tailPositive : 0 < tailConstant r := by unfold tailConstant; positivity

theorem tail (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    (s t : ℝ) (hs : s = -1 ∨ s = 1) (hst : 0 ≤ s*t) (ht : |t| ≤ 1) :
    common t (fun x => mismatch r H s x ^ 2) * (width H + |t|)^8 ≤
      tailConstant r * width H ^ 8 := by
  let m : ℝ := H.card
  let d := Real.sqrt (Dsq H)
  let f := fun x => oddPart r H x - common t (oddPart r H)
  have pm : 0 < m := by unfold m; exact_mod_cast card_pos.mpr hm
  have pd : 0 < d := Real.sqrt_pos_of_pos (dpos r H hr hu hm)
  have h (x : Cube I) : (d+m*|t|)^8 * mismatch r H s x ^ 2 ≤
      1024 * (d^8 + f x ^ 8) := by
    by_cases e : mismatch r H s x = 0
    · rw [e]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      positivity
    have hx : m*|t| ≤ |f x| := discrepancy r H hr hu s t hs hst ht x e
    have hb : mismatch r H s x ^ 2 ≤ 4 := by
      unfold mismatch sign
      rcases hs with rfl|rfl <;> split <;> norm_num
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    rcases le_total d |f x| with h'|h'
    · apply le_trans (b := (2*|f x|)^8 * 4)
      · gcongr; linarith
      rw [mul_pow,show |f x|^8 = (f x)^8 from Even.pow_abs (by decide) _]
      linarith [show 0 ≤ d^8 by positivity]
    · apply le_trans (b := (2*d)^8 * 4)
      · gcongr; linarith
      linarith [show 0 ≤ f x ^ 8 by positivity]
  have he := exp_le (a := fun _ : I => t) (fun _ => ht) h
  rw [exp_mul,exp_mul,exp_add,exp_const] at he
  have hc : common t (fun x => f x ^ 8) ≤ 786 * ((2:ℝ)^r)^8 * d^8 := by
    apply (central r H t ht).trans
    have hsq : Dsq H = d^2 := (Real.sq_sqrt (dpos r H hr hu hm).le).symm
    rw [hsq]
    exact le_of_eq (by ring)
  change common t _ * (d/m + |t|)^8 ≤ tailConstant r * (d/m)^8
  rw [show d/m + |t| = (d+m*|t|)/m by field_simp,
    div_pow,div_pow,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold common tailConstant at *
  linarith only [he,hc]

end ExactSplit
