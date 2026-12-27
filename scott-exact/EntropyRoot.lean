module

public import Entropy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Real Set
noncomputable section
namespace TwoColours.Entropy

lemma exists_root {F : ℝ} (hf : 0 ≤ F) : ∃ L : ℝ, 1 ≤ L ∧ L-1-log L = F := by
  let y := 2*(F+1)
  have hy : 1 ≤ y := by unfold y; linarith
  have h0 := zero_lt_one.trans_le hy
  have hc : ContinuousOn (fun x : ℝ => x-1-log x) (Icc 1 y) :=
    (continuousOn_id.sub continuousOn_const).sub
      (continuousOn_id.log (fun x hx => (zero_lt_one.trans_le hx.1).ne'))
  have hm := log_le_sub_one_of_pos (show 0 < y/2 by positivity)
  rw [log_div h0.ne' (by norm_num)] at hm
  have hb : F ≤ y-1-log y := by unfold y at *; linarith [log_two_lt_d9]
  obtain ⟨L,hL,he⟩ := intermediate_value_Icc hy hc
    (show F ∈ Icc (1-1-log 1) (y-1-log y) from ⟨by simpa using hf,hb⟩)
  exact ⟨L,hL.1,he⟩

def root (F : ℝ) := (exists_root (le_max_left 0 F)).choose

lemma root_spec {F : ℝ} (hf : 0 ≤ F) : 1 ≤ root F ∧ root F-1-log (root F) = F := by
  have h := (exists_root (le_max_left 0 F)).choose_spec
  exact ⟨h.1,h.2.trans (max_eq_right hf)⟩

lemma minima {f : ℝ → ℝ} {a : ℝ} (ha : a ∈ Icc (1:ℝ) 3)
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (2*(x-a)*(x-3)/x) x)
    (h1 : 0 ≤ f 1) (h3 : 0 ≤ f 3) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ f x := by
  have mc {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) (hf : ∀ t ∈ Icc u v, 0 ≤ (t-a)*(t-3)) :
      f u ≤ f v := by
    have h (t) (ht : t ∈ Icc u v) := hd t (hu.trans ht.1)
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      ?_ (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
    intro t ht
    have ht' := interior_subset ht
    rw [(h t ht').deriv,mul_assoc]
    exact div_nonneg (mul_nonneg (by norm_num) (hf t ht')) ((zero_le_one.trans hu).trans ht'.1)
  rcases le_total x a with h|h
  · exact h1.trans (mc le_rfl hx (fun t ht => mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (ht.2.trans h)) (sub_nonpos.mpr ((ht.2.trans h).trans ha.2))))
  rcases le_total 3 x with h'|h'
  · exact h3.trans (mc (by norm_num) h' (fun t ht => mul_nonneg
      (sub_nonneg.mpr (ha.2.trans ht.1)) (sub_nonneg.mpr ht.1)))
  have he (t) (ht : t ∈ Icc x 3) := hd t (hx.trans ht.1)
  refine h3.trans (antitoneOn_of_deriv_nonpos (convex_Icc x 3)
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    ?_ (left_mem_Icc.mpr h') (right_mem_Icc.mpr h') h')
  intro t ht
  have ht' := interior_subset ht
  rw [(he t ht').deriv]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (h.trans ht'.1))) (sub_nonpos.mpr ht'.2))
    ((zero_le_one.trans hx).trans ht'.1)

theorem sharp {F : ℝ} (hf : 0 ≤ F) : 1/4 + √(33*F/4) ≤ root F := by
  obtain ⟨h1,he⟩ := root_spec hf
  rw [add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff]
  refine ⟨by linarith,?_⟩
  conv_lhs => rw [← he]
  apply sub_nonneg.mp
  apply minima (f := fun x => (x-1/4)^2 - 33*(x-1-log x)/4)
    (a := 11/8) (by constructor <;> norm_num) _ _ _ h1
  · intro x hx
    have h := zero_lt_one.trans_le hx
    have hi := hasDerivAt_id' x
    refine ((((hi.sub_const (1/4)).pow 2).sub
      ((((hi.sub_const 1).sub (hasDerivAt_log h.ne')).const_mul 33).div_const 4))).congr_deriv ?_
    norm_num
    field_simp
    ring
  · norm_num
  · linarith [log_three_gt_d9]


theorem coarse {F : ℝ} (hf : 0 ≤ F) : 3 * √F ≤ root F := by
  obtain ⟨h1,he⟩ := root_spec hf
  have h : 0 ≤ (root F)^2-9*(root F-1-log (root F)) := by
    apply minima (f := fun x => x^2 - 9*(x-1-log x))
      (a := 3/2) (by constructor <;> norm_num) _ _ _ h1
    · intro x hx
      have h := zero_lt_one.trans_le hx
      have hi := hasDerivAt_id' x
      refine ((hi.pow 2).sub (((hi.sub_const 1).sub (hasDerivAt_log h.ne')).const_mul 9)).congr_deriv ?_
      norm_num
      field_simp
      ring
    · norm_num
    · linarith [log_three_gt_d9]
  rw [he] at h
  nlinarith [Real.sq_sqrt hf]

def scale (n : ℕ) (p : ℝ) := n * max 1 (p/(1-p))
def rate (n : ℕ) (p τ : ℝ) := τ * scale n p / root (scale n p * (1-τ))

theorem rate_ceiling {n : ℕ} (hn : 0 < n) {p τ : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (ht : τ ∈ Ioc (0:ℝ) 1) :
    Ceiling n (p/(1-p)) (1-τ) (rate n p τ / τ) := by
  have hr := div_pos hp.1 (sub_pos.mpr hp.2)
  have hf := sub_nonneg.mpr ht.2
  have h1 : (n:ℝ) ≤ scale n p :=
    le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have h2 : n * (p/(1-p)) ≤ scale n p :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨hl,he⟩ := root_spec (mul_nonneg ((Nat.cast_nonneg n).trans h1) hf)
  rw [rate,mul_div_assoc,mul_div_cancel_left₀ _ ht.1.ne']
  exact ceiling hn hr hf h1 h2 hl he.le

end TwoColours.Entropy
