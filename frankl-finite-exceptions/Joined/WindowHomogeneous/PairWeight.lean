module

public import Mathlib.Analysis.Complex.Exponential
public import Joined.WindowHomogeneous.PairMove

@[expose] public section

/-! Change of the weight `∏(1+c(v_i-v_j))` and of the score under the exchange. -/

namespace WindowHomogeneous

open Finset
open scoped BigOperators

variable {Q L : Type*}

/-- `∏_{i<n}(1+c(v(p(α i))-v(p(β i))))`, the weight of the first `n` pairs. -/
def pairWeight (v : L → ℝ) (α β : ℕ → Q) (c : ℝ) (n : ℕ) (p : Q ≃ L) : ℝ :=
  ∏ i ∈ range n, (1+c*(v (p (α i))-v (p (β i))))

def rowScore (v : L → ℝ) (S : Finset Q) (p : Q ≃ L) : ℝ := ∑ t ∈ S, v (p t)

section
variable {v : L → ℝ} {α β : ℕ → Q} {c τ : ℝ} {n : ℕ}

theorem factor_bounds (hv : ∀ x, |v x| ≤ τ) (hc : 8*(|c| *τ) ≤ 1) (x y : L) :
    3/4 ≤ 1+c*(v x-v y) ∧ 1+c*(v x-v y) ≤ 5/4 := by
  have h : |c*(v x-v y)| ≤ 1/4 := by
    rw [abs_mul]
    have : |v x-v y| ≤ 2*τ := (abs_sub _ _).trans (by linarith [hv x,hv y])
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg c)]
  have := abs_le.mp h
  constructor <;> linarith

theorem pairWeight_pos (hv : ∀ x, |v x| ≤ τ) (hc : 8*(|c| *τ) ≤ 1) (p : Q ≃ L) :
    0 < pairWeight v α β c n p :=
  prod_pos fun i _ => by linarith [(factor_bounds hv hc (p (α i)) (p (β i))).1]
end

variable [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]

/-- The positions other than `e₁`, `e₂` that `weight` and `score` read. -/
structure Marked (S : Finset Q) (α β : ℕ → Q) (n : ℕ) (e₁ e₂ : Q) : Prop where
  injα : Set.InjOn α (range n : Set ℕ)
  injβ : Set.InjOn β (range n : Set ℕ)
  α₁ : ∀ i < n, α i ≠ e₁ ∧ α i ≠ e₂
  β₁ : ∀ i < n, β i ≠ e₁ ∧ β i ≠ e₂
  S₁ : ∀ t ∈ S, t ≠ e₁ ∧ t ≠ e₂

/-- Touched positions of the two pair lists. -/
def pairTouch (α β : ℕ → Q) (n : ℕ) (e₁ e₂ : Q) (p p' : Q ≃ L) : ℝ :=
  ∑ i ∈ range n, (touch e₁ e₂ p p' (α i)+touch e₁ e₂ p p' (β i))

def scoreTouch (S : Finset Q) (e₁ e₂ : Q) (p p' : Q ≃ L) : ℝ := ∑ t ∈ S, touch e₁ e₂ p p' t

variable {S : Finset Q} {α β : ℕ → Q} {n : ℕ} {e₁ e₂ : Q} {v : L → ℝ} {c τ : ℝ}

theorem pairTouch_nonneg (p p' : Q ≃ L) : 0 ≤ pairTouch α β n e₁ e₂ p p' :=
  sum_nonneg fun _ _ => add_nonneg (touch_nonneg _ _ _) (touch_nonneg _ _ _)

theorem scoreTouch_nonneg (p p' : Q ≃ L) : 0 ≤ scoreTouch S e₁ e₂ p p' :=
  sum_nonneg fun _ _ => touch_nonneg _ _ _

theorem pairTouch_eq (h : Marked S α β n e₁ e₂) (p p' : Q ≃ L) :
    pairTouch α β n e₁ e₂ p p' = scoreTouch ((range n).image α) e₁ e₂ p p'+
      scoreTouch ((range n).image β) e₁ e₂ p p' := by
  unfold pairTouch scoreTouch
  rw [sum_add_distrib,sum_image h.injα,sum_image h.injβ]

theorem pairTouch_le (h : Marked S α β n e₁ e₂) (p p' : Q ≃ L) :
    pairTouch α β n e₁ e₂ p p' ≤ 4 := by
  rw [pairTouch_eq h]
  unfold scoreTouch
  linarith [sum_touch_le (e₁ := e₁) (e₂ := e₂) p p' ((range n).image α),
    sum_touch_le (e₁ := e₁) (e₂ := e₂) p p' ((range n).image β)]

theorem rowScore_move (h : Marked S α β n e₁ e₂) (hv : ∀ x, |v x| ≤ τ) (p p' : Q ≃ L) :
    |rowScore v S (p.trans (move e₁ e₂ p p'))-rowScore v S p| ≤
      2*τ*scoreTouch S e₁ e₂ p p' := by
  unfold rowScore scoreTouch
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht =>
    move_score v hv p p' (h.S₁ t ht).1 (h.S₁ t ht).2)

theorem pairWeight_move_le (h : Marked S α β n e₁ e₂) (hv : ∀ x, |v x| ≤ τ)
    (hc : 8*(|c| *τ) ≤ 1) (p p' : Q ≃ L) :
    pairWeight v α β c n (p.trans (move e₁ e₂ p p')) ≤
        Real.exp (4*(|c| *τ)*pairTouch α β n e₁ e₂ p p')*pairWeight v α β c n p ∧
      pairWeight v α β c n p ≤ Real.exp (4*(|c| *τ)*pairTouch α β n e₁ e₂ p p')*
        pairWeight v α β c n (p.trans (move e₁ e₂ p p')) := by
  have hr : 0 ≤ |c| *τ := mul_nonneg (abs_nonneg _)
    ((abs_nonneg _).trans (hv (p e₁)))
  have key (a b w : ℝ) (hw : 0 ≤ w) (ha : 3/4 ≤ a) (hab : |b-a| ≤ 2*(|c| *τ)*w) :
      b ≤ Real.exp (4*(|c| *τ)*w)*a := by
    have h₁ := Real.add_one_le_exp (4*(|c| *τ)*w)
    have h₂ := (abs_le.mp hab).2
    nlinarith [mul_nonneg hr hw]
  have hd (i : ℕ) (hi : i ∈ range n) :
      |(1+c*(v (move e₁ e₂ p p' (p (α i)))-v (move e₁ e₂ p p' (p (β i)))))-
        (1+c*(v (p (α i))-v (p (β i))))| ≤
      2*(|c| *τ)*(touch e₁ e₂ p p' (α i)+touch e₁ e₂ p p' (β i)) := by
    have hi := mem_range.mp hi
    have h₁ := move_score v hv p p' (h.α₁ i hi).1 (h.α₁ i hi).2
    have h₂ := move_score v hv p p' (h.β₁ i hi).1 (h.β₁ i hi).2
    have he : (1+c*(v (move e₁ e₂ p p' (p (α i)))-v (move e₁ e₂ p p' (p (β i)))))-
        (1+c*(v (p (α i))-v (p (β i)))) = c*((v (move e₁ e₂ p p' (p (α i)))-v (p (α i)))-
          (v (move e₁ e₂ p p' (p (β i)))-v (p (β i)))) := by ring
    rw [he,abs_mul]
    calc _ ≤ |c| *(2*τ*touch e₁ e₂ p p' (α i)+2*τ*touch e₁ e₂ p p' (β i)) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)
      _ = _ := by ring
  have hs : Real.exp (4*(|c| *τ)*pairTouch α β n e₁ e₂ p p') = ∏ i ∈ range n,
      Real.exp (4*(|c| *τ)*(touch e₁ e₂ p p' (α i)+touch e₁ e₂ p p' (β i))) := by
    rw [← Real.exp_sum,pairTouch,mul_sum]
  rw [hs]
  unfold pairWeight
  rw [← prod_mul_distrib,← prod_mul_distrib]
  constructor
  · refine prod_le_prod₀ (fun i _ => ?_) fun i hi => key _ _ _
      (add_nonneg (touch_nonneg _ _ _) (touch_nonneg _ _ _))
      (factor_bounds hv hc _ _).1 (hd i hi)
    linarith [(factor_bounds hv hc (p.trans (move e₁ e₂ p p') (α i))
      (p.trans (move e₁ e₂ p p') (β i))).1]
  · refine prod_le_prod₀ (fun i _ => ?_) fun i hi => key _ _ _
      (add_nonneg (touch_nonneg _ _ _) (touch_nonneg _ _ _))
      (factor_bounds hv hc _ _).1 (by rw [abs_sub_comm]; exact hd i hi)
    linarith [(factor_bounds hv hc (p (α i)) (p (β i))).1]

/-- `|w'-w| ≤ 32|c|τ·(touched)·w` and `w' ≤ 8w`. -/
theorem pairWeight_move (h : Marked S α β n e₁ e₂) (hv : ∀ x, |v x| ≤ τ)
    (hc : 16*(|c| *τ) ≤ 1) (p p' : Q ≃ L) :
    |pairWeight v α β c n (p.trans (move e₁ e₂ p p'))-pairWeight v α β c n p| ≤
        16*(|c| *τ)*pairTouch α β n e₁ e₂ p p'*pairWeight v α β c n p ∧
      pairWeight v α β c n (p.trans (move e₁ e₂ p p')) ≤ 3*pairWeight v α β c n p := by
  have hr : 0 ≤ |c| *τ := mul_nonneg (abs_nonneg _)
    ((abs_nonneg _).trans (hv (p e₁)))
  obtain ⟨h₁,h₂⟩ := pairWeight_move_le h hv (by linarith) p p'
  have hw := pairWeight_pos (α := α) (β := β) (n := n) hv (by linarith : 8*(|c| *τ) ≤ 1) p
  have hw' := pairWeight_pos (α := α) (β := β) (n := n) hv (by linarith : 8*(|c| *τ) ≤ 1)
    (p.trans (move e₁ e₂ p p'))
  have ht := pairTouch_nonneg (α := α) (β := β) (n := n) (e₁ := e₁) (e₂ := e₂) p p'
  have ht' := pairTouch_le h p p'
  set x := 4*(|c| *τ)*pairTouch α β n e₁ e₂ p p' with hx
  set w := pairWeight v α β c n p
  set w' := pairWeight v α β c n (p.trans (move e₁ e₂ p p'))
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x ≤ 1 := by nlinarith
  have he : Real.exp x ≤ 1+2*x := by
    have := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx₀])
    rw [abs_of_nonneg hx₀] at this
    linarith [(abs_le.mp this).2]
  have h₃ : w' ≤ 3*w := h₁.trans (by nlinarith)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,h₃⟩
  · have h₄ : w*(1-x) ≤ w' := by
      have h₅ : Real.exp (-x)*w ≤ w' := by
        rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]; exact h₂
      have := Real.add_one_le_exp (-x)
      nlinarith
    nlinarith [mul_nonneg hx₀ hw.le]
  · nlinarith [mul_nonneg hx₀ hw.le]

end WindowHomogeneous
