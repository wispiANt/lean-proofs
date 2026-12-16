module

public import KLM.Cap

@[expose] public section

noncomputable section
namespace KLM.Cap
open Finset
open scoped Classical

variable {a : ℕ}

def cost (w : Source a → ℚ) (x y : Source a) : ℚ :=
  if x = y then 0 else w x * w y * w (-x-y)

def score (w : Source a → ℚ) : ℚ := ∑ x, (w x - ∑ y, cost w x y)

lemma binary (w : Source a → ℚ) (hw : ∀ x, w x = 0 ∨ w x = 1) :
    score w ≤ 3 * (3:ℚ)^(36*a) := by
  let s := univ.filter fun x => w x = 1 ∧ ∀ y, cost w x y = 0
  have hw' (x) : 0 ≤ w x := by rcases hw x with h | h <;> simp [h]
  have hc (x y) : 0 ≤ cost w x y := by
    unfold cost
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (hw' _) (hw' _)) (hw' _)
  have cap : #s ≤ 3 * 3^(36*a) := by
    apply cap_bound
    intro x hx y hy hz
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hx).2
    by_contra hn
    have he := h₂ y
    simp [cost,hn,h₁,(mem_filter.mp hy).2.1,(mem_filter.mp hz).2.1] at he
  calc
    _ ≤ ∑ x, if x ∈ s then (1:ℚ) else 0 := by
      apply sum_le_sum; intro x _
      have hs : 0 ≤ ∑ y, cost w x y := sum_nonneg fun y _ => hc x y
      split
      next hx => rw [(mem_filter.mp hx).2.1]; linarith
      next hx =>
        rcases hw x with h | h
        · linarith
        have bad : ∃ y, cost w x y ≠ 0 := by
          by_contra! good
          exact hx (mem_filter.mpr ⟨mem_univ _,h,good⟩)
        obtain ⟨y,hy⟩ := bad
        have one : cost w x y = 1 := by
          by_cases eq : x = y
          · simp [cost,eq] at hy
          rcases hw y with h₁ | h₁ <;> rcases hw (-x-y) with h₂ | h₂ <;>
            simp [cost,eq,h,h₁,h₂] at hy ⊢
        have := single_le_sum (f := cost w x) (fun i _ => hc x i) (mem_univ y)
        linarith
    _ = (#s:ℚ) := by simp
    _ ≤ _ := by exact_mod_cast cap

def setAt (w : Source a → ℚ) (i : Source a) (t : ℚ) (j : Source a) :=
  if j = i then t else w j

lemma affine (w : Source a → ℚ) (i : Source a) :
    score w = (1-w i) * score (setAt w i 0) + w i * score (setAt w i 1) := by
  have point (x y : Source a) : cost w x y =
      (1-w i) * cost (setAt w i 0) x y + w i * cost (setAt w i 1) x y := by
    by_cases eq : x = y
    · simp [cost,eq]
    have z₁ : -x-y ≠ x := by
      intro h
      have : y = -x-x := by
        calc
          _ = -x-(-x-y) := by abel
          _ = _ := by rw [h]
      exact eq (by rw [this]; funext j; exact (show ∀ t : F, t = -t-t by decide) _)
    have z₂ : -x-y ≠ y := by
      intro h
      have : x = -y-y := by
        calc
          _ = -y-(-x-y) := by abel
          _ = _ := by rw [h]
      exact eq (by rw [this]; funext j; exact (show ∀ t : F, -t-t = t by decide) _)
    by_cases hx : x = i
    · subst i; simp [cost,setAt,eq,Ne.symm eq,z₁]; ring
    by_cases hy : y = i
    · subst i; simp [cost,setAt,eq,z₂]; ring
    by_cases hz : -x-y = i <;> simp [cost,setAt,eq,hx,hy,hz] <;> ring
  unfold score
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro x _
  have px : w x = (1-w i) * setAt w i 0 x + w i * setAt w i 1 x := by
    by_cases h : x = i <;> simp [setAt,h]; ring
  have pc := sum_congr (s₁ := univ) rfl (fun y _ => point x y)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at pc
  linarith

lemma rounding (s : Finset (Source a)) (w : Source a → ℚ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (fixed : ∀ x ∉ s, w x = 0 ∨ w x = 1) :
    score w ≤ 3 * (3:ℚ)^(36*a) := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact binary w fun x => fixed x (notMem_empty _)
  | @insert i s hi ih =>
    have endpoint (t : ℚ) (ht : t = 0 ∨ t = 1) :
        score (setAt w i t) ≤ 3 * (3:ℚ)^(36*a) := by
      apply ih
      · intro x
        unfold setAt; split
        · rcases ht with rfl | rfl <;> simp
        exact hw x
      intro x hx
      unfold setAt; split
      · exact ht
      next ne => exact fixed x (by simp [ne,hx])
    rw [affine w i]
    nlinarith [mul_le_mul_of_nonneg_left (endpoint 0 (.inl rfl)) (sub_nonneg.mpr (hw i).2),
      mul_le_mul_of_nonneg_left (endpoint 1 (.inr rfl)) (hw i).1]
end KLM.Cap
