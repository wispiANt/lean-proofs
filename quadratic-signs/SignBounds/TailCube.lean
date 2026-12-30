module
public import SignBounds.TailEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Conditional tail functions realized on the original cube. Head variables
are overwritten, so their derivatives vanish and no reindexing is required. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n k : ℕ} (e : Fin (k+1) ↪ Fin n)

def head (x : Cube n) : Cube (k+1) := fun i => x (e i)

def put (z : Cube (k+1)) (x : Cube n) : Cube n := Function.extend e z x

theorem put_head (z : Cube (k+1)) (x : Cube n) (i : Fin (k+1)) :
    put e z x (e i) = z i := e.injective.extend_apply _ _ _

theorem head_put (z : Cube (k+1)) (x : Cube n) : head e (put e z x) = z :=
  funext (put_head e z x)

theorem put_tail (z : Cube (k+1)) (x : Cube n) {i : Fin n}
    (h : ¬∃ j, e j = i) : put e z x i = x i :=
  Function.extend_apply' _ _ _ h

theorem put_put (z t : Cube (k+1)) (x : Cube n) :
    put e z (put e t x) = put e z x := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    rw [put_head,put_head]
  · rw [put_tail _ _ _ h,put_tail _ _ _ h,put_tail _ _ _ h]

theorem put_self (x : Cube n) : put e (head e x) x = x := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    exact put_head _ _ _ _
  · exact put_tail _ _ _ h

theorem put_anti (z : Cube (k+1)) (x : Cube n) :
    put e (anti z) (anti x) = anti (put e z x) := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    simp [put_head, anti]
  · simp only [anti, put_tail _ _ _ h]

theorem put_avg (f : Cube n → ℝ) (z : Cube (k+1)) :
    avg (fun x => f (put e z x)) =
      Fintype.card (Cube (k+1))*avg (fun x => if head e x = z then f x else 0) := by
  let F := fun (w : Cube (k+1)) x => if head e x = w then f (put e z x) else 0
  have swap (w : Cube (k+1)) : ∑ x, F w x = ∑ x, if head e x = z then f x else 0 := by
    let σ := Equiv.swap w z
    let τ := fun x => put e (σ (head e x)) x
    have hτ : Function.Involutive τ := by
      intro x
      simp [τ,head_put,put_put,σ,put_self]
    apply Fintype.sum_equiv (Equiv.mk τ τ hτ hτ)
    intro x
    change F w x = if head e (τ x) = z then f (τ x) else 0
    have h : σ (head e x) = z ↔ head e x = w := by
      rw [← σ.injective.eq_iff (a := head e x) (b := w), show σ w = z from Equiv.swap_apply_left _ _]
    simp only [F,τ,head_put,h]
    split
    · rename_i he
      rw [he, show σ w = z from Equiv.swap_apply_left _ _]
    · rfl
  have he : ∑ x, f (put e z x) = ∑ w, ∑ x, F w x := by
    rw [sum_comm]
    simp [F]
  unfold avg
  rw [he]
  simp_rw [swap,sum_const,card_univ,nsmul_eq_mul,mul_div_assoc]

def code (z : Cube (k+1)) : Cube k := fun i => z i.succ ^^ z 0

def cell (x : Cube n) := code (head e x)

def rep (c : Cube k) : Cube (k+1) := Fin.cons false c

theorem code_eq (z : Cube (k+1)) (c : Cube k) :
    code z = c ↔ z = rep c ∨ z = anti (rep c) := by
  constructor
  · intro h
    cases hb : z 0
    · left
      funext i
      cases i using Fin.cases with
      | zero => simp [rep,hb]
      | succ j => simpa [code,rep,hb] using congrFun h j
    · right
      funext i
      cases i using Fin.cases with
      | zero => simp [rep,anti,hb]
      | succ j =>
        have hj := congrFun h j
        simp [code,hb] at hj
        simp [rep,anti,← hj]
  · rintro (rfl|rfl) <;> funext i <;> simp [code,rep,anti]

theorem cell_avg (f : Cube n → ℝ) (hf : ∀ x, f (anti x) = f x) (c : Cube k) :
    avg (fun x => f (put e (rep c) x)) =
      Fintype.card (Cube k)*avg (fun x => mark (cell e) c x*f x) := by
  have ha : avg (fun x => f (put e (anti (rep c)) x)) = avg (fun x => f (put e (rep c) x)) := by
    unfold avg
    rw [← anti_sum (fun x => f (put e (anti (rep c)) x))]
    simp_rw [put_anti,hf]
  have he (x : Cube n) : mark (cell e) c x*f x =
      (if head e x = rep c then f x else 0)+(if head e x = anti (rep c) then f x else 0) := by
    have hne : rep c ≠ anti (rep c) := by
      intro h
      simpa [anti,rep] using congrFun h 0
    simp only [mark,cell,code_eq]
    split_ifs <;> first | ring1 | grind
  have hc : (Fintype.card (Cube (k+1)):ℝ) = 2*Fintype.card (Cube k) := by
    simp [Cube,pow_succ,mul_comm]
  rw [put_avg,put_avg] at ha
  simp_rw [he,avg_add]
  rw [hc] at ha
  rw [put_avg,hc]
  linarith

end QuadraticSigns.Tail
