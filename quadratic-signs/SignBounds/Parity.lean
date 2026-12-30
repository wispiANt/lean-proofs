module
public import SignBounds.ParitySwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace QuadraticSigns.Parity
open Finset
variable {n : ℕ}

open Rigidity

theorem stamp_put (ι : Fin 4 ↪ Fin n) (x : Cube n) (y : Cube 4) :
    stamp ι y x = put ι (fun _ => true) x (if x (ι 0) then y else anti y) := by
  funext i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    rw [stamp_head, put_head]
    cases x (ι 0) <;> cases hy : y j <;> simp [anti,hy]
  · simp [stamp, put, Function.extend_apply' _ _ _ h]

theorem stamp_put_flip (ι : Fin 4 ↪ Fin n) (x : Cube n) (y : Cube 4) :
    stamp ι y (flip (ι 0) x) = put ι (fun _ => true) x (if x (ι 0) then anti y else y) := by
  funext i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    rw [stamp_head, put_head]
    simp only [flip, ↓reduceIte]
    cases x (ι 0) <;> cases hy : y j <;> simp [anti,hy]
  · have hi : i ≠ ι 0 := fun e => h ⟨0,e.symm⟩
    simp [stamp, put, Function.extend_apply' _ _ _ h, flip, hi]

theorem quad_anti (a b c d e f t u v w r : ℝ) (y : Cube 4) :
    quad a b c d e f t u v w r y + quad a b c d e f t u v w r (anti y) =
      2*(t + quad a b c d e f 0 0 0 0 0 y) := by
  have hs (i) : sign (anti y i) = - sign (y i) := by
    unfold anti; cases y i <;> simp [sign]
  simp only [quad,hs]; ring

theorem quad_patterns (a b c d e f : ℝ) (q : Bool) :
    patterns q (quad a b c d e f 0 0 0 0 0) = 0 := by
  cases q <;> norm_num [patterns, quad, sign] <;> ring

theorem slices (B : Mat n) (ι : Fin 4 ↪ Fin n) :
    ∃ (T : Cube n → ℝ) (b : Cube 4 → ℝ), avg T = 0 ∧ (∀ q, patterns q b = 0) ∧
    (∀ y, avg (slice B ι y) = b y) ∧
    (∀ y x, slice B ι y x + slice B ι y (flip (ι 0) x) = 2 * (T x + b y)) := by
  obtain ⟨a,b,c,d,e,f,t,u,v,w,r,h⟩ := restricted_centered B ι (fun _ => true)
  dsimp only at h
  let C := quad a b c d e f 0 0 0 0 0
  have he (y : Cube 4) (x : Cube n) :
      slice B ι y x + slice B ι y (flip (ι 0) x) = 2*(t x + C y) := by
    unfold slice
    rw [stamp_put_flip, stamp_put, h, h]
    cases x (ι 0) <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [add_comm]; exact quad_anti _ _ _ _ _ _ _ _ _ _ _ _
    · exact quad_anti _ _ _ _ _ _ _ _ _ _ _ _
  have hm (y : Cube 4) : avg (slice B ι y) = avg t + C y := by
    have ha := congrArg avg (funext (he y))
    rw [avg_add, avg_flip, avg_mul, avg_add t (fun _ => C y), avg_const] at ha
    linarith
  have hsum (q : Bool) : patterns q (fun y => avg (slice B ι y)) = 4 * avg t := by
    have hc : patterns q C = 0 := quad_patterns _ _ _ _ _ _ _
    unfold patterns at hc ⊢
    simp_rw [hm]
    linarith
  have ht : avg t = 0 := by
    have h₀ : avg (centered B) = 0 := by simp [avg, mean_zero]
    have htotal := patterns_total ι (centered B)
    change patterns true (fun y => avg (slice B ι y)) +
      patterns false (fun y => avg (slice B ι y)) = 8 * avg (centered B) at htotal
    rw [hsum,hsum,h₀] at htotal
    linarith
  exact ⟨t,C,ht,quad_patterns _ _ _ _ _ _,fun y => by rw [hm,ht,zero_add],he⟩

/-- Each prescribed four-sign parity contributes at least 3/64 unconditionally. -/
theorem parity_bound (box : LinearBox n) (shift : Shifted n)
    (B : Mat n) (ι : Fin 4 ↪ Fin n) (q : Bool) :
    3/64 ≤ prob (fun x => parity ι x = sign q ∧ 0 ≤ centered B x) := by
  obtain ⟨T,b,ht,hb,hm,he⟩ := slices B ι
  let F := fun y => branch (slice B ι y) (b y)
  have hv (y) : Valid (avg (fun x => gain (T x))) (avg (fun x => above (T x))) (F y) :=
    branch_valid box shift _ _ _ _ (stamp_quad B ι y) ht (he y)
  have hpair (y z) : Pair (F y) (F z) :=
    branch_pair box _ _ _ _ _ (select_quad B ι y z) (hm y) (hm z) (select_avg B ι y z)
  have hh : 3/8 ≤ patterns q (fun y => (F y).p) :=
    four _ _ _ _ (hv _) (hv _) (hv _) (hv _) (hb q) (hpair _ _) (hpair _ _)
      (hpair _ _) (hpair _ _) (hpair _ _) (hpair _ _)
  have hg := patterns_avg ι (fun x => hit (centered B x)) q
  change 3/8 ≤ patterns q (fun y => avg (fun x => hit (centered B (stamp ι y x)))) at hh
  rw [hg] at hh
  have hp : prob (fun x => parity ι x = sign q ∧ 0 ≤ centered B x) =
      avg (fun x => if parity ι x = sign q then hit (centered B x) else 0) := by
    simp only [prob, avg, hit]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases hx : parity ι x = sign q <;> simp [hx]
  rw [hp]
  linarith

end QuadraticSigns.Parity
