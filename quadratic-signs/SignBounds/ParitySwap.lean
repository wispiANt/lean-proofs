module
public import SignBounds.ParityStamp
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

abbrev Three := Bool × Bool × Bool

def head (y : Three) : Cube 4 := ![true,y.1,y.2.1,y.2.2]
def decode (ι : Fin 4 ↪ Fin n) (x : Cube n) : Three :=
  (x (ι 0) == x (ι 1), x (ι 0) == x (ι 2), x (ι 0) == x (ι 3))

theorem stamp_zero (ι : Fin 4 ↪ Fin n) (y : Three) (x : Cube n) :
    stamp ι (head y) x (ι 0) = x (ι 0) := by
  rw [stamp_head]; cases x (ι 0) <;> rfl

theorem decode_stamp (ι : Fin 4 ↪ Fin n) (y : Three) (x : Cube n) :
    decode ι (stamp ι (head y) x) = y := by
  unfold decode
  rw [stamp_zero, stamp_head, stamp_head, stamp_head]
  rcases y with ⟨a,b,c⟩
  cases x (ι 0) <;> simp [head]

theorem stamp_decode (ι : Fin 4 ↪ Fin n) (y : Three) (x : Cube n) :
    stamp ι (head (decode ι x)) (stamp ι (head y) x) = x := by
  funext i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    rw [stamp_head, stamp_zero]
    fin_cases j <;> cases he : x (ι 0) <;> simp [head, decode, he]
  · simp [stamp, Function.extend_apply' _ _ _ h]

def swap (ι : Fin 4 ↪ Fin n) (p : Three × Cube n) : Three × Cube n :=
  (decode ι p.2, stamp ι (head p.1) p.2)

theorem swap_twice (ι : Fin 4 ↪ Fin n) (p : Three × Cube n) : swap ι (swap ι p) = p := by
  simp [swap, decode_stamp, stamp_decode]

theorem avg_eight (ι : Fin 4 ↪ Fin n) (F : Cube n → ℝ) :
    (∑ y : Three, avg (fun x => F (stamp ι (head y) x))) = 8 * avg F := by
  let e := Equiv.mk (swap ι) (swap ι) (swap_twice ι) (swap_twice ι)
  have h : ∑ y : Three, ∑ x : Cube n, F (stamp ι (head y) x) =
      8 * ∑ x, F x := by
    calc
      _ = ∑ p : Three × Cube n, F (e p).2 := by rw [Fintype.sum_prod_type (fun p : Three × Cube n => F (e p).2)]; rfl
      _ = ∑ p : Three × Cube n, F p.2 := Equiv.sum_comp e (fun p => F p.2)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        change (∑ _ : Three, ∑ y, F y) = _
        rw [sum_const, card_univ, nsmul_eq_mul]
        norm_num [Three]
  simp only [avg, div_eq_mul_inv, ← sum_mul, h, mul_assoc]

def parity (ι : Fin 4 ↪ Fin n) (x : Cube n) :=
  sign (x (ι 0)) * sign (x (ι 1)) * sign (x (ι 2)) * sign (x (ι 3))

def tag (y : Three) := sign y.1 * sign y.2.1 * sign y.2.2

theorem parity_stamp (ι : Fin 4 ↪ Fin n) (y : Three) (x : Cube n) :
    parity ι (stamp ι (head y) x) = tag y := by
  simp only [parity, sign_stamp, tag, head]
  rcases y with ⟨a,b,c⟩
  cases x (ι 0) <;> cases a <;> cases b <;> cases c <;> norm_num [sign]

def patterns (q : Bool) (F : Cube 4 → ℝ) :=
  F ![true,true,true,q] + F ![true,true,false,!q] +
  F ![true,false,true,!q] + F ![true,false,false,q]

theorem sum_patterns (q : Bool) (F : Cube 4 → ℝ) :
    ∑ y : Three, (if tag y = sign q then F (head y) else 0) = patterns q F := by
  cases q <;> norm_num [Three, Fintype.sum_prod_type, Fintype.sum_bool, head,
    tag, sign, patterns] <;> ring

theorem patterns_avg (ι : Fin 4 ↪ Fin n) (F : Cube n → ℝ) (q : Bool) :
    patterns q (fun y => avg (fun x => F (stamp ι y x))) =
      8 * avg (fun x => if parity ι x = sign q then F x else 0) := by
  rw [← avg_eight ι, ← sum_patterns]
  apply sum_congr rfl
  intro y _
  simp only [parity_stamp]
  split <;> simp [*,avg_const]

theorem patterns_total (ι : Fin 4 ↪ Fin n) (F : Cube n → ℝ) :
    patterns true (fun y => avg (fun x => F (stamp ι y x))) +
      patterns false (fun y => avg (fun x => F (stamp ι y x))) = 8 * avg F := by
  rw [← avg_eight ι F]
  simp only [Three, Fintype.sum_prod_type, Fintype.sum_bool, head, patterns, Bool.not_true,
    Bool.not_false]
  ring

end QuadraticSigns.Parity
