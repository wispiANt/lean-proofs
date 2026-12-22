module

public import EH26.EnumGeneric

/-! High-degree algebraic points avoid bounded-degree roots even with
additional free real parameters. In a putative counterexample, replace
each free parameter by a rational while preserving root and nonzero. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {A : Type} {e : A → Env R} {u v : A → R} {C : List R} {x : R}

def Named (e : A → Env R) (u : A → R) :=
  ∀ {B : Type} (f : B → Env R) (r : B → A), Sub e f r →
    ∀ w, Fn f w → Rel f (fun b => w b = u (r b))

theorem Fn.named (h : Fn e u) : Named e u :=
  fun _ _ s _ g => g.eq (s h)

theorem Named.const (h : Gives e C) (d : Def C x) : Named e (fun _ => x) :=
  fun f _ s => d f (s.gives h)

theorem Named.app (h : Named e u) (k' : Named e v) (op : R → R → R)
    (l : ∀ {B : Type} {f : B → Env R} {a b : B → R}, Fn f a → Fn f b →
      Fn f (fun i => op (a i) (b i))) : Named e (fun i => op (u i) (v i)) := by
  intro B f r s w g
  apply (Rel.ex (P:=fun i y => y = u (r i) ∧ ∃ z, z = v (r i) ∧ w i = op y z) (e:=f) ?_).congr
    (by simp)
  intro E m j t y b
  refine (h _ _ (s.comp t) _ b).both ?_
  apply Rel.ex
  intro D n k p z a
  exact (k' n _ (s.comp (t.comp p)) _ a).both ((p (t g)).eq (l (p b) a))

theorem Named.term {w : A → Env R} (h : ∀ n i j, Named e (fun a => w a n i j)) (s : Term) :
    Named e (fun a => s.eval (ops R) (w a)) := by
  induction s with
  | int a => exact (Fn.int _ _).named
  | var n i j => exact h n i j
  | add s t a b => exact Named.app (e:=e) (u:=fun i => s.eval (ops R) (w i)) (v:=fun i => t.eval (ops R) (w i)) (fun {_} => a) (fun {_} => b) (· + ·) (fun p q => p.add q)
  | mul s t a b => exact Named.app (e:=e) (u:=fun i => s.eval (ops R) (w i)) (v:=fun i => t.eval (ops R) (w i)) (fun {_} => a) (fun {_} => b) (· * ·) (fun p q => p.mul q)

def Simple (C : List R) (e : Env R) := ∀ n i j, e n i j ∈ C ∨ ∃ q, e n i j = rat q

open scoped Classical
def replace (e : Env R) (t y : R) : Env R := fun n i j => if e n i j = t then y else e n i j

theorem replaced {e : Env R} {t : R} (h : Simple (t::C) e) (q : Rat) :
    Simple C (replace e t (rat q)) := by
  intro n i j
  have m := h n i j
  simp only [List.mem_cons] at m
  unfold replace; split
  · exact .inr ⟨q,rfl⟩
  · grind

theorem unary_root {e : Env R} {t : R} (h : Simple (t::C) e) (a : Algebraic x) (s : Term) :
    Unary C (fun y => special (replace e t y) s x = 0) := by
  intro A f c u b
  let w i := put (replace e t (u i)) (0,0) x
  have n (l i j : Nat) : Named f (fun z => w z l i j) := by
    unfold w put replace
    by_cases p : l = 0 ∧ (i,j) = (0,0)
    · simp only [if_pos p]; exact Named.const c (Def.ofAlg a)
    simp only [if_neg p]
    by_cases d : e l i j = t
    · simp only [if_pos d]; exact b.named
    simp only [if_neg d]
    rcases h l i j with k|⟨q,k⟩
    · exact (c _ ((List.mem_cons.mp k).resolve_left d)).named
    · rw [k]; exact Named.const c (Def.ofAlg (rat_algebraic _))
  have m := Named.term (w:=w) n s f id (fun _ z => z) _ (Fn.zero f)
  exact m.congr fun i => by dsimp only [id]; rw [special_eq,eq_comm]

theorem rationalize {s : Term} (a : Algebraic x) {e : Env R}
    (f : Free C) (h : Simple C e) (z : special e s x = 0) (m : special e s ≠ 0) :
    ∃ e : Env R, Simple [] e ∧ special e s x = 0 ∧ special e s ≠ 0 := by
  induction C generalizing e with
  | nil => exact ⟨e,h,z,m⟩
  | cons t C ih =>
    obtain ⟨k,g⟩ := integer_point m
    have p : Unary C (fun y => special (replace e t y) s x = 0 ∧
        special (replace e t y) s (cast k) ≠ 0) :=
      fun b c u v => (unary_root h a s b c u v).both
        (unary_root h (x:=cast k) (rat_algebraic _) s b c u v).neg
    have w : replace e t t = e := by funext n i j; simp [replace]; grind
    obtain ⟨y,l,v⟩ := generic (C:=C) (p:=fun y => special (replace e t y) s x = 0 ∧ special (replace e t y) s (cast k) ≠ 0) p f.head (by rw [w]; exact ⟨z,g⟩)
    obtain ⟨q,r,u⟩ := dense (show t < y from l)
    obtain ⟨c,b⟩ := v _ r u
    exact ih f.tail (replaced h q) c (fun d => b (by rw [d]; rfl))

end EH26.Sweep.Scalar.Field.Uni.R.Enum
