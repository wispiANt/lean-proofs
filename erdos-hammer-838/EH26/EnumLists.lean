module

public import EH26.EnumPrimitive

/-! Checking designated sublists independently, in a shared power basis. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Flags
variable {k d n : Nat}
abbrev Block (k d : Nat) := List (Coord k d)

def pick {α : Type} (m : Matrix α k d) (l : Block k d) (default : α) (j : Nat) :=
  if h : j < l.length then m l[j].1 l[j].2 else default

noncomputable def combine (f : Nat → R) (u : Nat → Rat) : Nat → R
  | 0 => 0
  | n+1 => combine f u n + rat (u n) * f n

def Independent (m : Matrix R k d) (l : Block k d) :=
  ∀ u : Nat → Rat, combine (pick m l 0) u l.length = 0 → ∀ j, j < l.length → u j = 0

def linearCheck (v : Matrix (Vec n) k d) (l : Block k d) :=
  Independence.check (Sweep.finite n) l.length (pick v l (fun _ => 0))

noncomputable def decodeMatrix (x : R) (v : Matrix (Vec n) k d) : Matrix R k d :=
  fun i j => read x n (v i j)

theorem combine_read (x : R) (v : Nat → Vec n) (u : Nat → Rat) (s : Nat) :
    combine (fun j => read x n (v j)) u s =
      read x n (fun i => dot (fun j => v j i) u s) := by
  induction s with
  | zero => exact (read_zero ..).symm
  | succ s ih =>
    rw [combine,ih,← read_scale,← read_add]
    rfl

theorem linearCheck_iff {g : Generator} {x : R} (m : g.Denotes x)
    (v : Matrix (Vec g.dim) k d) (l : Block k d) :
    linearCheck v l = true ↔ Independent (decodeMatrix x v) l := by
  have h : pick (decodeMatrix x v) l 0 = fun j =>
      read x g.dim (pick v l (fun _ => 0) j) := by
    funext j
    simp only [pick,decodeMatrix]; split
    · rfl
    · exact (read_zero ..).symm
  have lt : g.dim < g.iso.coeff.length := by
    have := nonempty m.2.1; unfold Generator.dim short; omega
  simp only [linearCheck,Independence.check_iff,Independence.Independent,Independent,h,combine_read,
    independent m.2 lt]

def cell (a : Coord k d) (v : Vec n) : Sentence :=
  .equal (polyTerm (.var 0 0 0) (clear n v).1) (.mul (.var 1 a.1 a.2) (.int (clear n v).2))

def bind (g : Generator) (v : Matrix (Vec g.dim) k d) : Sentence :=
  .ex 1 1 (.both (g.iso.pin (.var 0 0 0)) (.all (R.coordinates k d)
    fun a => cell a (v a.1 a.2)))

theorem cell_iff (m : Matrix R k d) (t : Matrix R 1 1) (a : Coord k d) (v : Vec n) :
    (cell a v).holds (ops R) (extend (ops R) t (extend (ops R) m zeroEnv)) ↔
      read (t 0 0) n v = m a.1 a.2 := by
  simp only [cell,Sentence.holds,eval_polyTerm,Term.eval,extend,dif_pos a.1.isLt,dif_pos a.2.isLt]
  change val (clear n v).1 (t 0 0) = m a.1 a.2 * cast (clear n v).2 ↔ _
  rw [clear_eq]; have := clear_pos n v
  constructor
  · intro e
    have eq : (read (t 0 0) n v - m a.1 a.2) * cast (clear n v).2 = 0 := by grind
    have := (Lean.Grind.Field.of_mul_eq_zero eq).resolve_right (by grind)
    grind
  · intro h; rw [h]

theorem coord_mem (a : Coord k d) : a ∈ R.coordinates k d :=
  List.mem_flatMap.mpr ⟨a.1,all_fin _,List.mem_map.mpr ⟨a.2,all_fin _,rfl⟩⟩

theorem bind_iff {g : Generator} {x : R} (h : g.Denotes x)
    (v : Matrix (Vec g.dim) k d) (m : Matrix R k d) :
    (bind g v).holds (ops R) (extend (ops R) m zeroEnv) ↔ decodeMatrix x v = m := by
  simp only [bind,Sentence.holds,Isolator.pin_iff,h.1,Sentence.all_iff,cell_iff,coord_mem,true_implies]
  constructor
  · rintro ⟨t,u,e⟩
    change t 0 0 = x at u
    subst x
    funext i j; exact e (i,j)
  · rintro rfl; exact ⟨fun _ _ => x,rfl,fun _ => rfl⟩

def probe (p : Sentence) (ls : List (Block k d)) (g : Generator) (v : Matrix (Vec g.dim) k d) :=
  g.check && ls.all (linearCheck v) && check (.ex k d (.both p (bind g v)))

def Meets (p : Sentence) (ls : List (Block k d)) (m : Matrix R k d) : Prop :=
  p.holds (ops R) (extend (ops R) m zeroEnv) ∧ ∀ l ∈ ls, Independent m l

theorem probe_iff {g : Generator} {x : R} (u : g.check = true) (h : g.Denotes x)
    (v : Matrix (Vec g.dim) k d) (p : Sentence) (ls : List (Block k d)) :
    probe p ls g v = true ↔ Meets p ls (decodeMatrix x v) := by
  simp only [probe,Bool.and_eq_true,List.all_eq_true,u,true_and,linearCheck_iff h,
    check_correct,Sentence.holds,bind_iff h,Meets]
  grind

theorem feasible (p : Sentence) (ls : List (Block k d)) :
    (∃ g v, probe p ls g v = true) ↔
      ∃ m : Matrix R k d, Meets p ls m ∧ ∀ i j, Algebraic (m i j) := by
  constructor
  · rintro ⟨g,v,h⟩
    have u : g.check = true := by
      simp only [probe,Bool.and_eq_true] at h
      exact h.1.1
    obtain ⟨x,a⟩ := g.sound u
    exact ⟨_,(probe_iff u a v p ls).mp h,fun i j =>
      In.algebraic ⟨_,a.2.1⟩ (In.ofRead ..)⟩
  · rintro ⟨m,h,r⟩
    obtain ⟨g,u,x,a,v,e⟩ := primitive (I:=Coord k d) ⟨_,coord_mem⟩ (fun c => m c.1 c.2)
      (fun _ => r _ _)
    let w i j := v (i,j)
    have eq : decodeMatrix x w = m := by funext i j; exact e (i,j)
    exact ⟨g,w,(probe_iff u a w p ls).mpr (eq.symm ▸ h)⟩

end EH26.Sweep.Scalar.Field.Uni.R.Enum
