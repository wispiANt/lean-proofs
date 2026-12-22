module

public import EH26.LiftRoles

/-! Recognize a sorted role description with fresh existential word
positions. A pattern need not use all its roles. -/

@[expose] public section
namespace EH26.Valued.Indexed.Flat
open EH26.Trajectory (Increasing)
variable {L : Type} {m n : Nat} {ρ : Nat → Fin n} {σ : Nat → Nat}

def paints (m : Nat) : List Nat → List L → Word L
  | [], [] => literal true
  | i::is, x::xs => .both (.color (m-i) x) (paints m is xs)
  | _, _ => literal false

def equal (m : Nat) : List Nat → List Nat → Word L
  | [], [] => literal true
  | i::is, j::js => .both (.eq (m-i) (m-j)) (equal m is js)
  | _, _ => literal false

def earlier (m i : Nat) : List Nat → Word L
  | [] => literal true
  | j::js => .both (.lt (m-i) (m-j)) (earlier m i js)

def ordered (m : Nat) : List Nat → Word L
  | [] => literal true
  | i::is => .both (earlier m i is) (ordered m is)

def hit (m : Nat) (is : List Nat) (p : Pattern L) : Word L :=
  let k := m+p.r
  let js := List.range p.r
  blocks m p.r (.both (ordered k js) (.both (paints k js p.colors)
    (equal k (p.order.map Fin.val) (is.map (p.r+·)))))

def color (c : Nat → L) (i : Fin n) := c i.val

variable (c : Nat → L) (h : Agrees m ρ σ)
include h

theorem paints_iff (is : List Nat) (xs : List L) :
    (paints m is xs).holds n c σ ↔ (is.map ρ).map (color c) = xs := by
  unfold Agrees at h
  induction is generalizing xs with
  | nil => cases xs <;> simp [paints,literal_iff]
  | cons i is ih =>
    cases xs <;> simp [paints,literal_iff,Sweep.Formula.holds,h,ih,color]

theorem equal_iff (is js : List Nat) :
    (equal m is js).holds n c σ ↔ is.map ρ = js.map ρ := by
  unfold Agrees at h
  induction is generalizing js with
  | nil => cases js <;> simp [equal,literal_iff]
  | cons i is ih =>
    cases js <;> simp [equal,literal_iff,Sweep.Formula.holds,h,ih,Fin.ext_iff]

theorem earlier_iff (i : Nat) (is : List Nat) :
    (earlier m i is).holds n c σ ↔ ∀ j ∈ is.map ρ, ρ i < j := by
  unfold Agrees at h
  induction is with
  | nil => simp [earlier,literal_iff]
  | cons j js ih =>
    rw [earlier,Sweep.Formula.holds,ih,List.map_cons,List.forall_mem_cons]
    simp [Sweep.Formula.holds,h,Fin.lt_def]

theorem ordered_iff (is : List Nat) :
    (ordered m is).holds n c σ ↔ Increasing (is.map ρ) := by
  induction is with
  | nil => simp [ordered,literal_iff,Increasing]
  | cons j is ih =>
    rw [ordered,Sweep.Formula.holds,earlier_iff c h,ih,List.map_cons]
    simp only [Increasing,List.pairwise_cons]

theorem hit_iff (is : List Nat) (p : Pattern L) :
    (hit m is p).holds n c σ ↔ Occurs p (color c) (is.map ρ) := by
  rw [hit,blocks_iff c h _ _ (fun a => Increasing ((List.range p.r).map a) ∧
      ((List.range p.r).map a).map (color c) = p.colors ∧
      (p.order.map Fin.val).map a = (is.map (p.r+·)).map a)
    (by intro a b k; rw [Sweep.Formula.holds,ordered_iff c k,Sweep.Formula.holds,
          paints_iff c k,equal_iff c k])]
  apply exists_congr
  intro x
  rw [stack_args]
  have a : (p.order.map Fin.val).map (stack p.r x ρ) = p.order.map (fun i => x i.val) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => if_pos i.isLt
  have b : (is.map (p.r+·)).map (stack p.r x ρ) = is.map ρ := by
    rw [List.map_map]
    apply List.map_congr_left; intro i _
    simp [stack,Nat.not_lt.mpr (Nat.le_add_right p.r i)]
  rw [a,b]

end EH26.Valued.Indexed.Flat
