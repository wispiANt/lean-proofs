module

public import BM.Statement
public import BM.Compile

@[expose] public section

/-! Flatten all direction unknowns into one vector. Every occurrence of
a repeated name uses the same variables, irrespective of position. -/
namespace BM.Compile
open Lean.Grind EH26.Frame.Linear BM.Scale
open EH26.Valued (coordinate unit unit_dot)

variable {G : Type} [IntModule G] {c r : Nat}
attribute [local instance high] slotBEq
local instance slotLawful : LawfulBEq (Slot c r) := by
  exact { rfl := by intro a; change decide (a = a) = true; simp, eq_of_beq := by intro a b; exact of_decide_eq_true }

def get {A : Type} [BEq A] (ks : List A) (xs : List G) (a : A) :=
  coordinate xs (ks.idxOf a)

theorem get_map {A : Type} [BEq A] [LawfulBEq A] (ks : List A) (f : A → G)
    (a : A) (m : a ∈ ks) : get ks (ks.map f) a = f a := by
  induction ks with
  | nil => contradiction
  | cons b ks ih =>
    by_cases e : a = b
    · subst b; simp [get,List.idxOf_cons_self,coordinate]
    rw [get,List.idxOf_cons,show (b == a) = false by simp [Ne.symm e]]
    exact ih ((List.mem_cons.mp m).resolve_left e)

def unpack (c r d k : Nat) (xs : List G) : Dir G c r :=
  let f := get (keys c r d k) xs
  ⟨fun i => (yKeys r d i).map f,fun i => (bKeys r k i).map f,fun i => (wKeys c k i).map f⟩

theorem sized (c r d k : Nat) (xs : List G) : (unpack c r d k xs).Sized d k := by
  simp [Dir.Sized,unpack,yKeys,bKeys,wKeys]

def lookup (D : Dir G c r) : Slot c r → G
  | .inl (i,j) => coordinate (D.y i) j
  | .inr (.inl (i,j)) => coordinate (D.b i) j
  | .inr (.inr (i,j)) => coordinate (D.w i) j

theorem read_range (xs : List G) (d : Nat) (l : xs.length = d) :
    (List.range d).map (coordinate xs) = xs := by
  apply List.ext_getElem
  · simp [l]
  intro i _ hi
  simp [coordinate,hi]

theorem pack (D : Dir G c r) {d k : Nat} (h : D.Sized d k) :
    ∃ xs : List G, xs.length = (keys c r d k).length ∧ unpack c r d k xs = D := by
  let ks := keys c r d k
  refine ⟨ks.map (lookup D),by simp [ks],?_⟩
  have same (l : List (Slot c r)) (hl : l ⊆ ks) :
      l.map (get ks (ks.map (lookup D))) = l.map (lookup D) :=
    List.map_congr_left (fun a ha => get_map ks _ a (hl ha))
  have yy (i : Fin c) : yKeys r d i ⊆ ks :=
    fun _ ha => List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i,by simp [List.finRange],ha⟩))
  have bb (i : Fin c) : bKeys r k i ⊆ ks :=
    fun _ ha => List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,by simp [List.finRange],ha⟩))
  have ww (i : Fin r) : wKeys c k i ⊆ ks :=
    fun _ ha => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,by simp [List.finRange],ha⟩)
  unfold unpack
  change Dir.mk (fun i => (yKeys r d i).map (get ks _))
    (fun i => (bKeys r k i).map (get ks _)) (fun i => (wKeys c k i).map (get ks _)) = D
  have auxY (i : Fin c) : (yKeys r d i).map (lookup D) = D.y i := by
    rw [yKeys,List.map_map]; exact read_range _ _ (h.1 i)
  have auxB (i : Fin c) : (bKeys r k i).map (lookup D) = D.b i := by
    rw [bKeys,List.map_map]; exact read_range _ _ (h.2.1 i)
  have auxW (i : Fin r) : (wKeys c k i).map (lookup D) = D.w i := by
    rw [wKeys,List.map_map]; exact read_range _ _ (h.2.2 i)
  simp only [same _ (yy _),same _ (bb _),same _ (ww _),auxY,auxB,auxW]

theorem dot_row {A : Type} [BEq A] (ks l : List A) (is : Row) (xs : List G) :
    dot (row ks l is) xs = dot is (l.map (get ks xs)) := by
  induction l generalizing is with
  | nil => cases is <;> rfl
  | cons a l ih =>
    cases is with
    | nil => rfl
    | cons i is =>
      rw [row,dot_sum,dot_times,unit_dot,ih]; rfl

theorem dot_offset (ks l : List (Slot c r)) (rs : List Row) (xs : List G) :
    dot (offset ks l rs) xs =
      (rs.zipWith dot (List.replicate rs.length (l.map (get ks xs)))).sum := by
  induction rs with
  | nil => rfl
  | cons b rs ih =>
    rw [offset,dot_sum,dot_row,ih,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,List.sum_cons]

theorem dot_coeff (d k : Nat) (p : Test) (a : Name c r) (xs : List G) :
    dot (coeffRow d k p a) xs = (unpack c r d k xs).coeff p a := by
  rcases a with i|⟨j,i⟩
  · rw [coeffRow,dot_sum,dot_row,dot_offset]; rfl
  · rw [coeffRow,dot_row]; rfl

end BM.Compile
