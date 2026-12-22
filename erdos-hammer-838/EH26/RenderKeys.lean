module

public import EH26.RenderTerminal

/-! Strategy variables are shared by identical prior reply arrays. Only
the word coordinates of the actual copies are enumerated. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane EH25.Opt

variable {k c : Nat} {A : Nat → Code} {w v : Word}

def words (c : Nat) (A : Nat → Code) :=
  tables none (fun r => (List.range ((A r).last+1)).map Code.letter) (List.range c)

def pad (c : Nat) (w : Word) : Word := fun r => if r < c then w r else none

theorem key_pad {r : Nat} (hr : r < c) : key (pad c w) r = key w r := by
  simp only [pad,key,if_pos hr]

theorem spells (h : w ∈ words c A) : Spells c A w := by
  intro r hr
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (((tables_iff _ _ _ List.nodup_range w).mp h).1 r
    (List.mem_range.mpr hr))
  rw [key,← e,Code.rank_letter]
  exact Nat.le_of_lt_succ (List.mem_range.mp hi)

theorem pad_mem (h : Spells c A w) : pad c w ∈ words c A := by
  apply (tables_iff _ _ _ List.nodup_range _).mpr
  simp only [List.mem_range,List.mem_map,pad]
  constructor
  · intro r hr
    refine ⟨key w r,Nat.lt_succ_of_le (h r hr),?_⟩
    rw [if_pos hr,key]
    cases w r <;> rfl
  · exact fun r hr => if_neg hr

abbrev PastKey := List (List Nat)
abbrev Key := Nat × Nat × Nat × PastKey

def past (a : Arena k c A) (w : Word) (t : Nat) : PastKey :=
  (List.range c).map fun r => (List.range t).map fun s => a.tree r s (key w r)

theorem past_iff (a : Arena k c A) (t : Nat) : past a w t = past a v t ↔
    ∀ r < c, SamePast (a.tree r) t (key w r) (key v r) := by
  simp only [past,List.map_inj_left,List.mem_range,SamePast]

def slot (a : Arena k c A) (w : Word) (r t x : Nat) : Key := (r,t,x,past a w t)

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::l => let out := unique l; if x ∈ out then out else x::out

theorem distinct {α : Type} [DecidableEq α] (l : List α) :
    (unique l).Nodup ∧ ∀ x, x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons x l ih =>
    rw [unique]
    dsimp only
    split
    · next h =>
      refine ⟨ih.1,fun y => ?_⟩
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr,fun h' => h'.elim (fun e => e.symm ▸ (ih.2 _).mp h) id⟩
    · next h =>
      exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,fun y => by rw [List.mem_cons,List.mem_cons,ih.2]⟩

def slots (a : Arena k c A) : List Key :=
  unique <| (words c A).flatMap fun w => (List.range c).flatMap fun r =>
    (List.range a.stop).flatMap fun t =>
      ((List.range ((A r).last+1)).filter fun l => 0 < a.tree r t l).map fun l =>
      slot a w r t (a.tree r t l)

theorem slot_mem (a : Arena k c A) (hw : w ∈ words c A) {r t l}
    (hr : r < c) (ht : t < a.stop) (hl : l ≤ (A r).last) (active : 0 < a.tree r t l) :
    slot a w r t (a.tree r t l) ∈ slots a := by
  simp only [slots,(distinct _).2,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,List.mem_range,List.mem_map,Nat.lt_succ_iff]
  exact ⟨w,hw,r,hr,t,ht,l,⟨hl,active⟩,rfl⟩

def assigned (a : Arena k c A) (w : Word) : Symbols :=
  fun r t x =>
    let i := (slots a).idxOf (slot a w r t x)
    ((.var 0 i 0,.var 0 i 1),(.var 0 i 2,.var 0 i 3),(.var 0 i 4,.var 0 i 5))

def paint (T : Triangle) : Vec Name 6 :=
  fun i => match i.val with
    | 0 => (name T.a).1
    | 1 => (name T.a).2
    | 2 => (name T.b).1
    | 3 => (name T.b).2
    | 4 => (name T.d).1
    | _ => (name T.d).2

def write (a : Arena k c A) (F : Key → Triangle) : Matrix Name (slots a).length 6 :=
  fun i => paint (F ((slots a).get i))

private theorem read_idx {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : x ∈ l) :
    l.get ⟨_,List.idxOf_lt_length_of_mem h⟩ = x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y = x
    · subst y
      simp
    · have m : x ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simpa [List.idxOf_cons,show (y == x) = false by simpa using e] using ih m

theorem access (a : Arena k c A) (F : Key → Triangle) (ρ : Env Name)
    {r t x : Nat} (h : slot a w r t x ∈ slots a) :
    archive (EH26.Sweep.Scalar.extend ops (write a F) ρ) (assigned a w) r t x =
      F (slot a w r t x) := by
  have hi := List.idxOf_lt_length_of_mem h
  have he : (slots a).get ⟨_,hi⟩ = slot a w r t x := read_idx h
  simp only [archive,atMoves,assigned,atTri,mapTri,mapXY,Term.eval,
    EH26.Sweep.Scalar.extend,dif_pos hi,write,he]
  rfl

end EH26.Geo.Words.Game.Render
