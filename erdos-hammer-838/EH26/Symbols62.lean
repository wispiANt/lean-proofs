module

public import EH26.Sampled59
public import EH26.Symbols61
public import EH26.Syntax60

/-! Install the formal template in the physical packet layout. The old
prefix remains in place, followed by the selected column and a block
for each possible answer, with padding after the last block. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Symbols62
open Std Lean.Grind Linear Trajectory Cert50 Syntax60 AtlasVisit56 Describe60
open Sweep Sweep.Flags Symbols61
open EH26.Sweep.Scalar.Field (Sign)
open scoped Classical

def mark {M : Type} [Zero M] : List Sign → List M → Marks M
  | [], _ => []
  | s::ss, xs => if s = .zero then (s,0) :: mark ss xs
      else (s,xs.headD 0) :: mark ss xs.tail

theorem signs {M : Type} [Zero M] (ss : List Sign) (xs : List M) :
    (mark ss xs).map Prod.fst = ss := by
  induction ss generalizing xs with
  | nil => rfl
  | cons s ss ih => by_cases h : s = .zero <;> simp [mark,h,ih]

theorem values {M : Type} [Zero M] (ss : List Sign) (xs : List M)
    (h : Word53.countNZ ss = xs.length) : Cert50.nonzero (mark ss xs) = xs := by
  induction ss generalizing xs with
  | nil => simp [Word53.countNZ] at h; exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons s ss ih =>
    by_cases e : s = .zero
    · have a := ih xs (by simpa [Word53.countNZ,e] using h)
      simpa [mark,e,Cert50.nonzero] using a
    cases xs with
    | nil => simp [Word53.countNZ,e] at h
    | cons x xs =>
      have a := ih xs (by simpa [Word53.countNZ,e] using h)
      simp [mark,e,Cert50.nonzero] at a ⊢
      exact a

variable {A B I K J H L D : Type} {a r : Nat}
  [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  [DecidableEq K] [DecidableLT K]
  (C : Cert A B) (U : Ultra I) (p : Input C U (Formal Nat K))
  (m : Pivot57.Menu a r D L H) (t : Keys J L) (b : Blocks a J H) (β : Basis H K)
  (code : B → Fin a) (ss : (Nat → B) → List Sign)
local notation "M" => Formal Nat K
local notation "v" => Symbols61.value t β

structure Sizes : Prop where
  oldCommon : ∀ f, (p.entries f).common.length = C.recipe.oldCommon
  oldLocal : ∀ f x, ((p.entries f).site x).length = C.recipe.oldLocal
  common : b.common.length = C.size
  column : ∀ i c, (b.column i (code c)).length = C.layout.dim c
  optionCol : ∀ i c d, (b.optionCol i (code c) (code d)).length = C.layout.dim d
  optionQ : ∀ i c d, (b.optionQ i (code c) (code d)).length = C.size

def block (i : Nat) (c d : B) :=
  (b.optionCol i (code c) (code d)).map v ++ (b.optionQ i (code c) (code d)).map v

def pad (c : B) : List M :=
  List.replicate ((C.l.new.map C.layout.dim).sum - C.layout.dim c) 0

def entries (f : Nat → B) : Entries M where
  common := (p.entries f).common ++ b.common.map v
  site x :=
    let i := p.rank x
    (p.entries f).site x ++ (b.column i (code (f i))).map v ++
      C.l.new.flatMap (block t b β code i (f i)) ++ pad (K := K) C (f i)

def input : Input C U M :=
  { p with
    entries := entries C U p t b β code
    marks := fun f => mark (ss f) (Symbols61.lower m t b β p.xs.length (code ∘ f)) }

local notation "q" => input C U p m t b β code ss
variable (size : Sizes C U p b code)
include size

theorem lengths (f : Nat → B) :
    ((q).entries f).common.length = C.recipe.oldCommon + C.size := by
  simp [input,entries,size.oldCommon,size.common]

theorem blocks (i : Nat) (c : B) (ds : List B) :
    (ds.flatMap (block t b β code i c)).length = C.widths ds := by
  simp [List.length_flatMap,block,size.optionCol,size.optionQ,Cert.widths]

theorem width (f : Nat → B) (x : Index) :
    (((q).entries f).site x).length =
      C.recipe.oldLocal + (C.l.new.map C.layout.dim).sum + C.widths C.l.new := by
  have le : C.layout.dim (f (p.rank x)) ≤ (C.l.new.map C.layout.dim).sum := by
    obtain ⟨xs,ys,e⟩ := List.append_of_mem (C.l.allB (f (p.rank x)))
    rw [e,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons]
    omega
  simp only [input,entries,List.length_append,List.length_map,size.oldLocal,size.column,
    blocks C U p t b β code size,pad,List.length_replicate]
  omega

variable (base : Fin C.m → Scalar U)
local notation "gm" => Syntax60.game C U base M (q)

theorem column (f : Nat → B) (i : Nat) (hi : i < p.xs.length) :
    (gm).col f i = (b.column i (code (f i))).map v := by
  let pre := (p.entries f).common ++ b.common.map v ++ (p.entries f).site (p.loc i)
  let post := C.l.new.flatMap (block t b β code i (f i)) ++ pad (K := K) C (f i)
  let cur := (b.column i (code (f i))).map v
  have h := Sampled59.listAt_slots _ _ _ (Forward56.stored pre cur post)
  simpa only [Syntax60.game,input,packet,entries,p.inv i hi,pre,cur,post,
    List.length_append,List.length_map,size.common,size.column,size.oldCommon,size.oldLocal,
    Cert.offset,Nat.add_assoc,List.append_assoc] using h

theorem option (f : Nat → B) (i : Nat) (hi : i < p.xs.length) (d : B) :
    (gm).optionCol f i d = (b.optionCol i (code (f i)) (code d)).map v ∧
    (gm).optionQ f i d = (b.optionQ i (code (f i)) (code d)).map v := by
  let cut := (List.append_of_mem (C.l.allB d)).choose
  obtain ⟨tail,split⟩ : ∃ tail, C.l.new = cut ++ d :: tail :=
    (List.append_of_mem (C.l.allB d)).choose_spec
  let pre := (p.entries f).common ++ b.common.map v ++ (p.entries f).site (p.loc i) ++
    (b.column i (code (f i))).map v ++ cut.flatMap (block t b β code i (f i))
  let post := tail.flatMap (block t b β code i (f i)) ++ pad (K := K) C (f i)
  let col := (b.optionCol i (code (f i)) (code d)).map v
  let vals := (b.optionQ i (code (f i)) (code d)).map v
  have len : pre.length = C.alt (f i) d := by
    simp only [pre,List.length_append,List.length_map,size.common,size.oldCommon,
      size.oldLocal,size.column,blocks C U p t b β code size,Cert.alt,Cert.offset,cut]
  have e : packet C U M (q) ((q).entries f) i = pre ++ col ++ vals ++ post := by
    simp only [packet,input,entries,p.inv i hi,pre,col,vals,post,split,List.flatMap_append,
      List.flatMap_cons,block,List.append_assoc]
  change listAt (Valued.coordinate (packet C U M (q) ((q).entries f) i)) _ _ = _ ∧
    listAt (Valued.coordinate (packet C U M (q) ((q).entries f) i)) _ _ = _
  rw [e]
  constructor
  · simpa only [len,List.append_assoc,col,List.length_map,size.optionCol] using
      Sampled59.listAt_slots _ _ _ (Forward56.stored pre col (vals ++ post))
  · simpa only [List.length_append,len,col,vals,List.length_map,size.optionCol,size.optionQ] using
      Sampled59.listAt_slots _ _ _ (Forward56.stored (pre ++ col) vals post)

theorem common (f : Nat → B) : (gm).common f = b.common.map v := by
  change ((p.entries f).common ++ b.common.map v).drop C.recipe.oldCommon = _
  rw [← size.oldCommon f,List.drop_left]

local notation "fg" => Symbols61.game m t b β (gm) code

theorem earlier (f : Nat → B) (i : Nat) (hi : i < p.xs.length) :
    Direct59.earlier (gm) f i = Direct59.earlier (fg) f i := by
  rw [Direct59.earlier,Direct59.earlier,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact column C U p m t b β code ss size base f j
    (Nat.lt_trans (List.mem_range.mp (List.mem_reverse.mp hj)) hi)

omit size in
theorem stable (f g : Nat → B) (h : ss f = ss g) :
    ((q).marks f).map Prod.fst = ((q).marks g).map Prod.fst := by
  simp [input,signs,h]

variable (counts : ∀ f : Nat → B, Word53.countNZ (ss f) =
  (Symbols61.lower m t b β p.xs.length (code ∘ f)).length)
include counts

omit size in
theorem lower (f : Nat → B) : (gm).lower f = (fg).lower f :=
  values (ss f) _ (counts f)

end EH26.Frame.Symbols62
