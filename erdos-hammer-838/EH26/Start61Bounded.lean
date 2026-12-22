module

public import EH26.Start61

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Start61
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
open Syntax60 Erdos838.Sweep
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "V" => valuation U

variable {width : Nat} {extra : Word53.Source B} {resp : Rank54.Program B}
  (shape : Shape C width extra resp)
  (M : Type) [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
  [Lean.Grind.OrderedAdd M] (p : Input C U M)
  {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
  (fam : Family C U M p) (base : Fin C.m → Scalar U)

local notation "gm" => game C U base M p

local notation "bd" => board C U base (tapes C U M p)
local notation "dt" => Game.data (gm) (bd) V
local notation "reportOf" => fun f : Nat → B =>
  Slate.report (Value55.template (f ∘ p.rank) p.xs (p.entries f) (p.marks f))

def Pinned :=
  ∀ (h : List (Visit (Fin C.l.width → K) B)) f y, h.length < (gm).n → (dt).Ready h f y →
    ∀ col q : B → List (Gamma U),
      (∀ b, (col b).length = ((gm).optionCol f h.length b).length) →
      (∀ b, (q b).length = ((gm).optionQ f h.length b).length) →
      cone ((bd).colors.flatMap (fun b => col b ++ q b) ++
        ((gm).older ++ ((dt).actual f y h ++ (gm).q y))) =
      cone ((gm).Extra (bd) f h.length ++ ((gm).lower f ++
        ((dt).predicted f h ++ (gm).common f))) →
      ∃ g : Entries (Gamma U), ∃ pre : List (Gamma U),
        (Value55.selected V C.tests (f ∘ p.rank) p.tape g p.xs).report = (reportOf) f ∧
        g.common = pre ++ (gm).q y ∧ pre.length = C.recipe.oldCommon ∧
        (∀ x ∈ h, (bd).u V x.i (f x.i) x.z y =
          listAt (Valued.coordinate (packet C U M p g x.i))
            (C.offset) (C.layout.dim (f x.i))) ∧
        ∀ b, (gm).allowed h.length b →
          let v := Valued.coordinate (packet C U M p g h.length)
          let off := C.alt (f h.length) b
          listAt v off (C.layout.dim b) = col b ∧
          listAt v (off + C.layout.dim b) C.size = q b

private theorem columns {G : Type} {n : Nat} (c : Fin n → G) (v : Nat → G) (off : Nat) :
    (List.finRange n).map c = listAt v off n ↔ c = colAt v off n := by
  simp only [List.finRange,listAt]
  constructor
  · intro h
    funext i
    have hh := congrArg (fun a : List G => a[i.val]?) h
    simpa [i.isLt] using! hh
  · rintro rfl
    apply List.ext_getElem (by simp)
    intros; simp [colAt]


theorem pinned {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
    (sizes : ∀ f, (p.entries f).common.length = C.recipe.oldCommon + C.size) :
    Pinned C U M p base := by
  intro h f y hi ready col q lc lq same
  obtain ⟨lo,lp,lv⟩ := Syntax60.lengths C U base M p sizes h f y ready
  let c (b : B) := col b ++ q b
  let d (b : B) := (gm).optionCol f h.length b ++ (gm).optionQ f h.length b
  have lens (b : B) (_ : b ∈ (bd).colors) : (c b).length = (d b).length := by
    simp only [c,d,List.length_append,lc,lq]
  have le : ((bd).colors.flatMap c).length = ((gm).Extra (bd) f h.length).length := by
    change _ = ((bd).colors.flatMap d).length
    rw [List.length_flatMap,List.length_flatMap,List.map_congr_left lens]
  let u := (dt).actual f y h ++ (gm).q y
  let v := (dt).predicted f h ++ (gm).common f
  have lu : u.length = v.length := by simp only [u,v,List.length_append,lp,lv]
  have lr : ((gm).older ++ u).length = ((gm).lower f ++ v).length := by
    simp only [List.length_append,lo,lu]
  have tailView := Project.tail le lr
  have obs := tailView.trans (Project.head lo)
  obtain ⟨g,rep,X,Y,all,orig,comm,sites⟩ := Value55.over U tall div C.tests (f ∘ p.rank)
    p.tape p.xs (p.entries f) (p.marks f) p.nd ready.signs same
    (by simp only [List.length_append,lo,lp,lv]; exact congrArg (· + _) le) obs
  have pastQ := orig.trans (tailView.trans (Project.tail lo lu))
  have past := pastQ.trans (Project.head lp)
  have record := pastQ.trans (Project.tail lp lv)
  have suffix := Project.suffixEq all comm C.recipe.oldCommon record
  have place (i : Nat) (lt : i < p.xs.length) :
      Project X Y (packet C U M p g i) (packet C U M p (p.entries f) i) := by
    obtain ⟨k,hk⟩ := p.get i lt
    exact comm.append (sites _ (hk ▸ List.get_mem p.xs ⟨p.rankPos i,k⟩))
  refine ⟨g,g.common.take C.recipe.oldCommon,rep,?_,?_,?_,?_⟩
  · rw [← suffix,List.take_append_drop]
  · rw [List.length_take,comm.1,sizes]; omega
  · intro x hx
    have view := Project.pick h (fun z => (bd).u V z.i (f z.i) z.z y)
      (fun z => (gm).col f z.i) (by
        intro z _
        simp [Atlas.u,board,Syntax60.matrices,Matrices.atlas,game,listAt]) past x hx
    exact (Project.readAt all (place x.i (Nat.lt_trans (ready.records x hx).1 hi))
      (C.offset) (C.layout.dim (f x.i)) view).symm
  · intro b _
    have both := Project.pick (bd).colors c d lens (orig.trans (Project.head le)) b (C.l.allB b)
    let off := C.alt (f h.length) b
    exact ⟨Project.readAt all (place _ hi) off (C.layout.dim b) (both.trans (Project.head (lc b))),
      Project.readAt all (place _ hi) (off + C.layout.dim b) C.size
        (both.trans (Project.tail (lc b) (lq b)))⟩

/-- Local obligation left to the decoder of transition formulas. -/
def Response (width : Nat) (extra : Word53.Source B) (resp : Rank54.Program B) :=
  ∀ (f : Nat → B) (g : Entries (Gamma U)) (pre : List (Gamma U))
    (i : Nat) (_hi : i < p.xs.length) (_allow : C.l.prior (f i) = p.old i)
    (y : State C U) (_hy : (gm).cell i y)
    (_packed : g.common = pre ++ (gm).q y) (_old : pre.length = C.recipe.oldCommon)
    (_regular : Regular C U width p.tape p.xs)
    (_common : ∀ k : Fin p.xs.length, Common C U (read [p.tape (p.xs.get k)]) base)
    (_sites : Value55.holds V extra (f ∘ p.rank) p.tape g p.xs)
    (_pass : Value55.rankHolds V resp (f ∘ p.rank) p.tape g p.xs)
    (n : Nat) (_le : n ≤ bound (bd).dim (bd).colors) (r : Nat → Nat) (_lt : ∀ j < n, r j < i),
    ∃ u : Fin C.l.width → K, ∀ b, (gm).allowed i b →
      ∃ y' : State C U, (gm).cell (i+1) y' ∧ (bd).valid i b u y' ∧
        EH26.Frame.values V ((bd).coords b y' i u) =
          colAt (Valued.coordinate (packet C U M p g i))
            (C.alt (f i) b) (C.layout.dim b) ∧
        (gm).q y' = listAt (Valued.coordinate (packet C U M p g i))
          (C.alt (f i) b + C.layout.dim b) C.size ∧
        ∀ j < n, Protects V ((bd).change (f (r j)) y y')
          (colAt (Valued.coordinate (packet C U M p g (r j)))
            (C.offset) (C.layout.dim (f (r j))))

include tall div shape fam in
theorem bounded
    (common : ∀ k : Fin p.xs.length, Common C U (read [p.tape (p.xs.get k)]) base)
    (response : Response C U M p base width extra resp) :
  ∀ (h : List (Visit (Fin C.l.width → K) B)) f y, h.length < (gm).n → (dt).Ready h f y →
    ∀ col q : B → List (Gamma U),
      (∀ b, (col b).length = ((gm).optionCol f h.length b).length) →
      (∀ b, (q b).length = ((gm).optionQ f h.length b).length) →
      cone ((bd).colors.flatMap (fun b => col b ++ q b) ++
        ((gm).older ++ ((dt).actual f y h ++ (gm).q y))) =
      cone ((gm).Extra (bd) f h.length ++ ((gm).lower f ++
        ((dt).predicted f h ++ (gm).common f))) →
      ∀ r : List (Visit (Fin C.l.width → K) B), r ⊆ h → r.length ≤ bound (bd).dim (bd).colors →
        ∃ (z : Fin C.l.width → K) (out : B → State C U), ∀ b, (gm).allowed h.length b →
          (gm).cell (h.length+1) (out b) ∧ (bd).valid h.length b z (out b) ∧
          (bd).u V h.length b z (out b) = col b ∧ (gm).q (out b) = q b ∧
          ∀ x ∈ r, Protects V ((bd).change (f x.i) y (out b))
            (EH26.Frame.values V ((bd).coords (f x.i) y x.i x.z)) := by
  intro h f y hi ready col q lc lq same
  obtain ⟨g,pre,eq,packed,old,past,opt⟩ := pinned C U M p base tall div fam.lengths h f y hi ready col q lc lq same
  have sz : g.common.length = C.recipe.oldCommon + C.size := by
    simp [packed,old,game,Syntax60.proposed,Cert.size,Forward56.valuesOf]
  obtain ⟨regular,_,sites,rank⟩ := decode C U shape (Valued.second U tall)
    (f ∘ p.rank) p.tape p.xs ⟨0,p.pos⟩ g sz (by rw [eq]; exact (fam.checked f).1)
  intro r sub le
  let dummy : Visit (Fin C.l.width → K) B := ⟨0,fun _ => 0,C.l.dummy⟩
  let j (k : Nat) := (r.getD k dummy).i
  have at_k (k : Nat) (hk : k < r.length) : r.getD k dummy = r[k] := by
    simp [List.getD_eq_getElem?_getD,hk]
  have early (k : Nat) (hk : k < r.length) : j k < h.length := by
    unfold j
    rw [at_k k hk]
    exact (ready.records _ (sub (List.getElem_mem hk))).1
  obtain ⟨u,res⟩ := response f g pre h.length hi
    (ready.allowed _ hi) y ready.cell packed old regular common sites rank r.length le j early
  let out (b : B) := if hb : (gm).allowed h.length b then (res b hb).choose else y
  refine ⟨u,out,fun b hb => ?_⟩
  have spec := (res b hb).choose_spec
  rw [show (res b hb).choose = out b by simp only [out,dif_pos hb]] at spec
  obtain ⟨cell',valid,coords,record,safe⟩ := spec
  refine ⟨cell',valid,?_,record.trans (opt b hb).2,fun x hx => ?_⟩
  · rw [← (opt b hb).1]
    exact (columns _ _ _).mpr coords
  · obtain ⟨k,hk,hx'⟩ := List.mem_iff_getElem.mp hx
    have hs := safe k hk
    have idx : j k = x.i := by unfold j; rw [at_k k hk,hx']
    rw [idx] at hs
    have e := (columns (n:=C.layout.dim (f x.i)) _ _ _).mp (past x (sub hx))
    rw [← e] at hs
    exact hs

end EH26.Frame.Start61
