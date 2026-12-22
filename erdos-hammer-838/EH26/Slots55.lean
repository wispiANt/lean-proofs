module

public import EH26.Group54
public import EH26.Joint54
public import EH26.Pivot54

/-! Offsets in a one-position lookup. The option column precedes its
value packet. The old site entries precede the protected column. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Slots55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Initial54
variable {A B F Z Y : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  (M : Scheme F A B (Group F) Z Y) (back : Bool) (a : Entries (Group F))

def offset (m : Nat) := a.common.length + M.q.length + m

def alt (m : Nat) (c b : B) := offset M a m + M.dim c + M.widths (M.cut b)

def packet (x : Index) := (M.store back a).common ++ (M.store back a).site x

theorem col {n : Nat} (p : Col (Group F) n) (pre post : List (Group F)) (r : Fin n) :
    Valued.coordinate (pre ++ vector p ++ post) (pre.length+r.val) = p r := by
  have h : r.val < (vector p).length := by simp [vector]
  have e := stored pre (vector p) post ⟨r.val,h⟩
  simpa [vector] using e.symm

variable {m : Nat} (size : ∀ x, (a.site x).length = m)
include size

theorem current (x : Index) (r : Fin (M.dim (M.color (direction back x)))) :
    Valued.coordinate (packet M back a x) (offset M a m + r.val) =
      M.u (direction back x) r := by
  let i := direction back x
  have h := col (M.u i) (a.common ++ M.q ++ a.site x)
    (M.colors.flatMap (M.block i) ++ M.padding i) r
  simpa only [i,Nat.add_assoc,packet,Scheme.store,offset,List.length_append,size,List.append_assoc] using h

theorem option (lengths : ∀ i b, (M.optionQ i b).length = M.q.length) (x : Index) (b : B) :
    let i := direction back x
    let off := alt M a m (M.color i) b
    let u := Valued.coordinate (packet M back a x)
    (∀ r : Fin (M.dim b), u (off + r.val) = M.optionCol i b r) ∧
      atSlots u (off + M.dim b) (M.optionQ i b) := by
  intro i off u
  obtain ⟨tail,split⟩ := M.splitAt b
  let pre := a.common ++ M.q ++ a.site x ++ vector (M.u i) ++ (M.cut b).flatMap (M.block i)
  let post := tail.flatMap (M.block i) ++ M.padding i
  have len : pre.length = off := by
    simp only [pre,off,alt,offset,List.length_append,size,M.blocks lengths,vector,List.length_map,
      List.length_finRange]
  have e : u = Valued.coordinate (pre ++ vector (M.optionCol i b) ++ M.optionQ i b ++ post) := by
    simp only [i,u,packet,Scheme.store,pre,post,split,List.flatMap_append,List.flatMap_cons,
      Scheme.block,List.append_assoc]
  rw [e,← len]
  constructor
  · intro r
    simpa only [List.append_assoc] using col (M.optionCol i b) pre (M.optionQ i b ++ post) r
  · simpa only [List.length_append,vector,List.length_map,List.length_finRange] using
      stored (pre ++ vector (M.optionCol i b)) (M.optionQ i b) post

end EH26.Frame.Slots55
