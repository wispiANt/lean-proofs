module

public import EH26.AtlasVisit56
public import EH26.LiftFixed56

/-! Pin blocks by comparing their integer rows in the same lift. The
observation block may be anywhere in the joint vector. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Linear.Project
open Std Lean.Grind Trajectory Cert50
variable {G M : Type} [IntModule G] [IntModule M] {X a u : List G} {Y b v : List M}

theorem pick {C : Type} (cs : List C) (f : C → List G) (g : C → List M)
    (len : ∀ i ∈ cs, (f i).length = (g i).length)
    (p : Project X Y (cs.flatMap f) (cs.flatMap g)) (i : C) (mem : i ∈ cs) :
    Project X Y (f i) (g i) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at p
    have lc := len c List.mem_cons_self
    rcases List.mem_cons.mp mem with eq | m
    · subst i; exact p.trans (head lc)
    have h := p.1
    rw [List.length_append,List.length_append,lc] at h
    exact ih (fun j hj => len j (List.mem_cons_of_mem c hj))
      (p.trans (tail lc (Nat.add_left_cancel h))) m

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]

theorem coincide (same : cone X = cone Y) (p : Project X Y a b) (q : Project X Y u v)
    (i j : Nat) (eq : b.getD i 0 = v.getD j 0) : a.getD i 0 = u.getD j 0 := by
  obtain ⟨r,ra,rb⟩ := p.2 (unit i)
  obtain ⟨s,su,sv⟩ := q.2 (unit j)
  have e := comparison same r s
  have d := comparison same s r
  rw [ra,su,rb,sv,dot_unit,dot_unit,dot_unit,dot_unit,eq] at e d
  rcases LinearOrder.trichotomy (a.getD i 0) (u.getD j 0) with lt | same | gt
  · exact False.elim (Preorder.lt_irrefl _ (e.mp lt))
  · exact same
  · exact False.elim (Preorder.lt_irrefl _ (d.mp gt))

theorem readAt (same : cone X = cone Y) (p : Project X Y a b) (off n : Nat)
    (q : Project X Y u (AtlasVisit56.listAt (Valued.coordinate b) off n)) :
    AtlasVisit56.listAt (Valued.coordinate a) off n = u := by
  have lu : u.length = n := by simpa [AtlasVisit56.listAt] using q.1
  apply List.ext_getElem (by simp [AtlasVisit56.listAt,lu])
  intro i _ hi
  have lt : i < n := lu ▸ hi
  have e := coincide same p q (off+i) i (by
    simp [List.getD_eq_getElem?_getD,AtlasVisit56.listAt,Valued.coordinate,lt])
  simpa [List.getD_eq_getElem?_getD,AtlasVisit56.listAt,Valued.coordinate,hi] using e

theorem suffixEq (same : cone X = cone Y) (p : Project X Y a b) (off : Nat)
    (q : Project X Y u (b.drop off)) : a.drop off = u := by
  apply List.ext_getElem (by rw [q.1,List.length_drop,List.length_drop,p.1])
  intro i hi hj
  have h := coincide same p q (off+i) i (by simp [List.getD_eq_getElem?_getD])
  have lt : off+i < a.length := by rw [List.length_drop] at hi; omega
  simpa [List.getD_eq_getElem?_getD,hj,lt] using h

end EH26.Frame.Linear.Project

namespace EH26.Frame.Value55
open Std Lean.Grind Linear Trajectory Cert50
open scoped Classical
variable {C M I : Type} [IntModule M] [LE M] [LT M] [LawfulOrderLT M]
  [IsLinearOrder M] [OrderedAdd M]
  (U : Ultra I) {cap : I → Nat} (tall : Tall U cap) (d : Divisible M)
  (T : Tests) (c : Index → C) (t : Index → Tape (Scalar U))
  (xs : List Index) (b : Entries M) (ms : Marks M)
local notation "seen" => List.flatMap (actual (valuation U) T t) (parts xs)

include tall d in
theorem over (nd : xs.Nodup) (signs : (seen).map Prod.fst = ms.map Prod.fst)
    {a : List (Gamma U)} {h : List M} (same : cone a = cone h)
    (len : a.length = h.length)
    (view : Project a h (Cert50.nonzero (seen)) (Cert50.nonzero ms)) :
    ∃ g : Entries (Gamma U), (selected (valuation U) T c t g xs).report =
      (template c xs b ms).report ∧
      ∃ X Y, cone X = cone Y ∧ Project X Y a h ∧ Project X Y g.common b.common ∧
        ∀ i ∈ xs, Project X Y (g.site i) (b.site i) := by
  obtain ⟨zs,lz,all⟩ := Linear.joint U tall d same (b.common ++ xs.flatMap b.site)
  obtain ⟨q,r,rfl,lq,lr⟩ := Linear.split lz
  obtain ⟨f,hf,eq⟩ := Linear.blocks xs nd b.site r lr
  subst r
  have top := Project.head (c:=a) (d:=h) lz
  have orig := Project.tail lz len
  have comm := top.trans (Project.head lq)
  have rest := top.trans (Project.tail lq lr)
  refine ⟨⟨q,f⟩,?_,_,_,all,orig,comm,Project.pick xs f b.site hf rest⟩
  have linear := (((orig.trans view).append comm).append rest).same all
  have sizes : xs.map (fun i => (f i).length) = xs.map (fun i => (b.site i).length) :=
    List.map_congr_left hf
  simp only [selected,template,Slate.report,List.map_map,Function.comp_def,
    List.flatMap_map,lq,sizes,signs,linear]

end EH26.Frame.Value55
