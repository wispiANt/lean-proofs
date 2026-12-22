module

public import EH26.FrameFlat
public import EH26.Value55

/-! On a fixed selection, a match of the field observations
suffices to lift an entire template of common and local group entries.
The same lifted entries serve every formula tested on this report. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Value55
open Std Lean.Grind Linear Trajectory Cert50
open scoped Classical
variable {C G M I : Type} [IntModule G] [IntModule M]

/-- Restore the site blocks of a joint lift. The projection formulation
also handles repetitions in the index list. -/
private theorem sites (xs : List Index) (b : Index → List M) (zs : List G)
    (len : zs.length = (xs.flatMap b).length) :
    ∃ f : Index → List G, (∀ i ∈ xs, (f i).length = (b i).length) ∧
      Project zs (xs.flatMap b) (xs.flatMap f) (xs.flatMap b) := by
  have atSite (i : Index) : ∃ z, i ∈ xs → Project zs (xs.flatMap b) z (b i) := by
    by_cases m : i ∈ xs
    · obtain ⟨z,h⟩ := Linear.block xs b len i m
      exact ⟨z,fun _ => h⟩
    exact ⟨[],fun h => False.elim (m h)⟩
  obtain ⟨f,h⟩ := Classical.axiomOfChoice atSite
  exact ⟨f,fun i m => (h i m).1,Project.collect xs f b h⟩

variable [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]

/-- A template consists of the prescribed marks in label order together
with the group records. It need not be realized in a valued field. -/
def template (c : Index → C) (xs : List Index) (b : Entries M) (ms : Marks M) : Slate C M :=
  ⟨b.common,xs.map (fun i => (c i,b.site i)),ms⟩

variable (U : Ultra I) {cap : I → Nat} (tall : Tall U cap) (d : Divisible M)
  (T : Tests) (c : Index → C) (t : Index → Tape (Scalar U))
  (xs : List Index) (b : Entries M) (ms : Marks M)

local notation "seen" => List.flatMap (actual (valuation U) T t) (parts xs)
local notation "goalReport" => Slate.report (template c xs b ms)

include tall d
theorem lift_report
    (signs : (seen).map Prod.fst = ms.map Prod.fst)
    (same : cone (Cert50.nonzero (seen)) = cone (Cert50.nonzero ms)) :
    ∃ a : Entries (Gamma U), (selected (valuation U) T c t a xs).report = goalReport := by
  have base : (Cert50.nonzero (seen)).length = (Cert50.nonzero ms).length := by
    rw [← Word53.count_ok,← Word53.count_ok,signs]
  obtain ⟨zs,len,all⟩ := Linear.joint U tall d same (b.common ++ xs.flatMap b.site)
  obtain ⟨q,r,rfl,lq,lr⟩ := Linear.split len
  obtain ⟨f,hf,pr⟩ := sites xs b.site r lr
  have top := (Project.head (c:=Cert50.nonzero (seen)) (d:=Cert50.nonzero ms) len)
  have obs := Project.tail len base
  have common := top.trans (Project.head lq)
  have localData := top.trans ((Project.tail lq lr).trans pr)
  have linear := ((obs.append common).append localData).same all
  have sizes : xs.map (fun i => (f i).length) = xs.map (fun i => (b.site i).length) :=
    List.map_congr_left hf
  refine ⟨⟨q,f⟩,?_⟩
  simp only [selected,template,Slate.report,List.map_map,Function.comp_def,
    List.flatMap_map,lq,sizes,signs,linear]

end EH26.Frame.Value55
