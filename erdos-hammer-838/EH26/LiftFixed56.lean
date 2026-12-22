module

public import EH26.Value55Lift

/-! Lift a template **over entries that are
already fixed**. On a later visit the actual observation values, the
earlier coordinate values and the incoming q are given. If these fixed
actual entries together with the observations have the linear type of
the corresponding template entries together with the prescribed marks,
then the whole template lifts with the designated slots taking exactly
the fixed values. The equalities follow from the linear type itself, so
no separate bookkeeping of the lifted values is needed. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Linear
open Std Lean.Grind Trajectory EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {G M : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M]

/-- The row reading one coordinate. -/
def unit (j : Nat) : Row := List.replicate j 0 ++ [1]

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem dot_unit (j : Nat) (xs : List G) : dot (unit j) xs = xs.getD j 0 := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change (1:Int) • x + 0 = x
      rw [IntModule.one_zsmul,AddCommMonoid.add_zero]
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change (0:Int) • x + dot (unit j) xs = xs.getD j 0
      rw [IntModule.zero_zsmul,AddCommMonoid.zero_add,ih]

/-- A linear type determines all coordinate equalities. -/
theorem getD_eq_of_cone {xs : List G} {ys : List M} (h : cone xs = cone ys) (j k : Nat)
    (e : ys.getD j 0 = ys.getD k 0) : xs.getD j 0 = xs.getD k 0 := by
  have h1 := comparison h (unit j) (unit k)
  have h2 := comparison h (unit k) (unit j)
  rw [dot_unit,dot_unit,dot_unit,dot_unit,e] at h1 h2
  have n1 : ¬ xs.getD j 0 < xs.getD k 0 := fun l => Preorder.lt_irrefl _ (h1.mp l)
  have n2 : ¬ xs.getD k 0 < xs.getD j 0 := fun l => Preorder.lt_irrefl _ (h2.mp l)
  rcases LinearOrder.trichotomy (xs.getD j 0) (xs.getD k 0) with lt | eq | gt
  · exact False.elim (n1 lt)
  · exact eq
  · exact False.elim (n2 gt)

section
variable {I : Type} (U : Ultra I) {cap : I → Nat} (tall : Tall U cap) (d : Divisible M)

include tall d in
/-- Joint lifting over a fixed vector, with designated slots. The fixed
actual entries `fx` stand at positions `S` of the template `T`. -/
theorem lift_fixed {fx obs : List (Gamma U)} {ms : List M}
    (T : List M) (S : List Nat) (hS : ∀ k ∈ S, k < T.length)
    (lf : fx.length = S.length) (lo : obs.length = ms.length)
    (same : cone (fx ++ obs) = cone (S.map (fun k => T.getD k 0) ++ ms)) :
    ∃ zs : List (Gamma U), zs.length = T.length ∧
      (∀ k (hk : k < S.length), zs.getD S[k] 0 = fx.getD k 0) ∧
      cone (zs ++ obs) = cone (T ++ ms) := by
  obtain ⟨zs,lz,all⟩ := joint U tall d same T
  refine ⟨zs,lz,fun k hk => ?_,?_⟩
  · have lt : S[k] < T.length := hS _ (List.getElem_mem hk)
    have lt' : S[k] < zs.length := lz ▸ lt
    have lk : k < fx.length := lf ▸ hk
    have e : (T ++ (S.map (fun k => T.getD k 0) ++ ms)).getD S[k] 0 =
        (T ++ (S.map (fun k => T.getD k 0) ++ ms)).getD (T.length + k) 0 := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simpa using hk : k < (S.map _).length),
        List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some]
    have r := getD_eq_of_cone all _ _ e
    rw [← lz] at r
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt',
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_append_left lk] using r
  · have lm : fx.length = (S.map (fun k => T.getD k 0)).length := by simp [lf]
    exact ((Project.head lz).append
      ((Project.tail lz (by simp [lm,lo])).trans (Project.tail lm lo))).same all
end

/-- Split a list into consecutive site blocks along a duplicate-free
list of sites. -/
theorem blocks {A H N : Type} (xs : List A) (nd : xs.Nodup) (b : A → List N)
    (r : List H) (len : r.length = (xs.flatMap b).length) :
    ∃ f : A → List H, (∀ i ∈ xs, (f i).length = (b i).length) ∧ xs.flatMap f = r := by
  induction xs generalizing r with
  | nil =>
    simp only [List.flatMap_nil,List.length_nil,List.length_eq_zero_iff] at len
    exact ⟨fun _ => [],by simp,by simp [len]⟩
  | cons x xs ih =>
    obtain ⟨nx,nd'⟩ := List.nodup_cons.mp nd
    simp only [List.flatMap_cons,List.length_append] at len
    obtain ⟨f,hf,eq⟩ := ih nd' (r.drop (b x).length) (by simp [len])
    refine ⟨fun i => if i = x then r.take (b x).length else f i,?_,?_⟩
    · intro i m
      by_cases e : i = x
      · subst e; simp; omega
      · simp only [e,if_false]
        exact hf i ((List.mem_cons.mp m).resolve_left e)
    · have same : xs.flatMap (fun i => if i = x then r.take (b x).length else f i) =
          xs.flatMap f := by
        unfold List.flatMap
        apply congrArg List.flatten
        apply List.map_congr_left
        intro i m
        have : i ≠ x := fun h => nx (h ▸ m)
        simp [this]
      simp only [List.flatMap_cons,if_true,same,eq,List.take_append_drop]

end EH26.Frame.Linear

namespace EH26.Frame.Value55
open Std Lean.Grind Linear Trajectory Cert50 EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {C M I : Type} [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M]
  [OrderedAdd M]
  (U : Ultra I) {cap : I → Nat} (tall : Tall U cap) (d : Divisible M)
  (T : Tests) (c : Index → C) (t : Index → Tape (Scalar U))
  (xs : List Index) (b : Entries M) (ms : Marks M)

local notation "seen" => List.flatMap (actual (valuation U) T t) (parts xs)
local notation "goalReport" => Slate.report (template c xs b ms)
local notation "flat" => b.common ++ xs.flatMap b.site

include tall d in
/-- Value55.lift_report over fixed entries. On a duplicate-free selection,
lift a whole template report so that designated positions of the
flattened entries `common ++ sites` take prescribed actual values. -/
theorem lift_report_fixed (nd : xs.Nodup)
    (signs : (seen).map Prod.fst = ms.map Prod.fst)
    (S : List Nat) (hS : ∀ k ∈ S, k < (flat).length) (fx : List (Gamma U))
    (lf : fx.length = S.length)
    (same : cone (fx ++ Cert50.nonzero (seen)) =
      cone (S.map (fun k => (flat).getD k 0) ++ Cert50.nonzero ms)) :
    ∃ a : Entries (Gamma U), (selected (valuation U) T c t a xs).report = goalReport ∧
      a.common.length = b.common.length ∧
      ∀ k (hk : k < S.length), (a.common ++ xs.flatMap a.site).getD S[k] 0 = fx.getD k 0 := by
  have base : (Cert50.nonzero (seen)).length = (Cert50.nonzero ms).length := by
    rw [← Word53.count_ok,← Word53.count_ok,signs]
  obtain ⟨zs,len,slots,all⟩ := lift_fixed U tall d flat S hS lf base same
  obtain ⟨q,r,rfl,lq,lr⟩ := Linear.split len
  obtain ⟨f,hf,eq⟩ := blocks xs nd b.site r lr
  subst eq
  have top := (Project.head (c:=Cert50.nonzero (seen)) (d:=Cert50.nonzero ms) len)
  have obs := Project.tail len base
  have common := top.trans (Project.head lq)
  have localData := top.trans (Project.tail lq lr)
  have linear := ((obs.append common).append localData).same all
  have sizes : xs.map (fun i => (f i).length) = xs.map (fun i => (b.site i).length) :=
    List.map_congr_left hf
  refine ⟨⟨q,f⟩,?_,lq,fun k hk => ?_⟩
  · simp only [selected,template,Slate.report,List.map_map,Function.comp_def,
      List.flatMap_map,lq,sizes,signs,linear]
  · exact slots k hk

end EH26.Frame.Value55
