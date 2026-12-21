module

public import BM.Statement
public import BM.Joint
public import BM.Constants

@[expose] public section

namespace BM.Joint
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

theorem closed_sign (iv : P.IVT F) :
    Menu.signs (empty (ops F)) = constSign := by
  funext t
  rw [Menu.signs,Tree.empty_eval (P.library iv).laws.toGround]
  exact sg_cast _

theorem closed_obs (iv : P.IVT F) (v : Valuation F G) (ts : List Term) :
    obs v (empty (ops F)) ts = List.replicate ts.length 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [obs,List.map_cons,Tree.empty_eval (P.library iv).laws.toGround,
      List.length_cons,List.replicate_succ]
    exact List.cons.injEq _ _ _ _ |>.mpr ⟨integer_value v _,ih⟩

/-- Only integer dot product comparisons remain. The zero prefix accounts
for the (constant) field terms in the projected test. -/
def query (p : EH26.Valued.Formula) (answer : Row → Bool) := Menu.run constSign answer p.menu

theorem query_iff (h : Laws v) (p : EH26.Valued.Formula) (xs : List G) :
    query p (Menu.answers (List.replicate p.observations.length 0 ++ xs)) = true ↔
      p.holds v (empty (ops F)) (coordinate xs) := by
  rw [← Formula.menu_iff h,closed_sign h.ivt,closed_obs h.ivt]
  rfl

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem readback (xs : List G) : targets (coordinate xs) 0 xs.length = xs := by
  suffices ∀ (i n : Nat), i+n = xs.length → targets (coordinate xs) i n = xs.drop i by
    simpa using this 0 xs.length (by simp)
  intro i n
  induction n generalizing i with
  | zero => intro h; simp at h; simp [targets,h]
  | succ n ih =>
    intro h
    have lt : i < xs.length := by omega
    rw [targets,ih _ (by omega),coordinate,List.getElem?_eq_getElem lt]
    exact List.getElem_cons_drop lt

theorem covers (ts : List Term) (f : Term → Sign) :
    ∃ s ∈ signsList ts, ∀ t ∈ ts, f t = s t := by
  induction ts with
  | nil => simp [signsList]
  | cons t ts ih =>
    obtain ⟨s,hs,e⟩ := ih
    refine ⟨fun x => if Tree.same x t then f t else s x,
      List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨f t,by cases f t <;> simp,rfl⟩⟩,?_⟩
    intro x hx
    dsimp only
    split
    · next h => rw [(Tree.same_iff ..).mp h]
    · next h => exact e _ ((List.mem_cons.mp hx).resolve_left (mt (Tree.same_iff ..).mpr h))

end BM.Joint

namespace BM.Joint
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

def globalTest (n : Nat) (s : Term → Sign) (ts : List Term) (answer : Row → Bool) :=
  query (common n s ts) answer

noncomputable def accepts (n : Nat) (s : Term → Sign) (ts : List Term) (ys : List G) :=
  globalTest n s ts (Menu.answers
    (List.replicate (common n s ts).observations.length 0 ++ ys)) = true

theorem accepts_iff (h : Laws v) (n : Nat) (s : Term → Sign) (ts : List Term)
    (ys : List G) (len : ys.length = ts.length) :
    accepts n s ts ys ↔ ∃ cs : List F, cs.length = n ∧
      (∀ t ∈ ts, Menu.signs (pack cs) t = s t) ∧ obs v (pack cs) ts = ys := by
  rw [accepts,globalTest,query_iff h,← Formula.reduce_iff h,common_iff h,← len,readback]

/-- Extra terms can include all coefficients in a multilinear expansion.
The same tuple cs must work for all the local witnesses, at every position. -/
theorem simultaneous (h : Laws v) (n : Nat) (p : EH26.Valued.Formula) (extra : List Term)
    (s : Term → Sign) (ys : List G) (len : ys.length = (p.observations ++ extra).length)
    {I : Type} (positions : I → List G) :
    (accepts n s (p.observations ++ extra) ys ∧
      ∀ i, Menu.run s (Menu.answers (ys.take p.observations.length ++ positions i)) p.menu = true) ↔
    ∃ cs : List F, cs.length = n ∧
      (∀ t ∈ p.observations ++ extra, Menu.signs (pack cs) t = s t) ∧
      obs v (pack cs) (p.observations ++ extra) = ys ∧
      ∀ i, p.holds v (pack cs) (coordinate (positions i)) := by
  rw [accepts_iff h _ _ _ _ len]
  have aux (cs : List F) (a : ∀ t ∈ p.observations ++ extra, Menu.signs (pack cs) t = s t)
      (b : obs v (pack cs) (p.observations ++ extra) = ys) (i : I) :
      Menu.run s (Menu.answers (ys.take p.observations.length ++ positions i)) p.menu = true ↔
        p.holds v (pack cs) (coordinate (positions i)) := by
    apply Formula.table_iff h
    · exact fun t ht => a t (List.mem_append_left _ ht)
    · intro r _
      have e : ys.take p.observations.length = obs v (pack cs) p.observations := by
        rw [← b,obs,List.map_append,obs]
        exact List.take_left' (by simp)
      rw [e]
  constructor
  · rintro ⟨⟨cs,l,a,b⟩,u⟩
    exact ⟨cs,l,a,b,fun i => (aux cs a b i).mp (u i)⟩
  · rintro ⟨cs,l,a,b,u⟩
    exact ⟨⟨cs,l,a,b⟩,fun i => (aux cs a b i).mpr (u i)⟩

end BM.Joint
