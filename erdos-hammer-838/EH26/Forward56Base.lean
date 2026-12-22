module

public import EH26.Initial54Point
public import EH26.Value55

/-! Read the q slots at an arbitrary point using the totalized
valuation of the report compiler. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Forward56
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

open Initial54
open Valued.Indexed hiding Index
variable {K G : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [Lean.Grind.IntModule G] [LT G] [LE G] [LawfulOrderLT G] [IsLinearOrder G]
  [Lean.Grind.OrderedAdd G] (ν : Valuation K G)

def valuesOf (e : Env K) (ts : List Term) :=
  ts.map (fun t => Valued.value ν (t.eval (ops K) e))

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem matchQ_iff (e : Env K) (u : Nat → G) (ts : List Term) (n : Nat) :
    (matchQ ts n).holds ν e u ↔ atSlots u n (valuesOf ν e ts) := by
  induction ts generalizing n with
  | nil => simp [matchQ,Valued.Formula.holds,Sentence.holds,atSlots,valuesOf]; exact fun i => Fin.elim0 i
  | cons t ts ih =>
    simp only [matchQ,Valued.Formula.holds,Valued.Lin.eval,ih]
    constructor
    · rintro ⟨⟨h,k⟩,g⟩ ⟨i,m⟩
      cases i with
      | zero => change Valued.value ν (t.eval (ops K) e) = u n; grind
      | succ i =>
        have r := g ⟨i,by simpa [valuesOf] using m⟩
        simp only [show n+1+i=n+(i+1) by omega] at r
        exact r
    intro h
    have z : Valued.value ν (t.eval (ops K) e) = u n := h ⟨0,by simp [valuesOf]⟩
    refine ⟨by rw [z]; simp [Lean.Grind.Preorder.lt_irrefl],?_⟩
    rintro ⟨i,m⟩
    rw [show n+1+i=n+(i+1) by omega]
    exact h ⟨i+1,by simpa [valuesOf] using m⟩

omit [LT G] [LE G] [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem stored (pre qs post : List G) :
    atSlots (Valued.coordinate (pre ++ qs ++ post)) pre.length qs := by
  rintro ⟨i,m⟩
  simp [Valued.coordinate,List.append_assoc,List.getElem?_append_right
    (Nat.le_add_right pre.length i),List.getElem?_append_left m,List.getElem?_eq_getElem m]

omit [LT G] [LE G] [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem atSlots_iff (pre qs post zs : List G) (len : zs.length = qs.length) :
    atSlots (Valued.coordinate (pre ++ qs ++ post)) pre.length zs ↔ zs = qs := by
  constructor
  · intro h
    apply List.ext_getElem len
    intro i a b
    exact (h ⟨i,a⟩).trans ((stored pre qs post ⟨i,b⟩).symm)
  rintro rfl
  exact stored _ _ _

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem existsTuple_iff (n : Nat) (p : Valued.Formula) (e : Env K) (u : Nat → G) :
    (existsTuple n p).holds ν e u ↔ ∃ t : Fin n → K,
      p.holds ν (binders e (List.ofFn t)) u := by
  have aux (k : Nat) (r : Env K) :
      (existsTuple k p).holds ν r u ↔ ∃ ys : List K, ys.length = k ∧
        p.holds ν (binders r ys) u := by
    induction k generalizing r with
    | zero => simp [existsTuple,binders]
    | succ k ih =>
      rw [existsTuple,Valued.Formula.holds]
      constructor
      · rintro ⟨x,h⟩
        obtain ⟨zs,len,t⟩ := (ih _).mp h
        exact ⟨zs++[x],by simp [len],by rw [binders_append]; exact t⟩
      rintro ⟨ys,len,h⟩
      rcases split_last ys with rfl|⟨zs,x,rfl⟩
      · simp at len
      rw [binders_append] at h
      exact ⟨x,(ih _).mpr ⟨zs,by simpa using len,h⟩⟩
  rw [aux]
  constructor
  · rintro ⟨ys,rfl,h⟩
    have hlist : List.ofFn ys.get = ys := by apply List.ext_getElem <;> simp
    exact ⟨ys.get,by rwa [hlist]⟩
  exact fun ⟨t,h⟩ => ⟨_,List.length_ofFn,h⟩

def bindWorld {I : Type} (w : World Unit I K G) (ys : List K) :
    World Unit I K G :=
  fun k is => (binders (w k is).1 ys,(w k is).2)

omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem fields_iff {I : Type} (w : World Unit I K G) (g : (List B → Prop) → List I → Prop)
    (ρ : Nat → I) (p : Word53.Source B) (n : Nat) :
    (Sweep53.fields n p).holds ν w g ρ ↔
      ∃ ys : List K, ys.length = n ∧ p.holds ν (bindWorld w ys) g ρ := by
  induction n generalizing w with
  | zero =>
    constructor
    · exact fun h => ⟨[],rfl,h⟩
    rintro ⟨ys,len,h⟩
    rw [List.length_eq_zero_iff.mp len] at h
    exact h
  | succ n ih =>
    have add (ys : List K) (x : K) :
        bindWorld w (ys++[x]) = bindWorld (pushWorld w .field x) ys := by
      funext k is
      simp only [bindWorld,binders_append]
      rfl
    rw [Sweep53.fields,Source.holds]
    constructor
    · rintro ⟨x,t⟩
      obtain ⟨ys,len,h⟩ := (ih _).mp t
      exact ⟨ys++[show K from x],by simp [len]; rfl,by rw [add]; exact h⟩
    rintro ⟨ys,len,h⟩
    rcases split_last ys with rfl|⟨zs,x,rfl⟩
    · simp at len
    rw [add] at h
    exact ⟨x,(ih _).mpr ⟨zs,by simpa using len,h⟩⟩

end EH26.Frame.Forward56
