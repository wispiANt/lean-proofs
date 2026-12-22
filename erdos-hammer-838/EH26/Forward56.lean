module

public import EH26.Coeff55Table
public import EH26.Combined55
public import EH26.Forward56Base

/-! Decode the whole joint source and read coefficients on a
proposed frame. The ambient ordered group can be independent of the
natural value group of the proposed field. -/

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

section
omit [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G]

theorem both (p q : Word53.Source B) (c : Index → B) (v : Index → Tape K)
    (a : Entries G) (xs : List Index) :
    Value55.holds ν (.both p q) c v a xs ↔ Value55.holds ν p c v a xs ∧ Value55.holds ν q c v a xs := by
  simp only [Value55.holds,Valued.Indexed.Source.holds,forall_and]

theorem tuple_iff {I : Type} (u : World Unit I K G) (g : (List B → Prop) → List I → Prop)
    (ρ : Nat → I) (p : Word53.Source B) (n : Nat) :
    (Sweep53.fields n p).holds ν u g ρ ↔
      ∃ t : Fin n → K, p.holds ν (bindWorld u (List.ofFn t)) g ρ := by
  rw [fields_iff]
  constructor
  · rintro ⟨ys,rfl,h⟩
    have hlist : List.ofFn ys.get = ys := by apply List.ext_getElem <;> simp
    exact ⟨ys.get,by rwa [hlist]⟩
  exact fun ⟨t,h⟩ => ⟨_,List.length_ofFn,h⟩

open Sweep53 in
theorem shared_iff (n : Nat) (c : Index → B) (v : Index → Tape K)
    (a : Entries G) (xs : List Index) :
    Value55.holds ν (shared n) c v a xs ↔ agrees n v xs := by
  simp only [Value55.holds,shared,Valued.Indexed.Source.holds,
    Valued.Indexed.world,Valued.Indexed.stack,Value55.data,Valued.eval,
    Valued.Formula.holds,Sentence.all_iff,Sentence.holds,Term.eval,
    List.mem_range,List.map_cons,List.map_nil,not_exists,Classical.not_not]
  constructor
  · intro h i j
    exact h i (fun _ => j)
  · intro h i ρ
    exact h i (ρ 0)

end

open Sweep53 in
omit [Lean.Grind.OrderedRing K] [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem specs_iff (S : Specs) (c : Index → B) (v : Index → Tape K)
    (a : Entries G) (xs : List Index) :
    Value55.holds ν S.source c v a xs ↔ S.valid v xs := by
  unfold Specs.source Value55.holds
  simp only [Source.holds,forall_and,fields_iff,not_exists,Classical.not_not]
  apply and_congr (shared_iff ν _ _ _ _ _)
  apply and_congr (forall_congr' (fun i => S.local_iff (read [v (xs.get i)])))
  apply forall_congr'
  intro i
  apply exists_congr
  intro ys
  apply and_congr_right
  intro _
  constructor
  · exact fun h j => h (fun _ => j)
  · exact fun h ρ => h (ρ 0)

variable [DecidableEq B]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)

variable (ps : Polys P)

open Lead52 Dominance53 Coeff55

def identityHom (G : Type) [Lean.Grind.IntModule G] [LT G] :
    Hom G G := ⟨id,rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩

end EH26.Frame.Forward56
