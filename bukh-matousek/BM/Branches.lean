module

public import BM.Projection

@[expose] public section

/-! Choosing one common sign branch for unbounded lengths. The common
field entries and all group entries may still vary with the length. -/
namespace BM.Joint
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni

def Often (p : Nat → Prop) := ∀ k, ∃ m, k ≤ m ∧ p m

theorem finite_choice {A : Type} (xs : List A) (P : A → Nat → Prop) :
    Often (fun m => ∃ x ∈ xs, P x m) ↔ ∃ x ∈ xs, Often (P x) := by
  constructor
  · induction xs with
    | nil => intro h; simpa using h 0
    | cons x xs ih =>
      intro h
      by_cases hx : Often (P x)
      · exact ⟨x,.head _,hx⟩
      have fail : ∃ k, ¬ ∃ m, k ≤ m ∧ P x m := Classical.not_forall.mp hx
      obtain ⟨k,hk⟩ := fail
      have rest : Often (fun m => ∃ y ∈ xs, P y m) := by
        intro l
        obtain ⟨m,hm,y,hy,a⟩ := h (max k l)
        refine ⟨m,by omega,y,?_,a⟩
        rcases List.mem_cons.mp hy with rfl|z
        · exact False.elim (hk ⟨m,by omega,a⟩)
        exact z
      obtain ⟨y,hy,u⟩ := ih rest
      exact ⟨y,.tail _ hy,u⟩
  · rintro ⟨x,hx,h⟩ k
    obtain ⟨m,hm,a⟩ := h k
    exact ⟨m,hm,x,hx,a⟩

variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

/-- The client may impose any further tests on the signs, common values and
position rows, including strict comparisons for chosen leading terms. -/
abbrev Tests (G : Type) :=
  (m : Nat) → List Sign → List G → (Fin m → List G) → Prop

variable (n : Nat) (p : EH26.Valued.Formula) (extra : List Term) (tests : Tests G)

def WithFields (v : Valuation F G) (m : Nat) :=
  let ts := p.observations ++ extra
  ∃ (cs : List F) (w : Fin m → List G), cs.length = n ∧
    tests m (ts.map (Menu.signs (pack cs))) (obs v (pack cs) ts) w ∧
    ∀ i, p.holds v (pack cs) (coordinate (w i))

def Projected (s : Term → Sign) (m : Nat) :=
  let ts := p.observations ++ extra
  ∃ (ys : List G) (w : Fin m → List G), ys.length = ts.length ∧
    tests m (ts.map s) ys w ∧ accepts n s ts ys ∧
    ∀ i, Menu.run s (Menu.answers (ys.take p.observations.length ++ w i)) p.menu = true

theorem at_length (h : Laws v) (m : Nat) :
    WithFields n p extra tests v m ↔
      ∃ s ∈ signsList (p.observations ++ extra), Projected n p extra tests s m := by
  let ts := p.observations ++ extra
  constructor
  · rintro ⟨cs,w,l,t,a⟩
    obtain ⟨s,hs,b⟩ := covers ts (Menu.signs (pack cs))
    have len : (obs v (pack cs) ts).length = ts.length := List.length_map _
    refine ⟨s,hs,_,w,len,?_,(simultaneous h n p extra s _ len w).mpr ⟨cs,l,b,rfl,a⟩⟩
    rwa [← List.map_congr_left b]
  · rintro ⟨s,_,ys,w,len,t,a⟩
    obtain ⟨cs,l,b,rfl,u⟩ := (simultaneous h n p extra s ys len w).mp a
    refine ⟨cs,w,l,?_,u⟩
    rwa [List.map_congr_left b]

theorem unbounded (h : Laws v) :
    Often (WithFields n p extra tests v) ↔
      ∃ s ∈ signsList (p.observations ++ extra), Often (Projected n p extra tests s) := by
  rw [← finite_choice]
  simp only [Often,at_length n p extra tests h]
end BM.Joint
