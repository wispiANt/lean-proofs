module

public import Std

@[expose] public section

/-! Finite interval refinements. Refine once per pair of
columns per row, obtaining an interval on which *all* comparisons
are fixed and strict. This avoids counting the winner patterns. -/

namespace EH26.Frame
open Lean.Grind Std
variable {I G : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
    [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
    {d : Nat}

def Dense (I : Type) [LT I] : Prop :=
  ∀ x y : I, x < y → ∃ z, x < z ∧ z < y

/-- Strict growth of all ratios in additive value notation. -/
def Growth (u : I → Fin d → G) : Prop :=
  ∀ x y, x < y → ∀ r s, r < s → u y r - u x r < u y s - u x s

def weight (u : I → Fin d → G) (m : Fin d → Fin d → G)
    (x : I) (r s : Fin d) := m r s + u x s

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem propagate {u : I → Fin d → G} (g : Growth u) (m : Fin d → Fin d → G)
    {x y : I} (xy : x < y) {r s t : Fin d} (st : s < t)
    (h : weight u m x r s ≤ weight u m x r t) :
    weight u m y r s < weight u m y r t := by
  have hi := g x y xy s t st
  unfold weight at *
  grind

def Fixed (u : I → Fin d → G) (m : Fin d → Fin d → G) (a b : I)
    (p : Fin d × Fin d × Fin d) : Prop :=
  let (r,s,t) := p
  s < t → (∀ x, a < x → x < b → weight u m x r s < weight u m x r t) ∨
          (∀ x, a < x → x < b → weight u m x r t < weight u m x r s)

theorem narrow (dense : Dense I) {u : I → Fin d → G} (g : Growth u)
    (m : Fin d → Fin d → G) (a b : I) (ab : a < b) (p : Fin d × Fin d × Fin d) :
    ∃ c e, a ≤ c ∧ c < e ∧ e ≤ b ∧ Fixed u m c e p := by
  obtain ⟨r,s,t⟩ := p
  by_cases st : s < t
  · obtain ⟨z,az,zb⟩ := dense _ _ ab
    by_cases h : weight u m z r s ≤ weight u m z r t
    · exact ⟨z,b,Preorder.le_of_lt az,zb,le_refl _,fun _ =>
        .inl fun _ zx _ => propagate g m zx st h⟩
    · refine ⟨a,z,le_refl _,az,Preorder.le_of_lt zb,fun _ => .inr ?_⟩
      intro x _ xz
      by_cases h' : weight u m x r s ≤ weight u m x r t
      · exact False.elim (h (Preorder.le_of_lt (propagate g m xz st h')))
      grind
  · exact ⟨a,b,le_refl _,ab,le_refl _,fun h => False.elim (st h)⟩

theorem refineList (dense : Dense I) {u : I → Fin d → G} (g : Growth u)
    (m : Fin d → Fin d → G) (a b : I) (ab : a < b)
    (ps : List (Fin d × Fin d × Fin d)) :
    ∃ c e, a ≤ c ∧ c < e ∧ e ≤ b ∧ ∀ p ∈ ps, Fixed u m c e p := by
  induction ps generalizing a b with
  | nil => exact ⟨a,b,le_refl _,ab,le_refl _,by simp⟩
  | cons p ps ih =>
    obtain ⟨c,e,ac,ce,eb,one⟩ := narrow dense g m a b ab p
    obtain ⟨x,y,cx,xy,ye,rest⟩ := ih c e ce
    refine ⟨x,y,le_trans ac cx,xy,le_trans ye eb,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with h | h
    · subst q
      obtain ⟨r,s,t⟩ := p
      intro st
      exact (one st).imp
        (fun h z xz zy => h z (Preorder.lt_of_le_of_lt cx xz) (Preorder.lt_of_lt_of_le zy ye))
        (fun h z xz zy => h z (Preorder.lt_of_le_of_lt cx xz) (Preorder.lt_of_lt_of_le zy ye))
    · exact rest q h

theorem separated (dense : Dense I) {u : I → Fin d → G} (g : Growth u)
    (m : Fin d → Fin d → G) (a b : I) (ab : a < b) :
    ∃ x y, a < x ∧ x < y ∧ y < b ∧ ∀ r s t, s ≠ t →
      (weight u m x r s < weight u m x r t ∧ weight u m y r s < weight u m y r t) ∨
      (weight u m x r t < weight u m x r s ∧ weight u m y r t < weight u m y r s) := by
  let rows := List.finRange d
  let ps := rows.flatMap fun r => rows.flatMap fun s => rows.map fun t => (r,s,t)
  obtain ⟨c,e,ac,ce,eb,fixed⟩ := refineList dense g m a b ab ps
  obtain ⟨x,cx,xe⟩ := dense _ _ ce
  obtain ⟨y,xy,ye⟩ := dense _ _ xe
  refine ⟨x,y,Preorder.lt_of_le_of_lt ac cx,xy,Preorder.lt_of_lt_of_le ye eb,?_⟩
  have both (r s t : Fin d) (st : s < t) :=
    (fixed (r,s,t) (by simp [ps,rows,List.finRange]) st).imp
      (fun h => And.intro (h x cx xe) (h y (Preorder.lt_trans cx xy) ye))
      (fun h => And.intro (h x cx xe) (h y (Preorder.lt_trans cx xy) ye))
  intro r s t ne
  by_cases h : s < t
  · exact both r s t h
  · exact (both r t s (by omega)).symm

end EH26.Frame
