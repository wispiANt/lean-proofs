module

public import EH26.Det48Read

/-! The two neighboring coordinates are complementary brackets
with exactly the common exterior columns on the two sides. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std
variable {F I : Type} [Field F] {n d : Nat}

def adjacent (rows : List (Fin n)) (sgn : F) (L R : List (Col F n)) (a : Nat) :=
  bracket rows sgn (L.take a) (R.drop (a+1))

variable (rows : List (Fin n)) (sgn : F) (L R : List (Col F n))

theorem coord_right (a : Nat) (h : a < R.length) (x : Col F n) :
    coord rows sgn L R x a = adjacent rows sgn L R a x (R.get ⟨a,h⟩) := by
  unfold coord adjacent bracket
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem coord_left (a : Nat) (h : a < L.length) (x : Col F n) :
    coord rows sgn L R x (a+1) = adjacent rows sgn L R a (L.get ⟨a,h⟩) x := by
  unfold coord adjacent bracket
  rw [List.take_succ_eq_append_getElem h,List.append_assoc]
  rfl

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

/-- Only the indicated ordered minors and the propagation of each proposed
integer bound from the exchanged-pair quadruple to interior quadruples
are needed. All columns here, including both lists, belong to one color. -/
structure Data (d : Nat) (V : I → Col F n) : Prop where
  left : L.length = d
  right : R.length = d-1
  diag : ∀ i : Fin d, 0 < coord rows sgn L R (L.get ⟨i.val,by omega⟩) i.val
  positive : ∀ x i, i < d → 0 < coord rows sgn L R (V x) i
  pairs : ∀ i, i+1 < d → ∀ x y, x < y → 0 < adjacent rows sgn L R i (V x) (V y)
  uniform : ∀ i, i+1 < d → ∀ x y, x < y → ∀ k : Nat,
    coord rows sgn L R (V y) (i+1) * coord rows sgn L R (V x) i ≤
      k • (coord rows sgn L R (V x) (i+1) * coord rows sgn L R (V y) i) →
      ∀ a b c e, a < b → b < c → c < e →
        adjacent rows sgn L R i (V a) (V c) * adjacent rows sgn L R i (V b) (V e) ≤
          k • (adjacent rows sgn L R i (V a) (V b) * adjacent rows sgn L R i (V c) (V e))

namespace Data
variable {rows : List (Fin n)} {sgn : F} {L R : List (Col F n)} {V : I → Col F n}
    (h : Data rows sgn L R d V)
include h

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem pos (x : I) (i : Fin d) : 0 < applyMat (read rows sgn L R d) (V x) i := by
  rw [apply_read]
  exact h.positive _ _ i.isLt

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem chart (i : Nat) (hi : i+1 < d) :
    Chart (adjacent rows sgn L R i) V
      (L.get ⟨i,by have := h.left; omega⟩) (R.get ⟨i,by have := h.right; omega⟩) := by
  refine ⟨plucker rows sgn _ _,?_,?_,h.pairs i hi⟩
  · rw [← coord_right]
    exact h.diag ⟨i,by omega⟩
  intro x
  rw [← coord_right]
  exact h.positive _ _ (by omega)

theorem growth (dense : Dense I) :
    Growth (fun x => values (Natural.value F) (applyMat (read rows sgn L R d) (V x))) := by
  apply Natural.frame_growth _ h.pos
  intro x y xy r s rs
  have hi : r.val + 1 < d := by omega
  apply (h.chart r.val hi).grows dense xy
  intro k bound
  apply h.uniform _ hi x y xy k
  simp only [apply_read,← rs] at bound
  rw [CommSemiring.mul_comm,CommSemiring.mul_comm (coord rows sgn L R (V x) (r.val+1))]
  exact bound

theorem tiny (dense : Dense I) (x y : I) (xy : x < y) (r s : Fin d) (rs : r < s) :
    Tiny (applyMat (read rows sgn L R d) (V y) r * applyMat (read rows sgn L R d) (V x) s)
      (applyMat (read rows sgn L R d) (V x) r * applyMat (read rows sgn L R d) (V y) s) :=
  (Natural.larger (h.pos _ _) (h.pos _ _) (h.pos _ _) (h.pos _ _)).mpr
    (h.growth dense x y xy r s rs)

end Data
end EH26.Frame.Det48
