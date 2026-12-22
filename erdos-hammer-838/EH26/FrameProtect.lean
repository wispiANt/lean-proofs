module

public import EH26.FrameMatrix

/-! Use the normalized reference to recover the strict diagonal
*correction* bound at every other protected position of the color. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] {d : Nat}
variable {I J : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
   [LE J] [LT J] [LawfulOrderLT J] [IsLinearOrder J]
   (v : Valuation F G) {M : Mat F d}

theorem StringAt.reference {x : I} {U : I → Col F d}
    (h : StringAt v M (fun _ => 1) x U) (norm : act M (fun _ => 1) = (fun _ => 1))
    (r : Fin d) : v.val (M r r) = 0 ∧ v.Small (M r r - 1) 0 := by
  obtain ⟨_,eq,dom⟩ := h.diagonal v r
  rw [norm] at eq
  have z : v.val (M r r) = 0 := by grind
  refine ⟨z,?_⟩
  let f (s : Fin d) := if r = s then (0 : F) else M r s
  have all : v.Small (total (List.finRange d) f) 0 := by
    apply total_small
    intro s _
    unfold f
    split
    · exact .inl rfl
    next ne =>
      by_cases n : M r s = 0
      · exact .inl n
      have lt := dom s n (Ne.symm ne)
      exact .inr (by grind)
  have sum : total (List.finRange d) (M r) = 1 := by
    have e := congrFun norm r
    simpa only [act,Semiring.mul_one] using e
  rw [split_term _ rows_distinct r (by simp [List.finRange])] at sum
  change M r r + total (List.finRange d) f = 1 at sum
  have sub : M r r - 1 = -total (List.finRange d) f := by grind
  rw [sub]
  rcases all with zero | lt
  · exact .inl (by rw [zero,AddCommGroup.neg_zero])
  · exact .inr (by rwa [v.neg])

theorem StringAt.protects {x : I} {U : I → Col F d} {w : Col F d}
    (h : StringAt v M w x U) {j : J} {W : J → Col F d}
    (ref : StringAt v M (fun _ => 1) j W) (norm : act M (fun _ => 1) = (fun _ => 1)) :
    Protects v M (values v w) := by
  intro r s nz
  obtain ⟨z,sm⟩ := ref.reference v norm r
  unfold error delta at nz ⊢
  unfold values
  by_cases same : r = s
  · subst s
    rw [if_pos rfl] at nz ⊢
    have lt := sm.resolve_left nz
    grind
  · rw [if_neg same,show M r s - 0 = M r s by grind] at nz ⊢
    have dom := (h.diagonal v r).2.2 s nz (Ne.symm same)
    grind

end EH26.Frame
