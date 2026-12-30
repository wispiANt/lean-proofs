module

public import Spanning.PairMoreSelect
public import Spanning.PairMoreStep

@[expose] public section
namespace Spanning
namespace PairMore
open Classical
variable {n k : Nat} {D : Digraph n} {M : Fin n → Nat}

/-- Peel off a maximum prescription and its partner. The residual
demands stay within the next budget down to order 35 or 40. -/
theorem solve (range : (n = 2*k+7 ∧ 14 ≤ k) ∨ (n = 2*k+8 ∧ 16 ≤ k))
    (d : Semicomplete D) (h : Strong D (2*k-1)) (plan : Plan D k M) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ ∀ i, Mark T (k+M i-1) i := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k rec =>
    by_cases base : (n = 35 ∧ k = 14) ∨ (n = 40 ∧ k = 16)
    · apply base_marked _ _ plan.total d h
      · unfold Base allowance
        rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
      intro i
      have := plan.cap i
      unfold maximum at this
      split at this <;> omega
    have tall : (n = 2*k+7 ∧ 15 ≤ k) ∨ (n = 2*k+8 ∧ 17 ≤ k) := by omega
    have cap (i) : M i ≤ 2 := by
      have := plan.cap i
      unfold maximum at this
      split at this <;> omega
    obtain ⟨x,y,ne,two,hi,total⟩ := select tall d h plan
    let E := fun z => z ∈ conflicts D x y
    letI : DecidablePred E := fun _ => Classical.propDecidable _
    have small : ∃ B : List (Fin n), B.length ≤ 2 ∧ ∀ z, E z → z ∈ B :=
      ⟨_,two,fun _ e => e⟩
    have off (z) (ez : E z) : z ≠ x ∧ z ≠ y := by
      have := conflict_mem.mp ez
      unfold Forced at this
      have := d.1 z
      grind
    have ih {m : Nat} (f : Fin m → Fin n) (eq : m+2 = n)
        (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j)
        (hd : Semicomplete (fun i j => D (f i) (f j)))
        (hs : Strong (fun i j => D (f i) (f j)) (2*(k-1)-1)) :
        ∃ T, Tournament T ∧ Subgraph T (fun i j => D (f i) (f j)) ∧ Strong T (k-1) ∧
          ∀ i, Mark T (k-1+(M (f i) + (if E (f i) then 1 else 0))-1) i := by
      have p := transfer (E := E) d h (by omega) plan ne (fun _ => Iff.rfl)
        hi total f eq avoid inj cap
      exact rec (k-1) (by omega) (by omega) hd hs p
    have legal := conflict_legal d x y
    rcases d.2 x y ne with xy|yx
    · exact pair_more_step (E := E) (M := M) (k := k) (by omega) (by omega) d h ne small off
        (fun f => ih f) cap xy legal
    exact pair_more_step (E := E) (M := M) (k := k) (by omega) (by omega) d h ne.symm small
      (fun z e => (off z e).symm) (fun f eq avoid => ih f eq (fun i => (avoid i).symm))
      cap yx (fun z zy zx e => (legal z zx zy e).symm)

end PairMore

theorem bangJensenJordan_gap_seven_eight {n k : Nat} {D : Digraph n}
    (range : (n = 2*k+7 ∧ 14 ≤ k) ∨ (n = 2*k+8 ∧ 16 ≤ k))
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  have plan : PairMore.Plan D k (fun _ => 0) := by
    refine ⟨fun _ => Nat.zero_le _,?_,fun _ h => False.elim (Nat.lt_irrefl _ h)⟩
    intro L nd
    clear nd
    induction L with
    | nil => simp
    | cons i L ih => simpa using ih
  obtain ⟨T,t,s,c,_⟩ := PairMore.solve range d h plan
  exact ⟨T,t,s,c⟩

end Spanning
