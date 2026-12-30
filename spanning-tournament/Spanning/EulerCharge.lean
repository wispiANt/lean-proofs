module

public import Spanning.EulerBalance

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β : Type} [DecidableEq β] {loc : α → β} {h : β → Nat}
  {E I : List (α × α)} {V W X : List β}

/-- Test balance while retaining all selected endpoints for the payoff. -/
noncomputable def charge (loc : α → β) (h : β → Nat) (V : List β)
    (f : List α → Nat) (s : List α) : Nat :=
  if Balanced loc h V s then f s else 0

theorem Symmetric.charge {f : List α → Nat} (sf : Symmetric f) :
    Symmetric (Euler.charge loc h V f) := by
  intro s t q
  have eq : Balanced loc h V s ↔ Balanced loc h V t := by
    unfold Balanced
    simp only [(q.filter _).length_eq]
  simp only [Euler.charge,eq,sf _ _ q]

theorem charge_one : charge loc h V (fun _ => 1) = impose loc h V (fun _ => 1) := rfl

theorem off_away {i : β} (hi : i ∉ W) (s : List α) :
    (off loc W s).filter (atSite loc i) = s.filter (atSite loc i) := by
  unfold off
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases e : loc x = i <;> simp [atSite,e,hi]

/-- First impose balance outside X. The remaining internal pairs have
both endpoints in X, so they cannot change any of those tests. -/
theorem charge_split (split : ∀ i, i ∈ V ↔ i ∈ W ∨ i ∈ X)
    (dis : ∀ i ∈ X, i ∉ W) (inside : ∀ x ∈ ends I, loc x ∈ X) (f : List α → Nat) :
    pairSum (E ++ I) (charge loc h V (fun s => f (off loc W s))) =
      pairSum E (impose loc h W (fun s => pairSum I (fun t => charge loc h X f (s++t)))) := by
  rw [pairSum_append]
  apply pairSum_support
  intro s _ _
  have bal (t : List α) (sub : t ⊆ ends I) :
      Balanced loc h V (s++t) ↔ Balanced loc h W s ∧ Balanced loc h X (off loc W s ++ t) := by
    have first (i) (iw : i ∈ W) :
        (s++t).filter (atSite loc i) = s.filter (atSite loc i) := by
      have empty : t.filter (atSite loc i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x xt hit
        have e : loc x = i := of_decide_eq_true hit
        exact dis _ (inside x (sub xt)) (e.symm ▸ iw)
      rw [List.filter_append,empty,List.append_nil]
    have second (i) (ix : i ∈ X) :
        (off loc W s ++ t).filter (atSite loc i) = (s++t).filter (atSite loc i) := by
      rw [List.filter_append,List.filter_append,off_away (dis i ix)]
    constructor
    · intro all
      constructor
      · intro i iw
        rw [← first i iw]
        exact all i ((split i).mpr (.inl iw))
      intro i ix
      rw [second i ix]
      exact all i ((split i).mpr (.inr ix))
    rintro ⟨left,right⟩ i iv
    rcases (split i).mp iv with iw|ix
    · rw [first i iw]
      exact left i iw
    rw [← second i ix]
    exact right i ix
  unfold impose
  by_cases pass : Balanced loc h W s
  · rw [ite_eq_left pass]
    apply pairSum_support
    intro t sub _
    have same : off loc W (s++t) = off loc W s ++ t := by
      unfold off
      rw [List.filter_append,List.filter_eq_self.mpr
        (fun x xt => decide_eq_true (dis _ (inside x (sub xt))))]
    simp only [charge,bal t sub,pass,true_and,same]
  rw [ite_eq_right pass,← Nat.mul_zero (2^I.length),← pairSum_const]
  apply pairSum_support
  intro t sub _
  simp only [charge,bal t sub,pass,false_and,ite_false]

end Spanning.Euler
