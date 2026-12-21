module

public import BM.Statement
public import BM.Bounds

@[expose] public section

/-! Repetition supplies a complete decision in dimension zero or for unary
families, and a sound negative test in any dimension and arity. -/
namespace BM
variable {X I : Type} {arity : I → Nat} {test : I → List X → Prop} {family : List I}

theorem repeat_avoids (x : X)
    (h : ∀ i ∈ family, ¬ test i (List.replicate (arity i) x)) (m : Nat) :
    Sweep arity test family m := by
  refine ⟨List.replicate m x,by simp,?_⟩
  intro i hi t sub len
  obtain ⟨k,_,rfl⟩ := List.sublist_replicate_iff.mp sub
  rw [List.length_replicate] at len
  exact len.symm ▸ h i hi

open EH26.Sweep.Scalar Field.Uni

theorem Input.constant_iff (a : Input) :
    a.constantTest = true ↔
      ∃ x : Point a.dim, ∀ p ∈ a.family, ¬ p.holds (List.replicate p.arity x) := by
  rw [constantTest,R.check_correct,Sentence.one_row]
  apply exists_congr
  intro x
  rw [Sentence.all_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  change (¬ (p.body.code _).holds (ops R) (env (m:=1) (fun _ => x))) ↔ _
  rw [Formula.correct,List.map_replicate]
  rfl

theorem Input.constant_failure (a : Input) (h : a.constantTest = true) : ¬ a.isES := by
  obtain ⟨x,hx⟩ := a.constant_iff.mp h
  exact a.failure.mpr (repeat_avoids x hx)

theorem Input.small_correct (a : Input)
    (small : a.dim = 0 ∨ ∀ p ∈ a.family, p.arity = 1) :
    (!a.constantTest) = true ↔ a.isES := by
  simp only [Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · intro no
    apply Classical.byContradiction
    intro fail
    let k := width Predicate.arity a.family
    obtain ⟨xs,len,avoid⟩ := a.failure.mp fail (k+1)
    cases xs with
    | nil => simp at len
    | cons x xs =>
      apply no
      apply a.constant_iff.mpr
      refine ⟨x,?_⟩
      intro p hp
      apply avoid p hp _ _ (List.length_replicate ..)
      rcases small with zero|one
      · have sub := List.take_sublist p.arity (x::xs)
        have eq : (x::xs).take p.arity = List.replicate p.arity x := by
          apply List.eq_replicate_iff.mpr
          constructor
          · have le : p.arity ≤ k := le_width Predicate.arity hp
            rw [List.length_take,len,Nat.min_eq_left (by omega)]
          · intro y _
            funext j
            exact False.elim (by have := j.isLt; omega)
        rwa [eq] at sub
      · rw [one p hp]
        exact List.Sublist.cons_cons _ (List.nil_sublist _)
  · exact fun h c => a.constant_failure c h
end BM
