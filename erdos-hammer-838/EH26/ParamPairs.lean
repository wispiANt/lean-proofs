module

public import EH26.ParamQuiet

/-! Exact joint inclusion rates for the selection family, allowing the
two distinct indices to depend on the ordinary trajectory. -/

@[expose] public section
namespace EH26.Param
open Laws (pick selections size count count_eq)
open Erdos838.Core

def hit (i j : Nat) (a : List Nat) := pick a i && pick a j
def hits (q h i j : Nat) := ((selections q h).filter (hit i j)).length

theorem hits_zero (q i j : Nat) : hits q 0 i j = 0 := by
  cases q <;> simp [hits,hit,pick,selections]

theorem hits_succ {q i j : Nat} (h : Nat)
    (hi : i < q+1) (hj : j < q+1) (ne : i ≠ j) :
    hits (q+1) (h+1) i j = count q h (if i = q then j else i) := by
  rw [hits,selections,List.filter_append,List.length_append,List.filter_map,List.length_map]
  by_cases a : i = q
  · subst i
    have t : j ≠ q := Ne.symm ne
    have z : (selections q (h+1)).filter (hit q j) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have u : q ∉ b := fun eq => Nat.lt_irrefl _ (Laws.bounded hb q eq)
      simp [hit,pick,u]
    rw [z]
    simp [hit,pick,t,count,Function.comp_def]
  by_cases b : j = q
  · subst j
    have z : (selections q (h+1)).filter (hit i q) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have u : q ∉ b := fun eq => Nat.lt_irrefl _ (Laws.bounded hb q eq)
      simp [hit,pick,u]
    rw [z]
    simp [hit,pick,a,count,Function.comp_def]
  have r (l : List Nat) : hit i j (q::l) = hit i j l := by simp [hit,pick,a,b]
  simp only [Function.comp_def,r,if_neg a]
  change hits q (h+1) i j + hits q h i j = _
  cases q with
  | zero => omega
  | succ q =>
    have u : i < q+1 := by omega
    have v : j < q+1 := by omega
    have p : (if i = q then j else i) < q := by split <;> omega
    rw [hits_succ h u v ne]
    cases h with
    | zero => simp [hits_zero]
    | succ h =>
      rw [hits_succ h u v ne,count_eq q h i u]
      generalize (if i = q then j else i) = l at *
      cases q with
      | zero => omega
      | succ q =>
        rw [count_eq q h l p]
        cases h with
        | zero => simp
        | succ h => rw [count_eq q h l p,Laws.size_succ]
termination_by q

theorem hits_bound {q h i j : Nat} (hi : i < q) (hj : j < q) (ne : i ≠ j)
    (few : h ≤ q) : hits q h i j * q^2 ≤ size q h * h^2 := by
  cases q with
  | zero => omega
  | succ q =>
    cases h with
    | zero => simp [hits_zero]
    | succ h =>
      rw [hits_succ h hi hj ne]
      have p : (if i = q then j else i) < q := by split <;> omega
      generalize (if i = q then j else i) = l at *
      have e := Laws.size_eq q h
      cases q with
      | zero => omega
      | succ q =>
        cases h with
        | zero => simp
        | succ h =>
          rw [count_eq q h l p]
          have x := Laws.size_eq q h
          have u := Nat.mul_le_mul_left (size q h) (show h+2 ≤ q+2 by omega)
          have v : size q h ≤ size (q+1) (h+1) := by rw [Laws.size_succ]; omega
          have b : size q h*(q+2) ≤ size (q+1) (h+1)*(h+2) := by grind
          have a := Nat.mul_le_mul_right (q+2) b
          have y := congrArg (· * (h+2)) e
          rw [Nat.pow_two,Nat.pow_two]
          grind

end EH26.Param
