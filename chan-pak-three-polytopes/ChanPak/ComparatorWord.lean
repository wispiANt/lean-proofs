module

public import ChanPak.ComparatorFast

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section


/-! Step words. Zero always labels the current mark. An index j+1 labels the
element left unmarked by step j. The only nonlocal query is whether the mark
changed in an intervening interval of the word. -/
noncomputable section
open Computability PaperLib.Computability
open scoped Classical
namespace ChanPak
namespace Comparator
open Step Step.Nodes

def name : (l : List Bool) → ℕ → (word l).carrier
  | [], _ => ()
  | true :: _, 0 => fresh
  | false :: l, 0 => old (word l).mark
  | true :: l, 1 => old (word l).mark
  | false :: _, 1 => fresh
  | true :: l, n + 2 => old (name l (n + 1))
  | false :: l, n + 2 => old (name l (n + 1))

theorem name_zero (l : List Bool) : name l 0 = (word l).mark := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> rfl

theorem name_succ (l : List Bool) (n : ℕ) : n < l.length → name l (n+1) ≠ (word l).mark := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    intro hn
    cases b <;> cases n <;> intro h
    · cases h
    · exact ih _ (by simp at hn; omega) (Nodes.old.inj h)
    · cases h
    · cases h

theorem name_surj (l : List Bool) (a : (word l).carrier) :
    ∃ i < l.length + 1, name l i = a := by
  induction l with
  | nil => exact ⟨0,by simp,Subsingleton.elim (α:=Unit) _ _⟩
  | cons b l ih =>
    cases b
    · change Nodes (word l) at a
      cases a with
      | fresh => exact ⟨1,by simp,rfl⟩
      | old x =>
        obtain ⟨i,hi,rfl⟩ := ih x
        cases i with
        | zero => exact ⟨0,by simp,congrArg old (name_zero l).symm⟩
        | succ i => exact ⟨i+2,by simp; omega,rfl⟩
    · change Nodes (word l) at a
      cases a with
      | fresh => exact ⟨0,by simp,rfl⟩
      | old x =>
        obtain ⟨i,hi,rfl⟩ := ih x
        cases i with
        | zero => exact ⟨1,by simp,congrArg old (name_zero l).symm⟩
        | succ i => exact ⟨i+2,by simp; omega,rfl⟩

def changed (l : List Bool) (n : ℕ) :=
  !((List.range n).all fun k => !(l.getD k false))

theorem changed_cons (l : List Bool) (b : Bool) (n : ℕ) :
    changed (b::l) (n+1) = (b || changed l n) := by
  simp [changed,List.range_succ_eq_map,List.all_map,Function.comp_def]

def test (l : List Bool) (i j : ℕ) :=
  decide (i = j) || (decide (i < j) &&
    ((decide (0 < i) && !(l.getD (i-1) false)) || changed (l.drop i) (j - i - 1)))

theorem test_spec (l : List Bool) (i j : ℕ) (hi : i < l.length + 1) (hj : j < l.length + 1) :
    test l i j = true ↔ name l i ≤ name l j := by
  induction l generalizing i j with
  | nil =>
    have : i = j := by simp at hi hj; omega
    subst i
    simp [test]
  | cons b l ih =>
    simp only [List.length_cons] at hi hj
    rcases i with _|_|i <;> rcases j with _|_|j
    all_goals cases b
    · simp [test]
    · simp [test]
    · exact iff_of_false (by simp [test,changed]) (fun h => False.elim h)
    · exact iff_of_false (by simp [test,changed]) (fun h => h rfl)
    · have h := ih 0 (j+1) (by omega) (by omega)
      rw [name_zero] at h
      simpa [test,changed_cons] using! h
    · exact iff_of_true (by simp [test,changed_cons]) (name_succ l j (by omega))
    · exact iff_of_false (by simp [test]) (fun h => h rfl)
    · exact iff_of_false (by simp [test]) (fun h => False.elim h)
    · simp [test]
    · simp [test]
    · exact iff_of_true (by simp [test]) (name_succ l j (by omega))
    · have h := ih 0 (j+1) (by omega) (by omega)
      rw [name_zero] at h
      simpa [test] using! h
    · exact iff_of_false (by simp [test]) (fun h =>
        name_succ l i (by omega) ((word l).minimal.eq_of_le h))
    · exact iff_of_false (by simp [test]) (fun h => False.elim h)
    · exact iff_of_false (by simp [test]) (fun h => False.elim h)
    · exact iff_of_false (by simp [test]) (fun h =>
        name_succ l i (by omega) ((word l).minimal.eq_of_le h))
    · simpa [test] using! ih (i+1) (j+1) (by omega) (by omega)
    · simpa [test] using! ih (i+1) (j+1) (by omega) (by omega)

theorem changed_fast {α Γ : Type} [Finite Γ] {ea : α → List Γ} {L : α → List Bool} {n : α → ℕ}
    (hL : ComputableInPolyTime ea id L) (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea encodeBool (fun x => changed (L x) (n x)) := by
  exact (hn.forall_lt (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hL)
    (computableInPolyTime_snd ea unaryUnit)).not).not

end Comparator
open Comparator
theorem fast_word : FastMarked id word := by
  let e := (id : List Bool → List Bool)
  let b := encodeProdList e unaryUnit
  have h := computableInPolyTime_fst b unaryUnit
  have w := h.comp (computableInPolyTime_fst e unaryUnit)
  have i := h.comp (computableInPolyTime_snd e unaryUnit)
  have j := computableInPolyTime_snd b unaryUnit
  have c := computableInPolyTime_const (query e) unaryUnit 1
  apply fast_of_test e word (fun l => l.length+1) size_word name name_zero name_surj test test_spec
  · exact polyTime_add (computableInPolyTime_length e) (computableInPolyTime_const e unaryUnit 1)
  · exact (polyTime_eq i j).or ((polyTime_lt i j).and
      (((polyTime_lt (computableInPolyTime_const (query e) unaryUnit 0) i).and
        (polyTime_list_getD w (polyTime_sub i c)).not).or
          (changed_fast (polyTime_list_drop w i) (polyTime_sub (polyTime_sub j i) c))))

end ChanPak
