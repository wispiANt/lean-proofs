module

public import Mathlib.Tactic.IntervalCases
public import FW.Domain
public import FW.Dim6
public import FW.Dim7
public import FW.Dim8
public import FW.Dim9
public import FW.Dim10
public import FW.Dim11
public import FW.Dim12
public import FW.Dim13
public import FW.Dim14
public import FW.Dim15
public import FW.Dim16
public import FW.Dim17
public import FW.Dim18
public import FW.Dim19
public import FW.Dim20
public import FW.Dim21
public import FW.Dim22
public import FW.Dim23
public import FW.Dim24
public import FW.Dim25
public import FW.Dim26
public import FW.Dim27
public import FW.Dim28

@[expose] public section

/-! Generated exponent schedule and evidence for every induction step. -/
namespace FW.Cells
def early : ℕ → Exp
  | 6 => ⟨51, 70⟩
  | 7 => ⟨18, 25⟩
  | 8 => ⟨17, 25⟩
  | 9 => ⟨47, 70⟩
  | 10 => ⟨9, 14⟩
  | 11 => ⟨40, 63⟩
  | 12 => ⟨35, 57⟩
  | 13 => ⟨23, 38⟩
  | 14 => ⟨36, 61⟩
  | 15 => ⟨29, 50⟩
  | 16 => ⟨37, 65⟩
  | 17 => ⟨14, 25⟩
  | 18 => ⟨11, 20⟩
  | 19 => ⟨27, 50⟩
  | 20 => ⟨35, 66⟩
  | 21 => ⟨13, 25⟩
  | 22 => ⟨26, 51⟩
  | 23 => ⟨1, 2⟩
  | 24 => ⟨25, 51⟩
  | 25 => ⟨12, 25⟩
  | 26 => ⟨23, 50⟩
  | _ => ⟨47, 60⟩

def exponent (n : ℕ) := if 27 ≤ n then (⟨9, 20⟩ : Exp) else early n

theorem certified (n : ℕ) (hn : 5 ≤ n) :
    ∃ r t, check (min (n+1) 28) (exponent n) (exponent (n+1)) r t = true := by
  by_cases h : 27 ≤ n
  · rw [min_eq_right (by omega),exponent,exponent]
    simp only [h,show 27 ≤ n+1 by omega,ite_true]
    exact ⟨_,_,checked28⟩
  have : n ≤ 26 := by omega
  interval_cases n
  · exact ⟨_,_,checked6⟩
  · exact ⟨_,_,checked7⟩
  · exact ⟨_,_,checked8⟩
  · exact ⟨_,_,checked9⟩
  · exact ⟨_,_,checked10⟩
  · exact ⟨_,_,checked11⟩
  · exact ⟨_,_,checked12⟩
  · exact ⟨_,_,checked13⟩
  · exact ⟨_,_,checked14⟩
  · exact ⟨_,_,checked15⟩
  · exact ⟨_,_,checked16⟩
  · exact ⟨_,_,checked17⟩
  · exact ⟨_,_,checked18⟩
  · exact ⟨_,_,checked19⟩
  · exact ⟨_,_,checked20⟩
  · exact ⟨_,_,checked21⟩
  · exact ⟨_,_,checked22⟩
  · exact ⟨_,_,checked23⟩
  · exact ⟨_,_,checked24⟩
  · exact ⟨_,_,checked25⟩
  · exact ⟨_,_,checked26⟩
  · exact ⟨_,_,checked27⟩

end FW.Cells
