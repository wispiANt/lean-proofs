module

public import Spanning.One
public import Spanning.Two
public import Spanning.Three
public import Spanning.Four
public import Spanning.Six
public import Spanning.LargeCut
public import Spanning.Seven
public import Spanning.Eight
public import Spanning.NineStrong
public import Spanning.SixOrders
public import Spanning.Ten
public import Spanning.Twelve
public import Spanning.Fourteen
public import Spanning.Sixteen
public import Spanning.Seventeen
public import Spanning.EulerSplit
public import Spanning.EulerTarget
public import Spanning.PairMore
public import Spanning.EulerExpose
public import Spanning.EulerForestCount
public import Spanning.EulerTriple
public import Spanning.EulerHits
public import Spanning.EulerTokens
public import Spanning.EulerEvent
public import Spanning.EulerTripleCount
public import Spanning.EulerLargeCount
public import Spanning.EulerLong
public import Spanning.ShortLarge
public import Spanning.ShortFinite

@[expose] public section
namespace Spanning

/-- The first three parameters, with the original order and connectivity bounds. -/
theorem bangJensenJordan_le_three (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 3)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl|rfl|rfl
  · exact bangJensenJordan_one hn hd hs
  · exact bangJensenJordan_two hn hd hs
  · exact bangJensenJordan_three hn hd hs

/-- The first four parameters with the conjectured sharp threshold. -/
theorem bangJensenJordan_le_four (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 4)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 4
  · subst k
    exact bangJensenJordan_four hn hd hs
  · exact bangJensenJordan_le_three k n hk (by omega) hn D hd hs

/-- The conjecture through five, including the sharp order boundary. -/
theorem bangJensenJordan_le_five (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 5)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 5
  · subst k
    exact bangJensenJordan_five hn hd hs
  · exact bangJensenJordan_le_four k n hk (by omega) hn D hd hs

/-- The conjecture through six, including the sharp order boundary. -/
theorem bangJensenJordan_le_six (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 6)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 6
  · subst k
    exact bangJensenJordan_six hn hd hs
  · exact bangJensenJordan_le_five k n hk (by omega) hn D hd hs

/-- The conjecture through seven, including the sharp order boundary. -/
theorem bangJensenJordan_le_seven (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 7)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 7
  · subst k
    exact bangJensenJordan_seven hn hd hs
  · exact bangJensenJordan_le_six k n hk (by omega) hn D hd hs

/-- The conjecture through eight, including the sharp order boundary. -/
theorem bangJensenJordan_le_eight (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 8)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 8
  · subst k
    exact bangJensenJordan_eight hn hd hs
  · exact bangJensenJordan_le_seven k n hk (by omega) hn D hd hs

/-- The conjecture through nine, including the sharp order boundary. -/
theorem bangJensenJordan_le_nine (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 9)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 9
  · subst k
    exact bangJensenJordan_nine hn hd hs
  · exact bangJensenJordan_le_eight k n hk (by omega) hn D hd hs

/-- The conjecture through ten, including the sharp order boundary. -/
theorem bangJensenJordan_le_ten (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 10)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases eq : k = 10
  · subst k
    exact bangJensenJordan_ten hn hd hs
  · exact bangJensenJordan_le_nine k n hk (by omega) hn D hd hs

theorem bangJensenJordan_le_twelve (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 12)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases small : k ≤ 10
  · exact bangJensenJordan_le_ten k n hk small hn D hd hs
  exact eleven_twelve (by omega) le hn hd hs

theorem bangJensenJordan_le_fourteen (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 14)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases small : k ≤ 12
  · exact bangJensenJordan_le_twelve k n hk small hn D hd hs
  exact thirteen_fourteen (by omega) le hn hd hs

theorem bangJensenJordan_le_sixteen (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 16)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases small : k ≤ 14
  · exact bangJensenJordan_le_fourteen k n hk small hn D hd hs
  exact fifteen_sixteen (by omega) le hn hd hs

theorem bangJensenJordan_le_seventeen (k n : Nat) (hk : 1 ≤ k) (le : k ≤ 17)
    (hn : 2*k + 1 ≤ n) (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases small : k ≤ 16
  · exact bangJensenJordan_le_sixteen k n hk small hn D hd hs
  have : k = 17 := by omega
  subst k
  exact bangJensenJordan_seventeen hn hd hs

/-- Verified range of the conjecture, including all parameters at the
first eight admissible orders. -/
theorem bangJensenJordan_partial (k n : Nat) (hk : 1 ≤ k) (hn : 2*k + 1 ≤ n)
    (range : k ≤ 18 ∨ n ≤ 2*k + 8 ∨ 5*k ≤ 2*n)
    (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases small : k ≤ 17
  · exact bangJensenJordan_le_seventeen k n hk small hn D hd hs
  by_cases large : 5*k ≤ 2*n
  · by_cases m : n ≤ 3*k
    · exact bangJensenJordan_middle hk large m hd hs
    exact bangJensenJordan_long (by omega) (by omega) hd hs
  have r : n ≤ 2*k+8 := by omega
  by_cases short : n ≤ 2*k+6
  · exact six_orders (by omega) hn short hd hs
  exact bangJensenJordan_gap_seven_eight (by omega) hd hs

/-- Classes of Directed Graphs, p. 44, Conjecture 2.3.4. -/
theorem bangJensenJordan (k n : Nat) (hk : 1 ≤ k) (hn : 2*k + 1 ≤ n)
    (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases broad : k ≤ 18 ∨ n ≤ 2*k + 8 ∨ 5*k ≤ 2*n
  · exact bangJensenJordan_partial k n hk hn broad D hd hs
  by_cases small : k ≤ 25
  · exact bangJensenJordan_short_finite small (by omega) (by omega) hd hs
  exact bangJensenJordan_short_large (by omega) (by omega) (by omega) hd hs

end Spanning
