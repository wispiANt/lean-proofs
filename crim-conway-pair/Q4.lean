module

public import Q4.Classification
public import Q4.Counts

@[expose] public section

namespace Crim

/-- On an odd boundary only odd successors need recursive value-one tests. -/
theorem odd_one {w} (l : Live w) (o : w.length % 2 ≠ 0) :
    One w ↔ (¬ ∃ v, Next w v ∧ S v) ∧
      ∀ v, Live v → Next w v → v.length % 2 ≠ 0 → ¬ One v := by
  constructor
  · intro p
    refine ⟨?_,fun _ _ c _ => excludes l c p⟩
    rintro ⟨v,c,s⟩
    obtain ⟨r,e⟩ := Bridge.sEven s
    exact excludes l c p ((even_word (.inr r) e).mpr s)
  rintro ⟨a,b⟩
  apply makeOne l (Bridge.oddWin l o)
  intro v r c p
  by_cases e : v.length % 2 = 0
  · exact a ⟨v,c,(even_word (.inr r) e).mp p⟩
  exact b v r c e p

/-- Count partitions by their unique valid boundary, using encode and decode. -/
noncomputable def partitionCount (X : Shape → Prop) :=
  wordCount (fun w => Valid w ∧ X (rows w))

theorem wordCount_congr {n} {X Y : FA.Lang}
    (h : ∀ w, w.length = n → (X w ↔ Y w)) : wordCount X n = wordCount Y n := by
  induction n generalizing X Y with
  | zero =>
    by_cases e : X []
    · simp [wordCount,e,(h [] rfl).mp e]
    simp [wordCount,e,mt (h [] rfl).mpr e]
  | succ n ih =>
    rw [wordCount,wordCount]
    exact congr (congrArg Nat.add (ih (fun w e => h (a::w) (by simp [e]))))
      (ih (fun w e => h (b::w) (by simp [e])))

theorem pair_count (m) :
    partitionCount (fun p => grundy 0 p = 1 ∧ grundy 1 p = 0) (2*m) = wordCount C (2*m) := by
  apply wordCount_congr
  intro w _
  exact ⟨fun h => (question_four_word h.1).mp h.2,fun h =>
    let v : Valid w := .inr (Bridge.sEven (Bridge.subC h)).1
    ⟨v,(question_four_word v).mpr h⟩⟩

theorem one_count (m) :
    partitionCount (fun p => grundy 0 p = 1) (2*m) = wordCount S (2*m) := by
  apply wordCount_congr
  intro w e
  have even : w.length % 2 = 0 := by omega
  exact ⟨fun h => (even_word h.1 even).mp h.2,fun h =>
    let v : Valid w := .inr (Bridge.sEven h).1
    ⟨v,(even_word v even).mpr h⟩⟩

theorem partition_counts (m) (h : 2 ≤ m) :
    partitionCount (fun p => grundy 0 p = 1 ∧ grundy 1 p = 0) (2*m) =
      2 + binom m 3 ∧
    partitionCount (fun p => grundy 0 p = 1) (2*m) =
      2 + 3*binom m 3 + 2*binom (m-1) 3 :=
  ⟨(pair_count m).trans (count_question_four m h),(one_count m).trans (count_even_one m h)⟩

theorem partition_counts_two :
    partitionCount (fun p => grundy 0 p = 1 ∧ grundy 1 p = 0) 2 = 1 ∧
    partitionCount (fun p => grundy 0 p = 1) 2 = 1 :=
  ⟨(pair_count 1).trans count_two.1,(one_count 1).trans count_two.2⟩
