module

public import Myers.WordLayer

@[expose] public section

/-! Split a large single expansion by its first insertion. The root has no
extra values and no lower bound on its slot. All later insertions are
checked by the original visit recursion. -/
namespace Myers.Word

def positions (t : ℕ) (p : List ℕ) := slots (t.choose 2) ((t+1).choose 2) p

def endCheck (h B t : ℕ) (K : Check) :=
  finish (credit h (t+1)) (target h (t+1)) B K

def firstInsertion (h B t : ℕ) (K : Check) (p : List ℕ) (s : ℕ × ℕ) :=
  visit (live (credit h (t+1)) ((t+1).choose 2) (target h (t+1)) B
      (weight h (t+1) * (t-1)))
    (endCheck h B t K) (positions t p) (maxSize h (t+1) - p.length - 1)
    ((p.map (raise s.2)).insertIdx s.1 s.2) s.1 [s.2]

theorem by_slots {h B t : ℕ} {K : Check} {p : List ℕ}
    (he : endCheck h B t K p = true)
    (hs : (positions t p).all (firstInsertion h B t K p) = true) :
    [p].all (level h t (maxSize h (t+1)) B K) = true := by
  rw [List.all_cons, List.all_nil, Bool.and_true]
  unfold level check
  unfold endCheck at he
  cases hn : maxSize h (t+1) - p.length with
  | zero => rw [visit, Bool.or_eq_true]; exact .inr he
  | succ n =>
    rw [visit, Bool.or_eq_true]
    apply Or.inr
    rw [Bool.and_eq_true]
    refine ⟨he,List.all_eq_true.mpr ?_⟩
    intro s hmem
    have he' := List.all_eq_true.mp hs s hmem
    unfold firstInsertion at he'
    rw [hn] at he'
    simp only [below, upto, List.countP_nil, Nat.sub_zero, Nat.add_zero, Nat.succ_sub_one,
      List.length_nil, each, Bool.and_true, Bool.or_eq_true]
    exact Or.inr he'

theorem by_parts {α : Type*} {l : List α} {f : α → Bool} (n : ℕ)
    (ha : (l.take n).all f = true) (hb : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, ha, hb]
  rfl

end Myers.Word
