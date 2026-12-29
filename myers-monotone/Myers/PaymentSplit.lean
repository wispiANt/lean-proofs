module

public import Myers.PaymentDirection

@[expose] public section

/-! Split the payment search at its 28 roots. The root list has its
own kernel check for each positive budget, separate from any recursive work. -/
namespace Myers.Payment

def roots : List (List ℕ) := [
  [1,0,3,2], [1,3,0,2], [2,0,3,1], [2,3,0,1],
  [1,0,4,3,2], [1,3,0,4,2], [1,3,4,0,2], [1,4,0,3,2],
  [2,0,4,1,3], [2,0,4,3,1], [2,1,0,4,3], [2,1,4,0,3],
  [2,3,0,4,1], [2,3,4,0,1], [2,4,0,1,3], [2,4,0,3,1],
  [3,0,4,1,2], [3,1,0,4,2], [3,1,4,0,2], [3,4,0,1,2],
  [2,1,0,5,4,3], [2,1,5,0,4,3], [2,4,0,5,1,3], [2,4,5,0,1,3],
  [3,1,0,5,4,2], [3,1,5,0,4,2], [3,4,0,5,1,2], [3,4,5,0,1,2]]

def subtree (h B : ℕ) : ℕ → Word.Check → Word.Check
  | 0, K => K
  | d+1, K => subtree h B d (Word.level h (d+2) (Word.maxSize h (d+3)) B K)

theorem unfold_search (h B d : ℕ) (K : Word.Check) :
    Word.search h B (Word.maxSize h) d K =
      Word.start h (Word.maxSize h 2) B (subtree h B d K) := by
  induction d generalizing K with
  | zero => rfl
  | succ d ih => rw [Word.search, subtree, ih]

theorem compose {h B : ℕ}
    (hb : Word.start h (Word.maxSize h 2) B (fun q => decide (q ∈ roots)) = true)
    (ht : roots.all (subtree h B h (terminal h)) = true) :
    Word.search h B (Word.maxSize h) h (terminal h) = true := by
  rw [unfold_search]
  simp only [Word.start, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb ht ⊢
  exact fun n hn p hp => (hb n hn p hp).imp_right (ht p)

end Myers.Payment
