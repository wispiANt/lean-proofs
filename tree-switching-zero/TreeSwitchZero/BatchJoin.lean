module

public import TreeSwitchZero.BatchCoverage

@[expose] public section


/-! Split a large order by the size of its first branch. Filter *before*
constructing the full list of trees, from two smaller tables of scores. -/
namespace TreeSwitchZero.Enumeration
open Shape CensusCheck

def bank (n m : ℕ) : List Shape := generate n n m

def joinTest (n : ℕ) (data : List (List (List ℤ))) (a b : Shape) : Bool :=
  !(passesCheap n (fork a b)) ||
  !(decide (first b ≤ key a) && oriented (fork a b)) ||
  !(fit n 100000019 (score (100000019 : ℤ) (fork a b)).1) ||
  explains n data (fork a b)

def group (n m : ℕ) (data : List (List (List ℤ))) : Bool :=
  (bank m m).all fun a => (bank (n-m) m).all (joinTest n data a)

theorem by_groups {n : ℕ} (hn : 2 ≤ n) {data : List (List (List ℤ))} (hv : Valid n data)
    (hg : ∀ m ∈ List.range (n/2), group n (m+1) data = true) : OrderCheck n := by
  intro t ht hs _
  obtain ⟨mem,ho⟩ := List.mem_filter.mp ht
  obtain ⟨e,s,k⟩ := generate_spec mem
  cases t with
  | tip => simp [order] at e; omega
  | fork a b =>
    rw [order] at e
    change order a ≤ n / 2 at k
    have ha : a ∈ bank (order a) (order a) :=
      mem_generate s.1 le_rfl (largest_le a).le
    have hb : b ∈ bank (n-order a) (order a) := by
      rw [← e, Nat.add_sub_cancel_left]
      exact mem_generate s.2.1 le_rfl (Prod.Lex.toLex_le_toLex'.mp s.2.2).1
    have pos := positive a
    have h := hg (order a - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel pos, group] at h
    have he := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
    obtain ⟨cheap,good⟩ := Bool.and_eq_true_iff.mp hs
    simp only [joinTest, cheap, s.2.2, ho, good, decide_true, Bool.not_true,
      Bool.true_and, Bool.false_or] at he
    exact explain_sound hv he

end TreeSwitchZero.Enumeration
