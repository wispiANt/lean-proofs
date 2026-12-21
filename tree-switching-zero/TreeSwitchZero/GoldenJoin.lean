module

public import TreeSwitchZero.BatchJoin
public import TreeSwitchZero.SieveBuckets

@[expose] public section


/-! A mandatory golden-ratio factor gives a modular join at 503.
The join tests only candidates whose keys can agree, plus all exceptions. -/
namespace TreeSwitchZero.Enumeration
open Shape CensusCheck Classification

def golden (n m d : ℕ) (data : List (List (List ℤ))) : Bool :=
  joinAll 503 (joinTest n data) d (bank m m) (bank (n-m) m)

theorem golden_dvd {n : ℕ} (hn : n = 17 ∨ n = 20) (t : Shape)
    (p : Passes n (model t)) : (4591 : ℤ) ∣ (score (503 : ℤ) t).1 := by
  have h := score_dvd n t p 503 6 (by rcases hn with rfl|rfl <;> unfold Needed <;> decide)
  exact dvd_trans (by decide +kernel : (4591 : ℤ) ∣ Visibility.value (coeffs 6) 503) h

def GoldenCheck (n : ℕ) : Prop :=
  ∀ t ∈ shapes n, selected n t = true → (4591 : ℤ) ∣ (score (503 : ℤ) t).1 →
    Classified representatives (model t)

theorem by_golden {n : ℕ} (hn : 2 ≤ n) {data : List (List (List ℤ))} (hv : Valid n data)
    (d : ℕ) (hg : ∀ m ∈ List.range (n/2), golden n (m+1) d data = true) : GoldenCheck n := by
  intro t ht hs hd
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
    rw [Nat.sub_add_cancel pos, golden] at h
    have he := join_ok h ha hb hd
    obtain ⟨cheap,good⟩ := Bool.and_eq_true_iff.mp hs
    simp only [joinTest, cheap, s.2.2, ho, good, decide_true, Bool.not_true,
      Bool.true_and, Bool.false_or] at he
    exact explain_sound hv he

end TreeSwitchZero.Enumeration
