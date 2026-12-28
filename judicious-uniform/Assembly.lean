module

public import Scaled

@[expose] public section

namespace AllColours

theorem small {r : ℕ} (hr : 1 ≤ r) (hu : r ≤ 3) (k : ℕ) (hk : 1 ≤ k) :
    Colour r k := by
  have split (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1) : Split r a b :=
    of_common hr ha hb (traces ha hb (low hu ha hb hs))
  apply recurse _ (fun a b ha hb hs _ _ => split a b ha hb hs) k hk
  simpa only [TwoColours.Balanced,Split,div_pow,one_pow] using
    split (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)

/-- The two still-needed rank families, with no hypotheses on the hypergraph. -/
theorem assemble
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (unequal : ∀ r : ℕ, 4 ≤ r → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      4/3 ≤ a/b → a/b ≤ 2 → Budget r a b) : Statement := by
  intro r k hr hk
  by_cases hu : r ≤ 3
  · exact small hr hu k hk
  have h4 : 4 ≤ r := by omega
  exact recurse (equal r h4) (fun a b ha hb hs hl hh =>
    of_common hr ha hb (traces ha hb (unequal r h4 a b ha hb hs hl hh))) k hk

end AllColours
