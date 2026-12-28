module

public import From34
public import Assembly

@[expose] public section

namespace AllColours

/-- At a fixed rank the recursive split needs only that rank's balanced input. -/
theorem colour_of_balanced {r : ℕ} (hr : 34 ≤ r) (eq : TwoColours.Balanced r)
    (k : ℕ) (hk : 1 ≤ k) : Colour r k := by
  apply recurse eq _ k hk
  intro a b ha hb hs hl hu
  have H := unequal_from_34 hr (a := a) (b := b) ⟨ha,hb,hs,hl,hu⟩
  have ht := clock_of_bill hb (bills ha (intersections_of_scalar H))
  have h4 : 4 ≤ r := by omega
  exact of_common (by omega) ha hb (traces ha hb
    (of_terminal h4 ha hb (by linarith) (terminal h4 ha hb (process ht))))

end AllColours
