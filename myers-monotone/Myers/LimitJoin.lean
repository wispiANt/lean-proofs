module

public import Myers.ContinuumUpper
public import Myers.LimitCases
public import Myers.LimitSmall

@[expose] public section

namespace Myers.K7.Limit

theorem from_estimates (o : Bool) (s h : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h)
    (mixed : ∀ {x y : ℚ}, 0 ≤ x → 0 ≤ y →
      A0 o s (normX o s h x) (normX o s h y) - delta o s (N o s h) ≤
        (A o s h x y : ℝ) / areaScale o s h)
    (four : L4 o s) (five : L5 o s) : Bounded o s h := by
  have hn := nMin_le o s h hh
  have hd := delta_antitone o s hs (nMin_pos o s) hn
  have H : Bounds o s h := {
    lower := fun x hx => (sub_le_sub_left hd _).trans (U_bounds o s h hs hx).1
    upper := fun x hx => (U_bounds o s h hs hx).2
    mixed := fun x y hx hy => (sub_le_sub_left hd _).trans (mixed hx hy)
    grad := fun x hx => (slope_bound o s h hs hx).trans
      (ell_antitone o s (nMin_pos o s) hn _)
  }
  exact assemble_limit o s h hs hs' hh H (small o s h hs hs' hh H) four five

end Myers.K7.Limit
