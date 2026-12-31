module
public import CameronGreedy

@[expose] public section
namespace CameronGreedy

theorem symmetric_bound (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r < n)
    (seq : List (Point n r)) (h : IsGreedySequence (sym n) seq) :
    seq.length < 5 * minBaseSize (sym n) r := by
  exact run_bound (sym n) hr hn sym_to_alt (fun _ => id)
    (fun B x _ k y => minimizes (sym n) B x y (k y)) seq h

theorem alternating_bound (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r < n)
    (seq : List (Point n r)) (h : IsGreedySequence (alt n) seq) :
    seq.length < 5 * minBaseSize (alt n) r := by
  exact run_bound (alt n) hr hn (fun _ => id) sym_to_alt alt_step seq h

end CameronGreedy
