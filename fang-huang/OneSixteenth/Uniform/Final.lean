module
public import OneSixteenth.Uniform
public import OneSixteenth.Uniform.Tail
public import OneSixteenth.Uniform.Late2

@[expose] public section


/-! # The uniform comparison for every `n ≥ 60`

Integer certificates cover dimensions 60 through 499. The analytic bound
`tail_dual` starts at 500. The exceptional pairs use `leftover_good` and `leftover2_good`. -/
namespace FangHuang
open Finset

theorem utail_all (n t : ℕ) (h1 : 60 ≤ n) (h3 : 3 ≤ t) (h4 : t + 4 ≤ n)
    (hL : ∀ ts, (n, ts) ∈ leftover → t ∉ ts) (hL2 : ∀ ts, (n, ts) ∈ leftover2 → t ∉ ts) :
    UTail n t := by
  rcases lt_or_ge n 500 with h | h
  · exact utail_lt n t h1 h h3 h4 hL hL2
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  unfold UTail
  rw [show N+2-2 = N by omega]
  exact tail_dual N (t-1) (by omega) (by omega) (by omega)

/-- **Uniform comparison**, every `n ≥ 60` and `3 ≤ t ≤ n-4`, no exceptions. -/
theorem uniform_good_all (n t : ℕ) (hn : 60 ≤ n) (h3 : 3 ≤ t) (h4 : t + 4 ≤ n)
    (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w)
    (hτ0 : 0 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * w j)
    (hτ1 : ∑ j ∈ range (n+1), (-1:ℝ)^j * w j ≤ 1)
    (hpad : w 1 + 3/16 * ∑ j ∈ range (n+1), (-1:ℝ)^j * w j ≤ 4)
    (htop : (n:ℝ) * w n ≤ w 1) : Good n t w := by
  by_cases hL : ∃ ts, (n, ts) ∈ leftover ∧ t ∈ ts
  · obtain ⟨ts, h1, h2⟩ := hL
    exact leftover_good n ts h1 t h2 w hw ha
  by_cases hL2 : ∃ ts, (n, ts) ∈ leftover2 ∧ t ∈ ts
  · obtain ⟨ts, h1, h2⟩ := hL2
    exact leftover2_good n ts h1 t h2 w hw ha
  exact uniform_good n t hn h3 h4 (fun ts h1 h2 => hL ⟨ts, h1, h2⟩) (fun ts h1 h2 => hL2 ⟨ts, h1, h2⟩)
    w hw ha hτ0 hτ1 hpad htop (fun _ => utail_all n t hn h3 h4 (fun ts h1 h2 => hL ⟨ts, h1, h2⟩)
      (fun ts h1 h2 => hL2 ⟨ts, h1, h2⟩))

end FangHuang
