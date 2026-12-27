module
public import OneSixteenth.CertCell

@[expose] public section


/-! # The rows of `FarAlt` used by the uniform comparison

Every far alternative gives `w₁ ≤ 398/100` and the two-level gap `35/1000`:
`small.h3` has `9/250`; `split.h3` has `min(4b - 1 - 13b²/4, 3/4 + 7b - 83b²/8) ≥ 35/1000` on
`[37/100, 3/4]` (both quadratics are concave; the first is `.035075` at `b = .37`); `split.h4`
has an entry of `g4tab` with gap at least `40/1000` at every `b ≥ 3/4`.

The uniform gap `35/1000` replaces `.036`. The pairs that then fail are listed in `leftover2`. -/
namespace FangHuang
open Finset

set_option maxRecDepth 100000 in
theorem g4tab_cover : tabOK 750 1000 35 g4tab = true := by decide +kernel

theorem farAlt_rows {n : ℕ} {w : ℕ → ℝ} (ha : FarAlt n w) :
    w 1 ≤ 398/100 ∧
    w 1 + w 2 ≤ 10 - 35/1000 + (∑ j ∈ range (n+1), (-1:ℝ)^j * w j)/4 := by
  rcases ha with ⟨h1, -, h3⟩ | ⟨b, X, Y, Z, -, b0, b1, h1, -, -, h3, h4⟩
  · exact ⟨h1, by linarith⟩
  · refine ⟨h1, ?_⟩
    rcases le_or_gt b (3/4) with hb | hb
    · have h := h3 hb
      have q1 : 0 ≤ (4*b - 1 - 13/4*b^2) - 35/1000 := by
        have := concave_quad (c0 := -1 - 35/1000) (c1 := 4) (c2 := 13/4) (x := 37/100) (y := 3/4)
          (B := b) (by norm_num) (by norm_num) (by norm_num) b0 hb
        linarith
      have q2 : 0 ≤ (3/4 + 7*b - 83/8*b^2) - 35/1000 := by
        have := concave_quad (c0 := 3/4 - 35/1000) (c1 := 7) (c2 := 83/8) (x := 37/100) (y := 3/4)
          (B := b) (by norm_num) (by norm_num) (by norm_num) b0 hb
        linarith
      have : 35/1000 ≤ min (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2) := le_min (by linarith)
        (by linarith)
      linarith
    · obtain ⟨e, he, e1, e2, e3⟩ := tabOK_sound 35 g4tab 750 1000 g4tab_cover (1000*b)
        (by push_cast; linarith) (by push_cast; linarith)
      have h := h4 e he (by linarith) (by linarith)
      have : (35:ℝ) ≤ e.2.2 := by exact_mod_cast e3
      linarith

end FangHuang
