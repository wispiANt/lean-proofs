module
public import OneSixteenth.LargeCoord
public import OneSixteenth.Finite

@[expose] public section


/-! `alt_split` (Finite.lean) with the clauses proved in `OneSixteenth.LargeCoord` discharged. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- `alt_split` with `h3` and every `g4tab` entry of right end at most `977` discharged. The
hypotheses `h1`, `h1'` and `h4` for the nine entries whose right end exceeds `977` are supplied in
SplitAlt.lean and Completion.lean. -/
theorem alt_split_rest (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (i : Fin n) (h0 : ∀ j, coe F {j} ≤ coe F {i}) (b0 : 37/100 ≤ coe F {i})
    (h1 : lev F 1 ≤ 398/100) (h1' : n ≤ 12 → 3/4 ≤ coe F {i} → lev F 1 ≤ 397/100)
    (h4 : ∀ e ∈ g4tab, 977 < e.2.1 → (e.1 : ℝ)/1000 ≤ coe F {i} → coe F {i} ≤ (e.2.1 : ℝ)/1000 →
      lev F 1 + lev F 2 ≤ 10 - (e.2.2 : ℝ)/1000 + tau F/4) : FarAlt n (lev F) :=
  alt_split F hF hd i h0 b0 h1 h1' (fun hb1 => split_h3 F hF hd i h0 b0 hb1) fun e he =>
    if hr : e.2.1 ≤ 977 then split_h4_le977 F hF hd i e he hr else h4 e he (by omega)


end FangHuang
