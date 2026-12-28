module

public import FixedProof.Compose.RankZeroTest
public import FixedProof.Compose.GaussianTame
public import FixedProof.Compose.TameWeight
public import FixedProof.Proposition64Interfaces

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

open Last.Sc

set_option maxHeartbeats 360000 in
/-- Apply the rank-zero replacement to the same Gaussian mean that
appears in the signed slack comparison. -/
theorem gaussian_slack_mean_at_zero {r : ℕ} (hr : 3 ≤ r) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ {n m t u d K L : ℕ} {h η S C : ℝ} {F : Finset (Finset (Fin n))}
    (cut : Cut r n t u d m K h η F) (frame : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r))
    (S1 : 1 ≤ S) (C0 : 0 ≤ C)
    (m2 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 2) ≤ C * S ^ 2)
    (m5 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 5) ≤ C * S ^ 5)
    {c : Fin n → ℝ} (hc : Centred m c),
    let a := 2 * lam r n m
    let G := gd (fun x => c x / √(m : ℝ)) (fun y => Real.exp (-a * y ^ 2))
    |MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L G -
      (curvedCutMeans cut f c).2| ≤
      40 * r * (2 * C + 16) * (S ^ 2 / m) *
        (2 * (B₁ / √m) * √(normSq c) + 8 * (B₂ / (√(m : ℝ)) ^ 2) * normSq c) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨B₁, B₂, B₃, b₁, b₂, _, tamo⟩ := gaussian_tame_uniform (lo := 1) (hi := 12 * r)
    one_pos (by linarith)
  refine ⟨B₁, B₂, b₁, b₂, ?_⟩
  intro n m t u d K L h η S C F cut frame f p₁ R hn fit S1 C0 m2 m5 c hc a G
  have lo : 1 ≤ a := by dsimp [a]; linarith only [cut.lam_ge, r3]
  have hi : a ≤ 12 * (r : ℝ) := by dsimp [a]; linarith only [cut.lam_le]
  let p := fun y : ℝ => Real.exp (-a * y ^ 2)
  let P := √(m : ℝ)
  obtain ⟨g1, g2, tm⟩ := tamo (k := a) lo hi
  have tm0 : Tame p g1 g2 B₁ B₂ B₃ := tm
  have scaled := tm0.div_input cut.P0
  have rankBound := f.layerMeans_rank_zero cut frame hn fit S1 C0 m2 m5 hc
    (G := fun y => p (y / P)) (G' := fun y => g1 (y / P) / P)
    (G₁ := B₁ / P) (G₂ := B₂ / P ^ 2)
    scaled.p1 scaled.p2 scaled.b1 (taylor_quad scaled.d1 scaled.d2 scaled.b2)
  let setMean := MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
  have eq : setMean (gd c (fun y => p (y / P))) = setMean G := by
    apply congrArg setMean
    change gd c (fun y => p (y / P)) = gd (fun x => c x / P) p
    funext X Y
    simp only [gd, ← sum_div, add_div]
  have meanEq : avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / P)) =
      (curvedCutMeans cut f c).2 := by
    change avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / P)) =
      avg n m (fun σ => (f.cut σ : ℝ) * Real.exp (-2 * lam r n m *
        (lin c (chain m d σ K) / P) ^ 2))
    apply avg_congr
    intro σ _
    have expEq : p (lin c (chain m d σ K) / P) =
        Real.exp (-2 * lam r n m * (lin c (chain m d σ K) / P) ^ 2) := by
      dsimp only [p, a]
      congr 1
      ring
    rw [expEq]
  change |setMean (gd c (fun y => p (y / P))) -
    avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / P))| ≤ _ at rankBound
  rw [eq, meanEq] at rankBound
  exact rankBound

end Last
