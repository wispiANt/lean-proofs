module

public import FixedProof.ActualScoreGap
public import FixedProof.RecenteredScore

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

def zeroRank (s : Frame r n t u d m K L) : Clip r L :=
  ⟨0, by have := s.LB; have := s.hL; rw [mem_Ioc]; omega⟩

/-- Prescribed score replacement at rank zero with the actual free score.
The uniform errors are measured on the ordinary clipped chain. -/
theorem prescribed_rank_zero_replacement (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (nonempty : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c) {A V : ℝ} (A₀ : 0 ≤ A)
    (bound : ∀ x, |c x| ≤ A)
    (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ V)
    (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ V)
    (T : (Clip r L → Finset (Fin n)) → ℝ) (f : ℝ → ℝ) {C M J E : ℝ}
    (C₀ : 0 ≤ C)
    (hf : ∀ x y, |f x - f y| ≤ C * |x - y| * (|x - y| + 2 * |y|))
    (hT : avg n m (fun σ => T (chainSets n m d K L r σ) ^ 2) ≤ M)
    (hY : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 4) ≤ J)
    (hE : avg n m (fun σ => (T (chainSets n m d K L r σ) *
        f (lin c (chain m d σ K) / √m) - f 0 * lin c (chain m d σ K)) ^ 2) ≤ E) :
    let W := 16 * fourthEnvelope A V / (m : ℝ) ^ 2
    |dmean n m t u (pin p m G) (fun σ => T (rowSets n m d K L r D σ) *
        f (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d D K))) -
      avg n m (fun σ => T (chainSets n m d K L r σ) * f (lin c (chain m d σ K) / √m)) -
      f 0 * (dmean n m t u (pin p m G) (fun σ => lin c (σ • rowPos n m d D K)) -
        avg n m (fun σ => lin c (chain m d σ K)))| ≤
      √(5 * (r : ℝ) * M) * √(C ^ 2 * (2 * W + 8 * (√(5 * (r : ℝ) * J) * √W))) +
        √(5 * (r : ℝ) / G.card) * √E := by
  let Z := fun X : Clip r L → Finset (Fin n) => lin c (X (zeroRank s))
  let Y := fun X => Z X / √m
  let Y' := fun σ : Equiv.Perm (Fin n) =>
    freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d D K)
  have uniform (σ : Equiv.Perm (Fin n)) : Z (chainSets n m d K L r σ) = lin c (chain m d σ K) := by
    simp [Z, chainSets, zeroRank, rank]
  have fixed (σ : Equiv.Perm (Fin n)) : Z (rowSets n m d K L r D σ) = lin c (σ • rowPos n m d D K) := by
    simp [Z, rowSets, zeroRank, rank]
  have hT' := prescribed_row_moment p s ht hD hG nonempty (fun X => T X ^ 2) (fun _ => sq_nonneg _) hT
  have hY' := prescribed_row_moment p s ht hD hG nonempty (fun X => Y X ^ 4) (fun _ => by positivity)
    (show avg n m (fun σ => Y (chainSets n m d K L r σ) ^ 4) ≤ J by simpa only [Y, uniform] using hY)
  have hW := prescribed_score_gap p s ht hD hG nonempty centre A₀ bound Vi Vo
  have result := prescribed_score_replacement p s ht hD hG nonempty T Y Z Y' f C₀ hf
    hT' hY' (by simpa only [Y, Y', fixed] using hW)
    (by simpa only [Y, uniform] using hE)
  simpa only [Y, Y', fixed, uniform] using result

end Last.Signs
