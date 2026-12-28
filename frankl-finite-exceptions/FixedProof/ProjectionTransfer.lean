module

public import FixedProof.Last.Proj
public import FixedProof.Last.Cutoff
public import FixedProof.Last.Cut
public import FixedProof.Band

@[expose] public section

/-! The change of the projected coefficients when the cutoff on the same
central chain is replaced by a shorter clip. -/

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- Cutting down the original clip truncates the larger cutoff at the
two new endpoints. Absent layers at the lower endpoint use the same dummy
convention as Last.cutoff. -/
theorem cutoff_shorten {r n d m K J L : ℕ} {F : Finset (Finset (Fin n))}
    (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (hd0 : 0 < d)
    (hJL : J ≤ L) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) :
    cutoff r m d K J F σ =
      max (-((r - 1 : ℕ) * J : ℤ)) (min (J : ℤ) (cutoff r m d K L F σ)) := by
  let a : ℤ := -((r - 1 : ℕ) * J : ℤ)
  let b : ℤ := -((r - 1 : ℕ) * L : ℤ)
  let X := cutoff r m d K J F σ
  let Y := cutoff r m d K L F σ
  have hab : b ≤ a := by
    have hJL' : (J : ℤ) ≤ L := by exact_mod_cast hJL
    exact neg_le_neg (mul_le_mul_of_nonneg_left hJL' (by positivity))
  have smallLo : a ≤ X := cutoff_ge J σ
  have smallHi : X ≤ J := cutoff_le J σ
  have hJL' : (J : ℤ) ≤ L := by exact_mod_cast hJL
  change X = max a (min (J : ℤ) Y)
  apply le_antisymm
  · by_contra! h
    have ha : a < X := (le_max_left _ _).trans_lt h
    have hm := (le_cutoff hF hs hd hd0 hσ ha smallHi).mp (le_refl X)
    have hy : X ≤ Y :=
      (le_cutoff hF hs hd hd0 hσ (hab.trans_lt ha) (smallHi.trans hJL')).mpr hm
    exact (not_lt_of_ge ((le_min smallHi hy).trans (le_max_right _ _))) h
  · by_contra! h
    have hmin : X < min (J : ℤ) Y := (lt_max_iff.mp h).resolve_left (not_lt_of_ge smallLo)
    have hi : min (J : ℤ) Y ≤ J := min_le_left _ _
    have lo := smallLo.trans_lt hmin
    have hy : min (J : ℤ) Y ≤ Y := min_le_right _ _
    have hmem := (le_cutoff hF hs hd hd0 hσ (hab.trans_lt lo) (hi.trans hJL')).mp hy
    exact (not_le_of_gt hmin) ((le_cutoff hF hs hd hd0 hσ lo hi).mpr hmem)

/-- At a fixed pair of central slice levels, a change of the cutoff has
squared projection norm at most its mean square divided by a lower bound
on the two variance factors. -/
theorem projection_change {n m : ℕ} (hm : 1 < m) (hn : 1 < n - m)
    (A : Finset (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    (vi : ρ ≤ vfac m (A ∩ inside n m).card)
    (vo : ρ ≤ vfac (n - m) (A \ inside n m).card)
    (T U : Equiv.Perm (Fin n) → ℝ) :
    ρ * normSq (fun x => proj m T A x - proj m U A x) ≤
      avg n m (fun σ => (T σ - U σ) ^ 2) := by
  let c := fun x => proj m T A x - proj m U A x
  have linDiff (X : Finset (Fin n)) : lin c X = lin (proj m T A) X - lin (proj m U A) X := by
    simp only [lin, c, sum_sub_distrib]
  have hc : Centred m c := by
    have hp : Centred m (proj m T A) := proj_centred (by omega) (by omega)
    have hq : Centred m (proj m U A) := proj_centred (by omega) (by omega)
    constructor
    · rw [linDiff, hp.1, hq.1, sub_self]
    · rw [linDiff, hp.2, hq.2, sub_self]
  have vni := (hρ.trans_le vi).ne'
  have vno := (hρ.trans_le vo).ne'
  let Z := fun σ : Equiv.Perm (Fin n) => lin c (σ • A)
  have cross : avg n m (fun σ => (T σ - U σ) * Z σ) =
      avg n m (fun σ => Z σ ^ 2) := by
    calc
      _ = avg n m (fun σ => T σ * Z σ) - avg n m (fun σ => U σ * Z σ) := by
        rw [← avg_sub]
        exact avg_congr fun σ _ => sub_mul _ _ _
      _ = avg n m (fun σ => lin (proj m T A) (σ • A) * Z σ) -
          avg n m (fun σ => lin (proj m U A) (σ • A) * Z σ) := by
        exact congrArg₂ (· - ·) (proj_inner hm hn vni vno hc) (proj_inner hm hn vni vno hc)
      _ = _ := by
        rw [← avg_sub]
        refine avg_congr fun σ _ => ?_
        rw [← sub_mul, ← linDiff, sq]
  have leSq : avg n m (fun σ => Z σ ^ 2) ≤ avg n m (fun σ => (T σ - U σ) ^ 2) := by
    have h := avg_nonneg (n := n) (m := m) (f := fun σ => ((T σ - U σ) - Z σ) ^ 2)
      (fun _ _ => sq_nonneg _)
    have eq : avg n m (fun σ => ((T σ - U σ) - Z σ) ^ 2) =
        avg n m (fun σ => (T σ - U σ) ^ 2) -
          2 * avg n m (fun σ => (T σ - U σ) * Z σ) + avg n m (fun σ => Z σ ^ 2) := by
      rw [← avg_mul, ← avg_sub, ← avg_add]
      exact avg_congr fun σ _ => by ring
    rw [eq, cross] at h
    linarith only [h]
  have var := cov_all hm hn A c hc
  change ρ * normSq c ≤ _
  refine le_trans ?_ leSq
  unfold normSq
  rw [split_sides (m := m)]
  simp only [sq, Z] at *
  rw [var, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right vi (sum_nonneg (fun x _ => mul_self_nonneg (c x))))
    (mul_le_mul_of_nonneg_right vo (sum_nonneg (fun x _ => mul_self_nonneg (c x))))

set_option maxHeartbeats 800000 in
/-- The fourth moment of the longer cutoff controls the error in the
projection after transferring to a short clip at the same width. -/
theorem projection_cutoff_shorten {r n t u d m K J L : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}
    (c : Cut r n t u d m K h η F) (hm : 1 < m) (hn : 1 < n - m)
    (hJ : 0 < J) (hJL : J ≤ L) {ρ : ℝ} (hρ : 0 < ρ)
    (vi : ρ ≤ vfac m (start n m d K ∩ inside n m).card)
    (vo : ρ ≤ vfac (n - m) (start n m d K \ inside n m).card) :
    let T := fun σ => (cutoff r m d K L F σ : ℝ)
    let U := fun σ => (cutoff r m d K J F σ : ℝ)
    ρ * normSq (fun x => proj m T (start n m d K) x - proj m U (start n m d K) x) ≤
      avg n m (fun σ => T σ ^ 4 / (J : ℝ) ^ 2) := by
  let T : Equiv.Perm (Fin n) → ℝ := fun σ => cutoff r m d K L F σ
  let U : Equiv.Perm (Fin n) → ℝ := fun σ => cutoff r m d K J F σ
  change ρ * normSq (fun x => proj m T (start n m d K) x - proj m U (start n m d K) x)
    ≤ avg n m (fun σ => T σ ^ 4 / (J : ℝ) ^ 2)
  refine (projection_change hm hn (start n m d K) hρ vi vo T U).trans ?_
  refine avg_mono fun σ hσ => ?_
  dsimp only [T, U]
  rw [cutoff_shorten c.sized c.shifted c.hdm c.hd0 hJL hσ]
  simp only [Int.cast_max, Int.cast_min, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  have br : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ r - 1 by have := c.hr; omega)
  have j0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  simpa only [neg_mul, (show Even (4 : ℕ) from ⟨2, rfl⟩).pow_abs] using
    Curved.clip_transfer_sq (T := (cutoff r m d K L F σ : ℝ)) br j0

end Last
