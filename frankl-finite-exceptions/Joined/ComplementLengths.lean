module

public import Joined.PoolArithmetic
public import Joined.RankStatements

@[expose] public section

open Window

namespace WindowRanks

/-- The two sizes left after removing h targets. Signed lengths are
written in integers so the outside deficit is retained. -/
theorem target_complement_lengths (a : Parameters) (K b h j s : ℕ)
    (hh : h ≤ a.r) (hK : K ≤ a.d) (hm : width a K + b ≤ a.n) :
    let v := shiftedSplit a K b
    let q := a.r - h
    let z : ℤ := (h : ℤ) * j - (q : ℤ) * s
    (v.m : ℤ) - (h : ℤ) * ((K : ℤ) + j) =
      (q : ℤ) * ((K : ℤ) - s) + ((a.t : ℤ) + b - z) ∧
    (v.N : ℤ) - (h : ℤ) * ((v.g : ℤ) - j) =
      (q : ℤ) * ((v.g : ℤ) + s) - ((a.t : ℤ) + a.u + b - z) := by
  have hg' : (((shiftedSplit a K b).g : ℕ) : ℤ) = (a.d : ℤ) - K :=
    Nat.cast_sub hK
  have hN' : (((shiftedSplit a K b).N : ℕ) : ℤ) =
      (a.n : ℤ) - ((width a K : ℤ) + b) := by
    change (((a.n - (width a K + b) : ℕ) : ℤ)) = _
    rw [Nat.cast_sub hm, Nat.cast_add]
  dsimp only
  rw [hN', hg', Nat.cast_sub hh]
  unfold shiftedSplit width Parameters.u
  push_cast
  constructor <;> ring

/-- Numeric slack in §22.3(1). At most .003r target excess leaves at
least .007r inside labels for the initial segment, and the outside
deficit is nonnegative before adding any dummies for removed labels. -/
theorem short_target_slack (a : Parameters) (s j b : ℕ)
    (hr : 4000 ≤ a.r) (ht : a.r ≤ 100 * a.t) (hu : 0 ≤ a.u)
    (hs : 1 ≤ s) (hj : 4000 * s ≤ j) :
    let h := shortTargetCount a.r s j
    let u := shortTargetOffset a.r s h
    let z := h * u - (a.r - h) * s
    7 * a.r ≤ 1000 * (a.t + b - z) ∧
    0 ≤ (a.t : ℤ) + a.u + b - z := by
  let h := shortTargetCount a.r s j
  let u := shortTargetOffset a.r s h
  let z := h * u - (a.r - h) * s
  obtain ⟨_, _, _, _, hZ, _⟩ := upper_tail_target_numbers a.r s j hr hs hj
  have hNat : z ≤ a.t + b := by change 1000 * z ≤ 3 * a.r at hZ; omega
  refine ⟨?_, ?_⟩
  · change 7 * a.r ≤ 1000 * (a.t + b - z)
    change 1000 * z ≤ 3 * a.r at hZ
    omega
  · have hZ' : (z : ℤ) ≤ (a.t : ℤ) + b := by exact_mod_cast hNat
    omega

end WindowRanks
