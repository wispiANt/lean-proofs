module

public import Fusible.Item3Steps

@[expose] public section

/-!
# `PureMono` proved

Pure monotonicity: `h(D_i) ≤ h(D_j)` for `i ≤ j`, `D_j = C - 2^-j`.

Made exact here: `D_{j+1} = (D_j + (C-1) + 1)/2` is one legal fusion of `D_j` with the
integer `C - 1` (their difference is `1 - 2^-j < 1`). A fusion presentation has height `max + 1`, so
`h(D_{j+1}) ≥ h(D_j) + 1` (`hmax_dp_succ`); induction on `j` gives `PureMono`. It holds at every cut
`C ≥ 1`, strictly; `Item3` uses it at `C ≥ 3`. No premise is added.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
noncomputable section

/-- Every natural number is fusible. -/
theorem natCast_fusible : ∀ n : ℕ, IsFusible (n : ℚ)
  | 0 => by simpa using IsFusible.zero
  | n + 1 => by
    have := FusibleNumber.add_one (natCast_fusible n)
    push_cast
    exact this

/-- `D_j = C - 2^-j` is fusible for `C ≥ 1` (window over the integer `C - 1`). -/
theorem dp_fusible {C : ℕ} (hC : 1 ≤ C) (j : ℕ) : IsFusible (Dp C j) := by
  have h := FusibleNumber.window (natCast_fusible (C - 1)) j
  unfold Dp
  convert h using 1
  rw [Nat.cast_sub hC]
  push_cast
  ring

/-- One fusion step: `h(D_{j+1}) ≥ h(D_j) + 1`, since `D_{j+1} = fuse(D_j, C-1)`. -/
theorem hmax_dp_succ {C : ℕ} (hC : 1 ≤ C) (j : ℕ) : hmax (Dp C j) + 1 ≤ hmax (Dp C (j + 1)) := by
  obtain ⟨k, hk⟩ := (natCast_fusible (C - 1)).exists_fusH
  have ha := fusH_hmax (dp_fusible hC j)
  have hp : (0 : ℚ) < 1 / 2 ^ j := by positivity
  have hle : (1 : ℚ) / 2 ^ j ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hab : |Dp C j - ((C - 1 : ℕ) : ℚ)| < 1 := by
    rw [Nat.cast_sub hC, abs_lt]
    unfold Dp
    push_cast
    constructor <;> linarith
  have h := FusH.fuse _ _ _ _ ha hk hab
  have e : (Dp C j + ((C - 1 : ℕ) : ℚ) + 1) / 2 = Dp C (j + 1) := by
    rw [Nat.cast_sub hC]
    unfold Dp
    push_cast
    have e2 : (2 : ℚ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [e2]
    field_simp
    ring
  rw [e] at h
  exact le_trans (Nat.succ_le_succ (le_max_left _ _)) (le_hmax h)

/-- Strict pure monotonicity at every cut `C ≥ 1`. -/
theorem hmax_dp_strict {C : ℕ} (hC : 1 ≤ C) {i j : ℕ} (hij : i < j) :
    hmax (Dp C i) < hmax (Dp C j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.lt_of_succ_le (hmax_dp_succ hC i)
  | succ j _ ih => exact lt_of_lt_of_le ih (le_trans (Nat.le_succ _) (hmax_dp_succ hC j))

/-- **`PureMono`**, exactly the premise of `item3_of_steps`. -/
theorem pureMono_holds : PureMono := by
  intro C hC i j hij
  rcases hij.lt_or_eq with h | h
  · exact (hmax_dp_strict (by omega) h).le
  · rw [h]

/-- `Item3` from the eight remaining step premises (`PureMono` discharged). -/
theorem item3_of_steps_pm (ot : OperandTable) (cg : ClockGate) (cr : ClockRun)
    (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect) (mc : GradeMidCross)
    (tl : GradeTail) : Item3 :=
  item3_of_steps ot pureMono_holds cg cr r1 mg md mc tl

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pureMono_holds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.item3_of_steps_pm
