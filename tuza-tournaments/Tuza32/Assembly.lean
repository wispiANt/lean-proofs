module

public import Tuza32.SmallPacking
public import Tuza32.AnchoredSmall
public import Tuza32.OddFinal
public import Tuza32.PMod2
public import Tuza32.Class6
public import Tuza32.Margin0
public import Tuza32.Margin4
public import Tuza32.Margin8
public import Tuza32.Margin10
public import Tuza32.Finite12
public import Tuza32.Finite16
public import Tuza32.Finite20
public import Tuza32.Finite28
public import Tuza32.Finite32
public import Tuza32.Finite34
public import Tuza32.Finite36
public import Tuza32.Finite40
public import Tuza32.Finite44
public import Tuza32.Finite46
public import Tuza32.Finite48
public import Tuza32.Finite52

@[expose] public section

namespace Tuza32

open Margin (gN)

/-- Every tournament of order at least four has at least `gN n`
arc-disjoint transitive triangles. -/
theorem P_all (n : ℕ) (h : 4 ≤ n) : NuLB n (gN n) := by
  by_cases hsmall : n < 12
  · interval_cases n
    · exact P4
    · exact P5
    · exact P6
    · exact P7
    · exact P8
    · exact P9
    · exact nuLB_ten
    · exact nuLB_eleven
  have h12 : 12 ≤ n := by omega
  by_cases hodd : n % 2 = 1
  · exact Odd.P_odd_all n hodd (by omega)
  have heven : n % 2 = 0 := by omega
  rcases (show n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 6 ∨
      n % 12 = 8 ∨ n % 12 = 10 by omega) with h0 | h2 | h4 | h6 | h8 | h10
  · by_cases h60 : 60 ≤ n
    · obtain ⟨B, hB⟩ := Fill.fdesign n heven (by rw [h0]; exact h60)
      exact Margin.C0.P_mod0 n h0 (by omega) B hB
    · rcases (show n = 12 ∨ n = 24 ∨ n = 36 ∨ n = 48 by omega)
        with rfl | rfl | rfl | rfl
      · exact Finite.nuLB_12
      · obtain ⟨B, hB⟩ := Fill.fdesign_small 24 (by decide)
        exact Margin.C0.P_mod0 24 (by decide) (by decide) B hB
      · exact Finite.nuLB_36
      · exact Finite.nuLB_48
  · exact P_mod2 n h2 (by omega)
  · by_cases h64 : 64 ≤ n
    · obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 28 := ⟨(n - 28) / 12, by omega⟩
      obtain ⟨B, hB⟩ := Fill.fdesign (12 * t + 28) heven (by rw [h4]; exact h64)
      exact Margin.C4.P_class4 t (by omega) B hB
    · rcases (show n = 16 ∨ n = 28 ∨ n = 40 ∨ n = 52 by omega)
        with rfl | rfl | rfl | rfl
      · exact Finite.nuLB_16
      · exact Finite.nuLB_28
      · exact Finite.nuLB_40
      · exact Finite.nuLB_52
  · exact Margin.P_class6 n h6 (by omega)
  · by_cases h56 : 56 ≤ n
    · obtain ⟨B, hB⟩ := Fill.fdesign n heven (by rw [h8]; exact h56)
      exact Margin8.P_class8_n n h8 h56 B hB
    · rcases (show n = 20 ∨ n = 32 ∨ n = 44 by omega) with rfl | rfl | rfl
      · exact Finite.nuLB_20
      · exact Finite.nuLB_32
      · exact Finite.nuLB_44
  · by_cases h58 : 58 ≤ n
    · obtain ⟨B, hB⟩ := Fill.fdesign n heven (by rw [h10]; exact h58)
      exact Margin.C10.P_class10 n h10 (by omega) B hB
    · rcases (show n = 22 ∨ n = 34 ∨ n = 46 by omega) with rfl | rfl | rfl
      · obtain ⟨B, hB⟩ := Fill.fdesign_small 22 (by decide)
        exact Margin.C10.P_class10 22 (by decide) (by decide) B hB
      · exact Finite.nuLB_34
      · exact Finite.nuLB_46

end Tuza32
