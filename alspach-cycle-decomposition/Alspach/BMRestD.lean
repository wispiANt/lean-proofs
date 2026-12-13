module

public import Alspach.BMRestDSegment3

@[expose] public section

/-! BM `h = 1` rest: the triples, the small orders, `OneHamRest`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
/-! ## The theorems -/

/-- **`BMH1.OneHamRest`**: `K_n - F` into triangles and one Hamilton cycle, `n ≡ 0, 16, 18 (mod 24)`. -/
theorem one_ham_rest : OneHamRest := by
  intro n a _ hr ha
  obtain ⟨ts, H, hdec, hcnt, h3, hH⟩ := head_rest hr
  have hev : n % 2 = 0 := by omega
  have hn : 16 ≤ n := by
    have := NeZero.pos n
    rcases hr with h | h | h <;> omega
  have e : (n - 1) / 2 = n / 2 - 1 := by omega
  have hb := from_head (D := n / 2 - 1) (h0 := 1) (by omega) (by omega) (by omega) hdec rfl h3
    (by simp) (by intro c hc; rw [List.mem_singleton] at hc; rw [hc, hH])
  rw [e, Nat.sub_self, Nat.add_zero] at hb
  rw [e] at ha
  have : ts.length = a := by omega
  rwa [this] at hb

/-- **BM Theorems 4.1 and 4.2 for `h ≥ 1`, every `n`**, no hypotheses: if
`3a + hn = n ⌊(n-1)/2⌋`, then `K_n` (odd `n`) / `K_n - F` (even `n`) is `a` triangles and `h`
Hamilton cycles. -/
theorem bm_thm_pos {n a h : ℕ} [NeZero n] (h1 : 1 ≤ h)
    (ha : 3 * a + h * n = n * ((n - 1) / 2)) : BMDec n a h :=
  BMH1.bm_thm_pos one_ham_rest h1 ha


end BMRest
end Alspach
