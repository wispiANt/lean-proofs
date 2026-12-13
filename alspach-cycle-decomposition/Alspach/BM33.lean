module

public import Alspach.BM33b
public import Alspach.BM33e
public import Alspach.BM33c
public import Alspach.BM33d

@[expose] public section

/-! # BM33: Lemma 3.3 assembly -/

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

theorem c18_ht {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ i < n, ∀ t ∈ L18 k, htd n (vb n1 n2 o2 o3 i) (vb n1 n2 o2 o3 ((i + 1) % n)) t := by
  intro i hi t ht
  simp only [L18, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact c18_ht1 hk hn hc i hi j hj
  · exact c18_ht2 hk hn hc i hi j hj

theorem case18 {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (L18 k) ++ [BM31.hl n (vb n1 n2 o2 o3)]) := by
  apply assemble1 (by omega) (c18_tok hk hn hc) (c18_pw hk hn hc) (c18_tE hk hn hc)
    ⟨c18_lt hk hn hc, c18_inj hk hn hc, c18_sub hk hn hc⟩ (c18_ht hk hn hc)
  rw [card124 (by omega)]
  simp [L18]
  omega

end BM33
end Alspach
