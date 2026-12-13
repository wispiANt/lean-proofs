module

public import Alspach.BM34Zp_f0
public import Alspach.BM34Zq_f0
public import Alspach.BM34Vf0
public import Alspach.BM34Zp_f6
public import Alspach.BM34Zq_f6
public import Alspach.BM34Vf6

@[expose] public section

/-! Lemma 3.4: assembly of the cases `n = 12t` and `n = 12t + 6`. -/

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

theorem case34_f0 {t : ℕ} (hn : n = 12 * t + 0) (ht : 1 ≤ t) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (S_f0 t) ++ [BM31.hl n (p_f0 t), BM31.hl n (q_f0 t)]) := by
  apply assemble2 (by omega) (tok_f0 hn ht) (pw_f0 hn ht) (tE_f0 hn ht)
    ⟨lt_p_f0 hn ht, inj_p_f0 hn ht, sub_p_f0 hn ht⟩ ⟨lt_q_f0 hn ht, inj_q_f0 hn ht, sub_q_f0 hn ht⟩
    (ht_p_f0 hn ht) (ht_q_f0 hn ht) (vw_f0 hn ht)
  rw [card124 (by omega)]
  simp only [S_f0, List.length_map, List.length_range]
  omega

theorem case34_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (S_f6 t) ++ [BM31.hl n (p_f6 t), BM31.hl n (q_f6 t)]) := by
  apply assemble2 (by omega) (tok_f6 hn ht) (pw_f6 hn ht) (tE_f6 hn ht)
    ⟨lt_p_f6 hn ht, inj_p_f6 hn ht, sub_p_f6 hn ht⟩ ⟨lt_q_f6 hn ht, inj_q_f6 hn ht, sub_q_f6 hn ht⟩
    (ht_p_f6 hn ht) (ht_q_f6 hn ht) (vw_f6 hn ht)
  rw [card124 (by omega)]
  simp only [S_f6, List.length_map, List.length_range]
  omega

end BM33
end Alspach
