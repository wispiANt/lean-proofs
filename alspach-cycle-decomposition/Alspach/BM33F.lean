module

public import Alspach.BM33Yz0
public import Alspach.BM33Zz0
public import Alspach.BM33Wz0
public import Alspach.BM33Yz18
public import Alspach.BM33Zz18
public import Alspach.BM33Wz18
public import Alspach.BM33Yz9
public import Alspach.BM33Zz9
public import Alspach.BM33Wz9
public import Alspach.BM33Yz27
public import Alspach.BM33Zz27
public import Alspach.BM33Wz27

@[expose] public section

/-! Lemma 3.3, cases `n ≡ 0, 9, 18, 27 (mod 36)`: assembly. -/

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

theorem case_z0 {t : ℕ} (hn : n = 36 * t + 0) (ht : 1 ≤ t) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (L_z0 t) ++ [BM31.hl n (v_z0 t)]) := by
  apply assemble1 (by omega) (tok_z0 hn ht) (pw_z0 hn ht) (tE_z0 hn ht)
    ⟨lt_z0 hn ht, inj_z0 hn ht, sub_z0 hn ht⟩ (ht_z0 hn ht)
  rw [card124 (by omega), len_L_z0]
  omega

theorem case_z18 {t : ℕ} (hn : n = 36 * t + 18) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (L_z18 t) ++ [BM31.hl n (v_z18 t)]) := by
  apply assemble1 (by omega) (tok_z18 hn) (pw_z18 hn) (tE_z18 hn)
    ⟨lt_z18 hn, inj_z18 hn, sub_z18 hn⟩ (ht_z18 hn)
  rw [card124 (by omega), len_L_z18]
  omega

theorem case_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (L_z9 t) ++ [BM31.hl n (v_z9 t)]) := by
  apply assemble1 (by omega) (tok_z9 hn ht) (pw_z9 hn ht) (tE_z9 hn ht)
    ⟨lt_z9 hn ht, inj_z9 hn ht, sub_z9 hn ht⟩ (ht_z9 hn ht)
  rw [card124 (by omega), len_L_z9]
  omega

theorem case_z27 {t : ℕ} (hn : n = 36 * t + 27) :
    IsDecomp (circulant n {1, 2, 4}) (tris n (L_z27 t) ++ [BM31.hl n (v_z27 t)]) := by
  apply assemble1 (by omega) (tok_z27 hn) (pw_z27 hn) (tE_z27 hn)
    ⟨lt_z27 hn, inj_z27 hn, sub_z27 hn⟩ (ht_z27 hn)
  rw [card124 (by omega), len_L_z27]
  omega

end BM33
end Alspach
