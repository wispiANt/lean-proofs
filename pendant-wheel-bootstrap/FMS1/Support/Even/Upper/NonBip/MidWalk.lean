module

public import FMS1.Support.Even.Upper.NonBip.MidPath
import all FMS1.Support.Even.Upper.NonBip.MidPath
public import FMS1.Support.Even.Upper.SigEven
import all FMS1.Support.Even.Upper.SigEven
public import FMS1.Support.Even.Upper.PathEven
import all FMS1.Support.Even.Upper.PathEven
public import FMS1.Cycbp.Far
import all FMS1.Cycbp.Far
public import FMS1.Cycbp.OrderK
import all FMS1.Cycbp.OrderK

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/MidWalk.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evn.midwalk`: Claim 6.9 (mid-length shortest odd walks)

Fold walk as in `evn.midpath`, `i ≥ 2`, `L + k³ ≤ (k−1)^i`: `u 0 u L` is an edge of `G_i`.
Route: `evn.midpath` gives a `G_1`-path on `m` vertices, `m − 1` odd, `(k−1)(m−1) ≤ L − 1 + 2(k−1)²`; hence
`2((k−1)^{i−1} − (m−1)) > k² − 6k + 4` (as `(k−1)(k²−6k+4)/2 + 2(k−1)² < k³`) and the difference is even, so
`InSig` by `evu.sig_even`; `PP_adj_of_inSig_even` (`ρ = i − 1`, `m ≥ 2(k−1)`), `topath` on `G_1`,
`proc_proc`. (The paper's threshold `ℓ + ℓ' ≤ b^r − bF' − 3b²` is replaced by `L + k³ ≤ b^i`.)
-/

namespace Cycbp

universe u

theorem FoldWalk.midwalk {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) {i : ℕ} (hi : 2 ≤ i)
    (hmid : L + k ^ 3 ≤ (k - 1) ^ i) :
    (proc k G i).Adj (u 0) (u L) := by
  obtain ⟨m, f, hp, hme, hm2, hmb⟩ := hf.midpath hk heven hodd hcL hL hne hlarge
  have hpos := hp.pos
  -- arithmetic in ℤ
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [show 1 ≤ m by omega]; ring
  have hL1 : 1 ≤ L := by
    have : 1 ≤ 4 * (k - 1) ^ 2 := by
      have : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hLm : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by push_cast [hL1]; ring
  set P : ℤ := ((k : ℤ) - 1) ^ (i - 1) with hP
  have hpowi : ((k : ℤ) - 1) ^ i = ((k : ℤ) - 1) * P := by
    rw [hP, ← pow_succ']; congr 1; omega
  have hmidZ : (L : ℤ) + (k : ℤ) ^ 3 ≤ ((k : ℤ) - 1) * P := by
    have h' : (((L + k ^ 3 : ℕ)) : ℤ) ≤ (((k - 1) ^ i : ℕ) : ℤ) := by exact_mod_cast hmid
    push_cast [hk1] at h'
    rw [← hpowi]; exact h'
  have hmbZ : ((k : ℤ) - 1) * ((m : ℤ) - 1) ≤ (L : ℤ) - 1 + 2 * ((k : ℤ) - 1) ^ 2 := by
    have h' : (((k - 1) * (m - 1) : ℕ) : ℤ) ≤ ((L - 1 + 2 * (k - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hmb
    push_cast [hk1, hm1, hLm] at h'
    exact h'
  have hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * (P - ((m - 1 : ℕ) : ℤ)) := by
    rw [hm1]
    by_contra hc
    push Not at hc
    have hB : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hc hB
    nlinarith [sq_nonneg ((k : ℤ)), mul_pos (show (0 : ℤ) < k by linarith)
      (show (0 : ℤ) < k by linarith)]
  have hev : Even (P - ((m - 1 : ℕ) : ℤ)) := by
    have hBodd : Odd ((k : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
    have hPodd : Odd P := hBodd.pow
    have hModd : Odd (((m - 1 : ℕ) : ℤ)) := by
      obtain ⟨r, hr⟩ := hme
      exact ⟨(r : ℤ) - 1, by rw [hm1, hr]; push_cast; ring⟩
    exact hPodd.sub_odd hModd
  have hsig := inSig_of_even_gt hk heven hev hgt
  have hadj : (PP k m (i - 1)).Adj (⟨0, hpos⟩ : Fin m) ⟨m - 1, by omega⟩ := by
    apply PP_adj_of_inSig_even hk heven hm2 (by omega)
    · show 0 < m - 1; omega
    · show InSig k (((k : ℤ) - 1) ^ (i - 1) - (((m - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
      simpa [hP] using hsig
  have := topath (k := k) hp hadj
  rw [proc_proc, show i - 1 + 1 = i by omega] at this
  exact this

end Cycbp
