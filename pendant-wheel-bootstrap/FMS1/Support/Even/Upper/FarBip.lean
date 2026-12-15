module

public import FMS1.Support.Even.RE
import all FMS1.Support.Even.RE
public import FMS1.Support.Even.Upper.PathEven
import all FMS1.Support.Even.Upper.PathEven
public import FMS1.Support.Even.Upper.SigEven
import all FMS1.Support.Even.Upper.SigEven
public import FMS1.Support.Even.Upper.Short
import all FMS1.Support.Even.Upper.Short
public import FMS1.Cycbp.Far
import all FMS1.Cycbp.Far
public import FMS1.Cycbp.WalkFn
import all FMS1.Cycbp.WalkFn
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/FarBip.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.far_bip`: Theorem 4.2(ii) (even `k`, bipartite)

For `n` large: in a connected, not `C_k`-stable graph on at least `k+1` and at most `n` vertices with a
2-colouring `c`, any two vertices of different colours are adjacent at time `rE n k`.
-/

namespace Cycbp

/-- For `n ≥ (k-1)^T` (with `T ≥ 2`), `T ≤ rE n k`. -/
theorem farBip_T_le_rE {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by
  have hb : 1 < k - 1 := by omega
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hB : k - 1 ≤ (k - 1) ^ S := by
    calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
      _ ≤ (k - 1) ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (k - 1) ^ (S + 1) = (k - 1) ^ S * (k - 1) := pow_succ _ _
  have h3 : 3 * (k - 1) ^ S ≤ n := by
    have : (k - 1) ^ S * 3 ≤ (k - 1) ^ S * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
  have hlt : (k - 1) ^ S < 2 * n + k ^ 2 - 5 * k := by omega
  have := (Nat.lt_clog_iff_pow_lt hb).mpr hlt
  unfold rE
  omega

theorem adj_rE_bip (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ∀ (c : G.Coloring Bool) (x y : V), c x ≠ c y → (proc k G (rE n k)).Adj x y := by
  refine ⟨(k - 1) ^ (2 + (k + (2 * k - 3) + 2) ^ 2), ?_⟩
  intro n hN V _ G hcardn hconn hcard hτ c x y hcxy
  set T := 2 + (k + (2 * k - 3) + 2) ^ 2 with hTdef
  set R := rE n k with hRdef
  have hTR : T ≤ R := farBip_T_le_rE hk (by omega) hN
  have hxy : x ≠ y := fun e => hcxy (by rw [e])
  obtain ⟨p, hp⟩ := hconn.exists_isPath x y
  have hodd : Odd p.length := by
    rw [c.odd_length_iff_not_congr p]
    revert hcxy
    cases c x <;> cases c y <;> simp
  have hlen : p.length < Fintype.card V := hp.length_lt
  by_cases hlong : 2 * (k - 1) ≤ p.length + 1
  · have hf := (pathFn_of_walk p hp).1
    apply topath hf
    have hR1 : 1 ≤ R := by omega
    refine PP_adj_of_inSig_even hk heven hlong hR1 (by simp; omega) ?_
    -- the difference `(k-1)^R - p.length`
    have hn2 : 2 ≤ n := by
      have : 1 ≤ (k - 1) ^ T := Nat.one_le_pow _ _ (by omega)
      have : k - 1 ≤ (k - 1) ^ T := by
        calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
          _ ≤ (k - 1) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hclog : 2 * n + k ^ 2 - 5 * k ≤ (k - 1) ^ R := Nat.le_pow_clog (by omega) _
    have hclogZ : 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) ≤ ((k : ℤ) - 1) ^ R := by
      rw [← rE_arg_cast hk hn2]
      have : (((k - 1) ^ R : ℕ) : ℤ) = ((k : ℤ) - 1) ^ R := by
        push_cast [show 1 ≤ k by omega]; ring
      rw [← this]
      exact_mod_cast hclog
    have hval : ((⟨p.length + 1 - 1, by omega⟩ : Fin (p.length + 1)).val : ℤ) -
        ((⟨0, by omega⟩ : Fin (p.length + 1)).val : ℤ) = (p.length : ℤ) := by
      simp
    rw [hval]
    have hlenZ : (p.length : ℤ) + 1 ≤ n := by exact_mod_cast (show p.length + 1 ≤ n by omega)
    have hkZ : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn2
    apply inSig_of_even_gt hk heven
    · have hb : Odd ((k : ℤ) - 1) := by
        obtain ⟨r, hr⟩ := heven
        exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
      obtain ⟨t, ht⟩ := hb.pow (n := R)
      obtain ⟨j, hj⟩ := hodd
      exact ⟨t - j, by rw [ht, hj]; push_cast; ring⟩
    · nlinarith
  · have hL : p.length ≤ 2 * k - 3 := by omega
    have h := adj_of_short_oddWalk hk heven hconn hcard hτ hxy p hodd hL
    exact (proc_mono k G hTR) h

end Cycbp
