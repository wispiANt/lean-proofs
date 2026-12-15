module

public import FMS1.Support.Even.Upper.NonBip.RepOdd
import all FMS1.Support.Even.Upper.NonBip.RepOdd

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/RepSum.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evn.rep_sum`: on a shortest odd walk all repeated pairs are mirror images about one centre

If `u p = u q` (`p < q ≤ L`) and `u p' = u q'` (`p' < q' ≤ L`) on a shortest odd walk, then
`p + q = p' + q'`. (Replaces the extremal argument of Claim 6.7, l.933–966.) Cases for `p < p'`
(`evn.rep_odd` gives odd differences): disjoint `q ≤ p'`: cut both loops, an odd shorter walk; crossing
`p' < q < q'`: `u 0 … u p (= u q), u (q−1), …, u p' (= u q'), u (q'+1), …, u L` is odd and shorter; nested
`q' < q`: the pieces `u p … u p'` and `u q' … u q` join the same two vertices with lengths of equal parity,
and replacing the longer by the reverse of the shorter gives a shorter odd walk unless `p' − p = q − q'`;
`q = q'` (with `p ≠ p'`) or `p = p'` (with `q ≠ q'`) contradict `evn.rep_odd`.
-/

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

/-- Walk forward `u 0 … u i`, then (since `u i = u j`) backward `u j, u (j-1), …, u k`, then (since
`u k = u m`) forward `u m, …`. -/
def spliceFn (u : ℕ → V) (i j k m : ℕ) : ℕ → V := fun t =>
  if t ≤ i then u t else if t ≤ i + (j - k) then u (j + i - t) else u (t + m - (i + (j - k)))

theorem adj_fwd {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (hu : WalkFn G L u) {a b : ℕ}
    (ha : a < L) (hb : b = a + 1) : G.Adj (u a) (u b) := hb ▸ hu a ha

theorem adj_bwd {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (hu : WalkFn G L u) {a b : ℕ}
    (hb : b < L) (ha : a = b + 1) : G.Adj (u a) (u b) := ha ▸ (hu b hb).symm

theorem spliceFn_walk {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (hu : WalkFn G L u) {i j k m : ℕ}
    (hi : i ≤ L) (hk : k ≤ j) (hj : j ≤ L) (hm : m ≤ L) (hij : u i = u j) (hkm : u k = u m) :
    WalkFn G (i + (j - k) + (L - m)) (spliceFn u i j k m) := by
  intro t ht
  simp only [spliceFn]
  by_cases hA : t + 1 ≤ i
  · rw [if_pos (by omega : t ≤ i), if_pos hA]
    exact adj_fwd hu (by omega) rfl
  by_cases hB : t ≤ i
  · have hti : t = i := by omega
    rw [if_pos hB, if_neg hA]
    by_cases hC : t + 1 ≤ i + (j - k)
    · rw [if_pos hC, hti, hij]
      exact adj_bwd hu (by omega) (by omega)
    · rw [if_neg hC, hti, hij, show j = k by omega, hkm]
      exact adj_fwd hu (by omega) (by omega)
  rw [if_neg hB, if_neg (by omega : ¬ t + 1 ≤ i)]
  by_cases hD : t + 1 ≤ i + (j - k)
  · rw [if_pos (by omega : t ≤ i + (j - k)), if_pos hD]
    exact adj_bwd hu (by omega) (by omega)
  by_cases hE : t ≤ i + (j - k)
  · rw [if_pos hE, if_neg hD, show j + i - t = k by omega, hkm]
    exact adj_fwd hu (by omega) (by omega)
  · rw [if_neg hE, if_neg hD]
    exact adj_fwd hu (by omega) (by omega)

theorem spliceFn_of_le (u : ℕ → V) {i j k m t : ℕ} (ht : t ≤ i) : spliceFn u i j k m t = u t := by
  simp only [spliceFn, if_pos ht]

theorem spliceFn_end {L : ℕ} {u : ℕ → V} {i j k m : ℕ} (hk : k ≤ j) (hm : m ≤ L)
    (hij : u i = u j) (hkm : u k = u m) : spliceFn u i j k m (i + (j - k) + (L - m)) = u L := by
  simp only [spliceFn]
  by_cases h1 : i + (j - k) + (L - m) ≤ i
  · rw [if_pos h1, show i + (j - k) + (L - m) = i by omega, hij, show j = k by omega, hkm,
      show m = L by omega]
  by_cases h2 : i + (j - k) + (L - m) ≤ i + (j - k)
  · rw [if_neg h1, if_pos h2, show j + i - (i + (j - k) + (L - m)) = k by omega, hkm,
      show m = L by omega]
  · rw [if_neg h1, if_neg h2, show i + (j - k) + (L - m) + m - (i + (j - k)) = L by omega]

/-- A splice of a shortest odd walk is not an odd walk that is strictly shorter. -/
theorem no_splice {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V} (h : MinOddWalk G x y L u)
    {i j k m : ℕ} (hi : i ≤ L) (hk : k ≤ j) (hj : j ≤ L) (hm : m ≤ L) (hij : u i = u j)
    (hkm : u k = u m) (hodd : (i + (j - k) + (L - m)) % 2 = 1) (hlt : i + (j - k) + (L - m) < L) : False := by
  have := h.min _ _ (Nat.odd_iff.mpr hodd) (spliceFn_walk h.walk hi hk hj hm hij hkm)
    (by rw [spliceFn_of_le u (Nat.zero_le _)]; exact h.start)
    (by rw [spliceFn_end hk hm hij hkm]; exact h.stop)
  omega

theorem odd_gap {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V} (h : MinOddWalk G x y L u)
    {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) : (q - p) % 2 = 1 :=
  Nat.odd_iff.mp (h.rep_odd hpq hq he)

/-- The case `p < p'`. -/
theorem rep_sum_lt {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') (hpp : p < p') : p + q = p' + q' := by
  have hL : L % 2 = 1 := Nat.odd_iff.mp h.odd
  have o1 := odd_gap h hpq hq he
  have o2 := odd_gap h hpq' hq' he'
  rcases le_or_gt q p' with hd | hd
  · -- disjoint: cut both loops
    exfalso
    have hw1 := spliceFn_walk h.walk (by omega) (le_refl p') (by omega) hq' rfl he'
    set L1 := p' + (p' - p') + (L - q') with hL1
    set w1 := spliceFn u p' p' p' q' with hw1def
    have e1 : w1 p = w1 q := by
      rw [hw1def, spliceFn_of_le u (by omega : p ≤ p'), spliceFn_of_le u hd, he]
    have hqL1 : q ≤ L1 := by omega
    have := h.min _ _ ?_ (spliceFn_walk hw1 (by omega) (le_refl p) (by omega) hqL1 rfl e1)
      (by rw [spliceFn_of_le w1 (Nat.zero_le _), hw1def, spliceFn_of_le u (Nat.zero_le _)];
          exact h.start)
      (by rw [spliceFn_end (le_refl p) hqL1 rfl e1, hw1def, spliceFn_end (le_refl p') hq' rfl he'];
          exact h.stop)
    · omega
    · apply Nat.odd_iff.mpr; omega
  rcases lt_trichotomy q q' with hc | hc | hc
  · -- crossing p < p' < q < q'
    exfalso
    exact no_splice h (i := p) (j := q) (k := p') (m := q') (by omega) (by omega) hq hq' he he'
      (by omega) (by omega)
  · -- q = q'
    exfalso
    have o3 := odd_gap h hpp (by omega) (by rw [he, he', hc])
    omega
  · -- nested p < p' < q' < q
    by_contra hne
    rcases lt_or_gt_of_ne (show p' - p ≠ q - q' by omega) with hab | hab
    · exact no_splice h (i := q') (j := p') (k := p) (m := q) (by omega) (by omega) (by omega) hq he'.symm he
        (by omega) (by omega)
    · exact no_splice h (i := p) (j := q) (k := q') (m := p') (by omega) (by omega) hq (by omega) he he'.symm
        (by omega) (by omega)

end RepSumAux

open RepSumAux in
theorem MinOddWalk.rep_sum {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') : p + q = p' + q' := by
  rcases lt_trichotomy p p' with hpp | hpp | hpp
  · exact rep_sum_lt h hpq hq he hpq' hq' he' hpp
  · subst hpp
    have o1 := odd_gap h hpq hq he
    have o2 := odd_gap h hpq' hq' he'
    rcases lt_trichotomy q q' with hc | hc | hc
    · have := odd_gap h hc hq' (by rw [← he, he'])
      omega
    · rw [hc]
    · have := odd_gap h hc hq (by rw [← he', he])
      omega
  · exact (rep_sum_lt h hpq' hq' he' hpq hq he hpp).symm

end Cycbp
