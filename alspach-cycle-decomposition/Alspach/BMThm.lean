module

public import Alspach.BM4
public import Alspach.BM42C

@[expose] public section

/-!
# Bryant-Maenhaut 2004, Lemma 4.2 on `ZMod n` and Theorems 4.1, 4.2

`BM4.BMDec n a h`: `a` triangles and `h` Hamilton cycles decomposing `K_n` (odd `n`) or `K_n - F`
(even `n`, leave a perfect matching). Both theorems are stated as one: the edge count
`3a + hn = n ⌊(n-1)/2⌋` (that is `n(n-1)/2` for odd `n`, `n(n-1)/2 - n/2` for even `n`) is
sufficient.

* `lemma_4_2`: BM Lemma 4.2, `n = 6m + 3`, `m ≥ 1`: two Hamilton cycles and
  `n(m-1) + 4m + 2` triangles (from `BM42.lemma_4_2_tv` and `TorusHam (2m + 1)`).
* `bm_thm_h2`: Theorems 4.1 and 4.2 for `h ≥ 2` (the case V uses), from Simpson's theorem
  (`BMDT.SimpsonLangford`, `BMDT.SimpsonHooked`) and `TorusHamNoncyclic` (`C_s × C_3`, `3 ∣ s`).
* `OneHamBase`: the `h = 1` base case as a named hypothesis (Colbourn-Rosa 1986 Lemma 0, BM
  Theorem 2.2, for `n ≡ 3 (mod 6)`, BM Lemma 4.1 for `n ≡ 0, 4 (mod 6)`).
-/

namespace Alspach
namespace BMThm

open BM4 BM42 BMDT

/-- **BM Lemma 4.2 (on `ZMod n`)**: `n = 3s`, `s` odd, `s ≥ 3`: two Hamilton cycles and
`s (3 ((s-1)/2 - 1) + 2)` triangles decompose `K_n`, given `TorusHam s`. -/
theorem lemma_4_2_s {s n : ℕ} [NeZero s] [NeZero n] (hs : s % 2 = 1) (hs3 : 3 ≤ s)
    (hn : n = 3 * s) (hT : TorusHam s) : BMDec n (s * (((s - 1) / 2 - 1) * 3 + 2)) 2 := by
  obtain ⟨H1, H2, l1, l2, hD⟩ := lemma_4_2_tv hs hs3 hT
  have hc : Fintype.card (TV s) = Fintype.card (ZMod n) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hn, mul_comm]
  let f : TV s ≃ ZMod n := Fintype.equivOfCardEq hc
  have hD' := hD.complete_equiv f
  rw [List.map_append] at hD'
  simp only [List.map_cons, List.map_nil] at hD'
  refine ⟨(bl s).map (List.map f), [H1.map f, H2.map f], by rw [List.length_map, bl_length],
    ?_, rfl, ?_, ?_, fun _ => ?_, fun h0 => absurd h0 (by omega)⟩
  · intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map]
    exact bl_len3 c0 hc0
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [List.length_map, l1, hn]
    · rw [List.length_map, l2, hn]
  · exact hD'.toIsPacking
  · exact hD'

/-- **BM Lemma 4.2**: `n = 6m + 3`, `m ≥ 1`: `K_n` decomposes into two Hamilton cycles and
`n (m - 1) + 4m + 2` triangles, given `TorusHam (2m + 1)`. -/
theorem lemma_4_2 {n m : ℕ} [NeZero n] (hn : n = 6 * m + 3) (hm : 1 ≤ m)
    (hT : ∀ s, [NeZero s] → s % 2 = 1 → 3 ≤ s → TorusHam s) :
    BMDec n (n * (m - 1) + 4 * m + 2) 2 := by
  haveI : NeZero (2 * m + 1) := ⟨by omega⟩
  have h := lemma_4_2_s (s := 2 * m + 1) (n := n) (by omega) (by omega) (by omega)
    (hT (2 * m + 1) (by omega) (by omega))
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have e1 : (2 * (q + 1) + 1 - 1) / 2 - 1 = q := by omega
  rw [e1] at h
  have e2 : n * (q + 1 - 1) + 4 * (q + 1) + 2 = (2 * (q + 1) + 1) * (q * 3 + 2) := by
    rw [show q + 1 - 1 = q by omega, hn]; ring
  rw [e2]
  exact h

/-- BM Lemma 2.2 with `r = 3` in the non-cyclic case `3 ∣ s` (a named hypothesis; `BM42C` proves
the cyclic case `3 ∤ s` from `Alspach.bfm`). -/
def TorusHamNoncyclic : Prop :=
  ∀ s, [NeZero s] → s % 2 = 1 → 3 ≤ s → s % 3 = 0 → TorusHam s

theorem torusHam_all (hT : TorusHamNoncyclic) :
    ∀ s, [NeZero s] → s % 2 = 1 → 3 ≤ s → TorusHam s := by
  intro s _ h1 h2
  by_cases h : s % 3 = 0
  · exact hT s h1 h2 h
  · exact BM42C.torusHam_coprime h1 h2 h

/-- The edge count gives `h ≤ ⌊(n-1)/2⌋` and `3a = n (⌊(n-1)/2⌋ - h)`. -/
theorem count {n a h : ℕ} [NeZero n] (ha : 3 * a + h * n = n * ((n - 1) / 2)) :
    ∃ D, (n - 1) / 2 = D + h ∧ 3 * a = n * D := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hle : n * h ≤ n * ((n - 1) / 2) := by nlinarith
  have hhQ := Nat.le_of_mul_le_mul_left hle hpos
  refine ⟨(n - 1) / 2 - h, by omega, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, (n - 1) / 2 = D + h := ⟨(n - 1) / 2 - h, by omega⟩
  rw [hD] at ha ⊢
  rw [show D + h - h = D by omega]
  nlinarith

theorem three_dvd {n D a : ℕ} (h : 3 * a = n * D) (hD : D % 3 ≠ 0) : n % 3 = 0 := by
  have : 3 ∣ n * D := ⟨a, by rw [h]⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h3 | h3
  · omega
  · omega

/-- **BM Theorems 4.1 and 4.2 for `h ≥ 2`**: if `h ≥ 2` and `3a + hn = n ⌊(n-1)/2⌋`, then `K_n`
(odd `n`) / `K_n - F` (even `n`) decomposes into `a` triangles and `h` Hamilton cycles. -/
theorem bm_thm_h2 (hL : SimpsonLangford) (hH : SimpsonHooked)
    (hT : TorusHamNoncyclic)
    {n a h : ℕ} [NeZero n] (h2 : 2 ≤ h) (ha : 3 * a + h * n = n * ((n - 1) / 2)) :
    BMDec n a h := by
  obtain ⟨D, hQ, h3a⟩ := count ha
  have hD3 : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hD3 with hr | hr | hr
  · -- Lemmas 4.3 / 4.6
    obtain ⟨x, rfl⟩ : ∃ x, D = 3 * x := ⟨D / 3, by omega⟩
    have ea : a = n * x := by nlinarith
    have eh : h = 2 + ((n - 1) / 2 - (3 * x + 2)) := by omega
    rw [ea, eh]
    exact lemma_4_3 hL hH (by omega)
  · obtain ⟨x, rfl⟩ : ∃ x, D = 3 * x + 1 := ⟨D / 3, by omega⟩
    have hn3 := three_dvd h3a (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have ea : a = n / 3 + n * x := by
      rw [show n / 3 = k by omega]; rw [hk] at h3a ⊢; nlinarith
    rcases Nat.even_or_odd n with ⟨r, hr2⟩ | ⟨r, hr2⟩
    · -- Lemma 4.8 (`n = 6m`)
      have eh : h = 4 + ((n - 1) / 2 - (3 * x + 5)) := by omega
      rw [ea, eh]
      exact lemma_4_8 hL hH (by omega) (by omega) (by omega)
    · -- Lemma 4.4 (`n = 6m + 3`)
      have eh : h = 3 + ((n - 1) / 2 - (3 * x + 4)) := by omega
      rw [ea, eh]
      exact lemma_4_4 hL hH (m := n / 6) (by omega) (by omega)
  · obtain ⟨x, rfl⟩ : ∃ x, D = 3 * x + 2 := ⟨D / 3, by omega⟩
    have hn3 := three_dvd h3a (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have ea : a = 2 * n / 3 + n * x := by
      rw [show 2 * n / 3 = 2 * k by omega]; rw [hk] at h3a ⊢; nlinarith
    by_cases hx : x + 2 ≤ n / 6
    · -- Lemmas 4.5 / 4.7
      have eh : h = 3 + ((n - 1) / 2 - (3 * x + 5)) := by omega
      rw [ea, eh]
      exact lemma_4_5 hL hH (by omega) (by omega) hx
    · -- Lemma 4.2 (`n = 6m + 3`, `h = 2`)
      have hodd : n % 2 = 1 := by omega
      have eh : h = 2 := by omega
      have hm : x + 1 = n / 6 := by omega
      have ea' : a = n * (n / 6 - 1) + 4 * (n / 6) + 2 := by
        rw [ea, ← hm, show x + 1 - 1 = x by omega]; omega
      rw [ea', eh]
      exact lemma_4_2 (m := n / 6) (by omega) (by omega) (torusHam_all hT)

/-! ## The `h = 1` base case (named hypothesis) -/

/-- `h = 1`: `K_n` (`n ≡ 3 (mod 6)`: Colbourn-Rosa 1986, BM Theorem 2.2 with `G = C_n`) and
`K_n - F` (`n ≡ 0, 4 (mod 6)`: BM Lemma 4.1, from Theorem 2.2 on `K_{n+1}`) decompose into
triangles and one Hamilton cycle. -/
def OneHamBase : Prop :=
  ∀ (n a : ℕ) [NeZero n], 3 * a + n = n * ((n - 1) / 2) → BMDec n a 1

end BMThm
end Alspach
