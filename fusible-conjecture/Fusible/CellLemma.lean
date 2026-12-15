module
public import Fusible.FusBase
public import Fusible.Framework
public import Fusible.GapA2Words
public import Fusible.GapA2

@[expose] public section

/-!
# The CELL LEMMA ((a)–(d))

Notation: base `Y ∈ F`, `G = m(Y) = gapOf Y`,
window `W(Y) = (Y + 1 - 2G, Y + 1)` (`InW`), `E_Y(t) = (Y + 1 - t)/G` (`Edef`),
`Z = base(t)` = largest fusible `≤ t - 1` (`IsBase`), `g = m(Z)`, `λ = log₂(g/G) = h(Y) - h(Z)`.
Binary words are encoded by threshold counts `cnt E i` (GapA2Words): the number of entries `≥ i`
of the non-terminating expansion of `E`.

* (a) `cell_setup`: `Y - 2G ≤ Z`, `s(Z) ≤ Y`, `t - 1 < s(Z)`, `h(Y) ≤ h(Z) + 1`, and
  `Y - s(Z) = N g` for a natural `N`, so `c = (Y - s(Z))/G = N 2^λ` (uses (F9) = E5, E3, E6).
* (b) `cell_lemma`, word part: `E_Y t = 2^λ (N + X)` with `X = (s(Z) + 1 - t)/g ∈ (2^-(p+1), 2^-p]`,
  and `cnt (E_Y t) j = pc (N / 2^(j-λ)) + cnt X (j - λ)`: `seq(E) = bits(c) ++ seq(E - c)`.
* (c) `cell_lemma`, descent part: the window map at `Z` (Lean `partner Z (s Z) t p`, i.e.
  `T_p t = 2t - 1 - s^(p+1)(Z)`, E7/E8) sends `E` to `E_Z(T t) = 2X - 2^-p = 2·strip X`, and
  `cnt (E_Z (T t)) i = cnt (E_Y t) (i + λ - 1) - (pc N + 1)`: the descent deletes the cell head
  (`pc N` entries) plus one entry and shifts by `1 - λ`.
* (d) `common_descent`: same base `Z` ⇒ `P(E_Y t_b, E_Y t_r) → P(E_Z(T t_b), E_Z(T t_r))`.
* Under the induction hypothesis (`GapA2.IH`, exact window maps):
  `cell_exact` (`T t ∈ F`, `h(t) = h(T t) + 1`) and `same_cell_mono`, the same-cell step of MON-P,
  with MON-P at the lower base `Z` as an explicit hypothesis (as `MonStar` is in GapA2).
-/

namespace FusibleNumber.Cell

open FusibleNumber FusibleNumber.GapA2

/-! ### Part 1: binary-word arithmetic -/

theorem pc_div_le (n : ℕ) : ∀ t : ℕ, pc (n / 2 ^ t) ≤ pc n
  | 0 => by simp
  | t + 1 => (pc_div_mono n t).trans (pc_div_le n t)

theorem cnt_mul_zpow (E : ℚ) (k i : ℤ) : cnt (E * 2 ^ k) i = cnt E (i - k) := by
  have e : E * 2 ^ k / 2 ^ i = E / 2 ^ (i - k) := by
    rw [zpow_sub₀ (by norm_num), div_div_eq_mul_div]
  unfold cnt; rw [e]

theorem ceil_unit {a : ℚ} (h0 : 0 < a) (h1 : a ≤ 1) : ⌈a⌉ = 1 := by
  rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith

theorem cnt_small {X : ℚ} {j : ℤ} (h0 : 0 < X) (h1 : X ≤ 2 ^ j) : cnt X j = 0 := by
  unfold cnt
  have hp : (0 : ℚ) < 2 ^ j := zpow_pos (by norm_num) _
  rw [ceil_unit (div_pos h0 hp) ((div_le_one hp).2 h1)]
  simp [pc_zero]

theorem cnt_neg (E : ℚ) (s : ℕ) : cnt E (-(s : ℤ)) = pc (⌈E * 2 ^ s⌉ - 1).toNat := by
  unfold cnt; rw [zpow_neg, zpow_natCast, div_inv_eq_mul]

theorem cnt_pos (E : ℚ) (s : ℕ) : cnt E (s : ℤ) = pc (⌈E / 2 ^ s⌉ - 1).toNat := by
  unfold cnt; rw [zpow_natCast]

/-- Head/tail split: for `X ∈ (0, 1]`, the word of `N + X` is `bits N ++ seq X`. -/
theorem cnt_nat_add (N : ℕ) {X : ℚ} (h0 : 0 < X) (h1 : X ≤ 1) (j : ℤ) :
    cnt ((N : ℚ) + X) j = pc (N / 2 ^ j.toNat) + cnt X j := by
  rcases Int.eq_nat_or_neg j with ⟨s, rfl | rfl⟩
  · have hp : (0 : ℚ) < 2 ^ s := by positivity
    have h1' : X ≤ 2 ^ (s : ℤ) := by
      rw [zpow_natCast]; exact h1.trans (one_le_pow₀ (by norm_num))
    rw [cnt_small h0 h1', cnt_pos, Int.toNat_natCast]
    have key : ∀ q r : ℕ, N = 2 ^ s * q + r → r < 2 ^ s →
        ⌈((N : ℚ) + X) / 2 ^ s⌉ = (q : ℤ) + 1 := by
      intro q r hN hr
      have hNq : (N : ℚ) = 2 ^ s * q + r := by exact_mod_cast hN
      have hr' : r + 1 ≤ 2 ^ s := hr
      have hrq : (r : ℚ) + 1 ≤ 2 ^ s := by exact_mod_cast hr'
      have hr0 : (0 : ℚ) ≤ r := by positivity
      rw [Int.ceil_eq_iff]
      constructor
      · rw [lt_div_iff₀ hp]; push_cast; rw [hNq]; nlinarith
      · rw [div_le_iff₀ hp]; push_cast; rw [hNq]; nlinarith
    rw [key (N / 2 ^ s) (N % 2 ^ s) (Nat.div_add_mod N (2 ^ s)).symm (Nat.mod_lt _ (by positivity))]
    rw [add_sub_cancel_right, Int.toNat_natCast, add_zero]
  · rw [cnt_neg, cnt_neg]
    rw [show (-(s : ℤ)).toNat = 0 by omega, pow_zero, Nat.div_one]
    have hp : (0 : ℚ) < 2 ^ s := by positivity
    have hc : ⌈((N : ℚ) + X) * 2 ^ s⌉ = ((N * 2 ^ s : ℕ) : ℤ) + ⌈X * 2 ^ s⌉ := by
      rw [add_mul, show (N : ℚ) * 2 ^ s = (((N * 2 ^ s : ℕ) : ℤ) : ℚ) by push_cast; ring,
        Int.ceil_intCast_add]
    have hm0 : 0 < ⌈X * 2 ^ s⌉ := Int.ceil_pos.mpr (by positivity)
    have hm1 : ⌈X * 2 ^ s⌉ ≤ 2 ^ s := by
      rw [Int.ceil_le]; push_cast; exact mul_le_of_le_one_left hp.le h1
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈X * 2 ^ s⌉ - 1 = m := ⟨(⌈X * 2 ^ s⌉ - 1).toNat, by omega⟩
    have hmlt : m < 2 ^ s := by
      have : (m : ℤ) < 2 ^ s := by omega
      exact_mod_cast this
    rw [hc, show ((N * 2 ^ s : ℕ) : ℤ) + ⌈X * 2 ^ s⌉ - 1 = ((2 ^ s * N + m : ℕ) : ℤ) by
      push_cast; rw [← hm]; ring, Int.toNat_natCast, hm, Int.toNat_natCast, pc_split s N m hmlt]

/-- Deleting the leading entry: for `X ∈ (2^-(p+1), 2^-p]`, `strip X = X - 2^-(p+1)`. -/
theorem cnt_strip {X : ℚ} {p : ℕ} (h1 : 1 / 2 ^ (p + 1) < X) (h2 : X ≤ 1 / 2 ^ p) (j : ℤ) :
    cnt (X - 1 / 2 ^ (p + 1)) j = cnt X j - 1 := by
  have hu : (0 : ℚ) < 1 / 2 ^ (p + 1) := by positivity
  have hX0 : 0 < X - 1 / 2 ^ (p + 1) := by linarith
  rcases le_or_gt (-(p : ℤ)) j with hj | hj
  · have hpj : (1 : ℚ) / 2 ^ p ≤ 2 ^ j := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) hj
    rw [cnt_small hX0 (by linarith), cnt_small (by linarith) (h2.trans hpj)]
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = -(s : ℤ) := ⟨(-j).toNat, by omega⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show p + 1 ≤ s by omega)
    rw [cnt_neg, cnt_neg]
    set u : ℚ := 1 / 2 ^ (p + 1) with hudef
    have hp : (0 : ℚ) < 2 ^ (p + 1 + a) := by positivity
    have hua : u * 2 ^ (p + 1 + a) = 2 ^ a := by
      rw [hudef, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]; ring
    have h2u : X ≤ 2 * u := by
      have : (1 : ℚ) / 2 ^ p = 2 * u := by rw [hudef, pow_succ]; field_simp
      linarith
    set Y' : ℚ := (X - u) * 2 ^ (p + 1 + a) with hY'
    have hY0 : 0 < Y' := mul_pos hX0 hp
    have hY1 : Y' ≤ 2 ^ a := by
      rw [hY', ← hua]; exact mul_le_mul_of_nonneg_right (by linarith) hp.le
    have hsplit : X * 2 ^ (p + 1 + a) = Y' + (((2 : ℤ) ^ a : ℤ) : ℚ) := by
      push_cast; rw [← hua, hY']; ring
    have hm0 : 0 < ⌈Y'⌉ := Int.ceil_pos.mpr hY0
    have hm1 : ⌈Y'⌉ ≤ 2 ^ a := by rw [Int.ceil_le]; push_cast; exact hY1
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈Y'⌉ - 1 = m := ⟨(⌈Y'⌉ - 1).toNat, by omega⟩
    have hmlt : m < 2 ^ a := by
      have : (m : ℤ) < 2 ^ a := by omega
      exact_mod_cast this
    rw [hsplit, Int.ceil_add_intCast,
      show ⌈Y'⌉ + 2 ^ a - 1 = ((2 ^ a * 1 + m : ℕ) : ℤ) by push_cast; rw [← hm]; ring,
      Int.toNat_natCast, hm, Int.toNat_natCast, pc_split a 1 m hmlt, pc_one]
    omega

/-- The canonical descent on words ((c)): with `E = 2^λ (N + X)`,
`X ∈ (2^-(p+1), 2^-p]`, the image `2X - 2^-p` has the word of `E` with the head (`pc N` entries)
and one more entry deleted, shifted by `1 - λ`. -/
theorem cnt_descent (N : ℕ) (lam : ℤ) {p : ℕ} {X : ℚ} (h1 : 1 / 2 ^ (p + 1) < X)
    (h2 : X ≤ 1 / 2 ^ p) (i : ℤ) :
    cnt (2 * X - 1 / 2 ^ p) i = cnt (2 ^ lam * ((N : ℚ) + X)) (i + lam - 1) - (pc N + 1) := by
  have hX0 : 0 < X := lt_trans (by positivity) h1
  have hX1 : X ≤ 1 := h2.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have e1 : 2 * X - 1 / 2 ^ p = (X - 1 / 2 ^ (p + 1)) * 2 ^ (1 : ℤ) := by
    rw [zpow_one, pow_succ]; field_simp
  rw [e1, mul_comm ((2 : ℚ) ^ lam), cnt_mul_zpow, cnt_mul_zpow, cnt_strip h1 h2, cnt_nat_add N hX0 hX1,
    show i + lam - 1 - lam = i - 1 by ring]
  rcases le_or_gt 0 (i - 1) with hi | hi
  · rw [cnt_small hX0 (hX1.trans (one_le_zpow₀ (by norm_num) hi))]
    have := pc_div_le N (i - 1).toNat
    omega
  · rw [show (i - 1).toNat = 0 by omega, pow_zero, Nat.div_one]; omega

/-- Common descent, word form ((d)): the new `P` at `i` is the old `P` at `i + λ - 1`. -/
theorem Pw_descent {Eb Er Eb' Er' : ℚ} (L : ℕ) (lam : ℤ)
    (hb : ∀ i, cnt Eb' i = cnt Eb (i + lam - 1) - (L + 1))
    (hr : ∀ i, cnt Er' i = cnt Er (i + lam - 1) - (L + 1)) (hP : Pw Eb Er) : Pw Eb' Er' := by
  intro i hi
  rw [hr] at hi ⊢
  rw [hb, show i - 1 + lam - 1 = i + lam - 1 - 1 by ring]
  have := hP (i + lam - 1) (by omega)
  omega

/-! ### Part 2: the cell of a point -/

theorem gapOf_pos (Y : ℚ) : 0 < gapOf Y := by unfold gapOf; positivity

theorem two_gapOf (Y : ℚ) : 2 * gapOf Y = 1 / 2 ^ hmax Y := by
  unfold gapOf; rw [pow_succ]; field_simp

/-- `(E - c)/2^λ = (s(Z) + 1 - t)/g`: the part of `E_Y t` below the cell head, at `Z`'s scale. -/
noncomputable def cellRest (Z t : ℚ) : ℚ := (Z + gapOf Z + 1 - t) / gapOf Z

/-- The base lies in the last gap: `t - 1 < s(Z)`. -/
theorem base_lt_succ {t Z : ℚ} (hZ : IsBase t Z) : t - 1 < Z + gapOf Z := by
  obtain ⟨hZF, -, hZmax⟩ := hZ
  by_contra hc
  push Not at hc
  have := hZmax (Z + gapOf Z) (succ_eq hZF).1 hc
  have := gapOf_pos Z
  linarith

/--(a). -/
theorem cell_setup {Y t Z : ℚ} (hY : IsFusible Y) (ht : InW Y t) (hZ : IsBase t Z) :
    Y - 2 * gapOf Y ≤ Z ∧ Z + gapOf Z ≤ Y ∧ hmax Y ≤ hmax Z + 1 ∧
      ∃ N : ℕ, Y = Z + gapOf Z + N * gapOf Z := by
  have h3 := base_lt_succ hZ
  obtain ⟨hZF, hZt, hZmax⟩ := hZ
  obtain ⟨ht1, ht2⟩ := ht
  have hY0 : 0 < Y := by have := hZF.nonneg; linarith
  have hh : 0 < hmax Y := by
    rcases Nat.eq_zero_or_pos (hmax Y) with h | h
    · have := FusH.eq_zero (h ▸ fusH_hmax hY); linarith
    · exact h
  have hlow : IsFusible (Y - 2 * gapOf Y) := by rw [two_gapOf]; exact (fusH_hmax hY).sub hh
  have h1 : Y - 2 * gapOf Y ≤ Z := hZmax _ hlow (by linarith)
  have hgZ := gapOf_pos Z
  have h2 : Z + gapOf Z ≤ Y := by
    by_contra hc
    push Not at hc
    exact gap hZF Y hY ⟨by linarith, hc⟩
  have h4 : hmax Y ≤ hmax Z + 1 := by
    have hg : gapOf Z ≤ 2 * gapOf Y := by linarith
    rw [two_gapOf] at hg
    unfold gapOf at hg
    by_contra hc
    push Not at hc
    have h5 : (2 : ℚ) ^ (hmax Z + 1) < 2 ^ hmax Y := pow_lt_pow_right₀ (by norm_num) hc
    have := one_div_lt_one_div_of_lt (by positivity) h5
    linarith
  refine ⟨h1, h2, h4, ?_⟩
  obtain ⟨A, hA⟩ := (fusH_hmax hY).dyadic (hmax Z + 1) h4
  obtain ⟨B, hB⟩ := (fusH_hmax hZF).dyadic (hmax Z + 1) (by omega)
  have hP : (0 : ℚ) < 2 ^ (hmax Z + 1) := by positivity
  have key : Y = Z + 1 / 2 ^ (hmax Z + 1) + ((A : ℚ) - B - 1) * (1 / 2 ^ (hmax Z + 1)) := by
    calc Y = A / 2 ^ (hmax Z + 1) := hA
      _ = B / 2 ^ (hmax Z + 1) + 1 / 2 ^ (hmax Z + 1) +
          ((A : ℚ) - B - 1) * (1 / 2 ^ (hmax Z + 1)) := by ring
      _ = _ := by rw [← hB]
  have hK : (0 : ℚ) ≤ (A : ℚ) - B - 1 := by
    have h6 : (0 : ℚ) ≤ ((A : ℚ) - B - 1) * (1 / 2 ^ (hmax Z + 1)) := by
      have : Z + gapOf Z ≤ Y := h2
      unfold gapOf at this
      linarith
    exact nonneg_of_mul_nonneg_left h6 (by positivity)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ A - B - 1 by exact_mod_cast hK)
  have hNq : (N : ℚ) = A - B - 1 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hN
    push_cast at this
    linarith
  refine ⟨N, ?_⟩
  rw [hNq]
  exact key

/-- The descent value at `Z` ((c)): `X ∈ (2^-(p+1), 2^-p]` and `E_Z(T_p t) = 2X - 2^-p`,
with `T_p t = partner Z s(Z) t p`; also `T_p t ∈ W(Z)` and `T_p t < t`. -/
theorem descent_value {Z t : ℚ} {p : ℕ} (hp : InIv Z (Z + gapOf Z) t p) :
    1 / 2 ^ (p + 1) < cellRest Z t ∧ cellRest Z t ≤ 1 / 2 ^ p ∧
      Edef Z (partner Z (Z + gapOf Z) t p) = 2 * cellRest Z t - 1 / 2 ^ p ∧
      InW Z (partner Z (Z + gapOf Z) t p) ∧ partner Z (Z + gapOf Z) t p < t := by
  obtain ⟨-, -, -, -, hlo, hhi⟩ := hp
  have hg := gapOf_pos Z
  set g := gapOf Z with hgdef
  have e0 : Z + g - Z = g := by ring
  rw [e0] at hlo hhi
  have hq : (0 : ℚ) < 2 ^ p := by positivity
  have e1 : g / 2 ^ (p + 1) = g * (1 / 2 ^ (p + 1)) := by ring
  have e2 : g / 2 ^ p = g * (1 / 2 ^ p) := by ring
  have hX : cellRest Z t * g = Z + g + 1 - t := by
    unfold cellRest; rw [← hgdef]; field_simp
  have hA : 1 / 2 ^ (p + 1) < cellRest Z t := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_right hc hg.le
    nlinarith
  have hB : cellRest Z t ≤ 1 / 2 ^ p := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hg
    nlinarith
  have hE : Edef Z (partner Z (Z + g) t p) = 2 * cellRest Z t - 1 / 2 ^ p := by
    unfold Edef partner cellRest
    rw [← hgdef]
    field_simp; ring
  have hp1 : (1 : ℚ) / 2 ^ (p + 1) = 1 / 2 ^ p / 2 := by rw [pow_succ]; field_simp
  have hpl : (1 : ℚ) / 2 ^ p ≤ 1 := by rw [div_le_one hq]; exact one_le_pow₀ (by norm_num)
  have hpos : (0 : ℚ) < 1 / 2 ^ p := by positivity
  have hT : partner Z (Z + g) t p = Z + 1 - g * Edef Z (partner Z (Z + g) t p) := by
    unfold Edef; rw [← hgdef]; field_simp; ring
  refine ⟨hA, hB, hE, ⟨?_, ?_⟩, ?_⟩
  · rw [hT, hE]; nlinarith
  · rw [hT, hE]; nlinarith
  · rw [hT, hE]
    have : t = Z + g + 1 - cellRest Z t * g := by linarith
    nlinarith

/-- Every point with a base lies in one of the Lean intervals `I_p(Z)`. -/
theorem cell_iv {t Z : ℚ} (hZ : IsBase t Z) : ∃ p, InIv Z (Z + gapOf Z) t p := by
  classical
  have h3 := base_lt_succ hZ
  obtain ⟨hZF, hZt, -⟩ := hZ
  have hg := gapOf_pos Z
  set g := gapOf Z with hgdef
  set X := (Z + g + 1 - t) / g with hXdef
  have hXg : X * g = Z + g + 1 - t := by rw [hXdef]; field_simp
  have hX0 : 0 < X := by rw [hXdef]; exact div_pos (by linarith) hg
  have hX1 : X ≤ 1 := by rw [hXdef, div_le_one hg]; linarith
  have hex : ∃ n : ℕ, 1 / 2 ^ (n + 1) < X := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hX0 (by norm_num : (1 / 2 : ℚ) < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp1 := Nat.find_spec hex
  have hp2 : X ≤ 1 / 2 ^ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa using hX1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
  refine ⟨Nat.find hex, hZF, (succ_eq hZF).1, by linarith, ?_, ?_, ?_⟩
  · intro w hw hmem
    exact gap hZF w hw hmem
  · rw [show Z + g - Z = g by ring]
    have := mul_le_mul_of_nonneg_right hp2 hg.le
    have e : g / 2 ^ Nat.find hex = 1 / 2 ^ Nat.find hex * g := by ring
    linarith
  · rw [show Z + g - Z = g by ring]
    have := mul_lt_mul_of_pos_right hp1 hg
    have e : g / 2 ^ (Nat.find hex + 1) = 1 / 2 ^ (Nat.find hex + 1) * g := by ring
    linarith

/-- THE CELL LEMMA. `t ∈ W(Y)`, `Z = base(t)`, `t ∈ I_p(Z)`.
With `λ = h(Y) - h(Z)` (so `2^λ = g/G`) and `c = N 2^λ = (Y - s(Z))/G`:
`E_Y t = 2^λ (N + X)`, `X = (E - c)/2^λ ∈ (2^-(p+1), 2^-p]`; the word of `E_Y t` is
`bits(c) ++ seq(E - c)`; and the window map `T_p` at `Z` gives `E_Z(T_p t) = 2X - 2^-p = 2·strip X`,
whose word is the word of `E_Y t` minus the head and one more entry, shifted by `1 - λ`. -/
theorem cell_lemma {Y t Z : ℚ} {p : ℕ} (hY : IsFusible Y) (ht : InW Y t) (hZ : IsBase t Z)
    (hp : InIv Z (Z + gapOf Z) t p) :
    ∃ N : ℕ, Y = Z + gapOf Z + N * gapOf Z ∧ Y - 2 * gapOf Y ≤ Z ∧ hmax Y ≤ hmax Z + 1 ∧
      gapOf Z / gapOf Y = 2 ^ ((hmax Y : ℤ) - hmax Z) ∧
      Edef Y t = 2 ^ ((hmax Y : ℤ) - hmax Z) * ((N : ℚ) + cellRest Z t) ∧
      1 / 2 ^ (p + 1) < cellRest Z t ∧ cellRest Z t ≤ 1 / 2 ^ p ∧
      (∀ j : ℤ, cnt (Edef Y t) j = pc (N / 2 ^ (j - ((hmax Y : ℤ) - hmax Z)).toNat) +
          cnt (cellRest Z t) (j - ((hmax Y : ℤ) - hmax Z))) ∧
      Edef Z (partner Z (Z + gapOf Z) t p) = 2 * cellRest Z t - 1 / 2 ^ p ∧
      ∀ i : ℤ, cnt (Edef Z (partner Z (Z + gapOf Z) t p)) i =
        cnt (Edef Y t) (i + ((hmax Y : ℤ) - hmax Z) - 1) - (pc N + 1) := by
  obtain ⟨h1, -, h4, N, hN⟩ := cell_setup hY ht hZ
  obtain ⟨hA, hB, hE, -, -⟩ := descent_value hp
  have hX0 : 0 < cellRest Z t := lt_trans (by positivity) hA
  have hX1 : cellRest Z t ≤ 1 :=
    hB.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have hratio : gapOf Z / gapOf Y = 2 ^ ((hmax Y : ℤ) - hmax Z) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    unfold gapOf; rw [pow_succ, pow_succ]; field_simp
  have hEd : Edef Y t = 2 ^ ((hmax Y : ℤ) - hmax Z) * ((N : ℚ) + cellRest Z t) := by
    rw [← hratio]
    unfold Edef cellRest
    have := gapOf_pos Y
    have := gapOf_pos Z
    rw [hN]; field_simp; ring
  refine ⟨N, hN, h1, h4, hratio, hEd, hA, hB, ?_, hE, ?_⟩
  · intro j
    rw [hEd, mul_comm, cnt_mul_zpow, cnt_nat_add N hX0 hX1]
  · intro i
    rw [hE, hEd]
    exact cnt_descent N _ hA hB i

/-- COMMON DESCENT ((d)): two points of `W(Y)` with the same base `Z` keep the word test
`P` through their window maps at `Z`. -/
theorem common_descent {Y tb tr Z : ℚ} {pb pr : ℕ} (hY : IsFusible Y)
    (hWb : InW Y tb) (hWr : InW Y tr) (hZb : IsBase tb Z) (hZr : IsBase tr Z)
    (hpb : InIv Z (Z + gapOf Z) tb pb) (hpr : InIv Z (Z + gapOf Z) tr pr)
    (hP : Pw (Edef Y tb) (Edef Y tr)) :
    Pw (Edef Z (partner Z (Z + gapOf Z) tb pb)) (Edef Z (partner Z (Z + gapOf Z) tr pr)) := by
  obtain ⟨Nb, hNb, -, -, -, -, -, -, -, -, hb⟩ := cell_lemma hY hWb hZb hpb
  obtain ⟨Nr, hNr, -, -, -, -, -, -, -, -, hr⟩ := cell_lemma hY hWr hZr hpr
  have hNN : Nb = Nr := by
    have hg := gapOf_pos Z
    have : (Nb : ℚ) * gapOf Z = Nr * gapOf Z := by linarith
    exact_mod_cast mul_right_cancel₀ hg.ne' this
  subst hNN
  exact Pw_descent (pc Nb) _ hb hr hP

/-! ### Part 3: under the induction hypothesis (exact window maps) -/

/-- EXACT WINDOW MAP at the base: under `IH u`, a fusible `t < u` has `T_p t ∈ F` and
`h(t) = h(T_p t) + 1`. -/
theorem cell_exact {u t Z : ℚ} {p : ℕ} (hIH : IH u) (ht : IsFusible t) (htu : t < u)
    (hp : InIv Z (Z + gapOf Z) t p) :
    IsFusible (partner Z (Z + gapOf Z) t p) ∧
      hmax t = hmax (partner Z (Z + gapOf Z) t p) + 1 :=
  hIH t ht htu Z (Z + gapOf Z) p hp

/-- MON-P at a base `Z`, for fusible points below `u` (the induction hypothesis of MON-P's
well-founded induction on the base; cf. `GapA2.MonStar`). -/
def MonPAt (u Z : ℚ) : Prop :=
  ∀ a b : ℚ, IsFusible a → IsFusible b → InW Z a → InW Z b → a < u → b < u →
    Pw (Edef Z a) (Edef Z b) → hmax a ≤ hmax b

/-- SAME CELL ⇒ MONOTONE ("same cell: 6.1 + exact window maps"; "Same base
Z"): if `t_b, t_r ∈ W(Y)` are fusible, below `u`, share the base `Z`, and pass the word test at `Y`,
then MON-P at `Z` gives `h(t_b) ≤ h(t_r)`. -/
theorem same_cell_mono {u Y tb tr Z : ℚ} (hIH : IH u) (hMonZ : MonPAt u Z) (hY : IsFusible Y)
    (hb : IsFusible tb) (hr : IsFusible tr) (hbu : tb < u) (hru : tr < u)
    (hWb : InW Y tb) (hWr : InW Y tr) (hZb : IsBase tb Z) (hZr : IsBase tr Z)
    (hP : Pw (Edef Y tb) (Edef Y tr)) : hmax tb ≤ hmax tr := by
  obtain ⟨pb, hpb⟩ := cell_iv hZb
  obtain ⟨pr, hpr⟩ := cell_iv hZr
  obtain ⟨hFb, hHb⟩ := cell_exact hIH hb hbu hpb
  obtain ⟨hFr, hHr⟩ := cell_exact hIH hr hru hpr
  obtain ⟨-, -, -, hWb', hltb⟩ := descent_value hpb
  obtain ⟨-, -, -, hWr', hltr⟩ := descent_value hpr
  have := hMonZ _ _ hFb hFr hWb' hWr' (by linarith) (by linarith)
    (common_descent hY hWb hWr hZb hZr hpb hpr hP)
  omega

end FusibleNumber.Cell
