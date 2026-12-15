module
public import Mathlib.Tactic.LinearCombination
public import Fusible.FusBase
public import Fusible.Framework
public import Fusible.GapA2Words

@[expose] public section

/-!
# GAP-A2: the corner configuration of a HIGH split is impossible

Notation (window indexing, `n ≥ 1`):

  `T = x + 1`, `e = m(x)`, `k = h(x) + n`, `H = 2^-k`, `z = x + 2e`, `c = z - H`, `M = h(r)`,
  `u = c ~ r`, HIGH split `a + b = c + r`, `z ≤ a ≤ b ≤ r - H`; corner `a = x + 4e - 2^-M`.

The three results used but not re-proved here are explicit hypotheses:
* `MonStar` — MON*, under the induction hypothesis below `u`;
* `SuccEntry1` — the successor-only entry bound at frame 1, under IH;
* `EnxLimitDyadic` — ENX Cor. 2.17, used direction: a limit `v` lies in `2^-(h(v)-1) ℤ`.
Everything else in steps 1–2 (the grid facts, `M > k`, calculation 1 for both words, the successor
`b + τ/2` at limit bases, the window arithmetic `b ∈ W(p)` at successor bases) is proved below.
-/

namespace FusibleNumber.GapA2

open FusibleNumber

/-- `m(v)`, the gap above a fusible `v` (ENX Lemma 2.12, Lean `succ_eq`). -/
noncomputable def gapOf (v : ℚ) : ℚ := 1 / 2 ^ (hmax v + 1)

/-- `v` is a successor: `v = s(p)` for a fusible `p`. -/
def IsSucc (v : ℚ) : Prop := ∃ p, IsFusible p ∧ v = p + gapOf p

/-- `t ∈ W(Y) = (Y + 1 - 2 m(Y), Y + 1)`. -/
def InW (Y t : ℚ) : Prop := Y + 1 - 2 * gapOf Y < t ∧ t < Y + 1

/-- Scaled deficit `E_Y(t) = (Y + 1 - t) / m(Y)`. -/
noncomputable def Edef (Y t : ℚ) : ℚ := (Y + 1 - t) / gapOf Y

/-- `p = base(t)`: the largest fusible `≤ t - 1`. -/
def IsBase (t p : ℚ) : Prop := IsFusible p ∧ p ≤ t - 1 ∧ ∀ w, IsFusible w → w ≤ t - 1 → w ≤ p

/-- A HIGH split `(a, b)` of `u = c ~ r`, `r` a limit in `J` or the endpoint `T - H`. -/
structure High (x : ℚ) (n : ℕ) (r a b : ℚ) : Prop where
  hx : IsFusible x
  hn : 1 ≤ n
  hr : IsFusible r
  hrlo : x + 1 - 1 / 2 ^ (hmax x + n) ≤ r
  hrhi : r < x + 1
  hrlim : ¬ IsSucc r ∨ r = x + 1 - 1 / 2 ^ (hmax x + n)
  ha : IsFusible a
  hb : IsFusible b
  hsum : a + b = (x + 2 * gapOf x - 1 / 2 ^ (hmax x + n)) + r
  hza : x + 2 * gapOf x ≤ a
  hab : a ≤ b
  hbw : b ≤ r - 1 / 2 ^ (hmax x + n)

/-- The induction point `u = c ~ r`. -/
noncomputable def uOf (x : ℚ) (n : ℕ) (r : ℚ) : ℚ :=
  ((x + 2 * gapOf x - 1 / 2 ^ (hmax x + n)) + r + 1) / 2

/-- The induction hypothesis below `u` (Lean `Good`). -/
def IH (u : ℚ) : Prop := ∀ v, IsFusible v → v < u → Good v

/-- CITED: MON*. Non-successor anchor `F`, `ρ ∈ W(F)`, any
fusible `t < F + 1`, both below `u`: the word test `P(E_F t, E_F ρ)` gives `h(t) ≤ h(ρ)`. -/
def MonStar : Prop :=
  ∀ u : ℚ, IH u → ∀ F ρ t : ℚ, IsFusible F → ¬ IsSucc F → IsFusible ρ → InW F ρ →
    IsFusible t → t < F + 1 → t < u → ρ < u → Pw (Edef F t) (Edef F ρ) → hmax t ≤ hmax ρ

/-- CITED: successor-only entry at frame 1:
at a successor base `x = s(p)`, `p > 0`, with `p = base(r)`, an upper part `b` of a HIGH split that
misses `W(x)` and enters `W(p)` has `h(b) ≤ h(r) - 1`. -/
def SuccEntry1 : Prop :=
  ∀ (x : ℚ) (n : ℕ) (r a b p : ℚ), High x n r a b → IH (uOf x n r) →
    IsFusible p → 0 < p → x = p + gapOf p → IsBase r p → InW p b → b ≤ x + 1 - 2 * gapOf x →
    hmax b + 1 ≤ hmax r

/-- CITED: ENX Cor. 2.17 (limit ⇒ `ν(v) ≤ h(v) - 1`). -/
def EnxLimitDyadic : Prop :=
  ∀ v : ℚ, IsFusible v → 0 < v → ¬ IsSucc v → ∃ p : ℤ, v = p / 2 ^ (hmax v - 1)

/-! ### Small facts -/

/-- `x ~ (x ~... ~ x)`: `x + 1 - 2^-j` has a tree of height `h + j`. -/
theorem fusH_window {x : ℚ} {h : ℕ} (hx : FusH x h) : ∀ j : ℕ, FusH (x + 1 - 1 / 2 ^ j) (h + j)
  | 0 => by
    have e : x + 1 - 1 / 2 ^ 0 = x := by norm_num
    rw [e]; simpa using hx
  | j + 1 => by
    have hp : (0 : ℚ) < 1 / 2 ^ j := by positivity
    have hp1 : (1 : ℚ) / 2 ^ j ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hab : |x + 1 - 1 / 2 ^ j - x| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have h1 := FusH.fuse _ _ _ _ (fusH_window hx j) hx hab
    have e : (x + 1 - 1 / 2 ^ j + x + 1) / 2 = x + 1 - 1 / 2 ^ (j + 1) := by
      field_simp; ring
    rw [e] at h1
    have e2 : max (h + j) h + 1 = h + (j + 1) := by omega
    rwa [e2] at h1

/-! ### The main theorem -/

set_option maxHeartbeats 2000000 in
theorem gapA2_corner_impossible (hMON : MonStar) (hSE : SuccEntry1) (hE9 : EnxLimitDyadic)
    {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hcorner : a = x + 4 * gapOf x - 1 / 2 ^ hmax r) : False := by
  obtain ⟨hx, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ := hS
  -- x > 0: at x = 0, z = 1 > r - H ≥ b ≥ a ≥ z.
  have hx0 : 0 < x := by
    rcases hx.nonneg.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hg : gapOf 0 = 1 / 2 := by unfold gapOf; rw [hmax_zero]; norm_num
      rw [hg] at hza
      have : (0 : ℚ) < 1 / 2 ^ (hmax 0 + n) := by positivity
      linarith
  have hhx : 1 ≤ hmax x := by
    by_contra hc
    have : hmax x = 0 := by omega
    have := FusH.eq_zero (this ▸ fusH_hmax hx)
    linarith
  set hx' := hmax x with hhx'
  obtain ⟨X0, hX0⟩ := (fusH_hmax hx).dyadic_self
  rw [← hhx'] at hX0
  -- Step 1: M ≥ k + 1 and r ∈ 2^-(M-1) ℤ.
  have hstep1 : ∃ j : ℕ, hmax r = hx' + n + j + 1 ∧ ∃ R1 : ℤ, r = R1 / 2 ^ (hx' + n + j) := by
    by_cases hend : r = x + 1 - 1 / 2 ^ (hx' + n)
    · have ht := le_hmax (hend ▸ fusH_window (fusH_hmax hx) (hx' + n))
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show hx' + n + 1 ≤ hmax r by omega)
      refine ⟨j, by omega, X0 * 2 ^ (n + j) + 2 ^ (hx' + n + j) - 2 ^ j, ?_⟩
      rw [hend, hX0]; push_cast; field_simp; ring
    · have hlim : ¬ IsSucc r := by
        rcases hrlim with h | h
        · exact h
        · exact absurd h hend
      have hlt : x + 1 - 1 / 2 ^ (hx' + n) < r := lt_of_le_of_ne hrlo (Ne.symm hend)
      have hMk : hx' + n + 1 ≤ hmax r := by
        by_contra hc
        obtain ⟨P, hP⟩ := (fusH_hmax hr).dyadic (hx' + n) (by omega)
        have hpos : (0 : ℚ) < 2 ^ (hx' + n) := by positivity
        have k1 : (P : ℚ) - (X0 * 2 ^ n + 2 ^ (hx' + n)) = (r - (x + 1)) * 2 ^ (hx' + n) := by
          rw [hP, hX0]; field_simp; ring
        have k2 : (P : ℚ) - (X0 * 2 ^ n + 2 ^ (hx' + n) - 1)
            = (r - (x + 1 - 1 / 2 ^ (hx' + n))) * 2 ^ (hx' + n) := by
          rw [hP, hX0]; field_simp; ring
        have i1 : (P : ℚ) - (X0 * 2 ^ n + 2 ^ (hx' + n)) < 0 := by
          rw [k1]; exact mul_neg_of_neg_of_pos (by linarith) hpos
        have i2 : 0 < (P : ℚ) - (X0 * 2 ^ n + 2 ^ (hx' + n) - 1) := by
          rw [k2]; exact mul_pos (by linarith) hpos
        have j1 : P < X0 * 2 ^ n + 2 ^ (hx' + n) := by
          have : (P : ℚ) < X0 * 2 ^ n + 2 ^ (hx' + n) := by linarith
          exact_mod_cast this
        have j2 : X0 * 2 ^ n + 2 ^ (hx' + n) - 1 < P := by
          have : (X0 : ℚ) * 2 ^ n + 2 ^ (hx' + n) - 1 < P := by linarith
          exact_mod_cast this
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hMk
      have hrpos : 0 < r := by
        have : (1 : ℚ) / 2 ^ (hx' + n) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        linarith
      obtain ⟨R0, hR0⟩ := hE9 r hr hrpos hlim
      refine ⟨j, by omega, R0, ?_⟩
      rw [hR0, show hmax r - 1 = hx' + n + j by omega]
  obtain ⟨j, hM, R1, hR1⟩ := hstep1
  rw [hM] at hcorner
  -- Everything in units of τ = 2^-M.
  set τ : ℚ := 1 / 2 ^ (hx' + n + j + 1) with hτdef
  have hτ : 0 < τ := by positivity
  set A : ℚ := 2 ^ (n + j) with hA
  set B : ℚ := 2 ^ j with hB
  have he : gapOf x = A * τ := by
    unfold gapOf; rw [← hhx', hA, hτdef]; field_simp; ring
  have hH : (1 : ℚ) / 2 ^ (hx' + n) = 2 * B * τ := by
    rw [hB, hτdef]; field_simp; ring
  have hB1 : (1 : ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have hAB : 2 * B ≤ A := by
    rw [hA, hB]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + n' + j = 1 + (n' + j) by ring, pow_add, pow_add]
    have : (1 : ℚ) ≤ 2 ^ n' := one_le_pow₀ (by norm_num)
    have : (0 : ℚ) < 2 ^ j := by positivity
    nlinarith
  -- d = T - r = 2 m τ with 1 ≤ m ≤ 2^j.
  set m' : ℤ := X0 * 2 ^ (n + j) + 2 ^ (hx' + n + j) - R1 with hm'
  have hd : x + 1 - r = 2 * (m' : ℚ) * τ := by
    rw [hm', hR1, hX0, hτdef]; push_cast; field_simp; ring
  have hm1 : 1 ≤ m' := by
    have : (0 : ℚ) < m' := by
      by_contra hc; push Not at hc
      have : 2 * (m' : ℚ) * τ ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (m' : ℚ) ≤ 0) hτ.le
        linarith
      linarith
    exact_mod_cast this
  have hm2 : m' ≤ 2 ^ j := by
    have h1 : 2 * (m' : ℚ) * τ ≤ 2 * B * τ := by rw [← hd, ← hH]; linarith
    have h2 : (m' : ℚ) ≤ B := by
      have := le_of_mul_le_mul_right (by linarith : (m' : ℚ) * (2 * τ) ≤ B * (2 * τ)) (by positivity)
      exact this
    rw [hB] at h2; exact_mod_cast h2
  obtain ⟨mN, hmN⟩ : ∃ mN : ℕ, (mN : ℤ) = m' := ⟨m'.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hmNq : (mN : ℚ) = (m' : ℚ) := by exact_mod_cast hmN
  have hmN1 : 1 ≤ mN := by omega
  have h3le : 3 ≤ 4 * (2 ^ (n + j) + 2 ^ j + mN) := by
    generalize 2 ^ (n + j) = P1; generalize 2 ^ j = P2; omega
  have hmN2 : mN ≤ 2 ^ j := by
    have : (mN : ℤ) ≤ 2 ^ j := hmN ▸ hm2
    exact_mod_cast this
  have hmNB : (mN : ℚ) ≤ B := by
    rw [hB]; exact_mod_cast hmN2
  -- the corner: T - b = 2e + H + d - τ
  have hTb : x + 1 - b = 2 * A * τ + 2 * B * τ + 2 * (mN : ℚ) * τ - τ := by
    have hb' : b = (x + 2 * gapOf x - 1 / 2 ^ (hx' + n)) + r - a := by linarith
    rw [hb', hcorner, he, hH, hmNq]
    linarith [hd]
  have hτB : τ ≤ B * τ := by nlinarith
  have hBA : 2 * B * τ ≤ A * τ := by nlinarith
  have hmτ : (mN : ℚ) * τ ≤ B * τ := by nlinarith
  have hmτ1 : τ ≤ (mN : ℚ) * τ := by
    have : (1 : ℚ) ≤ mN := by exact_mod_cast hmN1
    nlinarith
  have hbT : b < x + 1 := by linarith
  -- ν(b) = M: b ∉ 2^-(M-1) ℤ, hence h(b) ≥ M.
  have hbM : hx' + n + j + 1 ≤ hmax b := by
    by_contra hc
    obtain ⟨P, hP⟩ := (fusH_hmax hb).dyadic (hx' + n + j) (by omega)
    have i1 : (1 : ℚ) / 2 ^ hx' = 2 * A * τ := by rw [hA, hτdef]; field_simp; ring
    have i2 : (1 : ℚ) / 2 ^ (hx' + n + j) = 2 * τ := by rw [hτdef]; field_simp; ring
    have i3 : (1 : ℚ) = 2 ^ (hx' + n + j) * 2 * τ := by rw [hτdef]; field_simp; ring
    have hxq : x = X0 * (2 * A * τ) := by rw [hX0, ← i1]; ring
    have hbq : b = P * (2 * τ) := by rw [hP, ← i2]; ring
    have G : (2 * (X0 * A + 2 ^ (hx' + n + j) - P) - (2 * (A + B + mN) - 1)) * τ = 0 := by
      linear_combination hTb - hxq - i3 + hbq
    have G2 : 2 * ((X0 : ℚ) * A + 2 ^ (hx' + n + j) - P) = 2 * (A + B + mN) - 1 := by
      have := (mul_eq_zero.mp G).resolve_right hτ.ne'
      linarith
    rw [hA, hB] at G2
    have key' : 2 * (X0 * 2 ^ (n + j) + 2 ^ (hx' + n + j) - P)
        = 2 * ((2 : ℤ) ^ (n + j) + 2 ^ j + mN) - 1 := by exact_mod_cast G2
    generalize X0 * 2 ^ (n + j) + 2 ^ (hx' + n + j) - P = Z at key'
    generalize (2 : ℤ) ^ (n + j) + 2 ^ j + mN = W at key'
    omega
  -- word computations
  have hE_r : Edef x r = ((4 * mN : ℕ) : ℚ) / 2 ^ (n + j + 1) := by
    unfold Edef; rw [he, hd, ← hmNq, hA]; push_cast; field_simp; ring
  have hE_b : Edef x b = ((4 * (2 ^ (n + j) + 2 ^ j + mN) - 2 : ℕ) : ℚ) / 2 ^ (n + j + 1) := by
    unfold Edef; rw [he, hTb, hA, hB]
    rw [Nat.cast_sub (le_trans (by norm_num) h3le)]
    push_cast; field_simp; ring
  by_cases hxs : IsSucc x
  · -- successor base x = s(p): b enters W(p) at frame 1
    obtain ⟨p, hp, hxp⟩ := hxs
    have hgp : gapOf p = 2 * gapOf x := by
      have h1 : hmax x = hmax p + 1 := by
        rw [hxp]; unfold gapOf; exact hmax_succ hp
      unfold gapOf; rw [h1]; field_simp; ring
    have hpx : p = x - 2 * A * τ := by rw [hgp, he] at hxp; linarith
    -- p + 1 - b = H + d - τ ∈ (0, 4e)
    have hpb : p + 1 - b = 2 * B * τ + 2 * (mN : ℚ) * τ - τ := by rw [hpx]; linarith
    rcases hp.nonneg.lt_or_eq with hp0 | hp0
    · have hbase : IsBase r p := by
        refine ⟨hp, by rw [hpx]; linarith, ?_⟩
        intro w hw hwr
        by_contra hc; push Not at hc
        exact (succ_eq hp).2 w hw ⟨hc, by
          have : w < x := by linarith
          unfold gapOf at hxp; linarith⟩
      have hW : InW p b := by
        constructor
        · rw [hgp, he]; linarith
        · linarith
      have := hSE x n r a b p ⟨hx, hn, hr, hrlo, hrhi, hrlim, ha, hb, hsum, hza, hab, hbw⟩ hIH hp hp0
        hxp hbase hW (by rw [he]; linarith)
      omega
    · -- p = 0: then b < p + 1 = 1 ≤ z ≤ b
      subst hp0
      have hg0 : gapOf (0 : ℚ) = 1 / 2 := by unfold gapOf; rw [hmax_zero]; norm_num
      have hgx : gapOf x = 1 / 4 := by linarith
      have hx2 : x = 1 / 2 := by rw [hxp, hg0]; ring
      have hb1 : b < 1 := by linarith [hpb, hτB, hmτ1, hτ]
      linarith
  · -- limit base: MON* on b and on its successor b + τ/2
    have hu : x + 1 ≤ uOf x n r := by
      unfold uOf; rw [he, hH]
      have : x + 1 - r ≤ 2 * B * τ := by rw [hd, ← hmNq]; linarith [hmτ]
      linarith
    have hrW : InW x r := by
      constructor
      · rw [he]; have := hH ▸ hrlo; linarith
      · exact hrhi
    have hPb : Pw (Edef x b) (Edef x r) := by
      rw [hE_b, hE_r]
      exact Pw_scale (n + j + 1) (calc1_nat (n + j) j mN 2 (by omega) hmN1 hmN2 (Or.inl rfl))
    have hb_le := hMON _ hIH x r b hx hxs hr hrW hb hbT (by linarith) (by linarith) hPb
    have hbeq : hmax b = hx' + n + j + 1 := by omega
    -- the successor b' = b + 2^-(M+1)
    obtain ⟨b', hb'def⟩ : ∃ b', b' = b + 1 / 2 ^ (hmax b + 1) := ⟨_, rfl⟩
    have hb'F : IsFusible b' := hb'def ▸ (succ_eq hb).1
    have hb'h : hmax b' = hmax b + 1 := hb'def ▸ hmax_succ hb
    have hτ2 : (1 : ℚ) / 2 ^ (hmax b + 1) = τ / 2 := by
      rw [hbeq, hτdef]; field_simp; ring
    have hTb' : x + 1 - b' = 2 * A * τ + 2 * B * τ + 2 * (mN : ℚ) * τ - τ - τ / 2 := by
      rw [hb'def, hτ2]; linarith
    have hb'T : b' < x + 1 := by linarith
    have hE_b' : Edef x b' = ((4 * (2 ^ (n + j) + 2 ^ j + mN) - 3 : ℕ) : ℚ) / 2 ^ (n + j + 1) := by
      unfold Edef; rw [he, hTb', hA, hB]
      rw [Nat.cast_sub h3le]
      push_cast; field_simp; ring
    have hPb' : Pw (Edef x b') (Edef x r) := by
      rw [hE_b', hE_r]
      exact Pw_scale (n + j + 1) (calc1_nat (n + j) j mN 3 (by omega) hmN1 hmN2 (Or.inr rfl))
    have hb'_le := hMON _ hIH x r b' hx hxs hr hrW hb'F hb'T (by linarith) (by linarith) hPb'
    omega

end FusibleNumber.GapA2
