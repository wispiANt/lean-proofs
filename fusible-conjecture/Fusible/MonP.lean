module
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.Log
public import Mathlib.Tactic.LinearCombination
public import Fusible.FusBase
public import Fusible.Framework
public import Fusible.GapA2Words
public import Fusible.GapA2
public import Fusible.CellLemma
public import Fusible.GC

@[expose] public section

/-!
# MON-P and MON*

Notation as `GapA2` and `CellLemma`. Under the induction hypothesis `IH u` (exact window maps below `u`):

* `monP` — MON-P: every fusible base `Y`, fusible `t, ρ ∈ W(Y)` below `u`:
              `P(E_Y t, E_Y ρ) → h(t) ≤ h(ρ)` (`Cell.MonPAt u Y`).
* `monStar` — MON* exactly as `GapA2.MonStar` states it (non-successor anchor, any fusible `t < F + 1`).

Both come from one statement `MainAt u Y` proved by well-founded induction on the base `Y`:
`ρ ∈ W(Y)`, `t < Y + 1`, and `t ≥ Y + 1 - 2 m(Y)` OR `Y` not a successor.

Proof (with two repairs):
* `Y = 0`: points below 1 are `1 - 2^-k` with height `k`; `P` forces `t ≤ ρ`.
* same cell (`t ≥ base(ρ) + 1`): `same_cell_mono'` (the cell lemma, with the window closed below so that
  `t` may sit at the left end of the cell).
* different cells, successor `Y`: impossible (the window of a successor is one cell).
* different cells, non-successor `Y`: the WALK. `N = (Y - Z')/m(Z')` is even (`h(Z') ≥ h(Y)`), GC
  (`gc_counts`) gives `P` at every frame `F_j` of the run of `Z' = base ρ` while `t < F_j + 1`;
  the walk (`walk`, induction on `h(F_j)`) stops when `t` enters `W(F_j)`, when `F_j` is a
  non-successor, or when `t` reaches the left end of `F_j`'s cell (same-cell case at `F_j`).
-/

namespace FusibleNumber.MonP

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell

/-! ### Part 1: popcount and count arithmetic — one owner each: `pc_pow`, `pc_add` (FASuperset.lean),
`cnt_*` and `gc_counts` (GC.lean); `pc`, `cnt`, `Pw` (GapA2Words.lean). -/

/-! ### Part 2: `P` orders the values (`P(X, R) ⇒ R ≤ X`) -/

theorem ceil_nonneg' {E : ℚ} (hE : 0 < E) (i : ℤ) : 0 ≤ ⌈E / (2:ℚ) ^ i⌉ - 1 := by
  have : 0 < ⌈E / (2:ℚ) ^ i⌉ := Int.ceil_pos.mpr (div_pos hE (zpow_pos (by norm_num) i))
  omega

/-- `n_y - cnt_y = 2 (n_(y+1) - cnt_(y+1)) + cnt_(y+1)` with `n_y = ⌈E/2^y⌉ - 1`. -/
theorem c_step {E : ℚ} (hE : 0 < E) (y : ℤ) :
    (⌈E / (2:ℚ) ^ y⌉ - 1) - (cnt E y : ℤ) =
      2 * ((⌈E / (2:ℚ) ^ (y + 1)⌉ - 1) - (cnt E (y + 1) : ℤ)) + (cnt E (y + 1) : ℤ) := by
  have h1 := cc_succ E y
  have h2 := cnt_succ E y
  have h0 := ceil_nonneg' hE y
  rw [h1]
  generalize ⌈E / (2:ℚ) ^ y⌉ - 1 = n at h2 h0 ⊢
  generalize cnt E (y + 1) = a at h2 ⊢
  generalize cnt E y = b at h2 ⊢
  omega

theorem c_top {E : ℚ} (hE : 0 < E) {K : ℤ} (hK : E ≤ 2 ^ K) :
    ⌈E / (2:ℚ) ^ K⌉ - 1 = 0 ∧ cnt E K = 0 := by
  have hp : (0 : ℚ) < 2 ^ K := zpow_pos (by norm_num) K
  have h1 : ⌈E / (2:ℚ) ^ K⌉ = 1 := ceil_unit (div_pos hE hp) ((div_le_one hp).2 hK)
  refine ⟨by omega, ?_⟩
  unfold cnt; rw [h1]; simp [pc_zero]

/-- Count dominance at all thresholds `≥ i` gives dominance of the truncations at `i`. -/
theorem c_mono {A B : ℚ} (hA : 0 < A) (hB : 0 < B) {K : ℤ} (hAK : A ≤ 2 ^ K) (hBK : B ≤ 2 ^ K)
    (h : ∀ y, cnt A y ≤ cnt B y) (t : ℕ) :
    (⌈A / (2:ℚ) ^ (K - t)⌉ - 1) - (cnt A (K - t) : ℤ) ≤
      (⌈B / (2:ℚ) ^ (K - t)⌉ - 1) - (cnt B (K - t) : ℤ) := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero, sub_zero]
    rw [(c_top hA hAK).1, (c_top hA hAK).2, (c_top hB hBK).1, (c_top hB hBK).2]
  | succ t ih =>
    have e : K - ((t + 1 : ℕ) : ℤ) + 1 = K - t := by push_cast; ring
    rw [c_step hA, c_step hB, e]
    have := h (K - t)
    have : (cnt A (K - t) : ℤ) ≤ cnt B (K - t) := by exact_mod_cast this
    linarith

theorem Pw_le {X R : ℚ} (hX : 0 < X) (hR : 0 < R) (hP : Pw X R) : R ≤ X := by
  -- B = 2·strip X = 2X - 2^e, 2^e < 2X ≤ 2^(e+1)
  set e : ℤ := Int.clog 2 (2 * X) - 1 with he
  have hb : (1 : ℕ) < 2 := by norm_num
  have hc1 : 2 * X ≤ (2 : ℚ) ^ (e + 1) := by
    have := Int.self_le_zpow_clog (R := ℚ) hb (2 * X)
    rw [he, show Int.clog 2 (2 * X) - 1 + 1 = Int.clog 2 (2 * X) by ring]
    exact_mod_cast this
  have hc2 : (2 : ℚ) ^ e < 2 * X := by
    have := Int.zpow_pred_clog_lt_self (R := ℚ) hb (show (0 : ℚ) < 2 * X by linarith)
    rw [he]; exact_mod_cast this
  have hpe : (0 : ℚ) < 2 ^ e := zpow_pos (by norm_num) e
  have hpe1 : (2 : ℚ) ^ (e + 1) = 2 * 2 ^ e := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  set X' : ℚ := 2 * X / 2 ^ (e + 1) with hX'
  have hX'1 : 1 / 2 ^ (0 + 1) < X' := by
    rw [hX', lt_div_iff₀ (by positivity), hpe1]; norm_num; linarith
  have hX'2 : X' ≤ 1 / 2 ^ 0 := by
    rw [hX', div_le_iff₀ (by positivity)]; norm_num; linarith
  have hBdef : 2 * X - 2 ^ e = (X' - 1 / 2 ^ (0 + 1)) * 2 ^ (e + 1) := by
    rw [hX', hpe1]; field_simp; ring
  have h2X : 2 * X = X' * 2 ^ (e + 1) := by
    rw [hX']; field_simp
  have hcB : ∀ y, cnt (2 * X - 2 ^ e) y = cnt (2 * X) y - 1 := by
    intro y
    rw [hBdef, cnt_mul_zpow, cnt_strip hX'1 hX'2, h2X, cnt_mul_zpow]
  have hdom : ∀ y, cnt R y ≤ cnt (2 * X - 2 ^ e) y := by
    intro y
    rw [hcB]
    rcases Nat.eq_zero_or_pos (cnt R y) with h0 | h0
    · omega
    · have := hP y h0
      have e2 : cnt (2 * X) y = cnt X (y - 1) := by
        rw [show 2 * X = X * 2 ^ (1 : ℤ) by rw [zpow_one]; ring, cnt_mul_zpow]
      omega
  have hB0 : 0 < 2 * X - 2 ^ e := by linarith
  have hBX : 2 * X - 2 ^ e ≤ X := by linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < R - X by linarith)
    (show (1 / 2 : ℚ) < 1 by norm_num)
  -- truncation level i = -n
  set i : ℤ := -(n : ℤ) with hi
  have h2i : (2 : ℚ) ^ i = (1 / 2) ^ n := by
    rw [hi, zpow_neg, zpow_natCast, one_div_pow, one_div]
  set K : ℤ := max (Int.clog 2 R) (max (Int.clog 2 (2 * X - 2 ^ e)) i) with hK
  have hRK : R ≤ 2 ^ K := by
    have h1 := Int.self_le_zpow_clog (R := ℚ) hb R
    have h1' : R ≤ (2 : ℚ) ^ Int.clog 2 R := by exact_mod_cast h1
    exact h1'.trans (zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _))
  have hBK : 2 * X - 2 ^ e ≤ 2 ^ K := by
    have h1 := Int.self_le_zpow_clog (R := ℚ) hb (2 * X - 2 ^ e)
    have h1' : 2 * X - 2 ^ e ≤ (2 : ℚ) ^ Int.clog 2 (2 * X - 2 ^ e) := by exact_mod_cast h1
    exact h1'.trans (zpow_le_zpow_right₀ (by norm_num) ((le_max_left _ _).trans (le_max_right _ _)))
  have hKi : i ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hm := c_mono hR hB0 hRK hBK hdom (K - i).toNat
  have eKi : K - (((K - i).toNat : ℕ) : ℤ) = i := by omega
  rw [eKi] at hm
  have hci : (cnt R i : ℤ) ≤ cnt (2 * X - 2 ^ e) i := by exact_mod_cast hdom i
  have hcc : ⌈R / (2:ℚ) ^ i⌉ - 1 ≤ ⌈(2 * X - 2 ^ e) / (2:ℚ) ^ i⌉ - 1 := by linarith
  have hpi : (0 : ℚ) < 2 ^ i := zpow_pos (by norm_num) i
  have r1 : R / 2 ^ i ≤ (⌈R / (2:ℚ) ^ i⌉ : ℚ) := Int.le_ceil _
  have r2 : (⌈(2 * X - 2 ^ e) / (2:ℚ) ^ i⌉ : ℚ) < (2 * X - 2 ^ e) / 2 ^ i + 1 :=
    Int.ceil_lt_add_one _
  have hcc' : (⌈R / (2:ℚ) ^ i⌉ : ℚ) ≤ (⌈(2 * X - 2 ^ e) / (2:ℚ) ^ i⌉ : ℚ) := by
    exact_mod_cast (show ⌈R / (2:ℚ) ^ i⌉ ≤ ⌈(2 * X - 2 ^ e) / (2:ℚ) ^ i⌉ by omega)
  have : R / 2 ^ i < (2 * X - 2 ^ e) / 2 ^ i + 1 := by linarith
  rw [div_lt_iff₀ hpi, add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
  rw [h2i] at this
  linarith

/-! ### Part 3: small facts -/

theorem hmax_one_sub (k : ℕ) : hmax (1 - 1 / 2 ^ k : ℚ) = k := by
  induction k with
  | zero => norm_num; exact hmax_zero
  | succ k ih =>
    have hF : IsFusible (1 - 1 / 2 ^ k : ℚ) := one_sub
    have h := hmax_succ hF
    rw [ih] at h
    have e : (1 : ℚ) - 1 / 2 ^ k + 1 / 2 ^ (k + 1) = 1 - 1 / 2 ^ (k + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e] at h; exact h

theorem gapOf_zero : gapOf (0 : ℚ) = 1 / 2 := by unfold gapOf; rw [hmax_zero]; norm_num

/-- A successor `F = s(p)`: `p = F - 2 m(F)` and `h(F) = h(p) + 1`. -/
theorem succ_facts {F : ℚ} (hF : IsSucc F) :
    ∃ p, IsFusible p ∧ F = p + gapOf p ∧ gapOf p = 2 * gapOf F ∧ hmax F = hmax p + 1 := by
  obtain ⟨p, hp, hFp⟩ := hF
  have h1 : hmax F = hmax p + 1 := by rw [hFp]; unfold gapOf; exact hmax_succ hp
  refine ⟨p, hp, hFp, ?_, h1⟩
  unfold gapOf; rw [h1, pow_succ (2 : ℚ) (hmax p + 1)]; field_simp

/-- Nothing fusible strictly between `p` and `s(p)`. -/
theorem no_between {p w : ℚ} (hp : IsFusible p) (hw : IsFusible w) (h1 : p < w) (h2 : w < p + gapOf p) :
    False := gap hp w hw ⟨h1, by unfold gapOf at h2; exact h2⟩

theorem Edef_le_iff {Y a b : ℚ} : Edef Y a ≤ Edef Y b ↔ b ≤ a := by
  unfold Edef
  rw [div_le_div_iff_of_pos_right (gapOf_pos Y)]
  constructor <;> intro h <;> linarith

/-- Unscaling `P`: `P(2^λ A, 2^λ B) ⇒ P(A, B)`. -/
theorem Pw_unscale {A B : ℚ} (lam : ℤ) (h : Pw (2 ^ lam * A) (2 ^ lam * B)) : Pw A B := by
  intro i hi
  have h1 := h (i + lam)
  rw [mul_comm, cnt_mul_zpow, mul_comm, cnt_mul_zpow, show i + lam - lam = i by ring,
    show i + lam - 1 - lam = i - 1 by ring] at h1
  exact h1 hi

/-! ### Part 4: the same-cell step with the window closed below

`t` may sit at the left end `Y + 1 - 2 m(Y)` of the window (then `base(t) = Y - 2 m(Y)` and
`E_Y(t) = 2`); the cell lemma's proof never used the strict lower bound. -/

def InWc (Y t : ℚ) : Prop := Y + 1 - 2 * gapOf Y ≤ t ∧ t < Y + 1

theorem InW.wc {Y t : ℚ} (h : InW Y t) : InWc Y t := ⟨h.1.le, h.2⟩

theorem cell_setup' {Y t Z : ℚ} (hY : IsFusible Y) (ht : InWc Y t) (hZ : IsBase t Z) :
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

theorem cell_lemma' {Y t Z : ℚ} {p : ℕ} (hY : IsFusible Y) (ht : InWc Y t) (hZ : IsBase t Z)
    (hp : InIv Z (Z + gapOf Z) t p) :
    ∃ N : ℕ, Y = Z + gapOf Z + N * gapOf Z ∧
      ∀ i : ℤ, cnt (Edef Z (partner Z (Z + gapOf Z) t p)) i =
        cnt (Edef Y t) (i + ((hmax Y : ℤ) - hmax Z) - 1) - (pc N + 1) := by
  obtain ⟨-, -, -, N, hN⟩ := cell_setup' hY ht hZ
  obtain ⟨hA, hB, hE, -, -⟩ := descent_value hp
  have hratio : gapOf Z / gapOf Y = 2 ^ ((hmax Y : ℤ) - hmax Z) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    unfold gapOf; rw [pow_succ, pow_succ]; field_simp
  have hEd : Edef Y t = 2 ^ ((hmax Y : ℤ) - hmax Z) * ((N : ℚ) + cellRest Z t) := by
    rw [← hratio]
    unfold Edef cellRest
    have := gapOf_pos Y
    have := gapOf_pos Z
    rw [hN]; field_simp; ring
  refine ⟨N, hN, ?_⟩
  intro i
  rw [hE, hEd]
  exact cnt_descent N _ hA hB i

theorem same_cell_mono' {u Y tb tr Z : ℚ} (hIH : IH u) (hMonZ : MonPAt u Z) (hY : IsFusible Y)
    (hb : IsFusible tb) (hr : IsFusible tr) (hbu : tb < u) (hru : tr < u)
    (hWb : InWc Y tb) (hWr : InWc Y tr) (hZb : IsBase tb Z) (hZr : IsBase tr Z)
    (hP : Pw (Edef Y tb) (Edef Y tr)) : hmax tb ≤ hmax tr := by
  obtain ⟨pb, hpb⟩ := cell_iv hZb
  obtain ⟨pr, hpr⟩ := cell_iv hZr
  obtain ⟨hFb, hHb⟩ := cell_exact hIH hb hbu hpb
  obtain ⟨hFr, hHr⟩ := cell_exact hIH hr hru hpr
  obtain ⟨-, -, -, hWb', hltb⟩ := descent_value hpb
  obtain ⟨-, -, -, hWr', hltr⟩ := descent_value hpr
  obtain ⟨Nb, hNb, hcb⟩ := cell_lemma' hY hWb hZb hpb
  obtain ⟨Nr, hNr, hcr⟩ := cell_lemma' hY hWr hZr hpr
  have hNN : Nb = Nr := by
    have hg := gapOf_pos Z
    have : (Nb : ℚ) * gapOf Z = Nr * gapOf Z := by linarith
    exact_mod_cast mul_right_cancel₀ hg.ne' this
  subst hNN
  have := hMonZ _ _ hFb hFr hWb' hWr' (by linarith) (by linarith) (Pw_descent (pc Nb) _ hcb hcr hP)
  omega

/-! ### Part 5: the main statement and the walk -/

/-- MON-P at `Y` extended below the window when `Y` is not a successor (MON*). -/
def MainAt (u Y : ℚ) : Prop :=
  ∀ t ρ : ℚ, IsFusible t → IsFusible ρ → InW Y ρ → t < Y + 1 →
    (¬ IsSucc Y ∨ Y + 1 - 2 * gapOf Y ≤ t) → t < u → ρ < u →
    Pw (Edef Y t) (Edef Y ρ) → hmax t ≤ hmax ρ

theorem MainAt.monP {u Y : ℚ} (h : MainAt u Y) : MonPAt u Y :=
  fun a b ha hb hWa hWb hau hbu hP => h a b ha hb hWb hWa.2 (Or.inr hWa.1.le) hau hbu hP

/-- The base of a point of the window of a successor `F = s(F')` is `F'`. -/
theorem base_of_succ {F F' ρ : ℚ} (hF' : IsFusible F') (hFF : F = F' + gapOf F')
    (hg : gapOf F' = 2 * gapOf F) (hρ : InWc F ρ) : IsBase ρ F' := by
  obtain ⟨h1, h2⟩ := hρ
  refine ⟨hF', by linarith, ?_⟩
  intro w hw hwr
  by_contra hc; push Not at hc
  exact no_between hF' hw hc (by linarith)

/-- THE WALK inside one GC block . Anchor data: `E_Y t = 2^λ (N + v)`, `E_Y ρ = 2^λ (N-1+w)`,
`v = E_Z'(t)`, `Z' = base ρ`, `N` even; frame `F = F_j` of the run of `Z'` with `m(F) = 2^j m(Z')`,
`Z' - F = (2^(j+1) - 2) m(Z')`, and `ρ_j ∈ W(F)` the `(j+1)`-th descendant of `ρ`, whose word is that of
`w` with the first `j + 1` entries deleted. Induction on `h(F)`. -/
theorem walk {u Y Z' t : ℚ} {N : ℕ} {w : ℚ} (hIH : IH u)
    (hrec : ∀ F, IsFusible F → F < Y → MainAt u F) (hZY : Z' < Y)
    (hN : 2 ≤ N) (hNe : Even N) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hP : Pw ((N : ℚ) + Edef Z' t) ((N : ℚ) - 1 + w))
    (ht : IsFusible t) (htu : t < u) :
    ∀ n : ℕ, ∀ (j : ℕ) (F ρj : ℚ), hmax F = n → IsFusible F → F ≤ Z' →
      gapOf F = 2 ^ j * gapOf Z' → Z' - F = (2 ^ (j + 1) - 2) * gapOf Z' →
      IsFusible ρj → InW F ρj → ρj < u →
      (∀ i, cnt (Edef F ρj) i = cnt w (i - 1) - (1 + j)) → t < F + 1 →
      hmax t ≤ hmax ρj := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro j F ρj hn hF hFZ hgF hZF hρF hWρ hρu hcnt htF
  have hg' := gapOf_pos Z'
  have hFv : F = Z' - (2 ^ (j + 1) - 2) * gapOf Z' := by linarith
  have hpj : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hpj1 : (2 : ℚ) ^ (j + 1) = 2 * 2 ^ j := by ring
  -- GC premise at frame j: V = v - (2^(j+1) - 2) > 0
  have hv : (2 : ℚ) ^ (j + 1) - 2 < Edef Z' t := by
    unfold Edef; rw [lt_div_iff₀ hg']; linarith
  have hv0 : 0 < Edef Z' t := by linarith
  have hEt : Edef F t = (Edef Z' t - ((2 : ℚ) ^ (j + 1) - 2)) / 2 ^ j := by
    unfold Edef; rw [hgF, hFv]; field_simp; ring
  have hPF : Pw (Edef F t) (Edef F ρj) := by
    intro i hi
    rw [hcnt] at hi ⊢
    rw [hEt, cnt_scale]
    have := gc_counts N hN hNe (Edef Z' t) w hv0 hw0 hw1 hP j hv (i - 1) (by omega)
    omega
  have hFY : F < Y := by linarith
  by_cases hin : F + 1 - 2 * gapOf F < t
  · exact hrec F hF hFY t ρj ht hρF hWρ htF (Or.inr hin.le) htu hρu hPF
  by_cases hs : IsSucc F
  swap
  · exact hrec F hF hFY t ρj ht hρF hWρ htF (Or.inl hs) htu hρu hPF
  obtain ⟨F', hF', hFF, hgF', hhF⟩ := succ_facts hs
  have hgF'0 := gapOf_pos F'
  have hF'lt : F' < F := by linarith
  have hbase : IsBase ρj F' := base_of_succ hF' hFF hgF' (InW.wc hWρ)
  push Not at hin
  by_cases hte : F' + 1 ≤ t
  · -- `t` at the left end of the cell of `F'`: same cell as `ρ_j`
    have hbt : IsBase t F' := ⟨hF', by linarith, fun w' _ hwt => by linarith⟩
    exact same_cell_mono' hIH (hrec F' hF' (by linarith)).monP hF ht hρF htu hρu
      ⟨by linarith, htF⟩ (InW.wc hWρ) hbt hbase hPF
  · push Not at hte
    obtain ⟨p, hp⟩ := cell_iv hbase
    obtain ⟨hFr, hHr⟩ := cell_exact hIH hρF hρu hp
    obtain ⟨-, -, -, hW', hlt'⟩ := descent_value hp
    obtain ⟨Nc, hNc, hc⟩ := cell_lemma' hF (InW.wc hWρ) hbase hp
    have hNc0 : Nc = 0 := by
      have h0 : (Nc : ℚ) * gapOf F' = 0 := by linarith
      have : (Nc : ℚ) = 0 := (mul_eq_zero.mp h0).resolve_right hgF'0.ne'
      exact_mod_cast this
    subst hNc0
    have hlam : ((hmax F : ℤ) - hmax F') = 1 := by rw [hhF]; push_cast; ring
    have hc' : ∀ i, cnt (Edef F' (partner F' (F' + gapOf F') ρj p)) i = cnt w (i - 1) - (1 + (j + 1)) := by
      intro i
      rw [hc i, hlam, show i + 1 - 1 = i by ring, hcnt i, pc_zero]
      omega
    have hg2 : gapOf F' = 2 ^ (j + 1) * gapOf Z' := by
      linear_combination hgF' + 2 * hgF
    have hZF2 : Z' - F' = (2 ^ (j + 1 + 1) - 2) * gapOf Z' := by
      linear_combination hZF + hFF + hgF' + 2 * hgF
    have := ihn (hmax F') (by omega) (j + 1) F' _ rfl hF' (by linarith) hg2 hZF2 hFr hW'
      (by linarith) hc' hte
    omega

/-- One step of the well-founded induction on the base. -/
theorem mainStep {u Y : ℚ} (hIH : IH u) (hY : IsFusible Y)
    (hrec : ∀ F, IsFusible F → F < Y → MainAt u F) : MainAt u Y := by
  intro t ρ ht hρ hWρ htY hdisj htu hρu hP
  have hG := gapOf_pos Y
  have ht0 := ht.nonneg
  have hEt0 : 0 < Edef Y t := div_pos (by linarith) hG
  have hEr0 : 0 < Edef Y ρ := div_pos (by linarith [hWρ.2]) hG
  have htρ : t ≤ ρ := Edef_le_iff.mp (Pw_le hEt0 hEr0 hP)
  rcases hY.nonneg.lt_or_eq with hY0 | hY0
  swap
  · -- base `Y = 0`: points below 1 are `1 - 2^-k`, of height `k`
    subst hY0
    unfold InW at hWρ; rw [gapOf_zero] at hWρ
    obtain ⟨k, rfl⟩ := lt_one_iff hρ (by linarith [hWρ.2])
    obtain ⟨j, rfl⟩ := lt_one_iff ht (by linarith)
    rw [hmax_one_sub, hmax_one_sub]
    by_contra hc
    push Not at hc
    have h1 : (2 : ℚ) ^ k < 2 ^ j := pow_lt_pow_right₀ (by norm_num) hc
    have : (1 : ℚ) / 2 ^ j < 1 / 2 ^ k := one_div_lt_one_div_of_lt (by positivity) h1
    linarith
  -- `Y > 0`: the base `Z'` of `ρ`
  have hh : 0 < hmax Y := by
    rcases Nat.eq_zero_or_pos (hmax Y) with h | h
    · have := FusH.eq_zero (h ▸ fusH_hmax hY); linarith
    · exact h
  have hlow : IsFusible (Y - 2 * gapOf Y) := by rw [two_gapOf]; exact (fusH_hmax hY).sub hh
  have hlow0 := hlow.nonneg
  obtain ⟨Z', hZ'F, hZ'le, hZ'max⟩ := exists_pred (t := ρ - 1) (by linarith [hWρ.1])
  have hZ : IsBase ρ Z' := ⟨hZ'F, hZ'le, hZ'max⟩
  obtain ⟨h1, h2, h4, -⟩ := cell_setup hY hWρ hZ
  have hρs := base_lt_succ hZ
  have hg' := gapOf_pos Z'
  have hZY : Z' < Y := by linarith
  by_cases hsame : Z' + 1 ≤ t
  · -- same cell
    have hbt : IsBase t Z' := ⟨hZ'F, by linarith, fun w hw hwt => hZ'max w hw (by linarith)⟩
    exact same_cell_mono' hIH (hrec Z' hZ'F hZY).monP hY ht hρ htu hρu ⟨by linarith, by linarith⟩
      (InW.wc hWρ) hbt hZ hP
  push Not at hsame
  by_cases hs : IsSucc Y
  · -- a successor's window is one cell
    exfalso
    obtain ⟨p, hp, hYp, hgp, -⟩ := succ_facts hs
    have hlo : Y + 1 - 2 * gapOf Y ≤ t := hdisj.resolve_left (not_not.mpr hs)
    have hpZ : p ≤ Z' := by linarith
    rcases hpZ.lt_or_eq with hlt | heq
    · exact no_between hp hZ'F hlt (by linarith)
    · subst heq; linarith
  -- non-successor anchor: `h(Z') ≥ h(Y)`, so `N = (Y - Z')/m(Z')` is even
  have hhZ : hmax Y ≤ hmax Z' := by
    by_contra hc
    push Not at hc
    have hh1 : hmax Y = hmax Z' + 1 := by omega
    apply hs
    refine ⟨Z', hZ'F, ?_⟩
    have : gapOf Z' = 2 * gapOf Y := by unfold gapOf; rw [hh1, pow_succ (2 : ℚ) (hmax Z' + 1)]; field_simp
    linarith
  obtain ⟨p, hp⟩ := cell_iv hZ
  obtain ⟨N1, hN1, -, -, hratio, hEρ, hA, hB, -, hE1, -⟩ := cell_lemma hY hWρ hZ hp
  have hEven : Even (N1 + 1) := by
    obtain ⟨A, hA'⟩ := (fusH_hmax hY).dyadic (hmax Z') hhZ
    obtain ⟨B, hB'⟩ := (fusH_hmax hZ'F).dyadic_self
    have hp2 : (0 : ℚ) < 2 ^ hmax Z' := by positivity
    have e : ((N1 : ℚ) + 1) = 2 * ((A : ℚ) - B) := by
      have h3 : (A : ℚ) / 2 ^ hmax Z' - B / 2 ^ hmax Z' = ((N1 : ℚ) + 1) / (2 * 2 ^ hmax Z') := by
        rw [← hA', ← hB']
        have := hN1
        unfold gapOf at this
        rw [pow_succ] at this
        rw [this]; field_simp; ring
      field_simp at h3
      linarith
    have ez : ((N1 : ℤ) + 1) = 2 * (A - B) := by exact_mod_cast e
    exact ⟨(N1 + 1) / 2, by omega⟩
  have hN2 : 2 ≤ N1 + 1 := by
    obtain ⟨r, hr⟩ := hEven; omega
  set lam : ℤ := (hmax Y : ℤ) - hmax Z' with hlam
  have hEt : Edef Y t = 2 ^ lam * ((((N1 + 1 : ℕ) : ℚ)) + Edef Z' t) := by
    rw [← hratio]
    unfold Edef
    rw [hN1]; push_cast; field_simp; ring
  have hEρ' : Edef Y ρ = 2 ^ lam * ((((N1 + 1 : ℕ) : ℚ)) - 1 + cellRest Z' ρ) := by
    rw [hEρ]; push_cast; ring
  have hP' : Pw ((((N1 + 1 : ℕ) : ℚ)) + Edef Z' t) ((((N1 + 1 : ℕ) : ℚ)) - 1 + cellRest Z' ρ) :=
    Pw_unscale lam (by rw [← hEt, ← hEρ']; exact hP)
  have hX0 : 0 < cellRest Z' ρ := lt_trans (by positivity) hA
  have hX1 : cellRest Z' ρ ≤ 1 :=
    hB.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  obtain ⟨hFr, hHr⟩ := cell_exact hIH hρ hρu hp
  obtain ⟨-, -, -, hW', hlt'⟩ := descent_value hp
  have hc0 : ∀ i, cnt (Edef Z' (partner Z' (Z' + gapOf Z') ρ p)) i = cnt (cellRest Z' ρ) (i - 1) - (1 + 0) := by
    intro i
    have := cnt_descent 0 0 hA hB i
    simp only [zpow_zero, one_mul, Nat.cast_zero, zero_add, add_zero, pc_zero] at this
    rw [hE1, this]
  have := walk hIH hrec hZY hN2 hEven hX0 hX1 hP' ht htu (hmax Z') 0 Z' _ rfl hZ'F le_rfl
    (by simp) (by norm_num) hFr hW' (by linarith) hc0 hsame
  omega

/-- MON-P and MON* together, by well-founded induction on the base. -/
theorem main {u : ℚ} (hIH : IH u) : ∀ Y, IsFusible Y → MainAt u Y := by
  intro Y hY
  have key : ∀ s : {z : ℚ // IsFusible z}, MainAt u s.1 := fun s =>
    wellFounded_lt.induction s (fun s ih => mainStep hIH s.2 (fun F hF hlt => ih ⟨F, hF⟩ hlt))
  exact key ⟨Y, hY⟩

/-- THEOREM MON-P. -/
theorem monP : ∀ u : ℚ, IH u → ∀ Y : ℚ, IsFusible Y → MonPAt u Y :=
  fun _ hIH Y hY => (main hIH Y hY).monP

/-- THEOREM MON*, exactly the hypothesis `GapA2.MonStar`. -/
theorem monStar : MonStar := by
  intro u hIH F ρ t hF hns hρ hWρ ht htF htu hρu hP
  exact main hIH F hF t ρ ht hρ hWρ htF (Or.inl hns) htu hρu hP

end FusibleNumber.MonP
