module
public import Fusible.RangeC

@[expose] public section

/-!
# RUN-low at the limit of limits `x = 3/2` 

Condition C fails at `x = 3/2` for every `n` (`RangeC.not_condC_three_halves`), so `runLow_closed` does not
apply there. This module formalises the reference-chain argument:
follow the reference chain of `r` down to the limit frame `Y_k = 3/2 - H` (`H = 2^-(4+n)`, `h(3/2) = 4`) and
compare `b` with the chain point there by MON* (`MonP.monStar`).

* `Y_fus`, `hmax_Y`, `Y_not_succ`: `Y_m = 3/2 - 2^-m` is fusible, `h(Y_m) = m + 1`, and a limit (`m ≥ 2`).
* `not_succ_three_halves`: `3/2` is not a successor (so the first descent deletes a head bit, `A ≥ 1`).
* `frame_low`: a fusible `F ∈ (Y_m, 3/2)` has `F - 2m(F) ≥ Y_m` (grid argument), so the chain's frames,
  which drop by less than `2m(F)` per step and strictly decrease, stay `≥ Y_m` and must reach `Y_m`.
* `descent_abs`: the cell lemma in absolute units: one descent maps the word of `F + 1 - t` to that of
  `Z + 1 - T t` with the first `pc N + 1` entries deleted, shifted by one.
* `chain`: well-founded induction on the frame: the invariant
  `cnt(F + 1 - t) τ + i + 1 ≤ cnt d (τ - i)` (`R = 2^i strip^(i+A) d`, `A ≥ 1`) reaches the frame `Y_m`.
* `runLow32_b_side`: RUN-low (`b < T - H`) at `x = 3/2`, every `n ≥ 1`, interior or endpoint `r`, IH:
  `h(b) + 1 ≤ h(r)` (count rule for `B + P = d`, then MON* at `Y_k`). No `CondC` is required.
* `runLow32_closed`: RUN-low at `x = 3/2`: `h(a), h(b) ≤ h(r)` (a side: L8, or Lemma 3).
* `nonHigh_closed32`: at `x = 3/2`, every split with `a < x + 2m(x)` (A, CAN, RUN-J, RUN-low) has (4).
-/

namespace FusibleNumber.RunLow32

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.EnxLimit FusibleNumber.Cell FusibleNumber.Splits
  FusibleNumber.RunWords

/-! ### Part 1: the limits `Y_m = 3/2 - 2^-m` and the base `3/2` -/

theorem Y_fus (m : ℕ) : IsFusible (3 / 2 - 1 / 2 ^ m : ℚ) := by
  have h := window (z := 1 - 1 / 2 ^ 1) one_sub m
  have e : (1 - 1 / 2 ^ 1 + 1 - 1 / 2 ^ m : ℚ) = 3 / 2 - 1 / 2 ^ m := by ring
  rwa [e] at h

/-- Lemma H at `Y_(q+2)`: `2 - Y = (2^(q+1) + 1)/2^(q+2)`, so `h = q + 3`. -/
theorem hmax_Y (m : ℕ) (hm : 2 ≤ m) : hmax (3 / 2 - 1 / 2 ^ m : ℚ) = m + 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
  have hrep : 2 - (3 / 2 - 1 / 2 ^ (q + 2) : ℚ) = ((2 ^ (q + 1) + 1 : ℕ) : ℚ) / 2 ^ (q + 2) := by
    push_cast
    rw [show q + 2 = (q + 1) + 1 by ring, pow_succ (2:ℚ) (q + 1)]
    field_simp
    ring
  have hodd : (2 ^ (q + 1) + 1) % 2 = 1 := by rw [pow_succ]; omega
  have h2p : 2 ^ 1 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ≤ 2 ^ (q + 1) + 1 := by omega
  have hH := lemmaH (Y_fus (q + 2)) (q + 2) _ hodd h3 hrep
  have hpc : pc (2 ^ (q + 1) + 1) = 2 := by
    have := pc_two_pow_add (q + 1) 0 0 (by omega) (by norm_num)
    simpa [pc_zero] using this
  have hlog : Nat.log 2 (2 ^ (q + 1) + 1) = q + 1 :=
    log_eq _ _ (by omega) (by omega)
  rw [hpc, hlog] at hH
  omega

/-- A point of height `q + 1` on the grid `2^-q` is not a successor. -/
theorem not_succ_of_grid {v : ℚ} {q : ℕ} (hv : hmax v = q + 1) (hg : Grid v q) : ¬ IsSucc v := by
  rintro ⟨p, hp, rfl⟩
  have h1 : hmax (p + gapOf p) = hmax p + 1 := hmax_succ hp
  have hq : hmax p = q := by omega
  have gp : Grid p q := gridF hp hq.le
  have := gSub hg gp
  rw [show p + gapOf p - p = 1 / 2 ^ (q + 1) by unfold gapOf; rw [hq]; ring] at this
  exact not_grid_half q this

theorem not_succ_three_halves : ¬ IsSucc (3 / 2 : ℚ) :=
  not_succ_of_grid (q := 3) (by rw [RangeC.hmax_three_halves]) ⟨12, by norm_num⟩

theorem grid_three_halves {h : ℕ} (hh : 1 ≤ h) : Grid (3 / 2 : ℚ) h := gUp ⟨3, by norm_num⟩ hh

theorem Y_not_succ (m : ℕ) (hm : 2 ≤ m) : ¬ IsSucc (3 / 2 - 1 / 2 ^ m : ℚ) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  exact not_succ_of_grid (by rw [hmax_Y _ hm]) (gSub (grid_three_halves (by omega)) (gPow _ _ le_rfl))

/-- A fusible frame strictly between `Y_m` and `3/2` drops by at most to `Y_m`: `F - 2m(F) ≥ Y_m`. -/
theorem frame_low {F : ℚ} (m : ℕ) (hF : IsFusible F) (h1 : 3 / 2 - 1 / 2 ^ m < F) (h2 : F < 3 / 2) :
    3 / 2 - 1 / 2 ^ m ≤ F - 2 * gapOf F := by
  rw [two_gapOf]
  have hm1 : (1:ℚ) / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hpos : 1 ≤ hmax F := SE1.hmax_pos hF (by linarith)
  have gF : Grid F (hmax F) := gridF hF le_rfl
  rcases le_or_gt m (hmax F) with hm | hm
  · have gY : Grid (3 / 2 - 1 / 2 ^ m : ℚ) (hmax F) := gSub (grid_three_halves hpos) (gPow _ _ hm)
    have := gStep gY gF h1
    linarith
  · have := gStep gF (grid_three_halves hpos) h2
    have h3 : (1:ℚ) / 2 ^ m ≤ 1 / 2 ^ (hmax F) / 2 := by
      rw [div_div, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have : (0:ℚ) < 1 / 2 ^ hmax F := by positivity
    linarith

/-! ### Part 2: descents in absolute units -/

theorem cnt_edef (F t : ℚ) (τ : ℤ) : cnt (Edef F t) τ = cnt (F + 1 - t) (τ - ((hmax F : ℤ) + 1)) := by
  have e : Edef F t = (F + 1 - t) * 2 ^ ((hmax F : ℤ) + 1) := by
    unfold Edef gapOf
    rw [show ((hmax F : ℤ) + 1) = ((hmax F + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp
  rw [e, cnt_mul_zpow]

/-- The cell lemma in absolute units: `cnt (Z + 1 - T t) τ = cnt (F + 1 - t) (τ - 1) - (pc N + 1)`. -/
theorem descent_abs {F t Z : ℚ} {p : ℕ} (hF : IsFusible F) (ht : InW F t) (hZ : IsBase t Z)
    (hp : InIv Z (Z + gapOf Z) t p) :
    ∃ N : ℕ, F = Z + gapOf Z + N * gapOf Z ∧ F - 2 * gapOf F ≤ Z ∧
      ∀ τ : ℤ, cnt (Z + 1 - partner Z (Z + gapOf Z) t p) τ = cnt (F + 1 - t) (τ - 1) - (pc N + 1) := by
  obtain ⟨N, hN, h1, -, -, -, -, -, -, -, hc⟩ := cell_lemma hF ht hZ hp
  refine ⟨N, hN, h1, fun τ => ?_⟩
  have h := hc (τ + (hmax Z : ℤ) + 1)
  rw [cnt_edef, cnt_edef] at h
  have e1 : τ + (hmax Z : ℤ) + 1 - ((hmax Z : ℤ) + 1) = τ := by ring
  have e2 : τ + (hmax Z : ℤ) + 1 + ((hmax F : ℤ) - hmax Z) - 1 - ((hmax F : ℤ) + 1) = τ - 1 := by ring
  rw [e1, e2] at h
  exact h

/-- The reference chain (the reference-chain argument): from a frame `F ∈ [Y_m, 3/2)` with the invariant
`cnt(F + 1 - t) τ + i + 1 ≤ cnt D (τ - i)`, descents reach the frame `Y_m` with the invariant intact. -/
theorem chain {u : ℚ} (m : ℕ) (D : ℚ) (hIH : IH u) :
    ∀ F : {z : ℚ // IsFusible z}, 3 / 2 - 1 / 2 ^ m ≤ F.1 → F.1 < 3 / 2 →
    ∀ (t : ℚ) (i : ℕ), IsFusible t → InW F.1 t → t < u →
      (∀ τ : ℤ, 0 < cnt (F.1 + 1 - t) τ → cnt (F.1 + 1 - t) τ + i + 1 ≤ cnt D (τ - i)) →
      ∃ (t' : ℚ) (i' : ℕ), IsFusible t' ∧ InW (3 / 2 - 1 / 2 ^ m) t' ∧ t' < u ∧ i ≤ i' ∧
        hmax t' + i' = hmax t + i ∧
        ∀ τ : ℤ, 0 < cnt (3 / 2 - 1 / 2 ^ m + 1 - t') τ →
          cnt (3 / 2 - 1 / 2 ^ m + 1 - t') τ + i' + 1 ≤ cnt D (τ - i') := by
  intro F
  induction F using wellFounded_lt.induction
  rename_i F ih
  intro hlo hhi t i ht hW htu hinv
  rcases eq_or_lt_of_le hlo with heq | hlt
  · refine ⟨t, i, ht, by rw [heq]; exact hW, htu, le_rfl, rfl, ?_⟩
    rw [heq]; exact hinv
  have hFl := frame_low m F.2 hlt hhi
  have hm1 : (1:ℚ) / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨Z, hZF, hZt, hZmax⟩ := exists_pred (t := t - 1) (by linarith [hW.1])
  have hB : IsBase t Z := ⟨hZF, hZt, hZmax⟩
  obtain ⟨p, hp⟩ := cell_iv hB
  obtain ⟨N, hN, h1, hc⟩ := descent_abs F.2 hW hB hp
  obtain ⟨hTF, hTh⟩ := cell_exact hIH ht htu hp
  obtain ⟨-, -, -, hTW, hTt⟩ := descent_value hp
  have hgZ := gapOf_pos Z
  have hZlt : Z < F.1 := by
    have : (0:ℚ) ≤ N * gapOf Z := by positivity
    linarith
  have hZlo : 3 / 2 - 1 / 2 ^ m ≤ Z := le_trans hFl h1
  have hZhi : Z < 3 / 2 := lt_trans hZlt hhi
  have hinv' : ∀ τ : ℤ, 0 < cnt (Z + 1 - partner Z (Z + gapOf Z) t p) τ →
      cnt (Z + 1 - partner Z (Z + gapOf Z) t p) τ + (i + 1) + 1 ≤ cnt D (τ - ((i + 1 : ℕ) : ℤ)) := by
    intro τ hτ
    have e := hc τ
    have h0 : 0 < cnt (F.1 + 1 - t) (τ - 1) := by omega
    have h2 := hinv (τ - 1) h0
    rw [show τ - 1 - (i : ℤ) = τ - ((i + 1 : ℕ) : ℤ) by push_cast; ring] at h2
    omega
  obtain ⟨t', i', h1', h2', h3', h4', h5', h6'⟩ :=
    ih ⟨Z, hZF⟩ hZlt hZlo hZhi _ (i + 1) hTF hTW (lt_trans hTt htu) hinv'
  exact ⟨t', i', h1', h2', h3', by omega, by omega, h6'⟩

/-! ### Part 3: RUN-low at `x = 3/2` -/

/-- the reference-chain argument at `x = 3/2`: the `b` side of a RUN-low split (`b < T - H`), every `n ≥ 1`, interior or
endpoint `r`, under IH: `h(b) + 1 ≤ h(r)`. -/
theorem runLow32_b_side {r b : ℚ} {n j : ℕ} (hS : Setting (3 / 2) n r) (hIH : IH (uOf (3 / 2) n r))
    (hb : IsFusible b) (hsum : sj (3 / 2) j + b = sj (3 / 2) n + r)
    (hlow : b < 3 / 2 + 1 - 1 / 2 ^ (hmax (3 / 2 : ℚ) + n)) : hmax b + 1 ≤ hmax r := by
  have hK := RangeC.hmax_three_halves
  have hn := hS.hn
  have e := b_eq rfl hsum
  have hrlo := hS.hrlo
  have hrhi := hS.hrhi
  rw [hK] at e hlow hrlo
  rw [← pw_add, ← pw_add] at e
  have hru := r_lt_u hS
  have hH5 : (1:ℚ) / 2 ^ (4 + n) ≤ 1 / 32 :=
    calc (1:ℚ) / 2 ^ (4 + n) ≤ 1 / 2 ^ 5 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = 1 / 32 := by norm_num
  have hP0 : (0:ℚ) < 1 / 2 ^ (4 + j) := by positivity
  have hbr : b < r := by linarith
  -- the first descent, at the frame `3/2`
  have hg32 : 2 * gapOf (3 / 2 : ℚ) = 1 / 16 := by rw [two_gapOf, hK]; norm_num
  have hWr : InW (3 / 2) r := ⟨by linarith, hrhi⟩
  obtain ⟨Z, hZF, hZt, hZmax⟩ := exists_pred (t := r - 1) (by linarith)
  have hB : IsBase r Z := ⟨hZF, hZt, hZmax⟩
  have hYZ : 3 / 2 - 1 / 2 ^ (4 + n) ≤ Z := hZmax _ (Y_fus _) (by linarith)
  obtain ⟨p, hp⟩ := cell_iv hB
  obtain ⟨N, hN, -, hc⟩ := descent_abs hS.hx hWr hB hp
  have hgZ := gapOf_pos Z
  have hN0 : N ≠ 0 := by
    rintro rfl
    apply not_succ_three_halves
    exact ⟨Z, hZF, by norm_num at hN; linarith⟩
  have hpcN : 0 < pc N := pc_pos N (by omega)
  have hZlt : Z < 3 / 2 := by
    have : (0:ℚ) ≤ N * gapOf Z := by positivity
    linarith
  obtain ⟨hTF, hTh⟩ := cell_exact hIH hS.hr hru hp
  obtain ⟨-, -, -, hTW, hTt⟩ := descent_value hp
  have hinv : ∀ τ : ℤ, 0 < cnt (Z + 1 - partner Z (Z + gapOf Z) r p) τ →
      cnt (Z + 1 - partner Z (Z + gapOf Z) r p) τ + 1 + 1 ≤ cnt (3 / 2 + 1 - r) (τ - ((1 : ℕ) : ℤ)) := by
    intro τ hτ
    have := hc τ
    push_cast
    omega
  obtain ⟨t', i', ht'F, ht'W, ht'u, hi', hh', hinv'⟩ :=
    chain (4 + n) (3 / 2 + 1 - r) hIH ⟨Z, hZF⟩ hYZ hZlt _ 1 hTF hTW (lt_trans hTt hru) hinv
  -- the word test at the limit frame `Y = 3/2 - H`
  have hB0 : (0:ℚ) < 3 / 2 - 1 / 2 ^ (4 + n) + 1 - b := by linarith
  have hβ : (2:ℚ) ^ (-((4 + j : ℕ) : ℤ)) = 1 / 2 ^ (4 + j) := by
    rw [zpow_neg, zpow_natCast, one_div]
  have hDB : 3 / 2 - 1 / 2 ^ (4 + n) + 1 - b + 2 ^ (-((4 + j : ℕ) : ℤ)) = 3 / 2 + 1 - r := by
    rw [hβ, e]; ring
  have hP : Pw (Edef (3 / 2 - 1 / 2 ^ (4 + n)) b) (Edef (3 / 2 - 1 / 2 ^ (4 + n)) t') := by
    intro τ hτ
    rw [cnt_edef] at hτ
    rw [cnt_edef, cnt_edef]
    rw [show τ - 1 - ((hmax (3 / 2 - 1 / 2 ^ (4 + n) : ℚ) : ℤ) + 1)
        = τ - ((hmax (3 / 2 - 1 / 2 ^ (4 + n) : ℚ) : ℤ) + 1) - 1 by ring]
    generalize τ - ((hmax (3 / 2 - 1 / 2 ^ (4 + n) : ℚ) : ℤ) + 1) = σ at hτ ⊢
    have h1 := hinv' σ hτ
    have h2 := cnt_le_add (3 / 2 + 1 - r) (σ - i') (i' - 1)
    rw [show σ - (i' : ℤ) + ((i' - 1 : ℕ) : ℤ) = σ - 1 by omega] at h2
    have h3 := cnt_add_bit_le hB0 (-((4 + j : ℕ) : ℤ)) (σ - 1)
    rw [hDB] at h3
    omega
  have hmon := MonP.monStar _ hIH _ t' b (Y_fus _) (Y_not_succ _ (by omega)) ht'F ht'W hb
    (by linarith) (lt_trans hbr hru) ht'u hP
  omega

/-- RUN-low closed at `x = 3/2`: `h(a), h(b) ≤ h(r)` (a side: L8, or Lemma 3 at a successor `r`). -/
theorem runLow32_closed {r b : ℚ} {n j : ℕ} (hS : Setting (3 / 2) n r) (hIH : IH (uOf (3 / 2) n r))
    (hj : n < j) (hb : IsFusible b) (hab : |sj (3 / 2) j - b| < 1)
    (hsum : sj (3 / 2) j + b = sj (3 / 2) n + r)
    (hlow : b < 3 / 2 + 1 - 1 / 2 ^ (hmax (3 / 2 : ℚ) + n)) :
    hmax (sj (3 / 2) j) ≤ hmax r ∧ hmax b ≤ hmax r := by
  have hbr := runLow32_b_side hS hIH hb hsum hlow
  by_cases hrl : ¬ IsSucc r ∨ r = 3 / 2 + 1 - 1 / 2 ^ (hmax (3 / 2 : ℚ) + n)
  · rcases run_a_side hS hrl hj hb hsum with h | h <;> constructor <;> omega
  · push Not at hrl
    exact succ_r_bound hS hIH hrl.1 hrl.2 (sj_fus hS.hx j).1 hb hab hsum

/-- At `x = 3/2`, every split with `a < x + 2m(x)` (A, CAN, RUN-J, RUN-low) satisfies (4). -/
theorem nonHigh_closed32 {r a b : ℚ} {n : ℕ} (hS : Setting (3 / 2) n r) (hIH : IH (uOf (3 / 2) n r))
    (ha : IsFusible a) (hb : IsFusible b) (hab : |a - b| < 1)
    (hsum : a + b = sj (3 / 2) n + r) (hz : a < 3 / 2 + 2 * gapOf (3 / 2 : ℚ)) :
    hmax a ≤ hmax r ∧ hmax b ≤ hmax r := by
  rcases split_cases hS ha hab hsum with h | ⟨j, hj1, rfl⟩
  · exact absurd h (not_le.mpr hz)
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · exact classA hS hIH hj1 hjn hb hsum
  · have hbr : b = r := by linarith
    subst hbr
    exact ⟨can_height hS, le_rfl⟩
  · by_cases hJ : 3 / 2 + 1 - 1 / 2 ^ (hmax (3 / 2 : ℚ) + n) ≤ b
    · exact runJ_closed hS hIH hjn hb hab hsum hJ
    · push Not at hJ
      exact runLow32_closed hS hIH hjn hb hab hsum hJ

end FusibleNumber.RunLow32
