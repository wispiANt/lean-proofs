module
public import Mathlib.Tactic.LinearCombination
public import Fusible.R2w
public import Fusible.Splits
public import Fusible.LemmaEH

@[expose] public section

/-!
# GAP-A up to base 2, conditional on the upper bound at the same fusion

When medial pairing fails, the large child of the lower part is already below 2.
Thus at most one lift of the below-2 digit transfer is needed. This argument
uses the upper bound for all ordered splits, including medial replacements.
-/

namespace FusibleNumber.GapARange

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.EnxLimit FusibleNumber.Splits
open FusibleNumber.SE1 (hmax_pos runlim_ns)
open FusibleNumber.R2 (pw_lt pw_pred one_fus)
open FusibleNumber.Cell (cell_iv cell_exact gapOf_pos)

/-- Upper bound at a single induction point, for every valid ordered fusion split. -/
def Upper (u r : ℚ) : Prop :=
  ∀ a b : ℚ, IsFusible a → IsFusible b → a ≤ b → |a - b| < 1 →
    (a + b + 1) / 2 = u → hmax b ≤ hmax r

private theorem fv_add_bit (d P : ℕ) (h : 2 ^ d ≤ P) : fv (P + 2 ^ d) ≤ fv P + 1 := by
  induction d generalizing P with
  | zero => simpa using fv_add_one P (by simpa using h)
  | succ d ih =>
    rw [pow_succ] at h ⊢
    have hd : 0 < 2 ^ d := by positivity
    have h' : 2 ^ d ≤ P / 2 := by omega
    have ih' := ih (P / 2) h'
    rw [fv_rec P (by omega), fv_rec (P + 2 ^ d * 2) (by omega)]
    rw [show (P + 2 ^ d * 2) / 2 = P / 2 + 2 ^ d by omega,
        show (P + 2 ^ d * 2) % 2 = P % 2 by omega]
    omega

private theorem odd_deficit {v : ℚ} (hv : IsFusible v) (hv1 : 1 ≤ v) (hv2 : v < 2) :
    ∃ K N : ℕ, N % 2 = 1 ∧ 2 - v = (N : ℚ) / 2 ^ K := by
  suffices ∀ K N : ℕ, 2 - v = (N : ℚ) / 2 ^ K →
      ∃ k n : ℕ, n % 2 = 1 ∧ 2 - v = (n : ℚ) / 2 ^ k by
    obtain ⟨-, K, N, -, hrep, -⟩ := (lemmaE_fv hv2).mp hv
    exact this K N hrep
  intro K
  induction K with
  | zero =>
    intro N hN
    simp only [pow_zero, div_one] at hN
    have h : (N : ℚ) = 1 := by
      have hn0 : (0 : ℚ) < N := by linarith
      have hn : 1 ≤ N := by exact_mod_cast hn0
      have : (1 : ℚ) ≤ N := by exact_mod_cast hn
      linarith
    exact ⟨0, 1, by decide, by simpa [h] using hN⟩
  | succ K ih =>
    intro N hN
    rcases Nat.mod_two_eq_zero_or_one N with he | ho
    · have h : N = 2 * (N / 2) := by omega
      apply ih (N / 2)
      rw [hN, pow_succ]
      conv_lhs => arg 1; rw [h]
      push_cast
      ring
    · exact ⟨K + 1, N, ho, hN⟩

/-- Below 2, subtract a bit smaller than the deficit and restore the height bit. -/
theorem digit_transfer {v : ℚ} (hv : IsFusible v) (hv1 : 1 ≤ v) (hv2 : v < 2)
    {J : ℕ} (hJ : J < hmax v) (hbit : 1 / 2 ^ J < 2 - v) :
    IsFusible (v - 1 / 2 ^ J + 1 / 2 ^ hmax v) := by
  obtain ⟨K, N, hodd, hrep⟩ := odd_deficit hv hv1 hv2
  set A := hmax v
  have hK : K ≤ A := by
    by_cases hN : N = 1
    · have he : v = 2 - 1 / 2 ^ K := by rw [hN] at hrep; push_cast at hrep; linarith
      have hh : A = 2 * K + 2 := by rw [show A = hmax v from rfl, he, lemmaH_pow]
      omega
    · have hh := lemmaH hv K N hodd (by omega) hrep
      have hg := fa_good hv hv2 K N (by omega) hrep
      unfold fv at hg
      omega
  set k := A - K with hk
  set T := 2 ^ k * N with hT
  have ht : 2 - v = (T : ℚ) / 2 ^ A := by
    rw [hT, hrep, show A = K + k by omega, pow_add]
    push_cast; field_simp
  have hT0 : 0 < T := Nat.mul_pos (by positivity) (by omega)
  have hfv : fv (T - 1) = A + 1 := by
    by_cases hN : N = 1
    · have he : v = 2 - 1 / 2 ^ K := by rw [hN] at hrep; push_cast at hrep; linarith
      have hh : A = 2 * K + 2 := by rw [show A = hmax v from rfl, he, lemmaH_pow]
      have ks : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 0 < 2 ^ (k - 1) := by positivity
      rw [hT, hN, mul_one, fv, pc_pow_sub_one, log_eq (k - 1) _ (by omega) (by omega)]
      omega
    · have h3 : 3 ≤ N := by omega
      have hh := lemmaH hv K N hodd h3 hrep
      have hl0 : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
      have hpow := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
      have heven : 2 ^ Nat.log 2 N % 2 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 N = j + 1 := ⟨Nat.log 2 N - 1, by omega⟩
        rw [hj, pow_succ]; omega
      have hp : 2 ^ Nat.log 2 N ≤ N - 1 := by omega
      have he : T - 1 = 2 ^ k * (N - 1) + (2 ^ k - 1) := by
        have hle := Nat.mul_le_mul_left (2 ^ k) (show 1 ≤ N by omega)
        rw [mul_one] at hle
        have e1 := Nat.sub_add_cancel hle
        have e2 := Nat.sub_add_cancel (show 1 ≤ 2 ^ k from Nat.one_le_two_pow)
        rw [hT, Nat.mul_sub_one]; omega
      have hpk : 0 < 2 ^ k := by positivity
      have hlo : 2 ^ (k + Nat.log 2 N) ≤ T - 1 := by
        rw [pow_add, he]
        exact (Nat.mul_le_mul_left _ hp).trans (Nat.le_add_right ..)
      have hhi : T - 1 < 2 * 2 ^ (k + Nat.log 2 N) := calc
        T - 1 ≤ T := Nat.sub_le _ _
        _ < 2 ^ k * 2 ^ (Nat.log 2 N + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (b := 2) (by decide) N) hpk
        _ = _ := by rw [pow_add, pow_succ]; ring
      unfold fv
      rw [log_eq _ _ hlo hhi, he, pc_split _ _ _ (by omega), pc_pow_sub_one]
      have := pc_odd_pred hodd
      omega
  set d := A - J with hd
  have hscale : (1 : ℚ) / 2 ^ J = (2 ^ d : ℕ) / 2 ^ A := by
    rw [show A = J + d by omega, pow_add]
    push_cast; field_simp
  have hP : 2 ^ d ≤ T - 1 := by
    rw [hscale, ht] at hbit
    have h := (div_lt_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ A by positivity)).mp hbit
    have h' : 2 ^ d < T := by exact_mod_cast h
    omega
  have hf := fv_add_bit d (T - 1) hP
  rw [hfv] at hf
  have hdpos : 0 < 1 / (2 : ℚ) ^ A := by positivity
  have hdiff := pw_lt hJ
  have hj1 : 1 / (2 : ℚ) ^ J ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  apply (lemmaE_fv (by linarith : v - 1 / 2 ^ J + 1 / 2 ^ hmax v < 2)).mpr
  refine ⟨by linarith, A, T - 1 + 2 ^ d, by positivity, ?_, hf⟩
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ T)]
  push_cast
  change 2 - (v - 1 / 2 ^ J + 1 / 2 ^ A) = ((T : ℚ) - 1 + 2 ^ d) / 2 ^ A
  rw [hscale, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination ht

private theorem run_point_succ {y w : ℚ} (hy : IsFusible y) (hw : IsFusible w)
    (h1 : y < w) (h2 : w < y + 2 * gapOf y) : IsSucc w := by
  rw [two_gap] at h2
  obtain ⟨j, hj, -⟩ := run_char hy hw h1.le h2
  cases j with
  | zero => simp at hj; linarith
  | succ j =>
    rw [run_step] at hj
    refine ⟨_, (sj_fus hy j).1, ?_⟩
    rw [gapOf, (sj_fus hy j).2]
    exact hj

/-- Exact canonical children and the bound on how far the large child lies below its parent. -/
private theorem canonical {u w : ℚ} (hIH : IH u) (hw : IsFusible w) (hwu : w < u) (hw1 : 1 ≤ w) :
    ∃ y C t : ℚ, IsBase w y ∧ IsFusible C ∧ IsFusible t ∧
      y ≤ C ∧ C < y + 2 * gapOf y ∧ y + 1 - gapOf y ≤ t ∧
      C ≤ t ∧ |C - t| < 1 ∧ w = (C + t + 1) / 2 ∧ hmax w = hmax t + 1 ∧ w - t ≤ gapOf y := by
  obtain ⟨y, hy, hyw, hmaxy⟩ := exists_pred (t := w - 1) (by linarith)
  have hyB : IsBase w y := ⟨hy, hyw, hmaxy⟩
  obtain ⟨p, hp⟩ := cell_iv hyB
  obtain ⟨ht, hh⟩ := cell_exact hIH hw hwu hp
  obtain ⟨C, D, hC, hD, hCF, -, hD0, hDg, hg, -, hCe, hDe, hlo, hhi⟩ := iv_facts hp
  let t := partner y (y + gapOf y) w p
  have ht' : t = 2 * w - 1 - C := by unfold t partner; rw [hC]; ring
  have e : y + gapOf y - y = gapOf y := by ring
  rw [e] at hDg hg hCe
  have htlo : y + 1 - D ≤ t := by rw [ht']; linarith
  have hthi : t < y + 1 := by rw [ht']; linarith
  exact ⟨y, C, t, hyB, hCF, ht, by linarith, by linarith, by linarith, by linarith,
    by rw [abs_lt]; constructor <;> linarith, by linarith, hh, by linarith⟩

/-- A child of `b < 3` cannot occupy the top grid point below 3. -/
private theorem child_below_three {t : ℚ} (ht : IsFusible t) (ht3 : t < 3) (q : ℕ)
    (hh : hmax t = q) : t ≤ 3 - 2 * (1 / 2 ^ q) := by
  have h3 : Grid (3 : ℚ) q := gUp ⟨3, by norm_num⟩ (Nat.zero_le q)
  have hgrid := gridF ht hh.le
  have hstep := gStep hgrid h3 ht3
  have htne : t ≠ 3 - 1 / 2 ^ q := by
    intro e
    have hF : IsFusible (2 - 1 / 2 ^ q : ℚ) := by
      have h := e_sup q 1 (by decide) Nat.one_le_two_pow (by rw [fv_one]; omega)
      simpa using h
    have h := le_hmax (fusH_add_one (fusH_hmax hF))
    rw [lemmaH_pow, show (2 - 1 / 2 ^ q : ℚ) + 1 = 3 - 1 / 2 ^ q by ring, ← e, hh] at h
    omega
  have h := gStep hgrid (gSub h3 (gPow q q le_rfl)) (show t < 3 - 1 / 2 ^ q by exact lt_of_le_of_ne (by linarith) htne)
  linarith

/-- The endpoint partner is also a limit at a positive base. -/
private theorem endpoint_not_succ {x : ℚ} (hx : IsFusible x) (hx0 : 0 < x) (k : ℕ)
    (hk : hmax x ≤ k) : ¬ IsSucc (x + 1 - 1 / 2 ^ k) := by
  rintro ⟨p, hp, he⟩
  have hrh : hmax (x + 1 - 1 / 2 ^ k) = hmax p + 1 := by rw [he]; exact hmax_succ hp
  have hp0 := hmax_pos hx hx0
  have hwin := le_hmax (fusH_window (fusH_hmax hx) k)
  have hG := gSub (gAdd (gridF hx (show hmax x ≤ hmax p by omega)) (gOne _)) (gPow k _ (by omega))
  have hd := gSub hG (gridF hp le_rfl)
  rw [he, show p + gapOf p - p = 1 / 2 ^ (hmax p + 1) by unfold gapOf; ring] at hd
  exact not_grid_half _ hd

/-- A counterexample with base at most 2 gives a taller upper child of the same fusion. -/
theorem high_lower_le {x r a b : ℚ} {n : ℕ} (hs : High x n r a b)
    (hx2 : x ≤ 2) (hIH : IH (uOf x n r)) (hU : Upper (uOf x n r) r) : hmax a ≤ hmax r := by
  let u := uOf x n r
  change Upper u r at hU
  let z := x + 2 * gapOf x
  let H : ℚ := 1 / 2 ^ (hmax x + n)
  let c := z - H
  have hH : 0 < H := by dsimp [H]; positivity
  have hg := gapOf_pos x
  have hsum : a + b = c + r := hs.hsum
  have hza : z ≤ a := hs.hza
  have hbw : b ≤ r - H := hs.hbw
  have hu : u = (c + r + 1) / 2 := rfl
  have hcr : r - c < 1 := by
    have hHe : H ≤ gapOf x := div_pow_le (by norm_num) (by have := hs.hn; omega)
    dsimp [c, z]; linarith [hs.hrhi]
  have hrU : r < u := by rw [hu]; linarith
  have hbU : b < u := by linarith
  have haU : a < u := hs.hab.trans_lt hbU
  have hb3 : b < 3 := by linarith [hs.hrhi]
  have hx0 : 0 < x := by
    rcases hs.hx.nonneg.lt_or_eq with h | h
    · exact h
    · have hz : z = 1 := by dsimp [z]; rw [← h, two_gap, hmax_zero]; norm_num
      linarith [hs.hrhi, hs.hab]
  have hrlim : ¬ IsSucc r := by
    rcases hs.hrlim with h | h
    · exact h
    · rw [h]; exact endpoint_not_succ hs.hx hx0 _ (by omega)
  obtain ⟨hzF, hz0, hzn⟩ := runlim_ns hs.hx
  have ha1 : 1 ≤ a := (R2.limit_ge_one hzF hz0 hzn).trans hza
  have hab : |a - b| < 1 := by rw [abs_lt]; constructor <;> linarith [hs.hab]
  have hBu := hU a b hs.ha hs.hb hs.hab hab (by rw [hu, hsum])
  by_contra hnot
  have hAB : hmax b < hmax a := by omega
  set A := hmax a
  set B := hmax b
  set lam : ℚ := 1 / 2 ^ B
  set Δ : ℚ := lam - 1 / 2 ^ A
  have hΔ : 0 < Δ := sub_pos.mpr (pw_lt hAB)
  have hLam : 0 < lam := by dsimp [lam]; positivity
  have hΔLam : Δ < lam := by
    dsimp [Δ]
    have : (0 : ℚ) < 1 / 2 ^ A := by positivity
    linarith
  have hB : 1 ≤ B := hmax_pos hs.hb (by linarith [hs.hab])
  have hLamhalf : lam ≤ 1 / 2 := inv_pow_le_half hB
  have rq : b + lam ≤ r := by
    by_contra h
    have hrb : r < b + 2 * gapOf b := by rw [two_gap]; exact lt_of_not_ge h
    exact hrlim (run_point_succ hs.hb hs.hr (by linarith) hrb)
  have hreflect : IsFusible (a - Δ) → False := by
    intro ha'
    obtain ⟨hb', hh⟩ := sj_fus hs.hb (A - B)
    have he : sj b (A - B) = b + Δ := by
      rw [sj_eq, show hmax b = B from rfl, ← pw_add, show B + (A - B) = A by omega]
      dsimp [Δ, lam]; ring
    rw [he] at hb' hh
    have hval : |a - Δ - (b + Δ)| < 1 := by
      have : c < a - Δ := by linarith
      rw [abs_lt]; constructor <;> linarith [hs.hab]
    have := hU _ _ ha' hb' (by linarith [hs.hab]) hval (by rw [hu]; linarith)
    omega
  obtain ⟨ya, Ca, ta, hya, hCa, hta, -, -, htal, hCat, hCaT, hae, hAh, hlag⟩ :=
    canonical hIH hs.ha haU ha1
  obtain ⟨yb, Cb, tb, hyb, hCb, htb, hybC, hybC', -, hCbt, hCbT, hbe, hBh, -⟩ :=
    canonical hIH hs.hb hbU (ha1.trans hs.hab)
  have hCbz : Cb < z := by
    by_contra h
    exact hzn (run_point_succ hyb.1 hzF (by have := hyb.2.1; linarith [hs.hrhi])
      ((le_of_not_gt h).trans_lt hybC'))
  have habC : |Ca - Cb| < 1 := by
    have := fuse_gt_left hCaT
    have := fuse_gt_right hCbT
    have := fuse_gt_left hCbT
    rw [abs_lt] at hCaT hCbT ⊢
    constructor <;> linarith [hs.hab]
  have htb3 : tb < 3 := by have := fuse_gt_right hCbT; linarith
  have htbcap : tb ≤ 3 - 4 * lam := by
    have h := child_below_three htb htb3 (hmax tb) rfl
    have hh : 1 / (2 : ℚ) ^ hmax tb = 2 * lam := by
      dsimp [lam, B]; rw [hBh, pow_succ]; field_simp
    linarith
  by_cases hmed : tb - ta < 1
  · have habt : |ta - tb| < 1 := by
      have := fuse_gt_right hCaT
      have := fuse_gt_left hCbT
      rw [abs_lt] at hCbT ⊢
      constructor <;> linarith [hs.hab]
    let a' := (Ca + Cb + 1) / 2
    let b' := (ta + tb + 1) / 2
    have ha' : IsFusible a' := IsFusible.fuse _ _ hCa hCb habC
    obtain ⟨hb', hh, -⟩ := fuse_lb hta htb habt (show b' = _ from rfl)
    have horder : a' ≤ b' := by dsimp [a', b']; linarith
    have hvalid : |a' - b'| < 1 := by
      rw [abs_lt] at hCaT hCbT ⊢
      dsimp [a', b']; constructor <;> linarith
    have := hU a' b' ha' hb' horder hvalid (by dsimp [a', b']; rw [hu]; linarith)
    omega
  have hta2 : ta < 2 := by linarith
  rcases lt_or_ge a 2 with ha2 | ha2
  · apply hreflect
    have hbit : lam < 2 - a := by
      by_contra hn
      have hyL : 1 - lam ≤ ya := hya.2.2 _ one_sub (by linarith)
      have hya1 : ya < 1 := by have := hya.2.1; linarith
      have hym : ya + gapOf ya ≤ 1 := by
        by_contra hn'
        exact (succ_eq hya.1).2 1 one_fus ⟨hya1, lt_of_not_ge hn'⟩
      linarith
    convert digit_transfer hs.ha ha1 ha2 hAB hbit using 1
    dsimp [Δ, lam, A]; ring
  · have hya1 : 1 ≤ ya := hya.2.2 1 one_fus (by linarith)
    have hgy : gapOf ya ≤ 1 / 2 := inv_pow_le_half (by omega)
    have ht1 : 1 ≤ ta := by linarith
    have hJ : B - 1 < hmax ta := by omega
    have hp : 1 / (2 : ℚ) ^ (B - 1) = 2 * lam := pw_pred hB
    have hbit : 1 / (2 : ℚ) ^ (B - 1) < 2 - ta := by rw [hp]; linarith
    have ht' := digit_transfer hta ht1 hta2 hJ hbit
    have hp' : 1 / (2 : ℚ) ^ hmax ta = 2 * (1 / 2 ^ A) := by
      dsimp [A]; rw [hAh, pow_succ]; field_simp
    rw [hp, hp', show ta - 2 * lam + 2 * (1 / 2 ^ A) = ta - 2 * Δ by dsimp [Δ]; ring] at ht'
    apply hreflect
    have hvalid : |Ca - (ta - 2 * Δ)| < 1 := by
      rw [abs_lt] at hCaT ⊢
      constructor <;> linarith
    have h := IsFusible.fuse _ _ hCa ht' hvalid
    rwa [show (Ca + (ta - 2 * Δ) + 1) / 2 = a - Δ by linarith] at h

/-- Every HIGH split at a base at most 2, including successor partners. -/
theorem high_split_lower_le {x r a b : ℚ} {n : ℕ} (hs : Setting x n r) (hx2 : x ≤ 2)
    (hIH : IH (uOf x n r)) (hU : Upper (uOf x n r) r)
    (ha : IsFusible a) (hb : IsFusible b) (hab : a ≤ b) (hf : |a - b| < 1)
    (hsum : a + b = sj x n + r) (hza : x + 2 * gapOf x ≤ a) : hmax a ≤ hmax r := by
  by_cases h : ¬ IsSucc r ∨ r = x + 1 - 1 / 2 ^ (hmax x + n)
  · rw [sj_c] at hsum
    exact high_lower_le ⟨hs.hx, hs.hn, hs.hr, hs.hrlo, hs.hrhi, h, ha, hb,
      hsum, hza, hab, by linarith⟩ hx2 hIH hU
  · push Not at h
    exact (succ_r_bound hs hIH h.1 h.2 ha hb hf hsum).1

end FusibleNumber.GapARange
