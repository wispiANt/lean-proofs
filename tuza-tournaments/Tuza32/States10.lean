module

public import Tuza32.MarginStates
public import Tuza32.DesignSpec

@[expose] public section

/-!
# Tuza 32, Lemma D for `n ≡ 10 (mod 12)`: the states on the filled design `F(n)`

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), the family `F(n)`
and its weights (tuza32-w6-opus-general/RESULT.md §1-2, `symb.py`; tuza32-w7-sol-read/REVIEW.md), the type
counts (tuza32-w11-opus-lower/RESULT.md §2; tuza32-w12-sol-read/REVIEW.md).

The design is lean11's `FSpec n B` with `n = 12t + 22`: label `0` is the anchor `x`, label `1` is `u`, the
labels `2..9` are the four pairs of the star (pair `i` is `{2+2i, 3+2i}`), and the labels `10..n-1` are the
`d = 3t + 3` dipoles: dipole `j` has the pairs `{10+4j, 11+4j}` and `{12+4j, 13+4j}`.

A state is a set `SO` of star pairs sent to the out-side `O`, a set `Z` of dipoles sent wholly to `O`, and
for every other dipole the pair `o j` sent to `O`. Two families of states are used (the minimum-cost states
of `symb.py` for residue 10):
* `κ ≥ 3` (stable): `SO = {1,2,3}` and `|Z| = κ - 3`;
* `κ = 2` (and `a` odd): `SO ∈ {{0,1},{0,2},{1,3},{2,3}}` and `Z = ∅`.

`tri_sum`: the state sum of `ψ(#labels of a design triangle on O)` depends only on the triangle's type
(lean11's `ttype`); `total_sum` regroups the design by its type counts (`FSpec.counts`).
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C10

open Tuza32 Tuza32.Spec Tuza32.Margin Tuza32.Designs

/-! ## Labels and sides -/

/-- Dipole index of a label `v ≥ 10`. -/
def dj (v : ℕ) : ℕ := (v - 10) / 4
/-- Which pair of its dipole a label `v ≥ 10` is in (`true`: the second pair). -/
def dr (v : ℕ) : Bool := decide ((v - 10) / 2 % 2 = 1)

variable {d : ℕ}

def inZ (Z : Finset (Fin d)) (j : ℕ) : Bool := if h : j < d then decide ((⟨j, h⟩ : Fin d) ∈ Z) else false
def oN (o : Fin d → Bool) (j : ℕ) : Bool := if h : j < d then o ⟨j, h⟩ else false

/-- Side of a dipole label (`true` = out-side `O`). -/
def dside (Z : Finset (Fin d)) (o : Fin d → Bool) (v : ℕ) : Bool := inZ Z (dj v) || (oN o (dj v) == dr v)

/-- Side of a label `v ≠ 0` (`true` = out-side `O`). -/
def side (uO : Bool) (SO : Finset ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : ℕ) : Bool :=
  if v = 1 then uO else if v < 10 then decide (pidx v ∈ SO) else dside Z o v

/-- Class of a label: `0` the anchor, `1` out-side, `2` in-side. -/
def lab {n : ℕ} (uO : Bool) (SO : Finset ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : Fin n) : Fin 3 :=
  if v.val = 0 then 0 else if side uO SO Z o v.val then 1 else 2

lemma inZ_of {Z : Finset (Fin d)} {j : ℕ} (h : j < d) : inZ Z j = decide ((⟨j, h⟩ : Fin d) ∈ Z) := by
  simp [inZ, h]

lemma oN_of {o : Fin d → Bool} {j : ℕ} (h : j < d) : oN o j = o ⟨j, h⟩ := by
  simp [oN, h]

lemma ite_toNat (p : Bool) : (if p = true then 1 else 0) = p.toNat := by cases p <;> rfl

/-! ## Dipole shapes and their weights -/

abbrev X6 := (Bool × Bool × Bool) × (Bool × Bool × Bool)

/-- Number of the three dipoles in `Z`. -/
def zs (x : X6) : ℕ := x.1.1.toNat + x.1.2.1.toNat + x.1.2.2.toNat

/-- Out-side count of the dipole labels of a triangle of shape `(c, q)` (`c` labels on `q` dipoles),
in canonical position: `z` = in `Z`, `b` = orientation bit compared with the pair. -/
def cntShape : ℕ → ℕ → X6 → ℕ
  | 1, 1, ((z₁, _, _), (b₁, _, _)) => (z₁ || b₁).toNat
  | 2, 2, ((z₁, z₂, _), (b₁, b₂, _)) => (z₁ || b₁).toNat + (z₂ || b₂).toNat
  | 2, 1, ((z₁, _, _), (b₁, _, _)) => (z₁ || !b₁).toNat + (z₁ || b₁).toNat
  | 3, 3, ((z₁, z₂, z₃), (b₁, b₂, b₃)) => (z₁ || b₁).toNat + (z₂ || b₂).toNat + (z₃ || b₃).toNat
  | 3, 2, ((z₁, z₂, _), (b₁, b₂, _)) => (z₁ || !b₁).toNat + (z₁ || b₁).toNat + (z₂ || b₂).toNat
  | _, _, _ => 0

/-- Probability that a triangle of dipole shape `(c, q)` has `i` dipole labels on `O`. -/
def wdip (c q : ℕ) (d κ : ℚ) (i : ℕ) : ℚ :=
  ∑ x : X6, F3 d κ (zs x) / (8 * D3 d) * (if cntShape c q x = i then 1 else 0)

/-- `sum_states3` with the hypergeometric counts substituted. -/
theorem master (hd : 3 ≤ d) {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (κ : ℕ) (G : X6 → ℚ) :
    ∑ s ∈ St d κ, G ((decide (j₁ ∈ s.1), decide (j₂ ∈ s.1), decide (j₃ ∈ s.1)), (s.2 j₁, s.2 j₂, s.2 j₃)) =
      ((St d κ).card : ℚ) * ∑ x : X6, F3 d κ (zs x) / (8 * D3 d) * G x := by
  have h := sum_states3 h12 h13 h23 κ (fun z₁ z₂ z₃ b₁ b₂ b₃ => G ((z₁, z₂, z₃), (b₁, b₂, b₃)))
  beta_reduce at h
  rw [h, card_St]
  push_cast
  have hc : ∀ c, c ≤ 3 → (cZ d κ 3 c : ℚ) = d.choose κ * F3 d κ c / D3 d := fun c hc => by
    have hD : (D3 d : ℚ) ≠ 0 := by
      unfold D3
      have : (3 : ℚ) ≤ d := by exact_mod_cast hd
      apply mul_ne_zero (mul_ne_zero _ _) <;> linarith
    rw [eq_div_iff hD]; exact cZ3_spec d κ c hd hc
  rw [pow_split d 3 hd]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, zs, Bool.toNat_true, Bool.toNat_false,
    Nat.reduceAdd, hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num)]
  push_cast
  ring

/-- Flip the orientation bits: the weights do not see them. -/
def flip (r₁ r₂ r₃ : Bool) : X6 ≃ X6 where
  toFun x := (x.1, (x.2.1 == r₁, x.2.2.1 == r₂, x.2.2.2 == r₃))
  invFun x := (x.1, (x.2.1 == r₁, x.2.2.1 == r₂, x.2.2.2 == r₃))
  left_inv x := by
    obtain ⟨z, b₁, b₂, b₃⟩ := x
    cases r₁ <;> cases r₂ <;> cases r₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  right_inv x := by
    obtain ⟨z, b₁, b₂, b₃⟩ := x
    cases r₁ <;> cases r₂ <;> cases r₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

theorem finish (c q : ℕ) (hc : ∀ x, cntShape c q x < 4) (r₁ r₂ r₃ : Bool) (dq κ : ℚ) (ψ : ℕ → ℚ) :
    ∑ x : X6, F3 dq κ (zs x) / (8 * D3 dq) * ψ (cntShape c q (flip r₁ r₂ r₃ x)) =
      ∑ i ∈ range 4, wdip c q dq κ i * ψ i := by
  rw [Fintype.sum_equiv (flip r₁ r₂ r₃)
    (fun x => F3 dq κ (zs x) / (8 * D3 dq) * ψ (cntShape c q (flip r₁ r₂ r₃ x)))
    (fun y => F3 dq κ (zs y) / (8 * D3 dq) * ψ (cntShape c q y)) (fun x => rfl)]
  simp only [wdip, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq (range 4) (cntShape c q x) ψ, if_pos (mem_range.2 (hc x))]

/-! ## The dipole part of a triangle -/

section Dip

variable {n : ℕ}

lemma dj_lt (hn : n = 4 * d + 10) (hd : 3 ≤ d) (v : Fin n) : dj v.val < d := by
  have := v.isLt; unfold dj; omega

/-- The dipole of a label. -/
def J (hn : n = 4 * d + 10) (hd : 3 ≤ d) (v : Fin n) : Fin d := ⟨dj v.val, dj_lt hn hd v⟩

lemma dside_eq (hn : n = 4 * d + 10) (hd : 3 ≤ d) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : Fin n) :
    dside Z o v.val = (decide (J hn hd v ∈ Z) || (o (J hn hd v) == dr v.val)) := by
  rw [dside, inZ_of (dj_lt hn hd v), oN_of (dj_lt hn hd v)]; rfl

lemma bool_other_t {a b : Bool} (h : a ≠ b) (ha : a = false) : b = true := by
  cases a <;> cases b <;> simp_all
lemma bool_other_f {a b : Bool} (h : a ≠ b) (ha : a = true) : b = false := by
  cases a <;> cases b <;> simp_all
lemma bool_three {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma exists_pad (hd : 3 ≤ d) (j₁ j₂ : Fin d) : ∃ j, j ≠ j₁ ∧ j ≠ j₂ := by
  have h : (univ \ {j₁, j₂} : Finset (Fin d)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_two (a := j₁) (b := j₂); omega
  obtain ⟨j, hj⟩ := h
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hj
  exact ⟨j, hj.1, hj.2⟩

lemma card_filter_one {α : Type*} [DecidableEq α] (a : α) (p : α → Prop) [DecidablePred p] :
    (({a} : Finset α).filter p).card = if p a then 1 else 0 := by
  rw [filter_singleton]; split_ifs <;> simp

lemma card_filter_two {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (p : α → Prop) [DecidablePred p] :
    (({a, b} : Finset α).filter p).card = (if p a then 1 else 0) + (if p b then 1 else 0) := by
  rw [card_filter, sum_pair hab]

variable (hn : n = 4 * d + 10) (hd : 3 ≤ d)
include hn hd

theorem dip0 (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ (((∅ : Finset (Fin n)).filter fun v => dside s.1 s.2 v.val = true).card) =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip 0 0 d κ i * ψ i := by
  obtain ⟨j₂, h1, -⟩ := exists_pad hd ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨j₃, h2, h3⟩ := exists_pad hd ⟨0, by omega⟩ j₂
  have m := master hd (Ne.symm h1) (Ne.symm h2) (Ne.symm h3) κ
    (fun x => ψ (cntShape 0 0 (flip false false false x)))
  beta_reduce at m
  rw [← finish 0 0 (by decide) false false false, ← m]
  refine sum_congr rfl fun s _ => ?_
  rw [filter_empty, card_empty]
  rfl

theorem dip1 (v : Fin n) (h10 : 10 ≤ v.val) (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ (({v} : Finset (Fin n)).filter fun v => dside s.1 s.2 v.val = true).card =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip 1 1 d κ i * ψ i := by
  obtain ⟨j₂, h1, -⟩ := exists_pad hd (J hn hd v) (J hn hd v)
  obtain ⟨j₃, h2, h3⟩ := exists_pad hd (J hn hd v) j₂
  have m := master hd (Ne.symm h1) (Ne.symm h2) (Ne.symm h3) κ
    (fun x => ψ (cntShape 1 1 (flip (dr v.val) false false x)))
  beta_reduce at m
  rw [← finish 1 1 (by decide) (dr v.val) false false, ← m]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [card_filter_one, dside_eq hn hd, ite_toNat]
  rfl

theorem dip2a (v w : Fin n) (hvw : J hn hd v ≠ J hn hd w) (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ (({v, w} : Finset (Fin n)).filter fun v => dside s.1 s.2 v.val = true).card =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip 2 2 d κ i * ψ i := by
  have hne : v ≠ w := by rintro rfl; exact hvw rfl
  obtain ⟨j₃, h2, h3⟩ := exists_pad hd (J hn hd v) (J hn hd w)
  have m := master hd hvw (Ne.symm h2) (Ne.symm h3) κ
    (fun x => ψ (cntShape 2 2 (flip (dr v.val) (dr w.val) false x)))
  beta_reduce at m
  rw [← finish 2 2 (by decide) (dr v.val) (dr w.val) false, ← m]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [card_filter_two hne, dside_eq hn hd, dside_eq hn hd, ite_toNat, ite_toNat]
  rfl

theorem dip2b (v w : Fin n) (hvw : J hn hd v = J hn hd w) (hv : dr v.val = false) (hw : dr w.val = true)
    (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ (({v, w} : Finset (Fin n)).filter fun v => dside s.1 s.2 v.val = true).card =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip 2 1 d κ i * ψ i := by
  have hne : v ≠ w := by rintro rfl; rw [hv] at hw; exact absurd hw (by decide)
  obtain ⟨j₂, h1, -⟩ := exists_pad hd (J hn hd v) (J hn hd v)
  obtain ⟨j₃, h2, h3⟩ := exists_pad hd (J hn hd v) j₂
  have m := master hd (Ne.symm h1) (Ne.symm h2) (Ne.symm h3) κ
    (fun x => ψ (cntShape 2 1 (flip true false false x)))
  beta_reduce at m
  rw [← finish 2 1 (by decide) true false false, ← m]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [card_filter_two hne, dside_eq hn hd, dside_eq hn hd, ite_toNat, ite_toNat, ← hvw, hv, hw]
  generalize decide (J hn hd v ∈ s.1) = z
  generalize s.2 (J hn hd v) = b
  cases z <;> cases b <;> rfl

theorem dip3a (u v w : Fin n) (huv : J hn hd u ≠ J hn hd v) (huw : J hn hd u ≠ J hn hd w) (hvw : J hn hd v ≠ J hn hd w)
    (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ (({u, v, w} : Finset (Fin n)).filter fun v => dside s.1 s.2 v.val = true).card =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip 3 3 d κ i * ψ i := by
  have q1 : u ≠ v := by rintro rfl; exact huv rfl
  have q2 : u ≠ w := by rintro rfl; exact huw rfl
  have q3 : v ≠ w := by rintro rfl; exact hvw rfl
  have m := master hd huv huw hvw κ
    (fun x => ψ (cntShape 3 3 (flip (dr u.val) (dr v.val) (dr w.val) x)))
  beta_reduce at m
  rw [← finish 3 3 (by decide) (dr u.val) (dr v.val) (dr w.val), ← m]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [card_filter_three q1 q2 q3, dside_eq hn hd, dside_eq hn hd, dside_eq hn hd, ite_toNat, ite_toNat, ite_toNat]
  rfl

theorem dip3b (u v w : Fin n) (huv : J hn hd u = J hn hd v) (hu : dr u.val = false) (hv : dr v.val = true)
    (huw : J hn hd u ≠ J hn hd w) (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ (({u, v, w} : Finset (Fin n)).filter fun v => dside s.1 s.2 v.val = true).card =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip 3 2 d κ i * ψ i := by
  have q1 : u ≠ v := by rintro rfl; rw [hu] at hv; exact absurd hv (by decide)
  have q2 : u ≠ w := by rintro rfl; exact huw rfl
  have q3 : v ≠ w := by rintro rfl; exact huw huv
  obtain ⟨j₃, h2, h3⟩ := exists_pad hd (J hn hd u) (J hn hd w)
  have m := master hd huw (Ne.symm h2) (Ne.symm h3) κ
    (fun x => ψ (cntShape 3 2 (flip true (dr w.val) false x)))
  beta_reduce at m
  rw [← finish 3 2 (by decide) true (dr w.val) false, ← m]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [card_filter_three q1 q2 q3, dside_eq hn hd, dside_eq hn hd, dside_eq hn hd, ite_toNat, ite_toNat, ite_toNat,
    ← huv, hu, hv]
  generalize decide (J hn hd u ∈ s.1) = z
  generalize s.2 (J hn hd u) = b
  cases z <;> cases b <;> rfl

/-- **The dipole part.** For a set of at most three dipole labels on different pairs, the state sum
depends only on its number of labels and of dipoles. -/
theorem dip_sum (bD : Finset (Fin n)) (h10 : ∀ v ∈ bD, 10 ≤ v.val)
    (hinj : ∀ v ∈ bD, ∀ w ∈ bD, v ≠ w → pidx v.val ≠ pidx w.val) (hc : bD.card ≤ 3) (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St d κ, ψ ((bD.filter fun v => dside s.1 s.2 v.val = true).card) =
      ((St d κ).card : ℚ) * ∑ i ∈ range 4, wdip bD.card (bD.image fun v => dj v.val).card d κ i * ψ i := by
  have hJ : ∀ v w : Fin n, J hn hd v = J hn hd w ↔ dj v.val = dj w.val := fun v w => by
    simp only [J, Fin.mk.injEq]
  -- two labels of one dipole on different pairs are on different pairs of it
  have hdr : ∀ v ∈ bD, ∀ w ∈ bD, v ≠ w → dj v.val = dj w.val → dr v.val ≠ dr w.val := by
    intro v hv w hw hvw hj hr
    have h1 := h10 v hv
    have h2 := h10 w hw
    apply hinj v hv w hw hvw
    simp only [dr, decide_eq_decide] at hr
    unfold dj at hj; unfold pidx
    have key : (v.val - 10) / 2 % 2 = (w.val - 10) / 2 % 2 := by
      by_cases a : (v.val - 10) / 2 % 2 = 1
      · have b := hr.1 a; omega
      · have b : ¬ (w.val - 10) / 2 % 2 = 1 := fun b => a (hr.2 b)
        omega
    omega
  interval_cases hcard : bD.card
  · rw [card_eq_zero] at hcard; subst hcard
    rw [image_empty, card_empty]; exact dip0 hn hd κ ψ
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hcard
    rw [image_singleton, card_singleton]; exact dip1 hn hd v (h10 v (mem_singleton_self v)) κ ψ
  · obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 hcard
    have hv := h10 v (by simp)
    have hw := h10 w (by simp)
    rw [image_insert, image_singleton]
    by_cases hj : dj v.val = dj w.val
    · rw [hj, insert_eq_self.2 (mem_singleton_self _), card_singleton]
      have hr := hdr v (by simp) w (by simp) hvw hj
      cases hrv : dr v.val
      · have hrw : dr w.val = true := bool_other_t hr hrv
        exact dip2b hn hd v w ((hJ v w).2 hj) hrv hrw κ ψ
      · have hrw : dr w.val = false := bool_other_f hr hrv
        rw [pair_comm]
        exact dip2b hn hd w v ((hJ w v).2 hj.symm) hrw hrv κ ψ
    · rw [card_pair hj]
      exact dip2a hn hd v w (fun h => hj ((hJ v w).1 h)) κ ψ
  · obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.1 hcard
    have mu : u ∈ ({u, v, w} : Finset (Fin n)) := by simp
    have mv : v ∈ ({u, v, w} : Finset (Fin n)) := by simp
    have mw : w ∈ ({u, v, w} : Finset (Fin n)) := by simp
    -- not all three on one dipole
    have hnot3 : ¬ (dj u.val = dj v.val ∧ dj u.val = dj w.val) := by
      rintro ⟨h1, h2⟩
      have a1 := hdr u mu v mv huv h1
      have a2 := hdr u mu w mw huw h2
      have a3 := hdr v mv w mw hvw (h1.symm.trans h2)
      exact bool_three a1 a2 a3
    rw [image_insert, image_insert, image_singleton]
    by_cases h1 : dj u.val = dj v.val
    · have h2 : dj u.val ≠ dj w.val := fun h => hnot3 ⟨h1, h⟩
      rw [h1, insert_eq_of_mem (mem_insert_self _ _), card_pair (by rwa [← h1])]
      have hr := hdr u mu v mv huv h1
      cases hru : dr u.val
      · have hrv : dr v.val = true := bool_other_t hr hru
        exact dip3b hn hd u v w ((hJ u v).2 h1) hru hrv (fun h => h2 ((hJ u w).1 h)) κ ψ
      · have hrv : dr v.val = false := bool_other_f hr hru
        rw [show ({u, v, w} : Finset (Fin n)) = {v, u, w} by ext; simp; tauto]
        exact dip3b hn hd v u w ((hJ v u).2 h1.symm) hrv hru (fun h => h2 (h1.trans ((hJ v w).1 h))) κ ψ
    · by_cases h2 : dj u.val = dj w.val
      · rw [h2, insert_comm (dj w.val) (dj v.val), insert_eq_of_mem (mem_singleton_self _), card_pair (by rw [← h2]; exact Ne.symm h1)]
        have hr := hdr u mu w mw huw h2
        cases hru : dr u.val
        · have hrw : dr w.val = true := bool_other_t hr hru
          rw [show ({u, v, w} : Finset (Fin n)) = {u, w, v} by ext; simp; tauto]
          exact dip3b hn hd u w v ((hJ u w).2 h2) hru hrw (fun h => h1 ((hJ u v).1 h)) κ ψ
        · have hrw : dr w.val = false := bool_other_f hr hru
          rw [show ({u, v, w} : Finset (Fin n)) = {w, u, v} by ext; simp; tauto]
          exact dip3b hn hd w u v ((hJ w u).2 h2.symm) hrw hru (fun h => h1 (h2.trans ((hJ w v).1 h))) κ ψ
      · by_cases h3 : dj v.val = dj w.val
        · rw [h3, insert_eq_of_mem (mem_singleton_self _), card_pair h2]
          have hr := hdr v mv w mw hvw h3
          cases hrv : dr v.val
          · have hrw : dr w.val = true := bool_other_t hr hrv
            rw [show ({u, v, w} : Finset (Fin n)) = {v, w, u} by ext; simp; tauto]
            exact dip3b hn hd v w u ((hJ v w).2 h3) hrv hrw (fun h => h1 ((hJ u v).1 h.symm)) κ ψ
          · have hrw : dr w.val = false := bool_other_f hr hrv
            rw [show ({u, v, w} : Finset (Fin n)) = {w, v, u} by ext; simp; tauto]
            exact dip3b hn hd w v u ((hJ w v).2 h3.symm) hrw hrv (fun h => h2 ((hJ u w).1 h.symm)) κ ψ
        · rw [card_three h1 h2 h3]
          exact dip3a hn hd u v w (fun h => h1 ((hJ u v).1 h)) (fun h => h2 ((hJ u w).1 h))
            (fun h => h3 ((hJ v w).1 h)) κ ψ

end Dip

/-! ## One design triangle -/

/-- The out-side count of the special labels and `u` of a triangle of type `k` in star state `SO`. -/
def Aof (SO : Finset ℕ) (uO : Bool) (k : Key) : ℕ := (k.1.filter (· ∈ SO)).card + (k.2.1 && uO).toNat

/-- The state sum of a triangle of type `k`, averaged over the star states `SSet`. -/
def gK (SSet : Finset (Finset ℕ)) (uO : Bool) (dq κ : ℚ) (ψ : ℕ → ℚ) (k : Key) : ℚ :=
  ∑ SO ∈ SSet, ∑ j ∈ range 4, wdip k.2.2.sum (Multiset.card k.2.2) dq κ j * ψ (Aof SO uO k + j)

lemma nStar_n (t : ℕ) : nStar (12 * t + 22) = 4 := by
  unfold nStar; rw [if_pos (by omega)]

lemma nSpec_n (t : ℕ) : nSpec (12 * t + 22) = 4 := by
  unfold nSpec nTri nPairs; rw [nStar_n, if_neg (by omega)]

lemma cid_n (t : ℕ) {v : ℕ} (hv : 10 ≤ v) : cid (12 * t + 22) v = 2 + dj v := by
  unfold cid; rw [nStar_n, nSpec_n, if_neg (by unfold pidx; omega), if_neg (by unfold pidx; omega)]
  unfold pidx dj; omega

lemma card_val_filter {m : ℕ} (b : Finset (Fin m)) (P : ℕ → Prop) [DecidablePred P] :
    Multiset.card ((b.val.map Fin.val).filter P) = (b.filter fun v => P v.val).card := by
  rw [Multiset.filter_map, Multiset.card_map]; rfl

theorem tri_sum (t : ℕ) {b : Finset (Fin (12 * t + 22))} (hb3 : b.card = 3)
    (hadj : ∀ x ∈ b, ∀ y ∈ b, x ≠ y → Req (12 * t + 22) (min x.val y.val) (max x.val y.val))
    (uO : Bool) (SO : Finset ℕ) (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ s ∈ St (3 * t + 3) κ, ψ ((b.filter fun v => lab uO SO s.1 s.2 v = 1).card) =
      ((St (3 * t + 3) κ).card : ℚ) * ∑ j ∈ range 4, wdip (ttype (12 * t + 22) b).2.2.sum
        (Multiset.card (ttype (12 * t + 22) b).2.2) ((3 * t + 3 : ℕ) : ℚ) κ j *
          ψ (Aof SO uO (ttype (12 * t + 22) b) + j) := by
  have hn : 12 * t + 22 = 4 * (3 * t + 3) + 10 := by omega
  have hd : 3 ≤ 3 * t + 3 := by omega
  -- no anchor in a design triangle
  have h0 : ∀ v ∈ b, v.val ≠ 0 := by
    intro v hv h
    obtain ⟨w, hw, hwv⟩ : ∃ w ∈ b, w ≠ v := by
      by_contra hc; push_neg at hc
      have : b ⊆ {v} := fun w hw => mem_singleton.2 (hc w hw)
      have := card_le_card this; rw [card_singleton] at this; omega
    have := (hadj v hv w hw hwv.symm).1
    have : min v.val w.val = 0 := by rw [h]; simp
    omega
  have F3ne : ((2 : Fin 3) = 1) = False := by decide
  -- split the out-side count into `u`, the star labels and the dipole labels
  set bD := b.filter fun v => 10 ≤ v.val with hbD
  have hsplit : ∀ (Z : Finset (Fin (3 * t + 3))) (o : Fin (3 * t + 3) → Bool),
      (b.filter fun v => lab uO SO Z o v = 1).card =
        Aof SO uO (ttype (12 * t + 22) b) + (bD.filter fun v => dside Z o v.val = true).card := by
    intro Z o
    have e : ∀ v ∈ b, (if lab uO SO Z o v = 1 then 1 else 0 : ℕ) =
        (if v.val = 1 ∧ uO = true then 1 else 0) +
        (if 2 ≤ v.val ∧ v.val < 10 ∧ pidx v.val ∈ SO then 1 else 0) +
        (if 10 ≤ v.val ∧ dside Z o v.val = true then 1 else 0) := by
      intro v hv
      have hv0 := h0 v hv
      by_cases h1 : v.val = 1
      · simp only [lab, side, hv0, h1, if_true, if_false, true_and]
        cases uO <;> simp [F3ne]
      · by_cases h2 : v.val < 10
        · have h2' : 2 ≤ v.val := by omega
          have h3 : ¬ 10 ≤ v.val := by omega
          simp only [lab, side, hv0, h1, h2, h2', h3, if_true, if_false, true_and, false_and, and_false]
          by_cases h4 : pidx v.val ∈ SO <;> simp [h4, F3ne]
        · have h3 : 10 ≤ v.val := by omega
          simp only [lab, side, hv0, h1, h2, h3, if_true, if_false, true_and, false_and, and_false]
          cases dside Z o v.val <;> simp [F3ne]
    rw [card_filter, sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter,
      ← card_filter, hbD, filter_filter]
    have hu : (b.filter fun v => v.val = 1 ∧ uO = true).card =
        (decide (1 ∈ b.val.map Fin.val) && uO).toNat := by
      cases uO
      · simp
      · simp only [and_true, Bool.and_true]
        by_cases h : ∃ v ∈ b, v.val = 1
        · obtain ⟨v, hv, hv1⟩ := h
          have : b.filter (fun w => w.val = 1) = {v} := by
            ext w; simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨-, hw⟩; exact Fin.ext (hw.trans hv1.symm)
            · rintro rfl; exact ⟨hv, hv1⟩
          rw [this, card_singleton]
          have : 1 ∈ b.val.map Fin.val := Multiset.mem_map.2 ⟨v, hv, hv1⟩
          simp [this]
        · push_neg at h
          have : b.filter (fun w => w.val = 1) = ∅ := filter_eq_empty_iff.2 fun w hw => h w hw
          rw [this, card_empty]
          have : 1 ∉ b.val.map Fin.val := by
            rw [Multiset.mem_map]; rintro ⟨v, hv, hv1⟩; exact h v hv hv1
          simp [this]
    have hS : Multiset.card ((((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ pidx v < nSpec (12 * t + 22)).map pidx).filter
        (· ∈ SO)) = (b.filter fun v => 2 ≤ v.val ∧ v.val < 10 ∧ pidx v.val ∈ SO).card := by
      rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_filter, card_val_filter]
      congr 1
      apply filter_congr
      intro v _
      simp only [Function.comp, nSpec_n]
      constructor
      · rintro ⟨h3, h1, h2⟩; exact ⟨h1, by unfold pidx at h2; omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h1, by unfold pidx; omega⟩
    simp only [Aof, ttype, tkey]
    rw [hS, hu]
    omega
  -- the dipole part
  have hbDprop : ∀ v ∈ bD, ∀ w ∈ bD, v ≠ w → pidx v.val ≠ pidx w.val := by
    intro v hv w hw hvw hp
    have hv' := mem_filter.1 hv
    have hw' := mem_filter.1 hw
    have hR := (hadj v hv'.1 w hw'.1 hvw).2.2.2.1
    rcases le_total v.val w.val with h | h
    · rw [min_eq_left h, max_eq_right h] at hR; exact hR ⟨by omega, hp⟩
    · rw [min_eq_right h, max_eq_left h] at hR; exact hR ⟨by omega, hp.symm⟩
  have hbDc : bD.card ≤ 3 := hb3 ▸ card_filter_le _ _
  have hdip := dip_sum hn hd bD (fun v hv => (mem_filter.1 hv).2) hbDprop hbDc κ
    (fun j => ψ (Aof SO uO (ttype (12 * t + 22) b) + j))
  -- the type's dipole pattern
  set dl := ((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ nSpec (12 * t + 22) ≤ pidx v).map (cid (12 * t + 22)) with hdl
  have hdd : (ttype (12 * t + 22) b).2.2 = dl.dedup.map fun j => dl.count j := rfl
  have hdlc : Multiset.card dl = bD.card := by
    rw [hdl, Multiset.card_map, card_val_filter, hbD]
    congr 1; apply filter_congr; intro v _
    rw [nSpec_n]; unfold pidx; omega
  have hsum : (ttype (12 * t + 22) b).2.2.sum = bD.card := by
    rw [hdd, ← hdlc]
    exact Multiset.toFinset_sum_count_eq dl
  have himg : dl.toFinset = (bD.image fun v => dj v.val).image (2 + ·) := by
    rw [image_image]
    ext a
    simp only [hdl, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter, mem_image, hbD,
      mem_filter, Function.comp, nSpec_n]
    constructor
    · rintro ⟨_, ⟨⟨v, hv, rfl⟩, h1, h2⟩, rfl⟩
      refine ⟨v, ⟨hv, by unfold pidx at h2; omega⟩, ?_⟩
      rw [cid_n t (by unfold pidx at h2; omega)]
    · rintro ⟨v, ⟨hv, h1⟩, rfl⟩
      exact ⟨v.val, ⟨⟨v, hv, rfl⟩, by omega, by unfold pidx; omega⟩, cid_n t h1⟩
  have hcard : Multiset.card (ttype (12 * t + 22) b).2.2 = (bD.image fun v => dj v.val).card := by
    rw [hdd, Multiset.card_map, ← Multiset.card_toFinset, himg,
      card_image_of_injective _ (add_right_injective 2)]
  rw [hsum, hcard, ← hdip]
  refine sum_congr rfl fun s _ => ?_
  rw [hsplit]

/-! ## Regrouping the design by its type counts -/

lemma evalTab_cons (e : Key × ℤ × ℤ × ℤ) (L : List (Key × ℤ × ℤ × ℤ)) (T : ℤ) (k : Key) :
    evalTab (e :: L) T k = (if e.1 = k then e.2.1 + e.2.2.1 * T + e.2.2.2 * T ^ 2 else 0) + evalTab L T k := by
  simp [evalTab]

lemma mem_keys_of_evalTab {L : List (Key × ℤ × ℤ × ℤ)} {T : ℤ} {k : Key} (h : evalTab L T k ≠ 0) :
    k ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [evalTab] at h
  | cons e L ih =>
    rw [evalTab_cons] at h
    by_cases he : e.1 = k
    · exact List.mem_map.2 ⟨e, List.mem_cons_self .., he⟩
    · rw [if_neg he, zero_add] at h
      exact List.mem_cons_of_mem _ (ih h)

lemma regroup (L : List (Key × ℤ × ℤ × ℤ)) (T : ℤ) (g : Key → ℚ) (K : Finset Key)
    (hK : ∀ e ∈ L, e.1 ∈ K) :
    ∑ k ∈ K, (evalTab L T k : ℚ) * g k =
      (L.map fun e => ((e.2.1 + e.2.2.1 * T + e.2.2.2 * T ^ 2 : ℤ) : ℚ) * g e.1).sum := by
  induction L with
  | nil => simp [evalTab]
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, ← ih (fun e' he' => hK e' (List.mem_cons_of_mem _ he'))]
    have h1 : ∀ k, ((evalTab (e :: L) T k : ℤ) : ℚ) * g k =
        (if e.1 = k then ((e.2.1 + e.2.2.1 * T + e.2.2.2 * T ^ 2 : ℤ) : ℚ) * g k else 0) +
          (evalTab L T k : ℚ) * g k := by
      intro k; rw [evalTab_cons]; split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl fun k _ => h1 k, sum_add_distrib, sum_ite_eq K e.1,
      if_pos (hK e (List.mem_cons_self ..))]

lemma tOf_n (t : ℕ) : tOf (12 * t + 22) = t := by
  unfold tOf; rw [show (12 * t + 22) % 12 = 10 by omega]
  show (12 * t + 22 - 2 - 20) / 12 = t
  omega

/-- **The state sum over the whole design**, regrouped by the type counts of `FSpec`. -/
theorem total_sum (t : ℕ) {B : Finset (Finset (Fin (12 * t + 22)))} (hB : FSpec (12 * t + 22) B)
    (SSet : Finset (Finset ℕ)) (uO : Bool) (κ : ℕ) (ψ : ℕ → ℚ) :
    ∑ p ∈ SSet ×ˢ St (3 * t + 3) κ, ∑ b ∈ B, ψ ((b.filter fun v => lab uO p.1 p.2.1 p.2.2 v = 1).card) =
      ((St (3 * t + 3) κ).card : ℚ) * ((table 10).map fun e =>
        ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * (t : ℚ) ^ 2) *
          gK SSet uO ((3 * t + 3 : ℕ) : ℚ) κ ψ e.1).sum := by
  rw [sum_product]
  have htri : ∀ SO, ∑ s ∈ St (3 * t + 3) κ, ∑ b ∈ B,
      ψ ((b.filter fun v => lab uO SO s.1 s.2 v = 1).card) =
      ((St (3 * t + 3) κ).card : ℚ) * ∑ b ∈ B, ∑ j ∈ range 4, wdip (ttype (12 * t + 22) b).2.2.sum
        (Multiset.card (ttype (12 * t + 22) b).2.2) ((3 * t + 3 : ℕ) : ℚ) κ j *
          ψ (Aof SO uO (ttype (12 * t + 22) b) + j) := by
    intro SO
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have h1 := (hB.td.1 b hb)
    exact tri_sum t h1.1 (fun x hx y hy hxy => h1.2 x hx y hy hxy) uO SO κ ψ
  rw [sum_congr rfl fun SO _ => htri SO, ← mul_sum, sum_comm]
  congr 1
  -- regroup by type
  set K : Finset Key := ((table 10).map Prod.fst).toFinset
  have hmaps : ∀ b ∈ B, ttype (12 * t + 22) b ∈ K := by
    intro b hb
    have hc := hB.counts (ttype (12 * t + 22) b)
    have hpos : 0 < (B.filter fun b' => ttype (12 * t + 22) b' = ttype (12 * t + 22) b).card :=
      card_pos.2 ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
    have hne : want (12 * t + 22) (ttype (12 * t + 22) b) ≠ 0 := by rw [← hc]; omega
    unfold want at hne
    rw [show (12 * t + 22) % 12 = 10 by omega] at hne
    exact List.mem_toFinset.2 (mem_keys_of_evalTab hne)
  have hg : ∀ b ∈ B, ∑ SO ∈ SSet, ∑ j ∈ range 4, wdip (ttype (12 * t + 22) b).2.2.sum
      (Multiset.card (ttype (12 * t + 22) b).2.2) ((3 * t + 3 : ℕ) : ℚ) κ j *
        ψ (Aof SO uO (ttype (12 * t + 22) b) + j) =
      gK SSet uO ((3 * t + 3 : ℕ) : ℚ) κ ψ (ttype (12 * t + 22) b) := fun b _ => rfl
  rw [sum_congr rfl hg, ← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ K, ∑ b ∈ B with ttype (12 * t + 22) b = k, gK SSet uO ((3 * t + 3 : ℕ) : ℚ) κ ψ
      (ttype (12 * t + 22) b) = (evalTab (table 10) (t : ℤ) k : ℚ) * gK SSet uO ((3 * t + 3 : ℕ) : ℚ) κ ψ k := by
    intro k _
    rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const, nsmul_eq_mul]
    congr 1
    have hc := hB.counts k
    unfold want at hc
    rw [show (12 * t + 22) % 12 = 10 by omega, tOf_n] at hc
    exact_mod_cast hc
  rw [sum_congr rfl hfib, regroup (table 10) (t : ℤ) _ K (fun e he => List.mem_toFinset.2
    (List.mem_map.2 ⟨e, he, rfl⟩))]
  congr 1
  apply List.map_congr_left
  intro e _
  push_cast; ring

/-! ## Counting the labels on each side -/

variable {n : ℕ}

lemma side_dip (uO : Bool) (SO : Finset ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (j c : ℕ) (hc : c < 4) :
    side uO SO Z o (10 + 4 * j + c) = (inZ Z j || (oN o j == decide (2 ≤ c))) := by
  unfold side dside dj dr
  rw [if_neg (by omega), if_neg (by omega), show (10 + 4 * j + c - 10) / 4 = j by omega]
  congr 2
  interval_cases c <;> simp <;> omega

lemma sum_blocks (g : ℕ → ℕ) (D : ℕ) :
    ∑ x ∈ range (4 * D), g x = ∑ j ∈ range D, (g (4 * j) + g (4 * j + 1) + g (4 * j + 2) + g (4 * j + 3)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show 4 * (D + 1) = 4 * D + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring

/-- **The out-side has `uO + 2|SO| + 2d + 2|Z|` labels.** -/
theorem card_lab (hn : n = 4 * d + 10) (uO : Bool) (SO : Finset ℕ) (hSO : SO ⊆ range 4)
    (Z : Finset (Fin d)) (o : Fin d → Bool) :
    (univ.filter fun v : Fin n => lab uO SO Z o v = 1).card = uO.toNat + 2 * SO.card + 2 * d + 2 * Z.card := by
  have F3ne : ((2 : Fin 3) = 1) = False := by decide
  let f : ℕ → ℕ := fun i => if i = 0 then 0 else (side uO SO Z o i).toNat
  have e1 : (univ.filter fun v : Fin n => lab uO SO Z o v = 1).card = ∑ i ∈ range n, f i := by
    rw [card_filter, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun v _ => ?_
    simp only [lab, f]
    by_cases h : v.val = 0
    · simp [h]
    · simp only [h, if_false]
      cases side uO SO Z o v.val <;> simp [F3ne]
  rw [e1, hn, show 4 * d + 10 = 10 + 4 * d by ring, sum_range_add, sum_blocks]
  have hblock : ∀ j, f (10 + 4 * j) + f (10 + (4 * j + 1)) + f (10 + (4 * j + 2)) + f (10 + (4 * j + 3)) =
      2 + 2 * (inZ Z j).toNat := by
    intro j
    have e0 := side_dip uO SO Z o j 0 (by norm_num)
    have e1 := side_dip uO SO Z o j 1 (by norm_num)
    have e2 := side_dip uO SO Z o j 2 (by norm_num)
    have e3 := side_dip uO SO Z o j 3 (by norm_num)
    simp only [f, show 10 + 4 * j ≠ 0 by omega, show 10 + (4 * j + 1) ≠ 0 by omega,
      show 10 + (4 * j + 2) ≠ 0 by omega, show 10 + (4 * j + 3) ≠ 0 by omega, if_false]
    rw [show 10 + (4 * j + 1) = 10 + 4 * j + 1 by ring, show 10 + (4 * j + 2) = 10 + 4 * j + 2 by ring,
      show 10 + (4 * j + 3) = 10 + 4 * j + 3 by ring, show 10 + 4 * j = 10 + 4 * j + 0 by ring,
      e0, e1, e2, e3]
    cases inZ Z j <;> cases oN o j <;> rfl
  rw [sum_congr rfl fun j _ => hblock j, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
  have hZ : ∑ j ∈ range d, (inZ Z j).toNat = Z.card := by
    have hJ : ∀ J : Fin d, (inZ Z J.val).toNat = if J ∈ Z then 1 else 0 := by
      intro J; rw [inZ_of J.isLt]; by_cases h : J ∈ Z <;> simp [h]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (inZ Z j).toNat) d, sum_congr rfl (fun J _ => hJ J),
      ← card_filter, filter_mem_eq_inter, univ_inter]
  have hS : ∑ x ∈ range 10, f x = uO.toNat + 2 * SO.card := by
    have hc : SO.card = (decide (0 ∈ SO)).toNat + (decide (1 ∈ SO)).toNat + (decide (2 ∈ SO)).toNat +
        (decide (3 ∈ SO)).toNat := by
      have e : (range 4).filter (· ∈ SO) = SO := by rw [filter_mem_eq_inter, inter_eq_right.2 hSO]
      conv_lhs => rw [← e]
      rw [card_filter]
      simp only [sum_range_succ, sum_range_zero, zero_add]
      split_ifs <;> simp_all
    simp only [sum_range_succ, sum_range_zero, f, side, pidx]
    norm_num
    rw [hc]; ring
  rw [hS, hZ]; ring

/-- Both labels of a pair are on the same side. -/
lemma side_pair (uO : Bool) (SO : Finset ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (i : ℕ) :
    side uO SO Z o (2 + 2 * i) = side uO SO Z o (3 + 2 * i) := by
  unfold side
  have h1 : 2 + 2 * i ≠ 1 := by omega
  have h2 : 3 + 2 * i ≠ 1 := by omega
  simp only [h1, h2, if_false]
  by_cases h : i < 4
  · have h3 : 2 + 2 * i < 10 := by omega
    have h4 : 3 + 2 * i < 10 := by omega
    simp only [h3, h4, if_true]
    rw [show pidx (3 + 2 * i) = pidx (2 + 2 * i) by unfold pidx; omega]
  · have h3 : ¬ 2 + 2 * i < 10 := by omega
    have h4 : ¬ 3 + 2 * i < 10 := by omega
    simp only [h3, h4, if_false]
    unfold dside dj dr
    rw [show (3 + 2 * i - 10) / 4 = (2 + 2 * i - 10) / 4 by omega,
      show (3 + 2 * i - 10) / 2 = (2 + 2 * i - 10) / 2 by omega]

end Tuza32.Margin.C10

end
