module

public import Tuza32.MarginStates
public import Tuza32.DesignSpec

@[expose] public section

/-!
# Tuza 32, Lemma D for `n ≡ 8 (mod 12)`: tripole states, sides and the per-triangle state sum

Labels are lean11's layout (DesignSpec.lean) on `Fin n`, `n = 4d + 8`: `0` the anchor `x`, `1` the
label `u`, `2..7` the tripole (pair `p = (v-2)/2`), and `8 + 4j + 2r + e` element `e` of pair `r` of
dipole `j < d`. A state is a tripole state `st` (which tripole pairs go to the out-side `O`), a set `Z`
of dipoles sent wholly to `O`, and for every other dipole the pair `o j` sent to `O`
(tuza32-w5-opus-redesign/RESULT.md, Lemma D; the minimum-cost states of w11 symb.weights for residue 8:
all three tripole pairs on `O`, or exactly two).

`sum_tri`: for one design triangle `b`, the sum over `(Z, o)` (with `|Z| = K`) of `φ(#labels of b on O)`
is `C(d,K) 2^d ∑ᵢ wB (ttype n b) … i φ i`, a function of lean11's triangle type only. The dipole part
reuses lean10's `sumGen`, `sumDiag`, `sumU` through the encoding `enc` into lean10's labels.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin8

open Tuza32 Tuza32.Margin
open Tuza32.Spec (ttype tkey Key pidx cid nSpec nStar)

/-- Tripole states. -/
abbrev TSt := Fin 3 → Bool

/-- All three tripole pairs on `O`. -/
def s111 : TSt := fun _ => true
/-- Tripole pair `p` on the in-side, the other two on `O`. -/
def sI (p : Fin 3) : TSt := fun q => decide (q ≠ p)

/-- Side of label `v` (`true` = out-side `O`). -/
def sd {d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : ℕ) : Bool :=
  if v = 1 then uO
  else if h : v < 8 then st ⟨(v - 2) / 2, by omega⟩
  else if h' : (v - 8) / 4 < d then
    decide ((⟨(v - 8) / 4, h'⟩ : Fin d) ∈ Z) || (o ⟨(v - 8) / 4, h'⟩ == decide ((v - 8) / 2 % 2 = 1))
  else false

/-- Class of a vertex: `0` the anchor, `1` out-side, `2` in-side. -/
def lab {n d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : Fin n) : Fin 3 :=
  if v.val = 0 then 0 else if sd uO st Z o v.val then 1 else 2

/-- Number of labels of `b` on the out-side. -/
def Ocnt {n d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) (b : Finset (Fin n)) :
    ℕ := (b.filter fun v => lab uO st Z o v = 1).card

/-- A dipole label as a lean10 label. -/
def enc (d v : ℕ) : Lbl d :=
  if h : (v - 8) / 4 < d then Margin.lp ⟨(v - 8) / 4, h⟩ (decide ((v - 8) / 2 % 2 = 1)) (decide (v % 2 = 1))
  else none

/-- Dipole labels of `Db` on the out-side. -/
def Dip {n : ℕ} (d : ℕ) (Z : Finset (Fin d)) (o : Fin d → Bool) (Db : Finset (Fin n)) : ℕ :=
  ((Db.image fun v => enc d v.val).filter fun L => labC false Z o L = 1).card

/-- The dipole multiplicities of `Db`, as in lean11's `tkey`. -/
def ddOf {n : ℕ} (Db : Finset (Fin n)) : Multiset ℕ :=
  (Db.val.map fun v => 2 + (v.val - 8) / 4).dedup.map
    fun j => (Db.val.map fun v => 2 + (v.val - 8) / 4).count j

/-! ## Pattern weights -/

/-- One dipole label. -/
def w1 (d κ : ℚ) : ℕ → ℚ
  | 0 => (F2 d κ 0 + F2 d κ 1) / 2 / D2 d
  | 1 => ((F2 d κ 0 + F2 d κ 1) / 2 + F2 d κ 1 + F2 d κ 2) / D2 d
  | _ => 0

/-- Two labels on the two pairs of one dipole. -/
def w2 (d κ : ℚ) : ℕ → ℚ
  | 1 => (F2 d κ 0 + F2 d κ 1) / D2 d
  | 2 => (F2 d κ 1 + F2 d κ 2) / D2 d
  | _ => 0

/-- The weight of a dipole pattern, by the counts of multiplicities `2` and `1`. -/
def pdKey (dd : Multiset ℕ) (d κ : ℚ) (c : ℕ) : ℚ :=
  if dd.count 2 = 0 then
    (if dd.count 1 = 0 then (if c = 0 then 1 else 0)
     else if dd.count 1 = 1 then w1 d κ c
     else if dd.count 1 = 2 then wU d κ false c
     else wG d κ c)
  else (if dd.count 1 = 0 then w2 d κ c else wD d κ c)

/-- Tripole state of a pair index. -/
def stN (st : TSt) (p : ℕ) : Bool := if h : p < 3 then st ⟨p, h⟩ else false

/-- Labels of `u` and the tripole on `O`, from the type. -/
def Aof (k : Key) (uO : Bool) (st : TSt) : ℕ :=
  (if k.2.1 then uO.toNat else 0) + (k.1.map fun p => (stN st p).toNat).sum

/-- Probability-weight of `i` labels on `O` for a triangle of type `k`, given `st`. -/
def wB (k : Key) (uO : Bool) (st : TSt) (d κ : ℚ) (i : ℕ) : ℚ :=
  ∑ c ∈ range 4, pdKey k.2.2 d κ c * (if Aof k uO st + c = i then 1 else 0)

/-! ## One dipole label, and a diagonal -/

lemma exists_ne_fin {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : ∃ j' : Fin d, j ≠ j' := by
  by_cases h : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩

lemma labC_lp {d : ℕ} (Z : Finset (Fin d)) (o : Fin d → Bool) (j : Fin d) (r e : Bool) :
    (labC false Z o (Margin.lp j r e) = 1) ↔ (decide (j ∈ Z) || (o j == r)) = true := by
  simp only [labC, Margin.lp, sideW]
  split_ifs with h <;> simp [h, (by decide : ((2 : Fin 3) = 1) = False)]

theorem sum_w1 (φ : ℕ → ℚ) {d κ : ℕ} (hd : 2 ≤ d) (j : Fin d) (r e : Bool) :
    ∑ s ∈ St d κ, φ ((({Margin.lp j r e} : Finset (Lbl d))).filter
      fun v => labC false s.1 s.2 v = 1).card =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, w1 d κ i * φ i := by
  obtain ⟨j', hj⟩ := exists_ne_fin hd j
  let Φ : Bool → Bool → Bool → Bool → ℚ :=
    fun z₁ _ b₁ _ => φ (if (z₁ || (b₁ == r)) then 1 else 0)
  have step : ∀ s : Finset (Fin d) × (Fin d → Bool),
      φ ((({Margin.lp j r e} : Finset (Lbl d))).filter fun v => labC false s.1 s.2 v = 1).card =
      Φ (decide (j ∈ s.1)) (decide (j' ∈ s.1)) (s.2 j) (s.2 j') := by
    intro s
    rw [filter_singleton]
    by_cases h : (decide (j ∈ s.1) || (s.2 j == r)) = true
    · rw [if_pos ((labC_lp _ _ _ _ _).2 h)]; simp only [Φ, h, if_true, card_singleton]
    · rw [if_neg (fun h' => h ((labC_lp _ _ _ _ _).1 h'))]
      simp only [Φ, Bool.not_eq_true] at h ⊢; simp [h]
  rw [sum_congr rfl fun s _ => step s, sum_states2 hj κ Φ]
  simp only [Φ]
  clear step Φ
  have hD : (D2 d : ℚ) ≠ 0 := by
    unfold D2
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    apply mul_ne_zero <;> linarith
  have hc : ∀ c, c ≤ 2 → (cZ d κ 2 c : ℚ) = d.choose κ * F2 d κ c / D2 d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ2_spec d κ c hd hc
  rw [pow_split d 2 hd]
  cases r <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Nat.reduceAdd, Bool.false_eq_true, ite_true, ite_false]
    norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num),
      sum_range_succ, sum_range_zero, w1]
    field_simp
    ring

theorem sum_w2 (φ : ℕ → ℚ) {d κ : ℕ} (hd : 2 ≤ d) (j : Fin d) (e₁ e₂ : Bool) :
    ∑ s ∈ St d κ, φ ((({Margin.lp j false e₁, Margin.lp j true e₂} : Finset (Lbl d))).filter
      fun v => labC false s.1 s.2 v = 1).card =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, w2 d κ i * φ i := by
  obtain ⟨j', hj⟩ := exists_ne_fin hd j
  have q : (Margin.lp j false e₁ : Lbl d) ≠ Margin.lp j true e₂ := by simp [Margin.lp]
  let Φ : Bool → Bool → Bool → Bool → ℚ :=
    fun z₁ _ b₁ _ => φ ((if (z₁ || (b₁ == false)) then 1 else 0) + (if (z₁ || (b₁ == true)) then 1 else 0))
  have step : ∀ s : Finset (Fin d) × (Fin d → Bool),
      φ ((({Margin.lp j false e₁, Margin.lp j true e₂} : Finset (Lbl d))).filter
        fun v => labC false s.1 s.2 v = 1).card =
      Φ (decide (j ∈ s.1)) (decide (j' ∈ s.1)) (s.2 j) (s.2 j') := by
    intro s
    rw [card_filter, sum_pair q]
    simp only [Φ]
    congr 1
    congr 1
    · by_cases h : (decide (j ∈ s.1) || (s.2 j == false)) = true
      · rw [if_pos ((labC_lp _ _ _ _ _).2 h), if_pos h]
      · rw [if_neg (fun h' => h ((labC_lp _ _ _ _ _).1 h')), if_neg h]
    · by_cases h : (decide (j ∈ s.1) || (s.2 j == true)) = true
      · rw [if_pos ((labC_lp _ _ _ _ _).2 h), if_pos h]
      · rw [if_neg (fun h' => h ((labC_lp _ _ _ _ _).1 h')), if_neg h]
  rw [sum_congr rfl fun s _ => step s, sum_states2 hj κ Φ]
  simp only [Φ]
  clear step Φ
  have hD : (D2 d : ℚ) ≠ 0 := by
    unfold D2
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    apply mul_ne_zero <;> linarith
  have hc : ∀ c, c ≤ 2 → (cZ d κ 2 c : ℚ) = d.choose κ * F2 d κ c / D2 d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ2_spec d κ c hd hc
  rw [pow_split d 2 hd]
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
    beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
    if_true, if_false, Nat.reduceAdd, Bool.false_eq_true, ite_true, ite_false]
  norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num),
    sum_range_succ, sum_range_zero, w2]
  field_simp
  ring

/-! ## Dipole labels of a triangle -/

lemma enc_of {d v : ℕ} (h : (v - 8) / 4 < d) :
    enc d v = Margin.lp ⟨(v - 8) / 4, h⟩ (decide ((v - 8) / 2 % 2 = 1)) (decide (v % 2 = 1)) := dif_pos h

lemma sd_dip {d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) {v : ℕ}
    (hv : 8 ≤ v) : sd uO st Z o v = true ↔ labC false Z o (enc d v) = 1 := by
  unfold sd
  rw [if_neg (by omega), dif_neg (by omega)]
  by_cases h : (v - 8) / 4 < d
  · rw [dif_pos h, enc_of h, labC_lp]
  · rw [dif_neg h]; unfold enc; rw [dif_neg h]; simp [labC]

lemma enc_inj {d v w : ℕ} (hv : 8 ≤ v) (hw : 8 ≤ w) (hv' : (v - 8) / 4 < d) (hw' : (w - 8) / 4 < d)
    (h : enc d v = enc d w) : v = w := by
  rw [enc_of hv', enc_of hw'] at h
  simp only [Margin.lp, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at h
  omega

/-- `Dip` counts the dipole labels on `O`. -/
lemma Dip_eq {n d : ℕ} (hn : n = 4 * d + 8) (uO : Bool) (st : TSt) (Z : Finset (Fin d))
    (o : Fin d → Bool) (Db : Finset (Fin n)) (h8 : ∀ v ∈ Db, 8 ≤ v.val) :
    Dip d Z o Db = (Db.filter fun v => sd uO st Z o v.val = true).card := by
  unfold Dip
  rw [filter_image, card_image_of_injOn]
  · congr 1
    apply filter_congr
    intro v hv
    exact (sd_dip uO st Z o (h8 v hv)).symm
  · intro v hv w hw hvw
    have hv8 := h8 v (mem_filter.1 hv).1
    have hw8 := h8 w (mem_filter.1 hw).1
    exact Fin.ext (enc_inj hv8 hw8 (by omega) (by omega) hvw)

/-! ## The dipole state sum, by cases on the dipole labels of a triangle -/

lemma val_three {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).val = x ::ₘ y ::ₘ {z} := by
  rw [insert_val_of_notMem (by simp [hxy, hxz]), insert_val_of_notMem (by simp [hyz])]
  rfl

lemma val_two {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    ({x, y} : Finset α).val = x ::ₘ {y} := by
  rw [insert_val_of_notMem (by simp [hxy])]
  rfl

lemma Dip_card {n d : ℕ} (Z : Finset (Fin d)) (o : Fin d → Bool) (Db : Finset (Fin n)) :
    Dip d Z o Db = ((Db.image fun v => enc d v.val).filter fun L => labC false Z o L = 1).card := rfl

section Cases

variable {n d : ℕ} (hn : n = 4 * d + 8) (hd : 3 ≤ d) (K : ℕ) (ψ : ℕ → ℚ)
include hn hd

lemma jlt (v : Fin n) : (v.val - 8) / 4 < d := by have := v.isLt; omega

theorem LD0 :
    ∑ s ∈ St d K, ψ (Dip d s.1 s.2 (∅ : Finset (Fin n))) =
      (d.choose K : ℚ) * 2 ^ d * ∑ c ∈ range 4, pdKey (ddOf (∅ : Finset (Fin n))) d K c * ψ c := by
  simp only [Dip, image_empty, filter_empty, card_empty, sum_const, card_St, nsmul_eq_mul]
  simp [ddOf, pdKey, sum_range_succ]

theorem LD1 (x : Fin n) (hx : 8 ≤ x.val) :
    ∑ s ∈ St d K, ψ (Dip d s.1 s.2 ({x} : Finset (Fin n))) =
      (d.choose K : ℚ) * 2 ^ d * ∑ c ∈ range 4, pdKey (ddOf ({x} : Finset (Fin n))) d K c * ψ c := by
  have hp : pdKey (ddOf ({x} : Finset (Fin n))) d K = w1 d K := by
    funext c; simp [ddOf, pdKey]
  rw [hp]
  simp only [Dip, image_singleton, enc_of (jlt hn hd x)]
  exact sum_w1 ψ (by omega) _ _ _

theorem LD2 (x y : Fin n) (hxy : x ≠ y) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val)
    (hM : (x.val - 2) / 2 ≠ (y.val - 2) / 2) :
    ∑ s ∈ St d K, ψ (Dip d s.1 s.2 ({x, y} : Finset (Fin n))) =
      (d.choose K : ℚ) * 2 ^ d * ∑ c ∈ range 4, pdKey (ddOf ({x, y} : Finset (Fin n))) d K c * ψ c := by
  have hjx := jlt hn hd x
  have hjy := jlt hn hd y
  simp only [Dip, image_insert, image_singleton, enc_of hjx, enc_of hjy]
  by_cases hj : (x.val - 8) / 4 = (y.val - 8) / 4
  · have hp : pdKey (ddOf ({x, y} : Finset (Fin n))) d K = w2 d K := by
      funext c
      simp only [ddOf, val_two hxy, Multiset.map_cons, Multiset.map_singleton, hj,
        Multiset.dedup_cons_of_mem (Multiset.mem_singleton_self _), Multiset.dedup_singleton,
        Multiset.count_cons_self, Multiset.count_singleton_self]
      simp [pdKey]
    rw [hp]
    have hj' : (⟨(x.val - 8) / 4, hjx⟩ : Fin d) = ⟨(y.val - 8) / 4, hjy⟩ := Fin.ext hj
    rw [hj']
    by_cases hr : (x.val - 8) / 2 % 2 = 1
    · have hr' : ¬ (y.val - 8) / 2 % 2 = 1 := by omega
      simp only [hr, hr', decide_true, decide_false]
      rw [pair_comm]
      exact sum_w2 ψ (by omega) _ _ _
    · have hr' : (y.val - 8) / 2 % 2 = 1 := by omega
      simp only [hr, hr', decide_true, decide_false]
      exact sum_w2 ψ (by omega) _ _ _
  · have hcne : 2 + (x.val - 8) / 4 ≠ 2 + (y.val - 8) / 4 := by omega
    have hp : pdKey (ddOf ({x, y} : Finset (Fin n))) d K = wU d K false := by
      funext c
      simp only [ddOf, val_two hxy, Multiset.map_cons, Multiset.map_singleton,
        ]
      rw [Multiset.dedup_cons_of_notMem (by simp [hj]), Multiset.dedup_singleton]
      simp [Multiset.count_cons, Multiset.count_singleton, hj, Ne.symm hj, pdKey]
    rw [hp]
    have hne : (⟨(x.val - 8) / 4, hjx⟩ : Fin d) ≠ ⟨(y.val - 8) / 4, hjy⟩ := fun h => hj (Fin.ext_iff.1 h)
    have hlu : ∀ s : Finset (Fin d) × (Fin d → Bool),
        (({Margin.lp ⟨(x.val - 8) / 4, hjx⟩ (decide ((x.val - 8) / 2 % 2 = 1)) (decide (x.val % 2 = 1)),
          Margin.lp ⟨(y.val - 8) / 4, hjy⟩ (decide ((y.val - 8) / 2 % 2 = 1)) (decide (y.val % 2 = 1))} :
            Finset (Lbl d)).filter fun L => labC false s.1 s.2 L = 1) =
        (({lu, Margin.lp ⟨(x.val - 8) / 4, hjx⟩ (decide ((x.val - 8) / 2 % 2 = 1)) (decide (x.val % 2 = 1)),
          Margin.lp ⟨(y.val - 8) / 4, hjy⟩ (decide ((y.val - 8) / 2 % 2 = 1)) (decide (y.val % 2 = 1))} :
            Finset (Lbl d)).filter fun L => labC false s.1 s.2 L = 1) := by
      intro s
      symm
      rw [filter_insert, if_neg]
      simp [labC, lu, sideW, (by decide : ((2 : Fin 3) = 1) = False)]
    rw [sum_congr rfl fun s _ => by rw [hlu s]]
    exact sumU ψ false (by omega) hne _ _ _ _

/-- Three dipole labels on three different dipoles. -/
theorem LD3a (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : (x.val - 8) / 4 ≠ (y.val - 8) / 4) (h2 : (x.val - 8) / 4 ≠ (z.val - 8) / 4)
    (h3 : (y.val - 8) / 4 ≠ (z.val - 8) / 4) :
    ∑ s ∈ St d K, ψ (Dip d s.1 s.2 ({x, y, z} : Finset (Fin n))) =
      (d.choose K : ℚ) * 2 ^ d * ∑ c ∈ range 4, pdKey (ddOf ({x, y, z} : Finset (Fin n))) d K c * ψ c := by
  have hjx := jlt hn hd x
  have hjy := jlt hn hd y
  have hjz := jlt hn hd z
  have c1 : 2 + (x.val - 8) / 4 ≠ 2 + (y.val - 8) / 4 := by omega
  have c2 : 2 + (x.val - 8) / 4 ≠ 2 + (z.val - 8) / 4 := by omega
  have c3 : 2 + (y.val - 8) / 4 ≠ 2 + (z.val - 8) / 4 := by omega
  have hp : pdKey (ddOf ({x, y, z} : Finset (Fin n))) d K = wG d K := by
    funext c
    simp only [ddOf, val_three hxy hxz hyz, Multiset.map_cons, Multiset.map_singleton]
    rw [Multiset.dedup_cons_of_notMem (by simp [h1, h2]), Multiset.dedup_cons_of_notMem (by simp [h3]),
      Multiset.dedup_singleton]
    simp [Multiset.count_cons, Multiset.count_singleton, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      pdKey]
  rw [hp]
  simp only [Dip, image_insert, image_singleton, enc_of hjx, enc_of hjy, enc_of hjz]
  exact sumGen ψ false hd (fun h => h1 (Fin.ext_iff.1 h)) (fun h => h2 (Fin.ext_iff.1 h))
    (fun h => h3 (Fin.ext_iff.1 h)) _ _ _ _ _ _

/-- Two dipole labels on one dipole (`x`, `y`) and one on another (`z`). -/
theorem LD3b (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : (x.val - 2) / 2 ≠ (y.val - 2) / 2) (hx : 8 ≤ x.val) (hy : 8 ≤ y.val)
    (h1 : (x.val - 8) / 4 = (y.val - 8) / 4) (h2 : (x.val - 8) / 4 ≠ (z.val - 8) / 4) :
    ∑ s ∈ St d K, ψ (Dip d s.1 s.2 ({x, y, z} : Finset (Fin n))) =
      (d.choose K : ℚ) * 2 ^ d * ∑ c ∈ range 4, pdKey (ddOf ({x, y, z} : Finset (Fin n))) d K c * ψ c := by
  have hjx := jlt hn hd x
  have hjy := jlt hn hd y
  have hjz := jlt hn hd z
  have c2 : 2 + (x.val - 8) / 4 ≠ 2 + (z.val - 8) / 4 := by omega
  have c1 : 2 + (y.val - 8) / 4 = 2 + (x.val - 8) / 4 := by omega
  have hp : pdKey (ddOf ({x, y, z} : Finset (Fin n))) d K = wD d K := by
    funext c
    simp only [ddOf, val_three hxy hxz hyz, Multiset.map_cons, Multiset.map_singleton, c1]
    rw [Multiset.dedup_cons_of_mem (by simp), Multiset.dedup_cons_of_notMem (by simp [h2]),
      Multiset.dedup_singleton]
    simp [Multiset.count_cons, Multiset.count_singleton, h2, Ne.symm h2, pdKey]
  rw [hp]
  simp only [Dip, image_insert, image_singleton, enc_of hjx, enc_of hjy, enc_of hjz]
  have hj' : (⟨(y.val - 8) / 4, hjy⟩ : Fin d) = ⟨(x.val - 8) / 4, hjx⟩ := Fin.ext h1.symm
  have hne : (⟨(x.val - 8) / 4, hjx⟩ : Fin d) ≠ ⟨(z.val - 8) / 4, hjz⟩ := fun h => h2 (Fin.ext_iff.1 h)
  rw [hj']
  by_cases hr : (x.val - 8) / 2 % 2 = 1
  · have hr' : ¬ (y.val - 8) / 2 % 2 = 1 := by omega
    simp only [hr, hr', decide_true, decide_false]
    rw [insert_comm]
    exact sumDiag ψ false (by omega) hne _ _ _ _
  · have hr' : (y.val - 8) / 2 % 2 = 1 := by omega
    simp only [hr, hr', decide_true, decide_false]
    exact sumDiag ψ false (by omega) hne _ _ _ _

/-- **The dipole state sum** of a set of at most three dipole labels, no two in one pair. -/
theorem sum_dip (Db : Finset (Fin n)) (h8 : ∀ v ∈ Db, 8 ≤ v.val)
    (hM : ∀ v ∈ Db, ∀ w ∈ Db, v ≠ w → (v.val - 2) / 2 ≠ (w.val - 2) / 2) (hc : Db.card ≤ 3) :
    ∑ s ∈ St d K, ψ (Dip d s.1 s.2 Db) =
      (d.choose K : ℚ) * 2 ^ d * ∑ c ∈ range 4, pdKey (ddOf Db) d K c * ψ c := by
  rcases Nat.lt_or_ge Db.card 3 with h | h
  · interval_cases hk : Db.card
    · rw [card_eq_zero.1 hk]; exact LD0 hn hd K ψ
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hk
      exact LD1 hn hd K ψ x (h8 x (by simp))
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hk
      exact LD2 hn hd K ψ x y hxy (h8 x (by simp)) (h8 y (by simp)) (hM x (by simp) y (by simp) hxy)
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (show Db.card = 3 by omega)
    have hx := h8 x (by simp)
    have hy := h8 y (by simp)
    have hz := h8 z (by simp)
    have mxy := hM x (by simp) y (by simp) hxy
    have mxz := hM x (by simp) z (by simp) hxz
    have myz := hM y (by simp) z (by simp) hyz
    by_cases a : (x.val - 8) / 4 = (y.val - 8) / 4
    · exact LD3b hn hd K ψ x y z hxy hxz hyz mxy hx hy a (by omega)
    by_cases b : (x.val - 8) / 4 = (z.val - 8) / 4
    · have e : ({x, y, z} : Finset (Fin n)) = {x, z, y} := by rw [pair_comm]
      rw [e]
      exact LD3b hn hd K ψ x z y hxz hxy (Ne.symm hyz) mxz hx hz b (by omega)
    by_cases c : (y.val - 8) / 4 = (z.val - 8) / 4
    · have e : ({x, y, z} : Finset (Fin n)) = {y, z, x} := by
        ext v; simp only [mem_insert, mem_singleton]; tauto
      rw [e]
      exact LD3b hn hd K ψ y z x hyz (Ne.symm hxy) (Ne.symm hxz) myz hy hz c (by omega)
    exact LD3a hn hd K ψ x y z hxy hxz hyz a b c

end Cases

/-! ## The type of a triangle and its out-side count -/

section Key

variable {n d : ℕ} (hn : n = 4 * d + 8) (hs : nSpec n = 3) (hst : nStar n = 0)
include hn hs hst

lemma cid_dip {v : ℕ} (hv : 8 ≤ v) : cid n v = 2 + (v - 8) / 4 := by
  unfold cid pidx
  rw [hst, hs]
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- The dipole part of the type is `ddOf` of the dipole labels. -/
theorem key_dd (b : Finset (Fin n)) :
    (ttype n b).2.2 = ddOf (b.filter fun v => 8 ≤ v.val) := by
  have hdl : ((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ nSpec n ≤ pidx v).map (cid n) =
      (b.filter fun v => 8 ≤ v.val).val.map fun v => 2 + (v.val - 8) / 4 := by
    rw [Multiset.filter_map, Multiset.map_map, filter_val]
    rw [Multiset.filter_congr (q := fun v : Fin n => 8 ≤ v.val) (fun v _ => by
      simp only [Function.comp, hs, pidx]; omega)]
    apply Multiset.map_congr rfl
    intro v hv
    exact cid_dip hn hs hst (Multiset.mem_filter.1 hv).2
  unfold ttype tkey ddOf
  simp only
  rw [hdl]

/-- `Ocnt` splits into `u` and tripole labels (from the type) and dipole labels. -/
theorem Ocnt_split (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool)
    (b : Finset (Fin n)) (h0 : ∀ v ∈ b, v.val ≠ 0) :
    Ocnt uO st Z o b = Aof (ttype n b) uO st + Dip d Z o (b.filter fun v => 8 ≤ v.val) := by
  rw [Dip_eq hn uO st Z o _ (fun v hv => (mem_filter.1 hv).2)]
  unfold Ocnt
  have hlab : b.filter (fun v => lab uO st Z o v = 1) = b.filter fun v => sd uO st Z o v.val = true := by
    apply filter_congr
    intro v hv
    unfold lab
    rw [if_neg (h0 v hv)]
    split_ifs with h <;> simp [h, (by decide : ((2 : Fin 3) = 1) = False)]
  rw [hlab, card_filter, card_filter, ← sum_filter_add_sum_filter_not b (fun v => v.val < 8)]
  have e2 : ∑ v ∈ b.filter (fun v => ¬ v.val < 8), (if sd uO st Z o v.val = true then 1 else 0) =
      ∑ v ∈ b.filter (fun v => 8 ≤ v.val), (if sd uO st Z o v.val = true then 1 else 0) := by
    congr 1; apply filter_congr; intro v _; omega
  rw [e2, add_left_inj, ← sum_filter_add_sum_filter_not (b.filter _) (fun v => v.val = 1)]
  unfold Aof
  congr 1
  · -- the label `u`
    have hk : (ttype n b).2.1 = decide (1 ∈ b.val.map Fin.val) := rfl
    rw [hk]
    by_cases h1 : ∃ v ∈ b, v.val = 1
    · obtain ⟨v, hv, hv1⟩ := h1
      have hf : (b.filter fun v => v.val < 8).filter (fun v => v.val = 1) = {v} := by
        ext w
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨_, _⟩, hw1⟩; exact Fin.ext (hw1.trans hv1.symm)
        · rintro rfl; exact ⟨⟨hv, by omega⟩, hv1⟩
      have hm : (1 : ℕ) ∈ b.val.map Fin.val := Multiset.mem_map.2 ⟨v, hv, hv1⟩
      rw [hf, sum_singleton, decide_eq_true hm, if_pos rfl]
      unfold sd; rw [if_pos hv1]
      cases uO <;> rfl
    · have hf : (b.filter fun v => v.val < 8).filter (fun v => v.val = 1) = ∅ := by
        rw [filter_eq_empty_iff]
        intro w hw h; exact h1 ⟨w, (mem_filter.1 hw).1, h⟩
      have hm : ¬ (1 : ℕ) ∈ b.val.map Fin.val := by
        rw [Multiset.mem_map]; rintro ⟨v, hv, h⟩; exact h1 ⟨v, hv, h⟩
      rw [hf, sum_empty, decide_eq_false hm]
      rfl
  · -- the tripole labels
    rw [sum_eq_multiset_sum, filter_val, filter_val, Multiset.filter_filter]
    unfold ttype tkey
    simp only
    rw [Multiset.filter_map, Multiset.map_map, Multiset.map_map]
    rw [Multiset.filter_congr (p := (fun v => 2 ≤ v ∧ pidx v < nSpec n) ∘ Fin.val)
      (q := fun v : Fin n => ¬ v.val = 1 ∧ v.val < 8) (fun v hv => by
      have := h0 v hv
      simp only [Function.comp, hs, pidx]; omega)]
    apply congrArg
    apply Multiset.map_congr rfl
    intro v hv
    obtain ⟨_, h1, h8⟩ := Multiset.mem_filter.1 hv
    have h3 : (v.val - 2) / 2 < 3 := by omega
    simp only [Function.comp, stN]
    rw [dif_pos (show pidx v.val < 3 from h3)]
    unfold sd
    rw [if_neg h1, dif_pos h8]
    show _ = (st ⟨(v.val - 2) / 2, h3⟩).toNat
    cases st ⟨(v.val - 2) / 2, h3⟩ <;> rfl

end Key

/-! ## One triangle, all states -/

/-- `q₁₁₁ = 2(κ-2)/(d-κ+3)`: weight of the all-out tripole state (relative to a two-out state). -/
def q111 (d κ : ℚ) : ℚ := 2 * (κ - 2) / (d - κ + 3)

/-- Weight of `i` labels on `O` for a triangle of type `k`, summed over the four tripole states. -/
def uw (k : Key) (uO : Bool) (d κ : ℚ) (i : ℕ) : ℚ :=
  q111 d κ * wB k uO s111 d (κ - 3) i + ∑ p : Fin 3, wB k uO (sI p) d (κ - 2) i

/-- The weighted state sum: the all-out tripole state (weight `2`, `|Z| = κ - 3`) and the three
two-out states (weight `1`, `|Z| = κ - 2`). These are w11 symb's minimum-cost states with their
multiplicities `C(d, nOO) 2^(d - nOO)` (here each `(Z, o)` repeats `2^|Z|` times). -/
def TS {d : ℕ} (κ : ℕ) (F : TSt → Finset (Fin d) × (Fin d → Bool) → ℚ) : ℚ :=
  (if 3 ≤ κ then 2 * ∑ s ∈ St d (κ - 3), F s111 s else 0) + ∑ p : Fin 3, ∑ s ∈ St d (κ - 2), F (sI p) s

lemma lab_eq_zero {n d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : Fin n) :
    lab uO st Z o v = 0 ↔ v.val = 0 := by
  unfold lab
  split_ifs with h1 h2 <;> simp [h1]

/-- `C(d, κ-3) = C(d, κ-2) q₁₁₁ / 2`. -/
lemma choose_rel (d κ : ℕ) (h3 : 3 ≤ κ) (hκd : κ ≤ d) :
    (d.choose (κ - 3) : ℚ) = d.choose (κ - 2) * q111 d κ / 2 := by
  have hch := Nat.choose_succ_right_eq d (κ - 3)
  rw [show κ - 3 + 1 = κ - 2 by omega] at hch
  have hq : ((d.choose (κ - 2) * (κ - 2) : ℕ) : ℚ) = ((d.choose (κ - 3) * (d - (κ - 3)) : ℕ) : ℚ) := by
    rw [hch]
  push_cast [Nat.cast_sub (show 2 ≤ κ by omega), Nat.cast_sub (show κ - 3 ≤ d by omega),
    Nat.cast_sub h3] at hq
  have hpos : (d : ℚ) - κ + 3 ≠ 0 := by
    have : (κ : ℚ) ≤ d := by exact_mod_cast hκd
    intro h; linarith
  have key : (d.choose (κ - 3) : ℚ) * ((d : ℚ) - κ + 3) = d.choose (κ - 2) * ((κ : ℚ) - 2) := by
    linear_combination -hq
  calc (d.choose (κ - 3) : ℚ) = (d.choose (κ - 3) : ℚ) * ((d : ℚ) - κ + 3) / ((d : ℚ) - κ + 3) :=
        (mul_div_cancel_right₀ _ hpos).symm
    _ = d.choose (κ - 2) * ((κ : ℚ) - 2) / ((d : ℚ) - κ + 3) := by rw [key]
    _ = d.choose (κ - 2) * q111 d κ / 2 := by unfold q111; ring

section Tri

variable {n d : ℕ} (hn : n = 4 * d + 8) (hd : 3 ≤ d) (hs : nSpec n = 3) (hst : nStar n = 0)
include hn hd hs hst

/-- **The state sum over one design triangle** depends only on its type. -/
theorem sum_tri (b : Finset (Fin n)) (hb3 : b.card = 3) (h0 : ∀ v ∈ b, v.val ≠ 0)
    (hM : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 8 ≤ v.val → 8 ≤ w.val → (v.val - 2) / 2 ≠ (w.val - 2) / 2)
    (φ : ℕ → ℚ) (uO : Bool) (st : TSt) (K : ℕ) :
    ∑ s ∈ St d K, φ (Ocnt uO st s.1 s.2 b) =
      (d.choose K : ℚ) * 2 ^ d * ∑ i ∈ range 4, wB (ttype n b) uO st d K i * φ i := by
  let φ' : ℕ → ℚ := fun i => if i < 4 then φ i else 0
  have hle : ∀ s : Finset (Fin d) × (Fin d → Bool), Ocnt uO st s.1 s.2 b < 4 := fun s => by
    have := card_filter_le b (fun v => lab uO st s.1 s.2 v = 1); unfold Ocnt; omega
  have e1 : ∀ s ∈ St d K, φ (Ocnt uO st s.1 s.2 b) =
      φ' (Aof (ttype n b) uO st + Dip d s.1 s.2 (b.filter fun v => 8 ≤ v.val)) := by
    intro s _
    rw [← Ocnt_split hn hs hst uO st s.1 s.2 b h0]
    simp only [φ', if_pos (hle s)]
  rw [sum_congr rfl e1]
  rw [sum_dip hn hd K (fun c => φ' (Aof (ttype n b) uO st + c)) (b.filter fun v => 8 ≤ v.val)
    (fun v hv => (mem_filter.1 hv).2)
    (fun v hv w hw hvw => hM v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 hvw (mem_filter.1 hv).2
      (mem_filter.1 hw).2)
    ((card_le_card (filter_subset _ b)).trans hb3.le)]
  congr 1
  unfold wB
  rw [key_dd hn hs hst b]
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq (range 4) (Aof (ttype n b) uO st + c) φ]
  simp only [φ', mem_range]

/-- The weighted state sum over one design triangle. -/
theorem TS_tri (b : Finset (Fin n)) (hb3 : b.card = 3) (h0 : ∀ v ∈ b, v.val ≠ 0)
    (hM : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 8 ≤ v.val → 8 ≤ w.val → (v.val - 2) / 2 ≠ (w.val - 2) / 2)
    (φ : ℕ → ℚ) (uO : Bool) (κ : ℕ) (hκ : 2 ≤ κ) (hκd : κ ≤ d) :
    TS κ (fun st (s : Finset (Fin d) × (Fin d → Bool)) => φ (Ocnt uO st s.1 s.2 b)) =
      (d.choose (κ - 2) : ℚ) * 2 ^ d * ∑ i ∈ range 4, uw (ttype n b) uO d κ i * φ i := by
  unfold TS uw
  simp only [sum_tri hn hd hs hst b hb3 h0 hM φ uO]
  have c2 : ((κ - 2 : ℕ) : ℚ) = (κ : ℚ) - 2 := by rw [Nat.cast_sub hκ]; norm_num
  rw [c2]
  split_ifs with h3
  · have c3 : ((κ - 3 : ℕ) : ℚ) = (κ : ℚ) - 3 := by rw [Nat.cast_sub h3]; norm_num
    rw [c3, choose_rel d κ h3 hκd]
    simp only [sum_range_succ, sum_range_zero, Fin.sum_univ_three]
    ring
  · have hk2 : κ = 2 := by omega
    subst hk2
    simp only [q111, Nat.cast_ofNat, sub_self, mul_zero, zero_div, zero_mul, zero_add]
    simp only [sum_range_succ, sum_range_zero, Fin.sum_univ_three]
    ring

end Tri

end Tuza32.Margin8

end
