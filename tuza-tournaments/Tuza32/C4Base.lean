module

public import Tuza32.Margin2
public import Tuza32.DesignSpec

@[expose] public section

/-!
# Tuza 32, `n ≡ 4 (mod 12)`: states of the star/tripole layout and the state sums of a design

Paper: Lemma D with special groups (tuza32-w5-opus-redesign/RESULT.md, read in tuza32-w6-sol-read/REVIEW.md),
the type counts of `F(n)` (tuza32-w11-opus-lower/RESULT.md §2, symb.py / fam2.py; read in
tuza32-w12-sol-read/REVIEW.md).

Layout of lean11's `FSpec (12t+28) B` (DesignSpec.lean): vertex `0` is the anchor `x`, vertex `1` is `u`,
the pairs `{2+2i, 3+2i}` with `i < 4` form the star and `4 ≤ i < 7` the tripole (the specials), and
the vertices `v ≥ 16` form `d = 3t+3` dipoles: `v` lies in dipole `(v-16)/4`, in pair `((v-16)/2) % 2`
of that dipole.

A **state** is a special state `c : ℕ → Bool` (pair `i < 7` sent to the out-side `O` iff `c i`), the side
`uO` of `u`, and lean10's dipole state `(Z, o) ∈ St d κ'` (dipoles in `Z` wholly on `O`, otherwise pair
`o j` of dipole `j` on `O`). `labN` is the induced class labelling of `Fin (12t+28)`.

For a design triangle, the number of its vertices on `O` is a base part read off its type key
(specials and `u`) plus a dipole part; `sum_tri` gives the exact state sum of `φ (#on O)` from the
type key alone (`HK`), and `sum_B` sums it over the design with the type counts of `FSpec`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C4

open Tuza32 Tuza32.Margin

/-! ## One dipole -/

section OneDipole

variable {d : ℕ}

lemma card_fiber1 (j : Fin d) (b : Bool) :
    (univ.filter fun o : Fin d → Bool => o j = b).card = 2 ^ (d - 1) := by
  have e : (univ.filter fun o : Fin d → Bool => o j = b) =
      Fintype.piFinset (fun i => if i = j then {b} else univ) := by
    ext o
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro h i
      split_ifs with g
      · subst g; simp [h]
      · exact mem_univ _
    · intro h
      have := h j
      simpa using this
  rw [e, Fintype.card_piFinset]
  have : ∀ i, (if i = j then ({b} : Finset Bool) else univ).card =
      if i ∈ ({j} : Finset (Fin d)) then 1 else 2 := by
    intro i
    by_cases g : i = j <;> simp [g]
  rw [prod_congr rfl fun i _ => this i, card_prod_ite, card_singleton]

lemma sum_o1 (j : Fin d) (G : Bool → ℚ) :
    ∑ o : Fin d → Bool, G (o j) = 2 ^ (d - 1) * ∑ b, G b := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun o : Fin d → Bool => o j)
    (fun _ _ => mem_univ _)]
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl (g := fun _ => G b) (fun o ho => by rw [(mem_filter.1 ho).2])]
  rw [sum_const, card_fiber1 j b, nsmul_eq_mul]
  push_cast; ring

lemma card_Zfib1 (j : Fin d) (κ : ℕ) (z : Bool) :
    ((powersetCard κ (univ : Finset (Fin d))).filter fun Z => decide (j ∈ Z) = z).card =
      cZ d κ 1 z.toNat := by
  set J : Finset (Fin d) := {j}
  set A := J.filter fun _ => z = true
  have hA : A ⊆ J := filter_subset _ _
  have hcA : A.card = z.toNat := by cases z <;> simp [A, J]
  have key := card_Zfib J A hA κ
  rw [show J.card = 1 from card_singleton j, hcA] at key
  rw [← key]
  congr 1
  apply filter_congr
  intro Z _
  rw [inter_eq_iff hA]
  cases z <;> simp [A, J]

lemma sum_Z1 (j : Fin d) (κ : ℕ) (H : Bool → ℚ) :
    ∑ Z ∈ powersetCard κ (univ : Finset (Fin d)), H (decide (j ∈ Z)) =
      ∑ z, (cZ d κ 1 z.toNat : ℚ) * H z := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun Z : Finset (Fin d) => decide (j ∈ Z))
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_congr rfl (g := fun _ => H z) (fun Z hZ => by rw [(mem_filter.1 hZ).2])]
  rw [sum_const, card_Zfib1, nsmul_eq_mul]

lemma sum_states1 (j : Fin d) (κ : ℕ) (Φ : Bool → Bool → ℚ) :
    ∑ s ∈ St d κ, Φ (decide (j ∈ s.1)) (s.2 j) =
      2 ^ (d - 1) * ∑ z, (cZ d κ 1 z.toNat : ℚ) * ∑ b, Φ z b := by
  rw [St, sum_product]
  rw [sum_congr rfl fun Z _ => sum_o1 j (Φ (decide (j ∈ Z)))]
  rw [← mul_sum, sum_Z1 j κ (fun z => ∑ b, Φ z b)]

/-- `c` of the one dipole in `Z`. -/
def F1 (d κ : ℚ) : ℕ → ℚ
  | 0 => d - κ
  | _ => κ

theorem cZ1_spec (d κ c : ℕ) (hd : 1 ≤ d) (hc : c ≤ 1) :
    (cZ d κ 1 c : ℚ) * d = d.choose κ * F1 d κ c := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := ⟨d - 1, by omega⟩
  unfold cZ
  interval_cases c
  · simp only [zero_le, if_true, Nat.sub_zero, show N + 1 - 1 = N by omega, F1]
    have e0 := absorbB N κ
    push_cast at e0 ⊢
    linear_combination e0
  · rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · simp [F1]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 1 := ⟨κ - 1, by omega⟩
    simp only [show 1 ≤ K + 1 by omega, if_true, show N + 1 - 1 = N by omega,
      show K + 1 - 1 = K by omega, F1]
    have e0 := absorbA N K
    push_cast at e0 ⊢
    linear_combination e0

end OneDipole

/-! ## Pattern weights and pattern sums -/

/-- One label of one dipole. -/
def P1 (d κ : ℚ) : ℕ → ℚ
  | 0 => F1 d κ 0 / 2 / d
  | 1 => (F1 d κ 0 / 2 + F1 d κ 1) / d
  | _ => 0

/-- One label from each pair of one dipole. -/
def P2 (d κ : ℚ) : ℕ → ℚ
  | 1 => F1 d κ 0 / d
  | 2 => F1 d κ 1 / d
  | _ => 0

/-- The weight of a dipole pattern with `J` dipoles and `L` dipole labels. -/
def Psel (J L : ℕ) (d κ : ℚ) (h : ℕ) : ℚ :=
  if J = 0 then (if h = 0 then 1 else 0)
  else if J = 1 then (if L = 1 then P1 d κ h else P2 d κ h)
  else if J = 2 then (if L = 2 then wU d κ false h else wD d κ h)
  else wG d κ h

/-- Contribution of a dipole label `(j, r)` in state `s`. -/
def dsd {d : ℕ} (s : Finset (Fin d) × (Fin d → Bool)) (j : Fin d) (r : Bool) : ℕ :=
  (decide (j ∈ s.1) || (s.2 j == r)).toNat

section Patterns

variable {d : ℕ}

theorem sum_P0 (φ : ℕ → ℚ) (base κ : ℕ) :
    ∑ s ∈ St d κ, φ base = (d.choose κ : ℚ) * 2 ^ d * ∑ h ∈ range 4, Psel 0 0 d κ h * φ (base + h) := by
  rw [sum_const, card_St, nsmul_eq_mul]
  simp [Psel, sum_range_succ]

theorem sum_P1 (φ : ℕ → ℚ) (base : ℕ) {κ : ℕ} (hd : 1 ≤ d) (j : Fin d) (r : Bool) :
    ∑ s ∈ St d κ, φ (base + dsd s j r) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ h ∈ range 4, P1 d κ h * φ (base + h) := by
  rw [show (∑ s ∈ St d κ, φ (base + dsd s j r)) = ∑ s ∈ St d κ,
      (fun z b : Bool => φ (base + (z || (b == r)).toNat)) (decide (j ∈ s.1)) (s.2 j) from rfl,
    sum_states1 j κ (fun z b : Bool => φ (base + (z || (b == r)).toNat))]
  have hD : (d : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have hc : ∀ c, c ≤ 1 → (cZ d κ 1 c : ℚ) = d.choose κ * F1 d κ c / d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ1_spec d κ c hd hc
  rw [pow_split d 1 hd]
  cases r <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false]
    norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), sum_range_succ, sum_range_zero, P1,
      Bool.toNat_true, Bool.toNat_false]
    field_simp
    ring

theorem sum_P2 (φ : ℕ → ℚ) (base : ℕ) {κ : ℕ} (hd : 1 ≤ d) (j : Fin d) (r r' : Bool) (hr : r ≠ r') :
    ∑ s ∈ St d κ, φ (base + (dsd s j r + dsd s j r')) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ h ∈ range 4, P2 d κ h * φ (base + h) := by
  obtain rfl : r' = !r := by cases r <;> cases r' <;> simp_all
  rw [show (∑ s ∈ St d κ, φ (base + (dsd s j r + dsd s j (!r)))) = ∑ s ∈ St d κ,
      (fun z b : Bool => φ (base + ((z || (b == r)).toNat + (z || (b == !r)).toNat)))
        (decide (j ∈ s.1)) (s.2 j) from rfl,
    sum_states1 j κ (fun z b : Bool => φ (base + ((z || (b == r)).toNat + (z || (b == !r)).toNat)))]
  have hD : (d : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have hc : ∀ c, c ≤ 1 → (cZ d κ 1 c : ℚ) = d.choose κ * F1 d κ c / d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ1_spec d κ c hd hc
  rw [pow_split d 1 hd]
  cases r <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false]
    norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), sum_range_succ, sum_range_zero, P2,
      Bool.toNat_true, Bool.toNat_false]
    field_simp
    ring

lemma labC_lp (uO : Bool) (Z : Finset (Fin d)) (o : Fin d → Bool) (j : Fin d) (r e : Bool) :
    (if labC uO Z o (lp j r e) = 1 then 1 else 0) = (decide (j ∈ Z) || (o j == r)).toNat := by
  have hs : sideW uO Z o (some (j, r, e)) = (decide (j ∈ Z) || (o j == r)) := rfl
  show (if (if sideW uO Z o (some (j, r, e)) = true then (1 : Fin 3) else 2) = 1 then 1 else 0) = _
  rw [← hs]
  cases sideW uO Z o (some (j, r, e)) <;> decide

lemma labC_lu (Z : Finset (Fin d)) (o : Fin d → Bool) :
    (if labC false Z o (lu : Lbl d) = 1 then 1 else 0) = 0 := by
  simp [labC, lu, sideW]

theorem sum_P11 (φ : ℕ → ℚ) (base : ℕ) {κ : ℕ} (hd : 2 ≤ d) {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂)
    (r₁ r₂ : Bool) :
    ∑ s ∈ St d κ, φ (base + (dsd s j₁ r₁ + dsd s j₂ r₂)) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ h ∈ range 4, wU d κ false h * φ (base + h) := by
  have h := sumU (fun h => φ (base + h)) false hd h12 r₁ false r₂ false (κ := κ)
  beta_reduce at h
  rw [← h]
  refine sum_congr rfl fun s _ => ?_
  congr 2
  rw [card_filter_three (by simp [lu, lp]) (by simp [lu, lp]) (by simp [lp, h12]), labC_lu,
    labC_lp, labC_lp]
  simp [dsd]

theorem sum_P21 (φ : ℕ → ℚ) (base : ℕ) {κ : ℕ} (hd : 2 ≤ d) {j j' : Fin d} (hj : j ≠ j')
    (r r' r'' : Bool) (hr : r ≠ r') :
    ∑ s ∈ St d κ, φ (base + (dsd s j r + dsd s j r' + dsd s j' r'')) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ h ∈ range 4, wD d κ h * φ (base + h) := by
  have h := sumDiag (fun h => φ (base + h)) false hd hj false false r'' false (κ := κ)
  beta_reduce at h
  rw [← h]
  refine sum_congr rfl fun s _ => ?_
  congr 2
  rw [card_filter_three (by simp [lp]) (by simp [lp, hj]) (by simp [lp, hj]), labC_lp, labC_lp,
    labC_lp]
  obtain rfl : r' = !r := by cases r <;> cases r' <;> simp_all
  cases r <;> simp [dsd] <;> omega

theorem sum_P111 (φ : ℕ → ℚ) (base : ℕ) {κ : ℕ} (hd : 3 ≤ d) {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂)
    (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (r₁ r₂ r₃ : Bool) :
    ∑ s ∈ St d κ, φ (base + (dsd s j₁ r₁ + dsd s j₂ r₂ + dsd s j₃ r₃)) =
      (d.choose κ : ℚ) * 2 ^ d * ∑ h ∈ range 4, wG d κ h * φ (base + h) := by
  have h := sumGen (fun h => φ (base + h)) false hd h12 h13 h23 r₁ false r₂ false r₃ false (κ := κ)
  beta_reduce at h
  rw [← h]
  refine sum_congr rfl fun s _ => ?_
  congr 2
  rw [card_filter_three (by simp [lp, h12]) (by simp [lp, h13]) (by simp [lp, h23]), labC_lp,
    labC_lp, labC_lp]
  rfl

end Patterns

/-! ## The layout of `Fin (12t+28)` -/

section Layout

variable (t : ℕ)

lemma nStar_eq : Spec.nStar (12 * t + 28) = 4 := by
  unfold Spec.nStar
  rw [if_pos (by omega)]

lemma nSpec_eq : Spec.nSpec (12 * t + 28) = 7 := by
  unfold Spec.nSpec Spec.nTri Spec.nPairs
  rw [nStar_eq, if_pos (by omega)]

lemma cid_eq {v : ℕ} (hv : 16 ≤ v) : Spec.cid (12 * t + 28) v = 2 + (v - 16) / 4 := by
  unfold Spec.cid Spec.pidx
  rw [nStar_eq, nSpec_eq]
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- The dipole of a label `i ≥ 16`. -/
def jN (i : ℕ) : Fin (3 * t + 3) := ⟨min ((i - 16) / 4) (3 * t + 2), by omega⟩

/-- The pair (within its dipole) of a label `i ≥ 16`. -/
def rN (i : ℕ) : Bool := decide ((i - 16) / 2 % 2 = 1)

/-- Side of a label `i ≠ 0` (`true` = out-side `O`). -/
def sideN (uO : Bool) (c : ℕ → Bool) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool))
    (i : ℕ) : Bool :=
  if i = 1 then uO else if i < 16 then c ((i - 2) / 2) else
    (decide (jN t i ∈ s.1) || (s.2 (jN t i) == rN i))

/-- The class labelling of a state: `0` the anchor, `1` out-side, `2` in-side. -/
def labN (uO : Bool) (c : ℕ → Bool) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool))
    (v : Fin (12 * t + 28)) : Fin 3 :=
  if v.val = 0 then 0 else if sideN t uO c s v.val then 1 else 2

lemma jN_val {i : ℕ} (h : i < 12 * t + 28) : (jN t i).val = (i - 16) / 4 := by
  simp only [jN]; omega

end Layout

/-! ## The dipole part of a triangle -/

section Dip

variable (t : ℕ)

/-- Two labels of one pair: never both in a triangle. -/
lemma rN_ne {v w : ℕ} (hv : 16 ≤ v) (hw : 16 ≤ w) (hj : (v - 16) / 4 = (w - 16) / 4)
    (hp : (v - 2) / 2 ≠ (w - 2) / 2) : rN v ≠ rN w := by
  unfold rN
  intro h
  apply hp
  have : ((v - 16) / 2 % 2 = 1 ↔ (w - 16) / 2 % 2 = 1) := by
    constructor <;> intro h' <;> simp_all [decide_eq_decide]
  omega

theorem sum_dip (φ : ℕ → ℚ) (base κ : ℕ) (Dp : Finset (Fin (12 * t + 28)))
    (hD : ∀ v ∈ Dp, 16 ≤ v.val) (hc : Dp.card ≤ 3)
    (hp : ∀ v ∈ Dp, ∀ w ∈ Dp, v ≠ w → (v.val - 2) / 2 ≠ (w.val - 2) / 2) :
    ∑ s ∈ St (3 * t + 3) κ, φ (base + ∑ v ∈ Dp, dsd s (jN t v.val) (rN v.val)) =
      ((3 * t + 3).choose κ : ℚ) * 2 ^ (3 * t + 3) *
        ∑ h ∈ range 4, Psel (Dp.image fun v => Spec.cid (12 * t + 28) v.val).card Dp.card
          ((3 * t + 3 : ℕ) : ℚ) κ h * φ (base + h) := by
  have hcid : ∀ v ∈ Dp, Spec.cid (12 * t + 28) v.val = 2 + (v.val - 16) / 4 :=
    fun v hv => cid_eq t (hD v hv)
  have hjeq : ∀ v ∈ Dp, ∀ w ∈ Dp, (jN t v.val = jN t w.val ↔ (v.val - 16) / 4 = (w.val - 16) / 4) := by
    intro v _ w _
    rw [Fin.ext_iff, jN_val t v.isLt, jN_val t w.isLt]
  have hcideq : ∀ v ∈ Dp, ∀ w ∈ Dp,
      (Spec.cid (12 * t + 28) v.val = Spec.cid (12 * t + 28) w.val ↔ jN t v.val = jN t w.val) := by
    intro v hv w hw
    rw [hcid v hv, hcid w hw, hjeq v hv w hw]
    omega
  interval_cases h : Dp.card
  · -- no dipole label
    rw [card_eq_zero.1 h]
    simp only [sum_empty, add_zero, image_empty, card_empty]
    exact sum_P0 φ base κ
  · -- one label
    obtain ⟨v, rfl⟩ := card_eq_one.1 h
    simp only [sum_singleton, image_singleton, card_singleton]
    rw [sum_P1 φ base (by omega) _ _]
    simp [Psel]
  · -- two labels
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 h
    have hv : v ∈ ({v, w} : Finset _) := by simp
    have hw : w ∈ ({v, w} : Finset _) := by simp
    simp only [sum_pair hvw]
    rw [image_insert, image_singleton]
    by_cases hj : jN t v.val = jN t w.val
    · have e := (hcideq v hv w hw).2 hj
      rw [e, insert_eq_of_mem (mem_singleton_self _), card_singleton]
      have hr := rN_ne (hD v hv) (hD w hw) ((hjeq v hv w hw).1 hj) (hp v hv w hw hvw)
      rw [hj, sum_P2 φ base (by omega) _ _ _ hr]
      simp [Psel]
    · have e : Spec.cid (12 * t + 28) v.val ≠ Spec.cid (12 * t + 28) w.val :=
        fun e => hj ((hcideq v hv w hw).1 e)
      rw [card_pair e, sum_P11 φ base (by omega) hj]
      simp [Psel]
  · -- three labels
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.1 h
    have hu : u ∈ ({u, v, w} : Finset _) := by simp
    have hv : v ∈ ({u, v, w} : Finset _) := by simp
    have hw : w ∈ ({u, v, w} : Finset _) := by simp
    simp only [sum_insert (show u ∉ ({v, w} : Finset (Fin (12 * t + 28))) by simp [huv, huw]),
      sum_pair hvw]
    rw [image_insert, image_insert, image_singleton]
    have hne3 : ¬ (jN t u.val = jN t v.val ∧ jN t u.val = jN t w.val) := by
      rintro ⟨h1, h2⟩
      have r1 := rN_ne (hD u hu) (hD v hv) ((hjeq u hu v hv).1 h1) (hp u hu v hv huv)
      have r2 := rN_ne (hD u hu) (hD w hw) ((hjeq u hu w hw).1 h2) (hp u hu w hw huw)
      have r3 := rN_ne (hD v hv) (hD w hw) ((hjeq v hv w hw).1 (h1.symm.trans h2)) (hp v hv w hw hvw)
      revert r1 r2 r3
      cases rN u.val <;> cases rN v.val <;> cases rN w.val <;> decide
    have c12 := hcideq u hu v hv
    have c13 := hcideq u hu w hw
    have c23 := hcideq v hv w hw
    set cu := Spec.cid (12 * t + 28) u.val
    set cv := Spec.cid (12 * t + 28) v.val
    set cw := Spec.cid (12 * t + 28) w.val
    by_cases j12 : jN t u.val = jN t v.val
    · have j13 : jN t u.val ≠ jN t w.val := fun h => hne3 ⟨j12, h⟩
      have j23 : jN t v.val ≠ jN t w.val := fun h => j13 (j12.trans h)
      have hr := rN_ne (hD u hu) (hD v hv) ((hjeq u hu v hv).1 j12) (hp u hu v hv huv)
      have e : ({cu, cv, cw} : Finset ℕ) = {cv, cw} := by
        rw [c12.2 j12, insert_eq_of_mem (mem_insert_self _ _)]
      rw [e, card_pair (fun e => j23 (c23.1 e))]
      rw [sum_congr rfl (g := fun s => φ (base + (dsd s (jN t u.val) (rN u.val) +
          dsd s (jN t u.val) (rN v.val) + dsd s (jN t w.val) (rN w.val))))
          (fun s _ => by rw [← j12]; ring_nf)]
      rw [sum_P21 φ base (by omega) j13 _ _ _ hr]
      simp [Psel]
    · by_cases j13 : jN t u.val = jN t w.val
      · have j23 : jN t v.val ≠ jN t w.val := fun h => j12 (j13.trans h.symm)
        have hr := rN_ne (hD u hu) (hD w hw) ((hjeq u hu w hw).1 j13) (hp u hu w hw huw)
        have e : ({cu, cv, cw} : Finset ℕ) = {cv, cw} := by
          rw [c13.2 j13, insert_eq_of_mem (mem_insert_of_mem (mem_singleton_self _))]
        rw [e, card_pair (fun e => j23 (c23.1 e))]
        rw [sum_congr rfl (g := fun s => φ (base + (dsd s (jN t u.val) (rN u.val) +
            dsd s (jN t u.val) (rN w.val) + dsd s (jN t v.val) (rN v.val))))
            (fun s _ => by rw [← j13]; ring_nf)]
        rw [sum_P21 φ base (by omega) (fun h => j12 h) _ _ _ hr]
        simp [Psel]
      · by_cases j23 : jN t v.val = jN t w.val
        · have hr := rN_ne (hD v hv) (hD w hw) ((hjeq v hv w hw).1 j23) (hp v hv w hw hvw)
          have e : ({cu, cv, cw} : Finset ℕ) = {cu, cw} := by
            rw [c23.2 j23, insert_eq_of_mem (s := ({cw} : Finset ℕ)) (mem_singleton_self _)]
          rw [e, card_pair (fun e => j13 (c13.1 e))]
          rw [sum_congr rfl (g := fun s => φ (base + (dsd s (jN t v.val) (rN v.val) +
              dsd s (jN t v.val) (rN w.val) + dsd s (jN t u.val) (rN u.val))))
              (fun s _ => by rw [← j23]; ring_nf)]
          rw [sum_P21 φ base (by omega) (fun h => j12 h.symm) _ _ _ hr]
          simp [Psel]
        · have e : ({cu, cv, cw} : Finset ℕ).card = 3 :=
            card_three (fun e => j12 (c12.1 e)) (fun e => j13 (c13.1 e)) (fun e => j23 (c23.1 e))
          rw [e]
          rw [sum_congr rfl (g := fun s => φ (base + (dsd s (jN t u.val) (rN u.val) +
              dsd s (jN t v.val) (rN v.val) + dsd s (jN t w.val) (rN w.val))))
              (fun s _ => by ring_nf)]
          rw [sum_P111 φ base (by omega) j12 j13 j23]
          simp [Psel]

end Dip

end Tuza32.Margin.C4
