module

public import Joined.LastTools.Esymm

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Coefficient of the weight difference for two given labels in a design of size (k+1). -/
noncomputable def inclusionCoefficient (M : Finset α) (w : α → ℝ) (k : ℕ)
    (x y : α) : ℝ :=
  es ((M.erase x).erase y) w k / es M w (k + 1)

theorem inclusion_difference (M : Finset α) (w : α → ℝ) (k : ℕ)
    {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    wincl M w (k + 1) {x} - wincl M w (k + 1) {y} =
      (w x - w y) * inclusionCoefficient M w k x y := by
  rw [wincl_sub_wincl hx hy hxy, inclusionCoefficient, mul_div_assoc]

omit [DecidableEq α] in
private theorem es_mono_set {M A : Finset α} {w : α → ℝ}
    (hAM : A ⊆ M) (hw : ∀ x ∈ M, 0 ≤ w x) (k : ℕ) :
    es A w k ≤ es M w k :=
  sum_le_sum_of_subset_of_nonneg (powersetCard_mono hAM) fun _ hT _ =>
    prod_nonneg fun x hx => hw x ((mem_powersetCard.mp hT).1 hx)

/-- Exact finite form of the relative estimate in (25.2). Here `e` is the
number of marks times a weight bound, divided by the total weight. -/
theorem inclusionCoefficient_bounds (M : Finset α) (w : α → ℝ) (k : ℕ)
    (B : ℝ) (hw : ∀ x ∈ M, 0 < w x) (hB : ∀ x ∈ M, w x ≤ B)
    (hk : k + 1 ≤ M.card) {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y)
    (he : ((k : ℝ) + 1) * B / (∑ z ∈ M, w z) ≤ 1 / 4) :
    let S := ∑ z ∈ M, w z
    let e := ((k : ℝ) + 1) * B / S
    (1 - 3 * e) * ((k : ℝ) + 1) / S ≤ inclusionCoefficient M w k x y ∧
    inclusionCoefficient M w k x y ≤ (1 + 2 * e) * ((k : ℝ) + 1) / S := by
  dsimp only
  let S := ∑ z ∈ M, w z
  let e := ((k : ℝ) + 1) * B / S
  change (1 - 3 * e) * ((k : ℝ) + 1) / S ≤ inclusionCoefficient M w k x y ∧
    inclusionCoefficient M w k x y ≤ (1 + 2 * e) * ((k : ℝ) + 1) / S
  change e ≤ 1 / 4 at he
  have hs : 0 < S := sum_pos (fun z hz => hw z hz) ⟨x, hx⟩
  have hb : 0 ≤ B := (hw x hx).le.trans (hB x hx)
  have he0 : 0 ≤ e := div_nonneg (mul_nonneg (by positivity) hb) hs.le
  have hes : e * S = ((k : ℝ) + 1) * B := div_mul_cancel₀ _ hs.ne'
  have hw0 : ∀ z ∈ M, 0 ≤ w z := fun z hz => (hw z hz).le
  have hy' : y ∈ M.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hsubset : (M.erase x).erase y ⊆ M := (erase_subset _ _).trans (erase_subset _ _)
  have hden := es_pos hw hk
  have hnum := es_nonneg hw0 k
  have hloss : (1 - 3 * e) * es M w k ≤ es ((M.erase x).erase y) w k := by
    cases k with
    | zero =>
      simp only [es_zero, mul_one]
      linarith
    | succ j =>
      have hcount := le_es_succ hw0 hB j
      change (S - (j : ℝ) * B) * es M w j ≤ ((j : ℝ) + 1) * es M w (j + 1) at hcount
      have hSj : S * (1 - e) ≤ S - (j : ℝ) * B := by
        push_cast at hes
        nlinarith
      have hstep : S * (1 - e) * es M w j ≤ ((j : ℝ) + 1) * es M w (j + 1) :=
        (mul_le_mul_of_nonneg_right hSj (es_nonneg hw0 j)).trans hcount
      have hstep' := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * B by positivity)
      have hfactor : 2 * B * (((j : ℝ) + 1) * es M w (j + 1)) ≤
          3 * e * es M w (j + 1) * (S * (1 - e)) := by
        have hCoef : 2 * B * ((j : ℝ) + 1) ≤ 3 * e * (S * (1 - e)) := by
          push_cast at hes
          nlinarith [mul_nonneg hs.le (mul_nonneg he0 (show 0 ≤ 1 - 4 * e by linarith))]
        nlinarith [mul_le_mul_of_nonneg_right hCoef (es_nonneg hw0 (j + 1))]
      have hremove : 2 * B * es M w j ≤ 3 * e * es M w (j + 1) := by
        apply (mul_le_mul_iff_of_pos_right (mul_pos hs (by linarith : 0 < 1 - e))).mp
        calc
          _ = 2 * B * (S * (1 - e) * es M w j) := by ring
          _ ≤ _ := hstep'.trans hfactor
      have hxLoss : w x * es (M.erase x) w j ≤ B * es M w j :=
        mul_le_mul (hB x hx) (es_mono_set (erase_subset _ _) hw0 j)
          (es_nonneg (fun z hz => hw0 z (mem_of_mem_erase hz)) j) hb
      have hyLoss : w y * es ((M.erase x).erase y) w j ≤ B * es M w j :=
        mul_le_mul (hB y hy) (es_mono_set hsubset hw0 j)
          (es_nonneg (fun z hz => hw0 z (hsubset hz)) j) hb
      have hsplit : es M w (j + 1) = es ((M.erase x).erase y) w (j + 1) +
          w y * es ((M.erase x).erase y) w j + w x * es (M.erase x) w j := by
        rw [es_erase hx, es_erase hy']
      nlinarith
  have hlow := es_succ_le hw0 k
  have hhigh := le_es_succ hw0 hB k
  have hpos : 0 ≤ 1 - 3 * e := by linarith
  constructor
  · unfold inclusionCoefficient
    rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hs]
    calc
      _ = (1 - 3 * e) * (((k : ℝ) + 1) * es M w (k + 1)) := by ring
      _ ≤ (1 - 3 * e) * (S * es M w k) := mul_le_mul_of_nonneg_left hlow hpos
      _ ≤ _ := by
        rw [mul_left_comm, mul_comm (es ((M.erase x).erase y) w k) S]
        exact mul_le_mul_of_nonneg_left hloss hs.le
  · unfold inclusionCoefficient
    rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hs]
    have hSk : S * (1 - e) ≤ S - (k : ℝ) * B := by nlinarith
    have hscale : 1 ≤ (1 + 2 * e) * (1 - e) := by nlinarith [sq_nonneg e, mul_nonneg he0 (show 0 ≤ 1 - 2 * e by linarith)]
    have hE : 0 ≤ S * es M w k := mul_nonneg hs.le hnum
    have hh : S * (1 - e) * es M w k ≤ ((k : ℝ) + 1) * es M w (k + 1) :=
      (mul_le_mul_of_nonneg_right hSk hnum).trans hhigh
    calc
      _ ≤ es M w k * S := mul_le_mul_of_nonneg_right (es_mono_set hsubset hw0 k) hs.le
      _ ≤ (1 + 2 * e) * (S * (1 - e) * es M w k) := by
        calc
          _ = 1 * (S * es M w k) := by ring
          _ ≤ ((1 + 2 * e) * (1 - e)) * (S * es M w k) :=
            mul_le_mul_of_nonneg_right hscale hE
          _ = _ := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 + 2 * e by linarith)

end WindowTree
