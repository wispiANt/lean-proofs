module

public import OddHulls.D.Slide
public import OddHulls.Interface

/-! The directions `E h j = e(h + j)`, the decagon `deca`, and the area `big` of the hull of
decagons around given centres. `h` is a rotation, so that one search serves all positions. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Set Real
open EvenHulls (det dot area_segment length_projection_add area_generators compact_seg)
open scoped Pointwise

/-! ### Constants and directions -/

def t : ℝ := π / 5
def φ : ℝ := 2 * cos t
def s1 : ℝ := sin t
/-- Direction `j` in the frame turned by `h`. -/
def E (h j : ℤ) : Point := unit ((h + j : ℤ) * t)

theorem φ_sq : φ ^ 2 = φ + 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [φ, t, cos_pi_div_five]; linear_combination h5 / 4
theorem φ_bd : 1.618 < φ ∧ φ < 1.6181 := by
  have h1 : (2.236 : ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h2 : √5 < (2.2361 : ℝ) := by rw [Real.sqrt_lt'] <;> norm_num
  rw [φ, t, cos_pi_div_five]; constructor <;> linarith
theorem s1_pos : 0 < s1 := sin_pos_of_pos_of_lt_pi (by unfold t; positivity) (by unfold t; linarith [pi_pos])

theorem E_rec (h j : ℤ) : E h (j + 2) = φ • E h (j + 1) - E h j := by
  have h1 : (((h + (j + 2) : ℤ) : ℝ)) * t = ((h + (j + 1) : ℤ) : ℝ) * t + t := by push_cast; ring
  have h2 : (((h + j : ℤ) : ℝ)) * t = ((h + (j + 1) : ℤ) : ℝ) * t - t := by push_cast; ring
  ext <;> simp only [E, unit, h1, h2, φ, cos_add, sin_add, cos_sub, sin_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] <;> ring

theorem E_opp (h j : ℤ) : E h (j + 5) = -E h j := by
  have h1 : (((h + (j + 5) : ℤ) : ℝ)) * t = ((h + j : ℤ) : ℝ) * t + π := by push_cast; unfold t; ring
  ext <;> simp only [E, unit, h1, cos_add_pi, sin_add_pi, Prod.fst_neg, Prod.snd_neg]

theorem det_E (h i j : ℤ) : det (E h i) (E h j) = sin ((j - i : ℤ) * t) := by
  rw [show (((j - i : ℤ)) : ℝ) * t = ((h + j : ℤ) : ℝ) * t - ((h + i : ℤ) : ℝ) * t by push_cast; ring, sin_sub]
  simp only [det, E, unit]; ring

/-- `|sin (j t)|` in units of `sin t`: 0, 1, φ, φ, 1 for `j = 0, …, 4` mod 5. -/
def absin (j : ℤ) : ℝ := if j % 5 = 0 then 0 else if j % 5 = 1 ∨ j % 5 = 4 then 1 else φ

theorem abs_sin (j : ℤ) : |sin (j * t)| = absin j * s1 := by
  have per : ∀ (q : ℤ) (x : ℝ), |sin (x + q * π)| = |sin x| := fun q x => by
    rw [sin_add_int_mul_pi, abs_mul, abs_zpow]; simp
  have e : (j : ℝ) * t = ((j % 5 : ℤ) : ℝ) * t + ((j / 5 : ℤ) : ℝ) * π := by
    have : (j : ℝ) = ((j % 5 : ℤ) : ℝ) + 5 * ((j / 5 : ℤ) : ℝ) := by exact_mod_cast (Int.emod_add_mul_ediv j 5).symm
    rw [this]; unfold t; ring
  have h2 : sin (2 * t) = φ * s1 := by rw [sin_two_mul, φ, s1]; ring
  have hp := s1_pos
  have hφ := φ_bd
  rw [e, per]
  have : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
  rcases this with h | h | h | h | h <;> simp only [absin, h]
  · simp
  · simpa [s1] using hp.le
  · norm_num; rw [h2]; exact abs_of_pos (by nlinarith)
  · norm_num; rw [show 3 * t = π - 2 * t by unfold t; ring, sin_pi_sub, h2]; exact abs_of_pos (by nlinarith)
  · norm_num; rw [show 4 * t = π - t by unfold t; ring, sin_pi_sub]; exact abs_of_pos hp

theorem abs_det_E (h i j : ℤ) : |det (E h i) (E h j)| = absin (j - i) * s1 := by rw [det_E, abs_sin]

/-! ### Widths -/

theorem wid_le {v : Point} {N : Set Point} {lo hi : ℝ} (hle : lo ≤ hi) (H : ∀ p ∈ N, lo ≤ det v p ∧ det v p ≤ hi) :
    wid v (convexHull ℝ N) ≤ hi - lo := by
  let L : Point →ₗ[ℝ] ℝ := v.1 • LinearMap.snd ℝ ℝ ℝ - v.2 • LinearMap.fst ℝ ℝ ℝ
  have : (fun x => det v x) '' convexHull ℝ N ⊆ Icc lo hi := by
    change L '' _ ⊆ _
    rw [LinearMap.image_convexHull]
    exact convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact H p hp) (convex_Icc ..)
  refine (measureReal_mono this (by simp [Real.volume_Icc])).trans_eq ?_
  rw [Real.volume_real_Icc_of_le hle]

theorem wid_smul {c : ℝ} (hc : 0 ≤ c) (v : Point) (K : Set Point) : wid (c • v) K = c * wid v K := by
  have : (fun x => det (c • v) x) '' K = c • ((fun x => det v x) '' K) := by
    rw [← image_smul, image_image]
    refine image_congr fun x _ => ?_
    simp [det]; ring
  rw [wid, this, Measure.real, Measure.addHaar_smul]
  simp [wid, Measure.real, abs_of_nonneg hc, hc]

theorem wid_seg (v e : Point) : wid v (segment ℝ 0 e) = |det v e| := by
  let L : Point →ₗ[ℝ] ℝ := v.1 • LinearMap.snd ℝ ℝ ℝ - v.2 • LinearMap.fst ℝ ℝ ℝ
  change volume.real (L '' _) = _
  have : L '' segment ℝ 0 e = segment ℝ (L 0) (L e) := image_segment ℝ L.toAffineMap 0 e
  rw [this, map_zero, segment_eq_uIcc, Real.volume_real_interval, sub_zero]; rfl

/-- A zonotope: base point plus segments. -/
def zono (p : Point) (v : ℕ → Point) (n : ℕ) : Set Point := {p} + ∑ i ∈ Finset.range n, segment ℝ (0 : Point) (v i)

theorem zono_basic (p : Point) (v : ℕ → Point) (n : ℕ) :
    IsCompact (zono p v n) ∧ Convex ℝ (zono p v n) ∧ (zono p v n).Nonempty :=
  have h := area_generators (isCompact_singleton (x := (0 : Point))) (convex_singleton _) (singleton_nonempty _) p v n
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem zono_succ (p : Point) (v : ℕ → Point) (n : ℕ) : zono p v (n + 1) = zono p v n + segment ℝ 0 (v n) := by
  rw [zono, Finset.sum_range_succ, ← add_assoc]; rfl

theorem zono_wid (u p : Point) (v : ℕ → Point) (n : ℕ) : wid u (zono p v n) = ∑ i ∈ Finset.range n, |det u (v i)| := by
  induction n with
  | zero => simp [zono, wid, Measure.real]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := zono_basic p v n
    rw [zono_succ, wid, length_projection_add h1 h2 h3 (compact_seg _) (convex_segment ..) ⟨0, left_mem_segment ..⟩,
      Finset.sum_range_succ, ← ih, ← wid_seg]; rfl

theorem zono_area (p : Point) (v : ℕ → Point) (n : ℕ) :
    volume.real (zono p v n) = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, |det (v j) (v i)| := by
  induction n with
  | zero => simp [zono, Measure.real, Measure.volume_eq_prod]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := zono_basic p v n
    rw [zono_succ, area_segment h1 h2, Finset.sum_range_succ, ← ih, ← zono_wid _ p]; rfl

/-! ### The decagon with corners `r e_j` -/

/-- The decagon: sides are `r² = 2 - φ` times the directions. -/
def deca (h : ℤ) : Set Point := zono ((φ - 1) • E h 0) (fun i => (2 - φ) • E h (i + 3)) 5

theorem deca_step (h j : ℤ) : (φ - 1) • E h (j + 1) = (φ - 1) • E h j + (2 - φ) • E h (j + 3) := by
  have h1 := E_rec h j
  have h2 := E_rec h (j + 1)
  rw [show j + 1 + 2 = j + 3 by ring, show j + 1 + 1 = j + 2 by ring, h1] at h2
  have hφ := φ_sq
  rw [h2]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  · linear_combination (((E h (j+1)).1 - (E h j).1) + (φ - 2) * (E h (j+1)).1) * hφ
  · linear_combination (((E h (j+1)).2 - (E h j).2) + (φ - 2) * (E h (j+1)).2) * hφ

theorem deca_corner (h j : ℤ) : (φ - 1) • E h j ∈ deca h := by
  have mem : ∀ S : ℕ → Prop, [DecidablePred S] → (φ - 1) • E h 0 + (∑ i ∈ Finset.range 5, if S i then
      (2 - φ) • E h (i + 3) else 0) ∈ deca h := fun S _ =>
    add_mem_add rfl (finsetSum_mem_finsetSum _ _ _ fun i _ => by
      split_ifs; exacts [right_mem_segment .., left_mem_segment ..])
  have per : ∀ q : ℕ, ∀ i : ℤ, E h (i + 10 * q) = E h i := fun q i => by
    induction q with
    | zero => simp
    | succ q ih => rw [show i + 10 * ((q + 1 : ℕ) : ℤ) = i + 10 * q + 5 + 5 by push_cast; ring, E_opp, E_opp, ih, neg_neg]
  have red : E h j = E h (j % 10) := by
    have hq := Int.emod_add_mul_ediv j 10
    rcases le_total 0 (j / 10) with h1 | h1
    · obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le h1
      rw [← per q (j % 10), ← hq', hq]
    · obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h1)
      rw [← per q j, ← hq']; congr 1; linarith
  have s0 := deca_step h 0
  have s1 := deca_step h 1
  have s2 := deca_step h 2
  have s3 := deca_step h 3
  have s4 := deca_step h 4
  have o0 := E_opp h 0
  have o1 := E_opp h 1
  have o2 := E_opp h 2
  have o3 := E_opp h 3
  have o4 := E_opp h 4
  norm_num at s0 s1 s2 s3 s4 o0 o1 o2 o3 o4
  rw [red]
  have h1 : 0 ≤ j % 10 ∧ j % 10 < 10 := by omega
  generalize j % 10 = i at h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1.1
  have hn : n < 10 := by omega
  have fin : ∀ x y : Point, x.1 = y.1 → x.2 = y.2 → x = y := fun _ _ => Prod.ext
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    smul_eq_mul] at s0 s1 s2 s3 s4 o0 o1 o2 o3 o4
  rcases lt_or_ge n 5 with h5 | h5
  · convert mem (fun i => i < n) using 1
    apply fin <;> interval_cases n <;> norm_num [Finset.sum_range_succ] <;> linarith
  · convert mem (fun i => n ≤ i + 5) using 1
    simp only [o0] at s2 s4
    simp only [o1] at s3
    simp only [o2] at s4
    apply fin <;> interval_cases n <;> norm_num [Finset.sum_range_succ] <;> simp only [o0, o1, o2, o3, o4] <;> linarith

end OddHulls.D
