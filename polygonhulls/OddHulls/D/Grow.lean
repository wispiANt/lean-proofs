module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OddHulls.D.Decagon

/-! The hull of decagons when cells are added one at a time. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Set Real
open EvenHulls (det dot area_generators)
open scoped Pointwise

theorem det_smul_right (v x : Point) (c : ℝ) : det v (c • x) = c * det v x := by simp [det]; ring
theorem det_smul_left (v x : Point) (c : ℝ) : det (c • v) x = c * det v x := by simp [det]; ring
theorem det_add_right (v x y : Point) : det v (x + y) = det v x + det v y := by simp [det]; ring

theorem deca_basic (h : ℤ) : IsCompact (deca h) ∧ Convex ℝ (deca h) ∧ (deca h).Nonempty := zono_basic ..

theorem deca_wid (h a : ℤ) : wid (E h a) (deca h) = 2 * s1 := by
  have hφ := φ_sq; have h2 := φ_bd
  have e : ∀ i : ℕ, |det (E h a) ((2 - φ) • E h (i + 3))| = (2 - φ) * (absin (i + 3 - a) * s1) := fun i => by
    rw [det_smul_right, abs_mul, abs_det_E, abs_of_pos (by linarith)]
  rw [deca, zono_wid]
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul]
  have : ∑ i ∈ Finset.range 5, absin (i + 3 - a) = 2 + 2 * φ := by
    have : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, absin, Int.sub_emod _ a, h] <;>
      norm_num <;> ring
  rw [this]; linear_combination (-2 * s1) * hφ

theorem deca_area (h : ℤ) : volume.real (deca h) = (10 - 5 * φ) * s1 := by
  have hφ := φ_sq; have h2 := φ_bd
  rw [deca, zono_area]
  have e : ∀ i j : ℕ, |det ((2 - φ) • E h (j + 3)) ((2 - φ) • E h (i + 3))| = (2 - φ) ^ 2 * s1 * absin (i - j) := fun i j => by
    rw [det_smul_right, det_smul_left, abs_mul, abs_mul, abs_det_E, abs_of_pos (by linarith)]
    rw [show (i + 3 - (j + 3) : ℤ) = i - j by ring]; ring
  simp only [e, Finset.sum_range_succ, Finset.sum_range_zero, absin]
  norm_num
  linear_combination (5 * s1 * φ - 10 * s1) * hφ

/-- Doubled area of the hull of the decagons around the points of `N`. -/
def big (h : ℤ) (N : Set Point) : ℝ := 2 * volume.real (convexHull ℝ N + deca h)

theorem big_formula (h : ℤ) {N : Set Point} (hf : N.Finite) (hn : N.Nonempty) :
    big h N = 2 * volume.real (convexHull ℝ N) + 2 * (2 - φ) * (∑ i ∈ Finset.range 5, wid (E h (i + 3)) (convexHull ℝ N)) +
      (20 - 10 * φ) * s1 := by
  have := (area_generators (hf.isCompact_convexHull ℝ) (convex_convexHull ℝ N) hn.convexHull ((φ - 1) • E h 0)
    (fun i => (2 - φ) • E h (i + 3)) 5).2.2.2
  have e : ∀ i ∈ Finset.range 5, volume.real ((fun x => det ((2 - φ) • E h (i + 3)) x) '' convexHull ℝ N) =
      (2 - φ) * wid (E h (i + 3)) (convexHull ℝ N) := fun i _ => wid_smul (by linarith [φ_bd]) _ _
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at this
  have h2 := deca_area h
  simp only [deca, zono] at h2
  rw [h2] at this
  rw [big, deca, zono, this]; ring

theorem wid_add (v : Point) {K P : Set Point} (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hp : IsCompact P) (hq : Convex ℝ P) (ho : P.Nonempty) : wid v (K + P) = wid v K + wid v P :=
  EvenHulls.length_projection_add hk hc hn hp hq ho v

/-- One more centre next to an old one. -/
theorem big_insert (h : ℤ) {N : Set Point} (hf : N.Finite) {R : Point} (hR : R ∈ N) (v : Point) :
    big h (insert (R + v) N) ≤ big h N + wid v (convexHull ℝ N) + 2 * wid v (deca h) := by
  obtain ⟨d1, d2, d3⟩ := deca_basic h
  have k1 := hf.isCompact_convexHull ℝ
  have k2 := convex_convexHull ℝ N
  have k3 : (convexHull ℝ N).Nonempty := ⟨R, subset_convexHull ℝ N hR⟩
  have s := slide (k1.add d1) (k2.add d2) (isCompact_singleton.add d1) ((convex_singleton R).add d2)
    ((singleton_nonempty R).add d3) (add_subset_add_right (singleton_subset_iff.2 (subset_convexHull ℝ N hR))) v
  have w1 : wid v ({R} + deca h) = wid v (deca h) := by
    rw [wid_add v isCompact_singleton (convex_singleton R) (singleton_nonempty R) d1 d2 d3]
    simp [wid, Measure.real]
  rw [w1, wid_add v k1 k2 k3 d1 d2 d3] at s
  have sub : convexHull ℝ (insert (R + v) N) + deca h ⊆
      convexHull ℝ ((convexHull ℝ N + deca h) ∪ (fun x => x + v) '' ({R} + deca h)) := by
    rw [← d2.convexHull_eq, ← convexHull_add, d2.convexHull_eq]
    refine convexHull_mono ?_
    rintro _ ⟨p, hp, d, hd, rfl⟩
    rcases hp with rfl | hp
    · exact .inr ⟨R + d, ⟨R, rfl, d, hd, rfl⟩, by abel_nf⟩
    · exact .inl ⟨p, subset_convexHull ℝ N hp, d, hd, rfl⟩
  have fin : volume (convexHull ℝ ((convexHull ℝ N + deca h) ∪ (fun x => x + v) '' ({R} + deca h))) ≠ ⊤ := by
    have b1 := (k1.add d1).isBounded
    have b2 := ((isCompact_singleton (x := R)).add d1).image (f := fun x => x + v) (by fun_prop) |>.isBounded
    exact (isBounded_convexHull.2 (b1.union b2)).measure_lt_top.ne
  have := measureReal_mono sub fin
  unfold big; linarith

/-- `N` arises from `N₀` by adding `j` centres one after the other, each one step from an old one. -/
inductive Grow (h : ℤ) (N₀ : Set Point) : ℕ → Set Point → Prop
  | start : Grow h N₀ 0 N₀
  | add {j : ℕ} {N : Set Point} {R : Point} (b : ℤ) : Grow h N₀ j N → R ∈ N → Grow h N₀ (j + 1) (insert (R + E h b) N)

/-- Sum of `|sin|` over pairs of steps, `x a` steps on line `a`, in units of `sin t`. -/
def pr (x : Fin 5 → ℕ) : ℝ := ∑ a, ((x a : ℝ) * x (a + 1) + φ * (x a * x (a + 2)))
/-- What the steps add to the width across line `a`. -/
def wd (x : Fin 5 → ℕ) (a : Fin 5) : ℝ := x (a + 1) + x (a + 4) + φ * (x (a + 2) + x (a + 3))

theorem pr_add (x : Fin 5 → ℕ) (a : Fin 5) : pr (x + Pi.single a 1) = pr x + wd x a := by
  fin_cases a <;> simp [pr, wd, Fin.sum_univ_five, Pi.single_apply] <;> ring

theorem wd_add (x : Fin 5 → ℕ) (a b : Fin 5) : wd (x + Pi.single b 1) a = wd x a + absin (b.val - a.val) := by
  fin_cases a <;> fin_cases b <;> simp [wd, absin] <;> ring

/-- All points lie in a strip of width `w` across `E a`. -/
def Strip (h : ℤ) (a : ℤ) (N : Set Point) (w : ℝ) : Prop :=
  ∃ lo hi : ℝ, lo ≤ hi ∧ (∀ p ∈ N, lo ≤ det (E h a) p ∧ det (E h a) p ≤ hi) ∧ hi - lo ≤ w

theorem Strip.wid {h a : ℤ} {N : Set Point} {w : ℝ} (H : Strip h a N w) : wid (E h a) (convexHull ℝ N) ≤ w := by
  obtain ⟨lo, hi, h1, h2, h3⟩ := H
  exact (wid_le h1 h2).trans h3

theorem Strip.insert {h a : ℤ} {N : Set Point} {w : ℝ} (H : Strip h a N w) {R : Point} (hR : R ∈ N) (b : ℤ) :
    Strip h a (insert (R + E h b) N) (w + absin (b - a) * s1) := by
  obtain ⟨lo, hi, h1, h2, h3⟩ := H
  rw [← abs_det_E h a b]
  set d := det (E h a) (E h b)
  refine ⟨lo - (|d| - d) / 2, hi + (|d| + d) / 2, ?_, ?_, by linarith⟩
  · linarith [abs_nonneg d]
  · have := h2 R hR
    have := neg_abs_le d; have := le_abs_self d
    rintro p (rfl | hp)
    · rw [det_add_right]; constructor <;> linarith
    · have := h2 p hp; constructor <;> linarith

theorem E_mod (h b : ℤ) : E h b = E h (b % 5) ∨ E h b = -E h (b % 5) := by
  have key : ∀ q : ℕ, ∀ i : ℤ, E h (i + 5 * q) = E h i ∨ E h (i + 5 * q) = -E h i := fun q i => by
    induction q with
    | zero => left; simp
    | succ q ih =>
      rw [show i + 5 * ((q + 1 : ℕ) : ℤ) = i + 5 * q + 5 by push_cast; ring, E_opp]
      rcases ih with h | h <;> simp [h]
  have hq := Int.emod_add_mul_ediv b 5
  rcases le_total 0 (b / 5) with h1 | h1
  · obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le h1
    have := key q (b % 5); rwa [← hq', hq] at this
  · obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h1)
    have := key q b
    rw [← hq', show b + 5 * -(b / 5) = b % 5 by linarith] at this
    rcases this with h | h <;> simp [h]

theorem wid_neg (v : Point) (K : Set Point) : wid (-v) K = wid v K := by
  have : (fun x => det (-v) x) '' K = Neg.neg '' ((fun x => det v x) '' K) := by
    rw [image_image]; refine image_congr fun x _ => ?_; simp [det]; ring
  rw [wid, this, Set.image_neg_eq_neg, Measure.real, Measure.measure_neg]; rfl

/-- **Completion bound**. `x a` counts the steps on line `a`. -/
theorem Grow.bound {h : ℤ} {N₀ : Set Point} (hf : N₀.Finite) {w : Fin 5 → ℝ}
    (hw : ∀ a : Fin 5, Strip h a.val N₀ (w a)) {j : ℕ} {N : Set Point} (H : Grow h N₀ j N) :
    N.Finite ∧ ∃ x : Fin 5 → ℕ, ∑ a, x a = j ∧
      big h N ≤ big h N₀ + (4 * j + pr x) * s1 + ∑ a, x a * w a ∧
      ∀ a : Fin 5, Strip h a.val N (w a + wd x a * s1) := by
  induction H with
  | start => exact ⟨hf, 0, by simp, by simp [pr], fun a => by simpa [wd] using hw a⟩
  | @add j N R b hG hR ih =>
    obtain ⟨hN, x, h1, h2, h3⟩ := ih
    have hb : (b % 5).toNat < 5 := by omega
    set a : Fin 5 := ⟨(b % 5).toNat, hb⟩
    have ha : ((a.val : ℕ) : ℤ) = b % 5 := by simp only [a]; omega
    have hE : wid (E h b) (convexHull ℝ N) = wid (E h a.val) (convexHull ℝ N) := by
      rw [ha]; rcases E_mod h b with e | e <;> rw [e]
      rw [wid_neg]
    refine ⟨hN.insert _, x + Pi.single a 1, ?_, ?_, fun c => ?_⟩
    · simp [Finset.sum_add_distrib, h1]
    · have := big_insert h hN hR (E h b)
      have := (h3 a).wid
      rw [deca_wid, hE] at *
      have e : ∑ c, (((x + Pi.single a 1 : Fin 5 → ℕ) c : ℕ) : ℝ) * w c = ∑ c, (x c : ℝ) * w c + w a := by
        simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
      rw [pr_add, e]; push_cast; linarith
    · have := (h3 c).insert hR b
      rw [wd_add, ha]
      have e : absin (b - c.val) = absin (b % 5 - c.val) := by
        simp only [absin, Int.sub_emod b, Int.sub_emod (b % 5), Int.emod_emod]
      rw [e] at this
      convert this using 1; ring

end OddHulls.D
