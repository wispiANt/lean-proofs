module

public import OddHulls.Interface
public import Chains.Swap
public import EvenHulls.Crossing
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Cells in the common frame: half planes, the inscribed disc, distances, and shared sides.
The separation argument follows `EvenHulls.disk_subset_cell`. Angle facts come from `Chains.ang_facts`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot)

variable {k : ℕ}

theorem dot_unit (x y : ℝ) : dot (unit x) (unit y) = cos (x - y) := by
  simp only [dot, unit, cos_sub]

theorem det_unit (x y : ℝ) : det (unit x) (unit y) = sin (y - x) := by
  simp only [det, unit, sin_sub]; ring

theorem unit_add_pi (x : ℝ) : unit (x + π) = -unit x := by ext <;> simp [unit]

theorem unit_mul_k (hk : 5 ≤ k) (j : ℤ) : unit (((j + k : ℤ) : ℝ) * ang k) = -unit (j * ang k) := by
  rw [← unit_add_pi]; congr 1; push_cast; rw [add_mul, Chains.k_ang hk]

theorem unit_period (hk : 5 ≤ k) {a b : ℤ} (h : a ≡ b [ZMOD 2 * k]) : unit (a * ang k) = unit (b * ang k) := by
  obtain ⟨w, hw⟩ := h.dvd
  have : (b : ℝ) * ang k = a * ang k + w * (2 * π) := by
    have : (b : ℝ) = a + 2 * k * w := by have := congrArg (Int.cast (R := ℝ)) hw; push_cast at this; linarith
    rw [this, ← Chains.k_ang hk]; ring
  rw [this]; simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- A multiple of `t` is a multiple of `2π` or at least `t` away from one. -/
theorem cos_multiple (hk : 5 ≤ k) (n : ℤ) : (cos (n * ang k) = 1 ∧ sin (n * ang k) = 0) ∨ cos (n * ang k) ≤ cos (ang k) := by
  obtain ⟨h0, h1, _⟩ := ang_facts hk
  have hka := Chains.k_ang hk
  have hz : (0 : ℤ) < 2 * k := by omega
  have m0 := Int.emod_nonneg n hz.ne'
  have m1 := Int.emod_lt_of_pos n hz
  have e := unit_period hk (Int.mod_modEq n (2 * k)).symm
  have e1 : cos (n * ang k) = cos (((n % (2 * k) : ℤ) : ℝ) * ang k) := congrArg Prod.fst e
  have e2 : sin (n * ang k) = sin (((n % (2 * k) : ℤ) : ℝ) * ang k) := congrArg Prod.snd e
  rw [e1, e2]
  rcases m0.eq_or_lt with h | h
  · left; rw [← h]; simp
  · right
    have a1 : (1 : ℝ) ≤ ((n % (2 * k) : ℤ) : ℝ) := by exact_mod_cast h
    have a2 : ((n % (2 * k) : ℤ) : ℝ) ≤ 2 * k - 1 := by
      have : n % (2 * (k : ℤ)) ≤ 2 * k - 1 := by omega
      exact_mod_cast this
    set l : ℝ := ((n % (2 * k) : ℤ) : ℝ)
    rcases le_total (l * ang k) π with h' | h'
    · exact cos_le_cos_of_nonneg_of_le_pi h0.le h' (by nlinarith)
    · rw [← cos_two_pi_sub]; exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) (by nlinarith)

/-- Indices of one parity have representatives `z + 2i`, `i < k`. -/
theorem rep (hk : 5 ≤ k) {j z : ℤ} (h : (j - z) % 2 = 0) :
    ∃ i : Fin k, unit (j * ang k) = unit (((z + 2 * (i.val : ℤ) : ℤ) : ℝ) * ang k) := by
  have hk0 : (0 : ℤ) < k := by omega
  have h0 := Int.emod_nonneg ((j - z) / 2) hk0.ne'
  have h1 := Int.emod_lt_of_pos ((j - z) / 2) hk0
  have h2 := Int.emod_add_mul_ediv ((j - z) / 2) k
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨⟨u, by omega⟩, ?_⟩
  set w := (j - z) / 2 / (k : ℤ)
  have hj : j = z + 2 * u + 2 * (k * w) := by omega
  have e : (j : ℝ) * ang k = ((z + 2 * (u : ℤ) : ℤ) : ℝ) * ang k + w * (2 * π) := by
    rw [hj, ← Chains.k_ang hk]; push_cast; ring
  rw [e]; simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem vert_mem (p : Point) {z j : ℤ} (h : (j - z) % 2 = 1) : p + rad k • unit (j * ang k) ∈ tile k p z :=
  subset_convexHull ℝ _ ⟨j, h, rfl⟩

theorem verts_finite (hk : 5 ≤ k) (p : Point) (z : ℤ) :
    {q : Point | ∃ j : ℤ, (j - z) % 2 = 1 ∧ q = p + rad k • unit (j * ang k)}.Finite := by
  refine (finite_range fun i : Fin k => p + rad k • unit (((z + 1 + 2 * (i.val : ℤ) : ℤ) : ℝ) * ang k)).subset ?_
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨i, hi⟩ := rep hk (show (j - (z + 1)) % 2 = 0 by omega)
  exact ⟨i, by simp only [hi]⟩

theorem tile_compact (hk : 5 ≤ k) (p : Point) (z : ℤ) : IsCompact (tile k p z) :=
  (verts_finite hk p z).isCompact_convexHull ℝ

theorem tile_convex (p : Point) (z : ℤ) : Convex ℝ (tile k p z) := convex_convexHull ℝ _

theorem dot_lin (w : Point) : IsLinearMap ℝ (dot w) := by
  constructor <;> intros <;> simp [dot] <;> ring

/-- A linear bound on the corners of a cell holds on the cell. -/
theorem tile_le {p w : Point} {z : ℤ} {C : ℝ}
    (h : ∀ j : ℤ, (j - z) % 2 = 1 → dot w (p + rad k • unit (j * ang k)) ≤ C) {q : Point} (hq : q ∈ tile k p z) :
    dot w q ≤ C := by
  refine convexHull_min ?_ (convex_halfSpace_le (dot_lin w) C) hq
  rintro _ ⟨j, hj, rfl⟩; exact h j hj

/-- The cell lies in the half planes of its sides. -/
theorem tile_side (hk : 5 ≤ k) {p q : Point} {z j : ℤ} (hj : (j - z) % 2 = 0) (hq : q ∈ tile k p z) :
    dot (unit (j * ang k)) (q - p) ≤ 1 / 2 := by
  obtain ⟨h0, h1, _, _, _, _, _, hr, hr1⟩ := ang_facts hk
  have hpi := pi_pos
  have key : ∀ i : ℤ, (i - z) % 2 = 1 → cos (j * ang k - i * ang k) ≤ cos (ang k) := by
    intro i hi
    rw [← sub_nonneg, cos_sub_cos]
    have e1 : (ang k + (j * ang k - i * ang k)) / 2 = ((j - i + 1 : ℤ) : ℝ) / 2 * ang k := by push_cast; ring
    have e2 : (ang k - (j * ang k - i * ang k)) / 2 = -((((j - i + 1 : ℤ) : ℝ) / 2 - 1) * ang k) := by push_cast; ring
    obtain ⟨n, hn⟩ : ∃ n : ℤ, j - i + 1 = 2 * n := ⟨(j - i + 1) / 2, by omega⟩
    rw [e1, e2, hn, sin_neg]
    have e3 : ((2 * n : ℤ) : ℝ) / 2 = n := by push_cast; ring
    rw [e3]
    -- the two sines have equal sign
    have e4 : -2 * sin (n * ang k) * -sin ((n - 1) * ang k) = cos (ang k) - cos ((2 * n - 1) * ang k) := by
      rw [cos_sub_cos, show (ang k + (2 * n - 1) * ang k) / 2 = n * ang k by ring,
        show (ang k - (2 * n - 1) * ang k) / 2 = -((n - 1) * ang k) by ring, sin_neg]
    rw [e4, sub_nonneg]
    have hk0 : (0 : ℤ) < k := by omega
    have m0 := Int.emod_nonneg n hk0.ne'
    have m1 := Int.emod_lt_of_pos n hk0
    have m2 := Int.emod_add_mul_ediv n k
    have e5 : (2 * (n : ℝ) - 1) * ang k = (2 * (n % k : ℤ) - 1) * ang k + (n / k : ℤ) * (2 * π) := by
      have : (n : ℝ) = (n % k : ℤ) + k * (n / k : ℤ) := by exact_mod_cast m2.symm
      rw [this, ← Chains.k_ang hk]; ring
    rw [e5, cos_add_int_mul_two_pi]
    rcases lt_or_ge (n % (k:ℤ)) 1 with h | h
    · have : n % k = 0 := by omega
      rw [this]; norm_num
    · have a1 : (1 : ℝ) ≤ (n % k : ℤ) := by exact_mod_cast h
      have a2 : ((n % k : ℤ) : ℝ) ≤ k - 1 := by
        have : n % (k : ℤ) ≤ k - 1 := by omega
        exact_mod_cast this
      have e6 := Chains.k_ang hk
      rw [← cos_abs ((2 * ((n % k : ℤ) : ℝ) - 1) * ang k)]
      rcases le_total ((2 * ((n % k : ℤ) : ℝ) - 1) * ang k) π with h' | h'
      · rw [abs_of_nonneg (by nlinarith)]
        exact cos_le_cos_of_nonneg_of_le_pi h0.le h' (by nlinarith)
      · rw [abs_of_nonneg (by nlinarith), ← cos_two_pi_sub]
        exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) (by nlinarith)
  have := tile_le (w := unit (j * ang k)) (C := dot (unit (j * ang k)) p + 1 / 2) (fun i hi => by
    have e : dot (unit (j * ang k)) (p + rad k • unit (i * ang k)) =
        dot (unit (j * ang k)) p + rad k * dot (unit (j * ang k)) (unit (i * ang k)) := by simp [dot]; ring
    rw [e, dot_unit]; nlinarith [key i hi]) hq
  have e : dot (unit (j * ang k)) (q - p) = dot (unit (j * ang k)) q - dot (unit (j * ang k)) p := by
    simp [dot]; ring
  rw [e]; linarith

theorem dual_rep (f : StrongDual ℝ Point) (y : Point) : f y = dot (f (1, 0), f (0, 1)) y := by
  conv_lhs => rw [show y = y.1 • ((1, 0) : Point) + y.2 • ((0, 1) : Point) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp [dot]; ring

/-- The half planes of the sides cut out the cell. -/
theorem mem_tile (hk : 5 ≤ k) {p y : Point} {z : ℤ}
    (h : ∀ j : ℤ, (j - z) % 2 = 0 → dot (unit (j * ang k)) (y - p) ≤ 1 / 2) : y ∈ tile k p z := by
  obtain ⟨h0, h1, _, _, _, _, _, hr, hr1⟩ := ang_facts hk
  have hpi := pi_pos
  by_contra hn
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (tile_convex p z) (tile_compact hk p z).isClosed hn
  have hw : ((f (1, 0), f (0, 1)) : Point) ≠ 0 := by
    intro h'
    have := (hf _ (vert_mem p (show (z + 1 - z) % 2 = 1 by omega))).trans hu
    rw [dual_rep f, dual_rep f y, h'] at this; simp [dot] at this
  obtain ⟨ρ, hρ, φ, -, -, e⟩ := Chains.polar hw
  obtain ⟨j, hj, hx⟩ := Chains.near_letter h0 (z + 1) φ
  have hlt := (hf _ (vert_mem p (show (j - z) % 2 = 1 by omega))).trans hu
  rw [dual_rep f, dual_rep f y, e] at hlt
  have a1 := h (j - 1) (by omega)
  have a2 := h (j + 1) (by omega)
  set x := φ - j * ang k with hxd
  have hx' := abs_le.mp hx
  have s1 : 0 ≤ sin (ang k - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ sin (ang k + x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s3 : 0 < sin (2 * ang k) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hφ : φ = j * ang k + x := by rw [hxd]; ring
  have key : sin (2 * ang k) * dot (unit φ) (y - p) =
      sin (ang k - x) * dot (unit (((j - 1 : ℤ) : ℝ) * ang k)) (y - p) +
      sin (ang k + x) * dot (unit (((j + 1 : ℤ) : ℝ) * ang k)) (y - p) := by
    rw [hφ]; push_cast
    rw [sub_mul, add_mul, one_mul]
    simp only [dot, unit, cos_add, sin_add, cos_sub, sin_sub, sin_two_mul]
    ring
  have key2 : sin (ang k - x) + sin (ang k + x) = 2 * sin (ang k) * cos x := by
    rw [sin_add, sin_sub]; ring
  have val : dot (unit φ) (rad k • unit (j * ang k)) = rad k * cos x := by
    rw [hφ]; simp only [dot, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_add, sin_add]
    linear_combination rad k * cos x * sin_sq_add_cos_sq (j * ang k)
  have hle : dot (unit φ) (y - p) ≤ rad k * cos x := by
    refine le_of_mul_le_mul_left ?_ s3
    rw [key]
    have : sin (2 * ang k) * (rad k * cos x) = (sin (ang k - x) + sin (ang k + x)) / 2 := by
      rw [key2, sin_two_mul]; linear_combination sin (ang k) * cos x * hr1
    nlinarith
  have hlt' : ρ * dot (unit φ) (rad k • unit (j * ang k)) < ρ * dot (unit φ) (y - p) := by
    have : dot (ρ • Chains.unit φ) (p + rad k • unit (j * ang k)) < dot (ρ • Chains.unit φ) y := hlt
    simp only [dot, unit, Chains.unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith
  rw [val] at hlt'
  exact absurd hle (not_le.mpr (lt_of_mul_lt_mul_left hlt' hρ.le))

theorem interior_tile (hk : 5 ≤ k) {p y : Point} {z : ℤ}
    (h : ∀ j : ℤ, (j - z) % 2 = 0 → dot (unit (j * ang k)) (y - p) < 1 / 2) : y ∈ interior (tile k p z) := by
  let U : Set Point := ⋂ i : Fin k, {y | dot (unit (((z + 2 * (i.val : ℤ) : ℤ) : ℝ) * ang k)) (y - p) < 1 / 2}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt (by unfold dot; fun_prop) continuous_const
  refine interior_maximal (fun x hx => mem_tile hk fun j hj => ?_) hU (mem_iInter.mpr fun i => h _ (by omega))
  obtain ⟨i, hi⟩ := rep hk hj
  rw [hi]; exact (mem_iInter.mp hx i).le

theorem dot_unit_le {w : Point} {R : ℝ} (hR : 0 ≤ R) (h : dot w w ≤ R ^ 2) (x : ℝ) : dot (unit x) w ≤ R := by
  refine abs_le_of_sq_le_sq' ?_ hR |>.2
  have := sin_sq_add_cos_sq x
  simp only [dot, unit] at *
  nlinarith [sq_nonneg (cos x * w.2 - sin x * w.1)]

theorem disc_tile (hk : 5 ≤ k) {p y : Point} (z : ℤ) (h : dot (y - p) (y - p) ≤ 1 / 4) : y ∈ tile k p z :=
  mem_tile hk fun _ _ => dot_unit_le (by norm_num) (by linarith) _

theorem disc_interior (hk : 5 ≤ k) {p y : Point} (z : ℤ) (h : dot (y - p) (y - p) < 1 / 4) :
    y ∈ interior (tile k p z) := by
  have ho : IsOpen {x : Point | dot (x - p) (x - p) < 1 / 4} := isOpen_lt (by unfold dot; fun_prop) continuous_const
  exact interior_maximal (fun _ hx => disc_tile hk z (le_of_lt hx)) ho h

theorem tile_disc (hk : 5 ≤ k) {p q : Point} {z : ℤ} (h : q ∈ tile k p z) (x : ℝ) :
    dot (unit x) (q - p) ≤ rad k := by
  have hr := (ang_facts hk).2.2.2.2.2.2.2.1
  have := tile_le (w := unit x) (C := dot (unit x) p + rad k) (fun i _ => by
    have e : dot (unit x) (p + rad k • unit (i * ang k)) =
        dot (unit x) p + rad k * dot (unit x) (unit (i * ang k)) := by simp [dot]; ring
    rw [e, dot_unit]; nlinarith [cos_le_one (x - i * ang k)]) h
  have e : dot (unit x) (q - p) = dot (unit x) q - dot (unit x) p := by simp [dot]; ring
  rw [e]; linarith

/-- Distinct cells have centres at distance at least 1. -/
theorem dist_ge (hk : 5 ≤ k) {p q : Point} {z z' : ℤ}
    (h : Disjoint (interior (tile k p z)) (interior (tile k q z'))) : 1 ≤ dot (p - q) (p - q) := by
  by_contra! hl
  refine disjoint_left.mp h (disc_interior hk z (y := (1 / 2 : ℝ) • (p + q)) ?_) (disc_interior hk z' ?_) <;>
  · simp [dot] at hl ⊢; linarith

/-- Cells of opposite type are apart in the direction of one of the side normals. -/
theorem side_apart (hk : 5 ≤ k) (ho : Odd k) {p q : Point} {z z' : ℤ} (hz : (z' - z) % 2 = 1)
    (h : Disjoint (interior (tile k p z)) (interior (tile k q z'))) :
    ∃ j : ℤ, (j - z) % 2 = 0 ∧ 1 ≤ dot (unit (j * ang k)) (q - p) := by
  by_contra! hl
  obtain ⟨l, hl'⟩ := ho
  refine disjoint_left.mp h (interior_tile hk (y := (1 / 2 : ℝ) • (p + q)) fun j hj => ?_)
    (interior_tile hk fun j hj => ?_)
  · have := hl j hj
    simp [dot] at this ⊢; linarith
  · have := hl (j + k) (by omega)
    rw [unit_mul_k hk] at this
    simp [dot] at this ⊢; linarith

theorem Step.symm (hk : 5 ≤ k) (ho : Odd k) {n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ} {i j : Fin n} {h : ℤ}
    (H : Step k P σ i h j) : Step k P σ j (h + k) i := by
  obtain ⟨l, hl⟩ := ho
  refine ⟨?_, ?_, ?_⟩
  · have := H.1; have := H.2.1; omega
  · have := H.2.1; omega
  · rw [unit_mul_k hk, H.2.2]; abel

theorem Step.dist {n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ} {i j : Fin n} {h : ℤ}
    (H : Step k P σ i h j) : dot (P i - P j) (P i - P j) = 1 := by
  rw [H.2.2]; simp only [dot, unit, sub_add_cancel_left, Prod.fst_neg, Prod.snd_neg]
  linear_combination sin_sq_add_cos_sq (h * ang k)

theorem Step.ne {n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ} {i j : Fin n} {h : ℤ}
    (H : Step k P σ i h j) : i ≠ j := by
  rintro rfl; have := H.2.1; omega

theorem Animal.dist (hk : 5 ≤ k) {n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ} (A : Animal k P σ) {i j : Fin n}
    (h : i ≠ j) : 1 ≤ dot (P i - P j) (P i - P j) := dist_ge hk (A.disjoint i j h)

theorem Animal.inj (hk : 5 ≤ k) {n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ} (A : Animal k P σ) {i j : Fin n}
    (h : P i = P j) : i = j := by
  by_contra hn
  have := Animal.dist hk A hn
  rw [h] at this; simp [dot] at this; linarith

end OddHulls.A
