module

public import OddHulls.A.Tile
public import EvenHulls.CutsBoundary

/-! Hull corners, their order and their owners. The order comes from `EvenHulls.Fan.finite_boundary`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot)

variable {k n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ}

def verts (k : ℕ) (P : Fin n → Point) (σ : Fin n → ℤ) : Set Point :=
  {q | ∃ (i : Fin n) (j : ℤ), (j - σ i) % 2 = 1 ∧ q = P i + rad k • unit (j * ang k)}

theorem all_verts_finite (hk : 5 ≤ k) : (verts k P σ).Finite := by
  have : verts k P σ = ⋃ i, {q | ∃ j : ℤ, (j - σ i) % 2 = 1 ∧ q = P i + rad k • unit (j * ang k)} := by
    ext q; simp [verts]
  rw [this]; exact finite_iUnion fun i => verts_finite hk _ _

theorem hull_verts : hull k P σ = convexHull ℝ (verts k P σ) := by
  apply subset_antisymm
  · refine convexHull_min (iUnion_subset fun i => convexHull_min ?_ (convex_convexHull ℝ _)) (convex_convexHull ℝ _)
    rintro _ ⟨j, hj, rfl⟩; exact subset_convexHull ℝ _ ⟨i, j, hj, rfl⟩
  · refine convexHull_mono ?_
    rintro _ ⟨i, j, hj, rfl⟩; exact mem_iUnion.mpr ⟨i, vert_mem _ hj⟩

theorem tile_hull (i : Fin n) : tile k (P i) (σ i) ⊆ hull k P σ :=
  fun _ hx => subset_convexHull ℝ _ (mem_iUnion.mpr ⟨i, hx⟩)

/-- A vertex that beats its two neighbours in a direction is within `t` of it. -/
theorem near_support (hk : 5 ≤ k) {X : ℝ} (h1 : cos (X + 2 * ang k) < cos X) (h2 : cos (X - 2 * ang k) < cos X) :
    0 < cos X ∧ cos (ang k) ^ 2 < cos X ^ 2 := by
  obtain ⟨h0, ht, _⟩ := ang_facts hk
  have hpi := pi_pos
  have s0 : 0 < sin (ang k) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have c0 := (Chains.rad_lt hk).1
  have p := sin_sq_add_cos_sq (ang k)
  have p' := sin_sq_add_cos_sq X
  rw [cos_add, cos_two_mul', sin_two_mul] at h1
  rw [cos_sub, cos_two_mul', sin_two_mul] at h2
  have a1 : 0 < cos X * sin (ang k) + sin X * cos (ang k) := by
    refine pos_of_mul_pos_right (a := 2 * sin (ang k)) ?_ (by linarith)
    linear_combination h1 - cos X * p
  have a2 : 0 < cos X * sin (ang k) - sin X * cos (ang k) := by
    refine pos_of_mul_pos_right (a := 2 * sin (ang k)) ?_ (by linarith)
    linear_combination h2 - cos X * p
  refine ⟨pos_of_mul_pos_left (b := sin (ang k)) (by linarith) s0.le, ?_⟩
  nlinarith [mul_pos a1 a2]

/-- Two cells cannot share a strict hull corner: their angles add up to more than `π`. -/
theorem one_owner (hk : 5 ≤ k) {p q Q w : Point} {a b : ℤ} (ha : Q = p + rad k • unit (a * ang k))
    (hb : Q = q + rad k • unit (b * ang k))
    (h : ∀ j : ℤ, (j - a) % 2 = 0 → p + rad k • unit (j * ang k) ≠ Q → dot w (p + rad k • unit (j * ang k)) < dot w Q)
    (h' : ∀ j : ℤ, (j - b) % 2 = 0 → q + rad k • unit (j * ang k) ≠ Q → dot w (q + rad k • unit (j * ang k)) < dot w Q) :
    dot (p - q) (p - q) < 1 := by
  obtain ⟨h0, ht, _, _, _, _, _, hr, hr1⟩ := ang_facts hk
  have hpi := pi_pos
  have s0 : 0 < sin (ang k) := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have c0 := (Chains.rad_lt hk).1
  have p2 := sin_sq_add_cos_sq (ang k)
  have key : ∀ (p : Point) (a : ℤ), Q = p + rad k • unit (a * ang k) →
      (∀ j : ℤ, (j - a) % 2 = 0 → p + rad k • unit (j * ang k) ≠ Q →
        dot w (p + rad k • unit (j * ang k)) < dot w Q) →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → dot w (unit (a * ang k + ε * (2 * ang k))) < dot w (unit (a * ang k)) := by
    intro p a ha h ε hε
    have e : ((a + 2 * ε : ℤ) : ℝ) * ang k = a * ang k + ε * (2 * ang k) := by push_cast; ring
    have := h (a + 2 * ε) (by omega) (fun hq => by
      rw [ha] at hq
      have hq := smul_right_injective _ hr.ne' (add_left_cancel hq)
      have := dot_unit (((a + 2 * ε : ℤ) : ℝ) * ang k) (a * ang k)
      rw [hq, dot_unit, sub_self, cos_zero, e, add_sub_cancel_left] at this
      have : cos (2 * ang k) = 1 := by rcases hε with rfl | rfl <;> simpa using this.symm
      rw [cos_two_mul'] at this; nlinarith)
    rw [ha, e] at this
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    refine lt_of_mul_lt_mul_left (a := rad k) ?_ hr.le
    linarith
  have hw : w ≠ 0 := by
    rintro rfl; have := key p a ha h 1 (.inl rfl); simp [dot] at this
  obtain ⟨ρ, hρ, φ, -, -, e⟩ := Chains.polar hw
  have key' : ∀ (p : Point) (a : ℤ), Q = p + rad k • unit (a * ang k) →
      (∀ j : ℤ, (j - a) % 2 = 0 → p + rad k • unit (j * ang k) ≠ Q →
        dot w (p + rad k • unit (j * ang k)) < dot w Q) →
      0 < cos (a * ang k - φ) ∧ cos (ang k) ^ 2 < cos (a * ang k - φ) ^ 2 := by
    intro p a ha h
    have val : ∀ x, dot w (unit x) = ρ * cos (x - φ) := by
      intro x; rw [e]; simp only [dot, unit, Chains.unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_sub]; ring
    have k1 := key p a ha h 1 (.inl rfl)
    have k2 := key p a ha h (-1) (.inr rfl)
    rw [val, val] at k1 k2
    refine near_support hk ?_ ?_
    · convert lt_of_mul_lt_mul_left k1 hρ.le using 2; push_cast; ring
    · convert lt_of_mul_lt_mul_left k2 hρ.le using 2; push_cast; ring
  obtain ⟨a1, a2⟩ := key' p a ha h
  obtain ⟨b1, b2⟩ := key' q b hb h'
  set A := a * ang k - φ
  set B := b * ang k - φ
  have pA := sin_sq_add_cos_sq A
  have pB := sin_sq_add_cos_sq B
  have hcc : cos (ang k) ^ 2 < cos A * cos B := by
    have : cos (ang k) < cos A := lt_of_pow_lt_pow_left₀ 2 a1.le a2
    have : cos (ang k) < cos B := lt_of_pow_lt_pow_left₀ 2 b1.le b2
    nlinarith
  have hss : -(sin (ang k) ^ 2) ≤ sin A * sin B := by nlinarith [sq_nonneg (sin A + sin B)]
  have hAB : a * ang k - b * ang k = A - B := by simp only [A, B]; ring
  have hc : cos (ang k) ^ 2 - sin (ang k) ^ 2 < cos (a * ang k - b * ang k) := by rw [hAB, cos_sub]; linarith
  have e2 : dot (p - q) (p - q) = rad k ^ 2 * (2 - 2 * cos (a * ang k - b * ang k)) := by
    have : p - q = rad k • (unit (b * ang k) - unit (a * ang k)) := by
      rw [ha] at hb; rw [smul_sub, sub_eq_sub_iff_add_eq_add, hb]; abel
    rw [this, cos_sub]
    simp only [dot, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    linear_combination rad k ^ 2 * sin_sq_add_cos_sq (a * ang k) + rad k ^ 2 * sin_sq_add_cos_sq (b * ang k)
  rw [e2]
  have r2 : 0 < rad k ^ 2 := by positivity
  have : rad k ^ 2 * cos (ang k) ^ 2 = 1 / 4 := by
    rw [← mul_pow, show rad k * cos (ang k) = 1 / 2 by linarith]; norm_num
  nlinarith

theorem two_points {x : ℕ → Point} {m : ℕ} (hm : ¬ 3 ≤ m) :
    ∃ w : Point, w ≠ 0 ∧ ∃ C, ∀ z ∈ convexHull ℝ (x '' Iio m), dot w z = C := by
  have aux : ∀ w : Point, (∀ i < m, dot w (x i) = dot w (x 0)) → ∀ z ∈ convexHull ℝ (x '' Iio m), dot w z = dot w (x 0) := by
    intro w h z hz
    refine convexHull_min ?_ (convex_hyperplane (dot_lin w) (dot w (x 0))) hz
    rintro _ ⟨i, hi, rfl⟩; exact h i hi
  by_cases he : x 1 = x 0
  · refine ⟨(1, 0), by simp, _, aux _ fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rfl
    · rw [he]
  · refine ⟨((x 1 - x 0).2, -(x 1 - x 0).1), fun h => he ?_, _, aux _ fun i hi => ?_⟩
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rfl
      · simp [dot]; ring

theorem corners_exist : Target.corners_exist := by
  intro k n P σ hk ho hn A
  have hs := all_verts_finite (P := P) (σ := σ) hk
  have i₀ : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  have hne : (verts k P σ).Nonempty := ⟨_, i₀, σ i₀ + 1, by omega, rfl⟩
  obtain ⟨M, X, hM, hc, hpos, hsub, he, hext⟩ := EvenHulls.Fan.finite_boundary hs hne
  rw [← hull_verts] at he
  have h3 : 3 ≤ M := by
    by_contra h3
    obtain ⟨w, hw, C, hC⟩ := two_points (x := X) h3
    rw [he] at hC
    have hW : 0 < dot w w := by
      by_contra! h
      have := mul_self_nonneg w.1; have := mul_self_nonneg w.2
      simp only [dot] at h
      exact hw (Prod.ext (mul_self_eq_zero.mp (by linarith)) (mul_self_eq_zero.mp (by linarith)))
    set ε := 1 / (2 * (1 + dot w w)) with hε
    have h0 : 0 < ε := by positivity
    have h1 := hC _ (tile_hull i₀ (disc_tile hk (p := P i₀) (y := P i₀) _ (by simp [dot])))
    have h2 := hC _ (tile_hull i₀ (disc_tile hk (p := P i₀) (y := P i₀ + ε • w) _ (by
      have e : dot (P i₀ + ε • w - P i₀) (P i₀ + ε • w - P i₀) = ε ^ 2 * dot w w := by simp [dot]; ring
      have e' : ε * (1 + dot w w) = 1 / 2 := by rw [hε]; field_simp
      rw [e]; nlinarith)))
    have e : dot w (P i₀ + ε • w) = dot w (P i₀) + ε * dot w w := by simp [dot]; ring
    rw [e] at h2; nlinarith
  choose! c j hj hX using fun g (hg : g < M) => hsub ⟨g, hg, rfl⟩
  let x : ℕ → Fin n := fun g => if g < M then c g else c 0
  let p : ℕ → ℤ := fun g => if g < M then j g else j 0
  have hx : ∀ g < M, x g = c g ∧ p g = j g := fun g hg => by simp [x, p, hg]
  have hcor : ∀ g < M, corner k P x p g = X g := fun g hg => by
    rw [corner, (hx g hg).1, (hx g hg).2]; exact (hX g hg).symm
  refine ⟨M, x, p, h3, by simp [x, p], ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases hg.eq_or_lt with rfl | hg
    · simpa [x, p] using hj 0 hM
    · rw [(hx g hg).1, (hx g hg).2]; exact hj g hg
  · intro a b d hab hbd hd
    rw [hcor a (by omega), hcor b (by omega), hcor d hd]; exact hpos a b d hab hbd hd
  · rw [← he]; congr 1; exact image_congr fun g hg => hcor g hg
  · intro g hg i hi
    rw [hcor g hg] at hi
    rw [(hx g hg).1]
    -- a functional with its strict maximum at the corner
    have hcv : IsClosed (convexHull ℝ (verts k P σ \ {X g})) :=
      ((hs.subset sdiff_subset).isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcv (hext g hg)
    set w : Point := (f (1, 0), f (0, 1))
    have hw : ∀ z ∈ verts k P σ, z ≠ X g → dot w z < dot w (X g) := fun z hz hne => by
      rw [← dual_rep f, ← dual_rep f]
      exact (hf z (subset_convexHull ℝ _ ⟨hz, hne⟩)).trans hu
    -- the corner is a vertex of cell `i`
    have hv : ∃ b : ℤ, (b - σ i) % 2 = 1 ∧ X g = P i + rad k • unit (b * ang k) := by
      by_contra! hv
      refine hext g hg (convexHull_mono ?_ hi)
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨i, b, hb, rfl⟩, fun h => hv b hb h.symm⟩
    obtain ⟨b, hb, hb'⟩ := hv
    have := one_owner hk (w := w) hb' (hX g hg)
      (fun l hl h => hw _ ⟨i, l, by omega, rfl⟩ h)
      (fun l hl h => hw _ ⟨c g, l, by have := hj g hg; omega, rfl⟩ h)
    by_contra hne
    exact absurd (Animal.dist hk A hne) (not_le.mpr this)

end OddHulls.A
