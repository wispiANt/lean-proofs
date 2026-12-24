module

public import OddHulls.A.Polygon
public import OddHulls.Assembly
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! Every packing is similar to an animal. The side formula and the two cases of a common side follow
`EvenHulls.side_formula` and `EvenHulls.adjacent_centers`, with `k` sides instead of `2m`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set Relation
open Chains (ang rad ang_facts)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### Similarities -/

def sim (c φ : ℝ) (b x : Point) : Point := c • rot φ x + b

theorem sim_facts {c : ℝ} (hc : 0 < c) (φ : ℝ) (b : Point) :
    (∀ s, sim c φ b '' convexHull ℝ s = convexHull ℝ (sim c φ b '' s)) ∧
    (∀ s, interior (sim c φ b '' s) = sim c φ b '' interior s) ∧
    Function.Injective (sim c φ b) ∧ ∀ s, volume.real (sim c φ b '' s) = c ^ 2 * volume.real s := by
  let L : Point →ₗ[ℝ] Point := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![c * cos φ, c * sin φ; -(c * sin φ), c * cos φ]
  have hL : ∀ x, L x = c • rot φ x := fun x => by
    simp only [L, Matrix.toLin_finTwoProd_apply, rot]; ext <;> simp <;> ring
  have hdet : LinearMap.det L = c ^ 2 := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]; linear_combination c ^ 2 * sin_sq_add_cos_sq φ
  have hd : LinearMap.det L ≠ 0 := by rw [hdet]; positivity
  let F : Point ≃ₜ Point := (L.equivOfDetNeZero hd).toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)
  have hF : sim c φ b = F := funext fun x => by
    change _ = L x + b; rw [hL]; rfl
  let T : Point →ᵃ[ℝ] Point := L.toAffineMap + AffineMap.const ℝ Point b
  have hT : sim c φ b = T := funext fun x => by
    change _ = L x + b; rw [hL]; rfl
  refine ⟨fun s => by rw [hT]; exact T.image_convexHull s, fun s => by rw [hF]; exact (F.image_interior s).symm,
    by rw [hF]; exact F.injective, fun s => ?_⟩
  have e : sim c φ b '' s = (fun x => x + b) '' (L '' s) := by
    rw [image_image]; exact image_congr fun x _ => by rw [hL]; rfl
  rw [e, image_add_right, Measure.real, measure_preimage_add_right, Measure.addHaar_image_linearMap, hdet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (sq_nonneg c)]
  rfl

theorem sim_add (c φ : ℝ) (b x : Point) (ρ y : ℝ) :
    sim c φ b (x + ρ • unit y) = sim c φ b x + (c * ρ) • unit (y - φ) := by
  simp only [sim, rot_add, rot_smul, rot_unit, smul_add, smul_smul]; abel

variable {k : ℕ}

/-- A similarity takes a cell to a cell of the common frame. -/
theorem sim_cell (hk : 5 ≤ k) {c r : ℝ} (hc : c * r = rad k) (φ : ℝ) (b p : Point) {a : ℝ} {s w : ℤ}
    (ha : a = φ + s * ang k + w * (2 * π)) (hc0 : 0 < c) :
    sim c φ b '' cell k r p a = tile k (sim c φ b p) (s - 1) := by
  rw [← cell_eq_tile (by omega), cell, (sim_facts hc0 φ b).1, cell]
  congr 1
  rw [image_image]
  refine image_congr fun j _ => ?_
  simp only [vertex]
  rw [sim_add, hc, ha]
  have e : φ + s * ang k + w * (2 * π) + j * (2 * π / k) - φ = (((s - 1 : ℤ) : ℝ) + 1) * (π / k) + j * (2 * π / k) +
      w * (2 * π) := by simp only [ang]; push_cast; ring
  rw [e]
  simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rfl

theorem tile_volume (hk : 5 ≤ k) (p : Point) (z : ℤ) : volume.real (tile k p z) = volume.real (tile k 0 0) := by
  have h := sim_cell hk (c := 1) (r := radius k) (one_mul _) (-(z * ang k)) p 0 (a := (((0 : ℤ) : ℝ) + 1) * (π / k))
    (s := z + 1) (w := 0) (by simp only [ang]; push_cast; ring) one_pos
  rw [cell_eq_tile (by omega), show sim 1 (-(z * ang k)) p 0 = p by simp [sim, rot]] at h
  have e : z + 1 - 1 = z := by ring
  rw [e] at h
  rw [← h, (sim_facts one_pos _ _).2.2.2]; ring

/-! ### Sides -/

theorem vertex_period (hk : 5 ≤ k) (r : ℝ) (p : Point) (a : ℝ) {u : ℕ} (hu : u < k) :
    vertex k r p a ((u + 1) % k) = vertex k r p a (u + 1) := by
  rcases Nat.lt_or_ge (u + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have h' : u + 1 = k := by omega
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [h', Nat.mod_self]
    simp only [vertex]
    rw [show a + (k : ℝ) * (2 * π / k) = a + 2 * π by field_simp]
    simp only [unit, cos_add_two_pi, sin_add_two_pi, Nat.cast_zero, zero_mul, add_zero]

/-- Midpoint and direction of a side, from its normal `unit x`. -/
theorem side_eq (hk : 5 ≤ k) (r : ℝ) (p : Point) (a : ℝ) {u : ℕ} (hu : u < k) :
    let x := a + (2 * u + 1) * ang k
    vertex k r p a u + vertex k r p a ((u + 1) % k) = p + p + (2 * r * cos (ang k)) • unit x ∧
    vertex k r p a ((u + 1) % k) - vertex k r p a u = (2 * r * sin (ang k)) • unit (x + π / 2) := by
  intro x
  rw [vertex_period hk r p a hu]
  have e1 : a + u * (2 * π / k) = x - ang k := by simp only [x, ang]; ring
  have e2 : a + ((u + 1 : ℕ) : ℝ) * (2 * π / k) = x + ang k := by simp only [x, ang]; push_cast; ring
  simp only [vertex, e1, e2]
  constructor <;> ext <;> simp [unit, cos_add, sin_add, cos_sub, sin_sub] <;> ring

theorem cell_center (hk : 5 ≤ k) {r : ℝ} (hr : 0 < r) (p : Point) (a : ℝ) : p ∈ interior (cell k r p a) := by
  have hrad := (ang_facts hk).2.2.2.2.2.2.2.1
  have hc : 0 < rad k / r := by positivity
  have h := sim_cell hk (c := rad k / r) (r := r) (by field_simp) a 0 p (a := a) (s := 0) (w := 0) (by simp) hc
  obtain ⟨-, h2, h3, -⟩ := sim_facts hc a 0
  have := disc_interior hk (p := sim (rad k / r) a 0 p) (y := sim (rad k / r) a 0 p) (0 - 1) (by simp [EvenHulls.dot])
  rw [← h, h2] at this
  exact (h3.mem_set_image).mp this

theorem unit_inj {x y : ℝ} (h : unit x = unit y) : ∃ w : ℤ, x = y + w * (2 * π) := by
  have := Real.Angle.cos_sin_inj (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, hw⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp this
  exact ⟨w, by linarith⟩

/-- Two cells with a common side. -/
theorem common_side (hk : 5 ≤ k) {r : ℝ} (hr : 0 < r) {p q : Point} {a b : ℝ} {u v : ℕ} (hu : u < k) (hv : v < k)
    (hd : Disjoint (interior (cell k r p a)) (interior (cell k r q b))) (he : side k r p a u = side k r q b v) :
    q = p + (2 * r * cos (ang k)) • unit (a + (2 * u + 1) * ang k) ∧
    ∃ w : ℤ, b + (2 * v + 1) * ang k = a + (2 * u + 1) * ang k + π + w * (2 * π) := by
  have hpq : p ≠ q := by
    rintro rfl; exact disjoint_left.mp hd (cell_center hk hr p a) (cell_center hk hr p b)
  obtain ⟨ha, hb⟩ := side_eq hk r p a hu
  obtain ⟨hc, hd'⟩ := side_eq hk r q b hv
  have hs : 2 * r * sin (ang k) ≠ 0 := by
    obtain ⟨_, _, s0, _, c0, _, hsn, _⟩ := ang_facts hk
    rw [hsn]; positivity
  have half : ∀ {x y : Point}, x + x = y + y → x = y := fun {x y} h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  have quarter : ∀ {x y : ℝ}, unit (x + π / 2) = unit y → unit x = unit (y - π / 2) := fun {x y} h => by
    obtain ⟨w, hw⟩ := unit_inj h
    rw [show x = y - π / 2 + w * (2 * π) by linarith]
    simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rcases pair_eq_pair_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩
  · exfalso
    rw [h, h', hc] at ha
    rw [h, h', hd'] at hb
    have := quarter (smul_right_injective _ hs hb)
    rw [add_sub_cancel_right] at this
    rw [this] at ha
    exact hpq (half (add_right_cancel ha)).symm
  · rw [h, h', add_comm, hc] at ha
    rw [h, h', ← neg_sub, hd', ← smul_neg, ← unit_add_pi] at hb
    have hn := quarter (smul_right_injective _ hs hb.symm)
    rw [show b + (2 * v + 1) * ang k + π / 2 + π - π / 2 = b + (2 * v + 1) * ang k + π by ring, unit_add_pi] at hn
    constructor
    · rw [hn, smul_neg] at ha ⊢
      apply half
      have h1 := congrArg Prod.fst ha
      have h2 := congrArg Prod.snd ha
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> linarith
    · rw [← unit_add_pi] at hn
      obtain ⟨w, hw⟩ := unit_inj hn
      exact ⟨-w - 1, by push_cast; linarith⟩

theorem normalize : Target.normalize := by
  intro k n r p a hk ho ⟨hr, hdis, hlink⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  let o : Fin n := ⟨0, hn⟩
  obtain ⟨h0, h1, _, _, _, _, _, hrad, hr1⟩ := ang_facts hk
  have hka := Chains.k_ang hk
  obtain ⟨l, hl⟩ := id ho
  -- all angles agree with the first one up to multiples of `t`
  have phase : ∀ i, ∃ s w : ℤ, a i = a o + s * ang k + w * (2 * π) := by
    intro i
    induction hlink o i with
    | refl => exact ⟨0, 0, by simp⟩
    | @tail b c _ hbc ih =>
      by_cases e : b = c
      · exact e ▸ ih
      obtain ⟨s, w, hs⟩ := ih
      obtain ⟨u, hu, v, hv, huv⟩ := hbc
      obtain ⟨w', hw'⟩ := (common_side hk hr hu hv (hdis b c e) huv).2
      exact ⟨s + 2 * u - 2 * v + k, w + w', by push_cast; linear_combination hw' + hs - hka⟩
  choose s w hsw using phase
  set c := rad k / r with hcd
  have hc : 0 < c := by positivity
  have hcr : c * r = rad k := by rw [hcd]; field_simp
  set F := sim c (a o) 0 with hF
  obtain ⟨f1, f2, f3, f4⟩ := sim_facts hc (a o) 0
  have img : ∀ i, F '' cell k r (p i) (a i) = tile k (F (p i)) (s i - 1) := fun i =>
    sim_cell hk hcr (a o) 0 (p i) (hsw i) hc
  refine ⟨fun i => F (p i), fun i => s i - 1, ⟨fun i j hij => ?_, fun i j => ?_⟩, fun i => ?_⟩
  · rw [← img, ← img, f2, f2]; exact (disjoint_image_iff f3).mpr (hdis i j hij)
  · induction hlink i j with
    | refl => exact .refl
    | @tail b d _ hbc ih =>
      by_cases e : b = d
      · exact e ▸ ih
      obtain ⟨u, hu, v, hv, huv⟩ := hbc
      obtain ⟨g1, w', hw'⟩ := common_side hk hr hu hv (hdis b d e) huv
      refine ih.tail ⟨s b + 2 * u + 1, show (s b + 2 * u + 1 - (s b - 1)) % 2 = 0 by omega, ?_, ?_⟩
      · have : s d = s b + 2 * u - 2 * v + k + 2 * (k * (w' + w b - w d)) := by
          have : ((s d : ℤ) : ℝ) = ((s b + 2 * u - 2 * v + k + 2 * (k * (w' + w b - w d)) : ℤ) : ℝ) := by
            refine mul_right_cancel₀ h0.ne' ?_
            push_cast
            linear_combination hw' + hsw b - hsw d - (1 + 2 * (w' + w b - w d) : ℝ) * hka
          exact_mod_cast this
        change (s d - 1 - (s b - 1)) % 2 = 1
        omega
      · simp only [hF]
        rw [g1, sim_add, show c * (2 * r * cos (ang k)) = 1 by linear_combination 2 * cos (ang k) * hcr + hr1, one_smul,
          hsw b, show a o + s b * ang k + w b * (2 * π) + (2 * u + 1) * ang k - a o =
            ((s b + 2 * u + 1 : ℤ) : ℝ) * ang k + w b * (2 * π) by push_cast; ring]
        simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · have e : hull k (fun i => F (p i)) (fun i => s i - 1) = F '' convexHull ℝ (⋃ j, cell k r (p j) (a j)) := by
      rw [f1, image_iUnion]; exact congrArg _ (iUnion_congr fun i => (img i).symm)
    rw [e, f4, ← tile_volume hk (F (p i)) (s i - 1), ← img, f4]
    exact (mul_div_mul_left _ _ (by positivity)).symm

end OddHulls.A
