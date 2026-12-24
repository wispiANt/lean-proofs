module

public import OddHulls.B.BestValue

/-! The doubled area of a best polygon is at most `V(g; a, b)`, edge by edge. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real List
open Chains (det turn chain area2 ang rad pos Corner Label nth Best Base Edge Hop Shape Levers Crosses J)

variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

theorem unit_pair (u v : ℝ) : Chains.unit (u + v) + Chains.unit (u - v) = (2 * cos v) • Chains.unit u := by
  ext <;> simp [Chains.unit, cos_add, sin_add, cos_sub, sin_sub] <;> ring

/-- Prefix sums of the area formula, up to cell `x`. -/
def front (k : ℕ) (h : ℕ → ℤ) (E ε : ℤ) (x : ℕ) : ℝ :=
  ∑ y ∈ Finset.range x, (det (Chains.centre k h y) (Chains.centre k h (y + 1)) + one k ε) +
    extra k E ε * ∑ y ∈ Finset.range (x - 1), desc h y

theorem extra_pos (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (h2 : A - E = ε)
    (h3 : ε = 1 ∧ k % 4 = 1 ∨ ε = -1 ∧ k % 4 = 3) : 0 < extra k E ε ∧ extra k E ε < sin (ang k) := by
  obtain ⟨h0, h5, hs, hs1, hc, e1, e2, hr, hr1⟩ := Chains.ang_facts hk
  obtain ⟨r1, r2, _, _⟩ := Chains.rad_lt hk
  have ht : 0 < sin (ang k) := by rw [e2]; positivity
  have hc1 : cos (ang k) < 1 := by rw [e1]; nlinarith
  have r3 : 1 / 2 < rad k := by nlinarith
  rw [extra_eq hk h1 h2 h3]
  have q : 0 < rad k ^ 2 * (1 - cos (ang k)) := by have := sub_pos.mpr hc1; positivity
  have q2 : rad k ^ 2 * (1 - cos (ang k)) < 1 / 8 := by nlinarith
  split_ifs
  · constructor <;> nlinarith
  · have e : sin (ang k) * (1 - 2 * si k / cos (ang k)) + 2 * (rad k ^ 2 * sin (ang k) * (1 - cos (ang k))) =
        sin (ang k) * (1 - 2 * si k / cos (ang k) + 2 * (rad k ^ 2 * (1 - cos (ang k)))) := by ring
    have hct : 0 < cos (ang k) := by linarith
    have r5 : 2 * si k / cos (ang k) < 1 := by rw [div_lt_one hct, si]; linarith
    have r6 : 2 * si k ≤ 2 * si k / cos (ang k) := by
      rw [le_div_iff₀ hct, si]; nlinarith
    rw [e]
    refine ⟨by apply mul_pos ht; linarith, ?_⟩
    have : rad k ^ 2 * (1 - cos (ang k)) < si k := by rw [e1, si]; nlinarith [mul_pos hs hs]
    have := mul_pos ht (show 0 < 2 * si k / cos (ang k) - 2 * (rad k ^ 2 * (1 - cos (ang k))) by linarith)
    linarith

theorem desc_nonneg (h : ℕ → ℤ) (y : ℕ) : 0 ≤ desc h y := by unfold desc; split_ifs <;> norm_num

/-- One letter. -/
theorem front_single {E ε : ℤ} (hX : 0 < extra k E ε) (x : ℕ) :
    front k h E ε x + det (Chains.centre k h x) (Chains.centre k h (x + 1)) + one k ε ≤ front k h E ε (x + 1) := by
  rw [front, front, Finset.sum_range_succ]
  have : ∑ y ∈ Finset.range (x - 1), desc h y ≤ ∑ y ∈ Finset.range (x + 1 - 1), desc h y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun y _ _ => desc_nonneg h y
  nlinarith

/-- A run of descents. -/
theorem front_run {E ε j : ℤ} (hX : 0 < extra k E ε) (x q : ℕ)
    (hw : ∀ s < q, h (x + 2 * s) = j + 1 ∧ h (x + 2 * s + 1) = j) :
    Chains.centre k h (x + 2 * q) = Chains.centre k h x + (2 * cos (ang k / 2) * q) • Chains.unit ((j + 1 / 2) * ang k) ∧
    front k h E ε x + det (Chains.centre k h x) (Chains.centre k h (x + 2 * q)) +
      q * (2 * one k ε + extra k E ε - sin (ang k)) ≤ front k h E ε (x + 2 * q) := by
  induction q with
  | zero => simp [det, mul_comm]
  | succ q ih =>
    obtain ⟨c1, c2⟩ := ih fun s hs => hw s (by omega)
    obtain ⟨w1, w2⟩ := hw q (by omega)
    set y := x + 2 * q with hy
    set w := Chains.unit ((j + 1 / 2) * ang k) with hwd
    have s1 : Chains.centre k h (y + 1) = Chains.centre k h y + Chains.unit ((j + 1 : ℤ) * ang k) := by
      rw [Chains.centre_succ, w1]
    have s2 : Chains.centre k h (y + 2) = Chains.centre k h y + (2 * cos (ang k / 2)) • w := by
      rw [Chains.centre_succ k h (y + 1), s1, w2, hwd, add_assoc, ← unit_pair]
      push_cast; ring_nf
    have s3 : det (Chains.unit ((j + 1 : ℤ) * ang k)) (Chains.unit (j * ang k)) = -sin (ang k) := by
      rw [det_units, ← sin_neg]; congr 1; push_cast; ring
    have hyq : x + 2 * (q + 1) = y + 2 := by omega
    rw [hyq]
    refine ⟨by rw [s2, c1, add_assoc, ← add_smul]; push_cast; ring_nf, ?_⟩
    have f1 : front k h E ε y + det (Chains.centre k h y) (Chains.centre k h (y + 1)) +
        det (Chains.centre k h (y + 1)) (Chains.centre k h (y + 2)) + 2 * one k ε + extra k E ε ≤ front k h E ε (y + 2) := by
      rw [front, front, Finset.sum_range_succ, Finset.sum_range_succ, show y + 2 - 1 = y + 1 by omega,
        Finset.sum_range_succ (desc h)]
      have : ∑ y ∈ Finset.range (y - 1), desc h y ≤ ∑ y ∈ Finset.range y, desc h y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun y _ _ => desc_nonneg h y
      have hd : desc h y = 1 := by simp [desc, w1, w2]
      rw [hd]; nlinarith
    have hlin : det (Chains.centre k h y) (Chains.centre k h (y + 1)) +
        det (Chains.centre k h (y + 1)) (Chains.centre k h (y + 2)) =
        det (Chains.centre k h y) (Chains.centre k h (y + 2)) - sin (ang k) := by
      have := s3
      rw [Chains.centre_succ k h (y + 1), s1, w2]
      simp only [det, Prod.fst_add, Prod.snd_add] at this ⊢
      linear_combination this
    have hpar : det (Chains.centre k h y) (Chains.centre k h (y + 2)) =
        det (Chains.centre k h x) (Chains.centre k h (y + 2)) - det (Chains.centre k h x) (Chains.centre k h y) := by
      rw [s2, c1]
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    push_cast
    linarith

theorem gamma_zero {t : ℝ} {z : ℤ} (h : z = 0 ∨ z = 2 ∨ z = -2) : sin (z * t) - z / 2 * sin (2 * t) = 0 := by
  rcases h with rfl | rfl | rfl <;> simp

/-- What an edge adds, apart from the terms that cancel between neighbours. -/
def add (k : ℕ) (C C' : Point) (I I' : ℤ) : ℝ := det C C' +
  rad k * det (Chains.unit (I * ang k) + Chains.unit (I' * ang k)) (C' - C) +
  rad k ^ 2 * (sin ((I' - I : ℤ) * ang k) - (I' - I : ℤ) / 2 * sin (2 * ang k))

theorem add_single (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (h2 : A - E = ε) (h3 : ε = 1 ∨ ε = -1) (x : ℕ) :
    add k (Chains.centre k h x) (Chains.centre k h (x + 1)) (h x - A) (h x - E) =
      det (Chains.centre k h x) (Chains.centre k h (x + 1)) + one k ε := by
  obtain ⟨a1, a2, _⟩ := half_trig hk h1 h2 h3
  have hd : Chains.centre k h (x + 1) - Chains.centre k h x = Chains.unit (h x * ang k) := by
    rw [Chains.centre_succ]; abel
  have : ∀ u v w : Point, det (u + v) w = det u w + det v w := fun u v w => by simp [det]; ring
  rw [add, hd, this, det_units, det_units, show h x - E - (h x - A) = ε by omega]
  push_cast
  rw [show (h x : ℝ) * ang k - (h x - A) * ang k = A * ang k by ring,
    show (h x : ℝ) * ang k - (h x - E) * ang k = E * ang k by ring, a1, a2, one]
  ring

theorem add_run (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (hE : E % 2 = 0) (h2 : A - E = ε)
    (h3 : ε = 1 ∨ ε = -1) {x q : ℕ} {j I I' : ℤ} (hc : Chains.centre k h (x + 2 * q) =
      Chains.centre k h x + (2 * cos (ang k / 2) * q) • Chains.unit ((j + 1 / 2) * ang k))
    (hI : (I - j) % 2 = 0) (hI' : (I' - j) % 2 = 0) (h4 : |2 * I - 2 * j - 1 + k| ≤ 2)
    (h5 : |2 * I' - 2 * j - 1 + k| ≤ 2) :
    add k (Chains.centre k h x) (Chains.centre k h (x + 2 * q)) I I' =
      det (Chains.centre k h x) (Chains.centre k h (x + 2 * q)) + q * (2 * one k ε + extra k E ε - sin (ang k)) := by
  have h4 := abs_le.mp h4
  have h5 := abs_le.mp h5
  have hkt := Chains.k_ang hk
  -- both corners are equally high
  have val : ∀ I : ℤ, (I - j) % 2 = 0 → -2 ≤ 2 * I - 2 * j - 1 + k ∧ 2 * I - 2 * j - 1 + (k : ℤ) ≤ 2 →
      sin ((j + 1 / 2) * ang k - I * ang k) = sin ((E + 1 / 2) * ang k) := by
    intro I q1 q2
    have c : (I = j - E) ∨ (ε = -1 ∧ I = j - E + 2) := by omega
    rcases c with rfl | ⟨rfl, rfl⟩
    · congr 1; push_cast; ring
    · have r1 : (A : ℝ) + E = k := by exact_mod_cast h1
      have r2 : (A : ℝ) - E = -1 := by exact_mod_cast h2
      rw [← sin_pi_sub]; congr 1; push_cast
      rw [← hkt, ← r1]
      linear_combination ang k * r2
  have e1 : sin ((E + 1) * ang k) + sin (E * ang k) = 2 * sin ((E + 1 / 2) * ang k) * cos (ang k / 2) := by
    rw [show ((E : ℝ) + 1) * ang k = (E + 1 / 2) * ang k + ang k / 2 by ring,
      show (E : ℝ) * ang k = (E + 1 / 2) * ang k - ang k / 2 by ring, sin_add, sin_sub]; ring
  have hd : Chains.centre k h (x + 2 * q) - Chains.centre k h x =
      (2 * cos (ang k / 2) * q) • Chains.unit ((j + 1 / 2) * ang k) := by rw [hc]; abel
  have : ∀ (u v w : Point) (s : ℝ), det (u + v) (s • w) = s * (det u w + det v w) := fun u v w s => by
    simp [det]; ring
  rw [add, hd, this, det_units, det_units, val I hI h4, val I' hI' h5, gamma_zero (by omega), extra, e1]
  ring

theorem index_near (hk : 5 ≤ k) {ψ c : ℝ} {I : ℤ} (e : ψ = (c - k / 2) * ang k) (h1 : |I * ang k - ψ| ≤ ang k) :
    -2 ≤ 2 * (I : ℝ) - 2 * c + k ∧ 2 * (I : ℝ) - 2 * c + k ≤ 2 := by
  have h0 := (Chains.ang_facts hk).1
  have h1 := abs_le.mp h1
  rw [e] at h1
  constructor <;> refine le_of_mul_le_mul_right ?_ h0 <;> linarith

/-- The normal of a hop lies in the right interval. -/
theorem hop_range (hk : 5 ≤ k) {ν φ c : ℝ} {g : ℤ} (h1 : |g * ang k - φ| ≤ ang k) (h2 : ν - π < φ ∧ φ < ν)
    (h3 : (g : ℝ) - 1 / 2 ≤ c) (h4 : c ≤ g) : ν - 2 * π < (c - k / 2) * ang k ∧ (c - k / 2) * ang k < ν - 2 * π + 2 * π := by
  obtain ⟨h0, h5, _⟩ := Chains.ang_facts hk
  have hkt := Chains.k_ang hk
  have h1 := abs_le.mp h1
  have e : (c - k / 2) * ang k = c * ang k - π / 2 := by rw [← hkt]; ring
  have a1 := mul_le_mul_of_nonneg_right h3 h0.le
  have a2 := mul_le_mul_of_nonneg_right h4 h0.le
  rw [e]
  constructor <;> linarith

theorem step_single (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (hA : A % 2 = 1) (h2 : A - E = ε)
    (h3 : ε = 1 ∨ ε = -1) (hX : 0 < extra k E ε) {x : ℕ} {I I' : ℤ} (wx : (h x - x) % 2 = 0) (p1 : (I - x) % 2 = 1)
    (p2 : (I' - (x + 1 : ℕ)) % 2 = 1) {ψ : ℝ} (hψ : ψ = (h x - k / 2) * ang k) (b1 : |I * ang k - ψ| ≤ ang k)
    (b2 : |I' * ang k - ψ| ≤ ang k) : add k (Chains.centre k h x) (Chains.centre k h (x + 1)) I I' ≤
      front k h E ε (x + 1) - front k h E ε x := by
  have m1 : -2 ≤ 2 * I - 2 * h x + k ∧ 2 * I - 2 * h x + k ≤ 2 := by exact_mod_cast index_near hk hψ b1
  have m2 : -2 ≤ 2 * I' - 2 * h x + k ∧ 2 * I' - 2 * h x + k ≤ 2 := by exact_mod_cast index_near hk hψ b2
  push_cast at p2
  rw [show I = h x - A by omega, show I' = h x - E by omega, add_single hk h1 h2 h3]
  linarith [front_single (h := h) hX x]

theorem step_run (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (hE : E % 2 = 0) (h2 : A - E = ε)
    (h3 : ε = 1 ∨ ε = -1) (hX : 0 < extra k E ε) {x q : ℕ} {I I' l : ℤ} (wx : (l + 1 - x) % 2 = 0)
    (hw : ∀ s < q, h (x + 2 * s) = l + 1 ∧ h (x + 2 * s + 1) = l) (p1 : (I - x) % 2 = 1)
    (p2 : (I' - (x + 2 * q : ℕ)) % 2 = 1) {ψ : ℝ} (hψ : ψ = (l + 1 / 2 - k / 2) * ang k) (b1 : |I * ang k - ψ| ≤ ang k)
    (b2 : |I' * ang k - ψ| ≤ ang k) : add k (Chains.centre k h x) (Chains.centre k h (x + 2 * q)) I I' ≤
      front k h E ε (x + 2 * q) - front k h E ε x := by
  have n1 := index_near hk hψ b1
  have n2 := index_near hk hψ b2
  have m1 : -2 ≤ 2 * I - 2 * l - 1 + k ∧ 2 * I - 2 * l - 1 + k ≤ 2 := by
    have : (-2 : ℝ) ≤ 2 * I - 2 * l - 1 + k ∧ (2 * I - 2 * l - 1 + k : ℝ) ≤ 2 := by constructor <;> linarith
    exact_mod_cast this
  have m2 : -2 ≤ 2 * I' - 2 * l - 1 + k ∧ 2 * I' - 2 * l - 1 + k ≤ 2 := by
    have : (-2 : ℝ) ≤ 2 * I' - 2 * l - 1 + k ∧ (2 * I' - 2 * l - 1 + k : ℝ) ≤ 2 := by constructor <;> linarith
    exact_mod_cast this
  obtain ⟨c1, c2⟩ := front_run hX x q hw
  push_cast at p2
  rw [add_run hk h1 hE h2 h3 c1 (by omega) (by omega) (abs_le.mpr m1) (abs_le.mpr m2)]
  linarith

theorem edge_add (k : ℕ) (C C' : Point) (I I' : ℤ) : det (C + rad k • Chains.unit (I * ang k))
    (C' + rad k • Chains.unit (I' * ang k)) = add k C C' I I' + rad k * det C' (Chains.unit (I' * ang k)) -
      rad k * det C (Chains.unit (I * ang k)) + rad k ^ 2 * sin (2 * ang k) * ((I' - I) / 2) := by
  rw [det_edge, add]; push_cast
  rw [show (I' : ℝ) * ang k - I * ang k = (I' - I) * ang k by ring]; ring

theorem det_closing (r x y : ℝ) (P : Point) : det (P + r • Chains.unit x) (0 + r • Chains.unit y) =
    r * det P (Chains.unit y) + r ^ 2 * sin (y - x) := by
  simp only [zero_add, ← det_units, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Doubled area of a closed polygon whose edges satisfy `add ≤ F (j+1) - F j`. -/
theorem sum_edges (k : ℕ) (C : ℕ → Point) (I : ℕ → ℤ) (F : ℕ → ℝ) (h0 : C 0 = 0) (n : ℕ)
    (H : ∀ j < n, add k (C j) (C (j + 1)) (I j) (I (j + 1)) ≤ F (j + 1) - F j) :
    ∑ i ∈ Finset.range n, det (C i + rad k • Chains.unit (I i * ang k)) (C (i + 1) + rad k • Chains.unit (I (i + 1) * ang k)) +
      det (C n + rad k • Chains.unit (I n * ang k)) (C 0 + rad k • Chains.unit (I 0 * ang k)) ≤
    F n - F 0 + rad k * det (C n) (Chains.unit (I n * ang k)) + rad k * det (C n) (Chains.unit (I 0 * ang k)) +
      rad k ^ 2 * sin (2 * ang k) * ((I n - I 0) / 2) + rad k ^ 2 * sin (I 0 * ang k - I n * ang k) := by
  have : ∀ j ≤ n, ∑ i ∈ Finset.range j, det (C i + rad k • Chains.unit (I i * ang k))
      (C (i + 1) + rad k • Chains.unit (I (i + 1) * ang k)) ≤ F j - F 0 + rad k * det (C j) (Chains.unit (I j * ang k)) +
        rad k ^ 2 * sin (2 * ang k) * ((I j - I 0) / 2) := by
    intro j
    induction j with
    | zero => intro _; simp [h0, det]
    | succ j ih =>
      intro hj
      have q1 := H j hj
      have q2 := ih (by omega)
      rw [Finset.sum_range_succ, edge_add]
      linarith
  have := this n le_rfl
  rw [h0, det_closing]
  linarith

/-- One edge of a best polygon with lifted normal `ψ` and lifted indices `I`, `I'`. -/
theorem edge_step (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (hA : A % 2 = 1) (hE : E % 2 = 0) (h2 : A - E = ε)
    (h3' : ε = 1 ∨ ε = -1) (hX : 0 < extra k E ε) (B : Best k m h L) {φ : ℕ → ℝ} (hφ : Levers k m h L φ)
    (hshape : ∀ u v, Hop L u v → Shape k h u v) {ν ψ : ℝ} (i1 : ∀ i < m, ν - π < φ i ∧ φ i < ν) {j : ℕ} {I I' : ℤ}
    (hj : j + 1 < L.length) (j1 : Chains.Normal (pos k h (nth L j)) (pos k h (nth L (j + 1))) ψ)
    (j2 : ν - 2 * π < ψ) (j3 : ψ < ν) (j4 : |I * ang k - ψ| ≤ ang k) (j5 : |I' * ang k - ψ| ≤ ang k)
    (p1 : (I - (nth L j).1) % 2 = 1) (p2 : (I' - (nth L (j + 1)).1) % 2 = 1) (hm1 : (nth L (j + 1)).1 ≤ m) :
    add k (Chains.centre k h (nth L j).1) (Chains.centre k h (nth L (j + 1)).1) I I' ≤
      front k h E ε (nth L (j + 1)).1 - front k h E ε (nth L j).1 := by
  have h0 := (Chains.ang_facts hk).1
  have hmon : (nth L j).1 ≤ (nth L (j + 1)).1 := B.index_mono (Nat.le_succ j) (by omega)
  rcases hmon.eq_or_lt with he | hlt
  · -- inside one cell
    rw [← he] at p2 ⊢
    have b4 := abs_le.mp j4
    have b5 := abs_le.mp j5
    have d1 : I' ≤ I + 2 := int_le h0 (by push_cast; linarith)
    have d2 : I ≤ I' + 2 := int_le h0 (by push_cast; linarith)
    rw [add, gamma_zero (by omega)]
    simp [det, mul_comm]
  · have hop : Hop L (nth L j) (nth L (j + 1)) := ⟨Chains.edge_index.mpr ⟨j, by omega, rfl, rfl⟩, hlt⟩
    have hxm : (nth L j).1 < m := lt_of_lt_of_le hlt hm1
    have b6 := hφ.near (nth L j).1 hxm
    have b7 := i1 (nth L j).1 hxm
    have wx := B.mem.word (nth L j).1 hxm
    have j3 : ψ < ν - 2 * π + 2 * π := by linarith
    rcases hshape _ _ hop with ⟨hx, hnr⟩ | ⟨l, q, hq, hx, hw, hnr⟩
    · obtain ⟨r1, r2⟩ := hop_range hk b6 b7 (c := h (nth L j).1) (by linarith) le_rfl
      rw [hx] at p2 ⊢
      exact step_single hk h1 hA h2 h3' hX wx p1 p2 (normal_unique j1 hnr j2 j3 r1 r2) j4 j5
    · obtain ⟨w1, _⟩ := hw 0 hq
      simp only [mul_zero, add_zero] at w1
      obtain ⟨r1, r2⟩ := hop_range hk b6 b7 (c := l + 1 / 2) (by rw [w1]; push_cast; linarith)
        (by rw [w1]; push_cast; linarith)
      rw [w1] at wx
      rw [hx] at p2 ⊢
      exact step_run hk h1 hE h2 h3' hX wx hw p1 p2 (normal_unique j1 hnr j2 j3 r1 r2) j4 j5

theorem window (hk : 5 ≤ k) {ν φ : ℝ} {g x : ℤ} (h1 : ν - π < φ ∧ φ < ν) (h2 : |g * ang k - φ| ≤ ang k)
    (h3 : |x * ang k - ν| ≤ ang k) : g - 1 ≤ x ∧ x ≤ g + k + 1 := by
  have h0 := (Chains.ang_facts hk).1
  have hkt := Chains.k_ang hk
  have b1 := abs_le.mp h2
  have b3 := abs_le.mp h3
  constructor
  · have : g < x + 2 := int_lt h0 (by push_cast; linarith)
    omega
  · have : x < g + k + 2 := int_lt h0 (by push_cast; nlinarith)
    omega

theorem width (hk : 5 ≤ k) {ν φ φ' : ℝ} {g g' : ℤ} (h1 : ν - π < φ ∧ φ < ν) (h1' : ν - π < φ' ∧ φ' < ν)
    (h2 : |g * ang k - φ| ≤ ang k) (h3 : |g' * ang k - φ'| ≤ ang k) : g ≤ g' + k + 1 := by
  have h0 := (Chains.ang_facts hk).1
  have hkt := Chains.k_ang hk
  have b1 := abs_le.mp h2
  have b3 := abs_le.mp h3
  have : g < g' + k + 2 := int_lt h0 (by push_cast; nlinarith)
  omega

/-- The area formula for best polygons, as an inequality. -/
theorem best_value (hk : 5 ≤ k) (ho : Odd k) (hm : 1 ≤ m) (B0 : Best k m h L) : ∃ (g : ℕ → ℤ) (a b : ℤ),
    (∀ i < m, (g i - i) % 2 = 0) ∧ (∀ i j, i < j → j < m → g i ≤ g j + 1) ∧ (a - g 0) % 2 = 1 ∧
    (b - g (m - 1)) % 2 = 0 ∧ |a - b| ≤ 2 ∧
    (∀ i < m, (g i - 1 ≤ a ∧ a ≤ g i + k + 1) ∧ g i - 1 ≤ b ∧ b ≤ g i + k + 1) ∧
    (∀ i j, i < m → j < m → g i ≤ g j + k + 1) ∧ Chains.value k h L ≤ pathValue k m g a b := by
  obtain ⟨g, φ, _, hpos, B, hφ, hshape, hs⟩ := Chains.structure_theorem k m h L hk ho B0
  obtain ⟨A, E, ε, h1, hA, hE, hE2, hA3, h2, h3⟩ := halves hk ho
  have h3' : ε = 1 ∨ ε = -1 := by omega
  obtain ⟨h0, h5, hsi, _, hc, e1, e2, hr, hr1⟩ := Chains.ang_facts hk
  obtain ⟨ν, ψ, I, i1, i2, i3, i4, i5⟩ := best_lifts hk hm B hφ
  have hX := (extra_pos hk h1 h2 h3).1
  have hpi := pi_pos
  have hkt := Chains.k_ang hk
  have hN := B.mem.three
  set n := L.length - 1 with hn
  have hbase : Base L (nth L 0) (nth L n) := B.base_index.mpr ⟨rfl, rfl⟩
  obtain ⟨x0, xn⟩ := Chains.ends k m g L hk ho B _ _ hbase
  have cor : ∀ j ≤ n, (nth L j).1 ≤ m ∧ ((nth L j).2 - (nth L j).1) % 2 = 1 := fun j hj => by
    rw [Chains.nth_eq (show j < L.length by omega)]; exact B.mem.corner _ (getElem_mem _)
  have par : ∀ j ≤ n, (I j - (nth L j).1) % 2 = 1 := fun j hj => by
    obtain ⟨q, hq⟩ := (i3 j (by omega)).dvd
    have := (cor j hj).2
    have e : 2 * (k : ℤ) * q = 2 * (k * q) := by ring
    omega
  have wg := B.mem.word
  have win : ∀ i < m, ∀ x : ℤ, |x * ang k - ν| ≤ ang k → g i - 1 ≤ x ∧ x ≤ g i + k + 1 := fun i hi x hx =>
    window hk (i1 i hi) (hφ.near i hi) hx
  have hvalue : Chains.value k h L = Chains.value k g L := by
    unfold Chains.value; exact congrArg _ (map_congr_left fun c hc => (hpos c hc).symm)
  refine ⟨g, I 0 + 2 * k, I n, wg, hs, ?_, ?_, ?_, fun i hi => ⟨win i hi _ i4, win i hi _ i5⟩, ?_, ?_⟩
  · have q1 := par 0 (by omega); have q2 := wg 0 hm; rw [x0] at q1; push_cast at q1 q2; omega
  · have q1 := par n le_rfl; have q2 := wg (m - 1) (by omega); rw [xn] at q1; push_cast [Nat.cast_sub hm] at q2; omega
  · have b1 := abs_le.mp i4
    have b2 := abs_le.mp i5
    exact abs_le.mpr ⟨by
      have : I n ≤ I 0 + 2 * k + 2 := int_le h0 (by push_cast at b1 ⊢; linarith)
      omega, by
      have : I 0 + 2 * k ≤ I n + 2 := int_le h0 (by push_cast at b1 ⊢; linarith)
      omega⟩
  · exact fun i j hi hj => width hk (i1 i hi) (i1 j hj) (hφ.near i hi) (hφ.near j hj)
  rw [hvalue]
  -- the points through lifted indices
  have pt : ∀ j ≤ n, pos k g (nth L j) = Chains.centre k g (nth L j).1 + rad k • Chains.unit (I j * ang k) := fun j hj =>
    (pos_congr hk g (nth L j).1 (i3 j (by omega))).symm
  have edge : ∀ j < n, add k (Chains.centre k g (nth L j).1) (Chains.centre k g (nth L (j + 1)).1) (I j) (I (j + 1)) ≤
      front k g E ε (nth L (j + 1)).1 - front k g E ε (nth L j).1 := by
    intro j hj
    obtain ⟨j1, j2, j3, j4, j5⟩ := i2 j (by omega)
    exact edge_step hk h1 hA hE h2 h3' hX B hφ hshape i1 (by omega) j1 j2 j3 j4 j5 (par j hj.le) (par (j + 1) hj)
      (cor (j + 1) hj).1
  have hv : Chains.value k g L = ∑ i ∈ Finset.range n, det (pos k g (nth L i)) (pos k g (nth L (i + 1))) +
      det (pos k g (nth L n)) (pos k g (nth L 0)) :=
    area2_sum (0, 0) (pos k g) L (by rintro rfl; simp at hN)
  have hp0 : Chains.unit ((I 0 + 2 * k : ℤ) * ang k) = Chains.unit (I 0 * ang k) := by
    have : ((I 0 + 2 * k : ℤ) : ℝ) * ang k = I 0 * ang k + 2 * π := by push_cast; rw [← hkt]; ring
    simp only [Chains.unit, this, cos_add_two_pi, sin_add_two_pi]
  have hs0 : sin (((I 0 + 2 * k : ℤ) - I n : ℝ) * ang k) = sin (I 0 * ang k - I n * ang k) := by
    rw [← sin_add_two_pi (I 0 * ang k - I n * ang k), ← hkt]; congr 1; push_cast; ring
  have hf : front k g E ε m = rest k m g E ε 0 := by rw [front, rest, Finset.range_eq_Ico, Finset.range_eq_Ico]
  have total := sum_edges k (fun j => Chains.centre k g (nth L j).1) I (fun j => front k g E ε (nth L j).1)
    (by simp [x0, Chains.centre]) n edge
  have e0 : front k g E ε 0 = 0 := by simp [front]
  simp only [x0, xn, hf, e0] at total
  rw [hv, pathValue_eq hk h1 h2 h3, hp0, hs0, pt 0 (by omega), pt n le_rfl, x0, xn,
    Finset.sum_congr rfl fun i hi => by
      rw [pt i (by have := Finset.mem_range.mp hi; omega), pt (i + 1) (by have := Finset.mem_range.mp hi; omega)]]
  refine total.trans (le_of_eq ?_)
  push_cast; ring

end OddHulls.B
