module

public import OddHulls.A.Turning

/-! The contact bound with separate treatment of two cells of the same type. Every gap is compared with one or two
directions of the norm. The separation enters only for opposite types, through `side_apart`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot gapCross)

variable {k : ℕ}

theorem norm_ge (hk : 5 ≤ k) (G : Point) (n : ℤ) :
    (if n % 2 = 1 then 2 * rad k else contactOne k) * dot G (unit (n * (ang k / 2))) ≤ contactNorm k G := by
  have hz : (0 : ℤ) < 4 * k := by omega
  have m0 := Int.emod_nonneg n hz.ne'
  have m1 := Int.emod_lt_of_pos n hz
  have m2 := Int.emod_add_mul_ediv n (4 * k)
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le m0
  have hl' : n % (4 * (k : ℤ)) = l := hl
  refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove (⟨l, by omega⟩ : Fin (4 * k)))
  have hp : (l % 2 = 1) ↔ (n % 2 = 1) := by
    set w := n / (4 * (k : ℤ))
    have : 4 * (k : ℤ) * w = 2 * (2 * (k * w)) := by ring
    omega
  have e : (n : ℝ) * (ang k / 2) = l * (ang k / 2) + (n / (4 * k) : ℤ) * (2 * π) := by
    have : (n : ℝ) = l + 4 * k * (n / (4 * k) : ℤ) := by rw [hl'] at m2; exact_mod_cast m2.symm
    rw [← Chains.k_ang hk]; nth_rw 1 [this]; ring
  rw [e]; simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hp]

theorem same_ge (hk : 5 ≤ k) (G : Point) {j z : ℤ} (h : (j - z) % 2 = 1) :
    2 * rad k * det (unit (j * ang k)) G ≤ contactSame k z G := by
  obtain ⟨i, hi⟩ := rep hk (show (j - (z + 1)) % 2 = 0 by omega)
  rw [hi]; exact le_ciSup (f := fun i : Fin k => 2 * rad k * det (unit (((z + 1 + 2 * (i.val : ℤ) : ℤ) : ℝ) * ang k)) G)
    (Set.finite_range _).bddAbove i

/-- The norm in the frame of an integer direction. -/
theorem norm_frame (hk : 5 ≤ k) (G : Point) (j : ℤ) :
    contactOne k * dot (unit (j * ang k)) G ≤ contactNorm k G ∧
    2 * rad k * (co k * |dot (unit (j * ang k)) G| + si k * |det (unit (j * ang k)) G|) ≤ contactNorm k G := by
  have hka := Chains.k_ang hk
  have v : ∀ ε : ℝ, dot G (unit (j * ang k + ε)) = cos ε * dot (unit (j * ang k)) G + sin ε * det (unit (j * ang k)) G := by
    intro ε; simp only [dot, det, unit, cos_add, sin_add]; ring
  have a0 := norm_ge hk G (2 * j)
  rw [ite_eq_right (by omega), show ((2 * j : ℤ) : ℝ) * (ang k / 2) = j * ang k + 0 by push_cast; ring, v] at a0
  have a1 := norm_ge hk G (2 * j + 1)
  rw [ite_eq_left (by omega), show ((2 * j + 1 : ℤ) : ℝ) * (ang k / 2) = j * ang k + ang k / 2 by push_cast; ring, v] at a1
  have a2 := norm_ge hk G (2 * j - 1)
  rw [ite_eq_left (by omega), show ((2 * j - 1 : ℤ) : ℝ) * (ang k / 2) = j * ang k + -(ang k / 2) by push_cast; ring, v,
    cos_neg, sin_neg] at a2
  have a3 := norm_ge hk G (2 * j + 1 + 2 * k)
  rw [ite_eq_left (by omega), show ((2 * j + 1 + 2 * k : ℤ) : ℝ) * (ang k / 2) = j * ang k + (ang k / 2 + π) by
    push_cast; linear_combination hka, v, cos_add_pi, sin_add_pi] at a3
  have a4 := norm_ge hk G (2 * j - 1 + 2 * k)
  rw [ite_eq_left (by omega), show ((2 * j - 1 + 2 * k : ℤ) : ℝ) * (ang k / 2) = j * ang k + (-(ang k / 2) + π) by
    push_cast; linear_combination hka, v, cos_add_pi, sin_add_pi, cos_neg, sin_neg] at a4
  refine ⟨by simpa [mul_comm] using a0, ?_⟩
  unfold co si
  rcases abs_cases (dot (unit (j * ang k)) G) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (det (unit (j * ang k)) G) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> linarith

theorem opp_num {r s c z w b N : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hsc : s ≤ c) (hb : 0 < b) (hb1 : b ≤ 1)
    (n1 : (2 * r * c + 2 * r * (s * b)) * z ≤ N) (n2 : 2 * r * (c * |z| + s * |w|) ≤ N) (len : 1 ≤ |z| + |w|)
    (dir : z < 1 → 0 ≤ z → |w| < b → False) : 2 * r * c * z + 2 * r * (s * b) ≤ N := by
  rcases lt_or_ge z 0 with hz | hz
  · refine le_trans ?_ n2
    have h1 := mul_le_mul_of_nonneg_left (hb1.trans len) hs.le
    have h2 := mul_le_mul_of_nonneg_right hsc (abs_nonneg z)
    have h3 : c * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hz.le
    rw [show 2 * r * c * z + 2 * r * (s * b) = 2 * r * (c * z + s * b) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rcases le_or_gt 1 z with h | h
  · have := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * r * (s * b) by positivity)
    linarith
  rcases le_or_gt b |w| with hw | hw
  · refine le_trans ?_ n2
    rw [abs_of_nonneg hz, show 2 * r * c * z + 2 * r * (s * b) = 2 * r * (c * z + s * b) by ring]
    have := mul_le_mul_of_nonneg_left hw hs.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact (dir h hz hw).elim

theorem num_facts {r s c : ℝ} (hr : 0 < r) (hr' : r < 9 / 14) (hs : 0 < s) (hs' : s < 1 / 3) (hc : 0 < c) (hc' : c ≤ 1)
    (h : s ^ 2 + c ^ 2 = 1) : s ≤ c ∧ 0 < 2 * r * s ^ 2 * c ∧ 2 * r * s ^ 2 * c < 2 * s ^ 2 ∧ 2 * r * s ^ 2 * c ≤ 1 := by
  have s2 : s ^ 2 < 1 / 9 := by nlinarith
  have s3 : 0 < s ^ 2 := by positivity
  have rc : r * c < 1 := by nlinarith
  have b1 : 2 * r * s ^ 2 * c < 2 * s ^ 2 := by nlinarith
  exact ⟨by nlinarith, by positivity, b1, by linarith⟩

theorem frame_sq (a : ℝ) (G : Point) : dot (unit a) G ^ 2 + det (unit a) G ^ 2 = dot G G := by
  simp only [dot, det, unit]; linear_combination (G.1 * G.1 + G.2 * G.2) * sin_sq_add_cos_sq a

theorem frame_dir (a b : ℝ) (G : Point) :
    dot (unit b) G = cos (b - a) * dot (unit a) G + sin (b - a) * det (unit a) G := by
  rw [cos_sub, sin_sub]; simp only [dot, det, unit]
  linear_combination -(cos b * G.1 + sin b * G.2) * sin_sq_add_cos_sq a

/-- Two cells of opposite type: the term of the gap, in the frame of the integer direction `j t`. -/
theorem opposite (hk : 5 ≤ k) {G : Point} (j : ℤ) (hd : 1 ≤ dot G G)
    (hs : ∃ i : ℤ, 1 ≤ dot (unit (i * ang k)) G) :
    2 * rad k * co k * dot (unit (j * ang k)) G + rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) ≤ contactNorm k G := by
  obtain ⟨h0, h1, s0, s1, c0, hc, hsn, hr, hr1⟩ := ang_facts hk
  obtain ⟨r1, r2, -, -⟩ := Chains.rad_lt hk
  obtain ⟨n1, n2⟩ := norm_frame hk G j
  obtain ⟨f1, f2, f3, f4⟩ := num_facts hr r2 s0 s1 c0 (cos_le_one _) (sin_sq_add_cos_sq (ang k / 2))
  have e0 : rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) =
      2 * rad k * (si k * (2 * rad k * sin (ang k / 2) ^ 2 * cos (ang k / 2))) := by rw [hsn, hc]; unfold si; ring
  have len := frame_sq (j * ang k) G
  rw [contactOne, e0] at n1
  rw [e0]
  obtain ⟨i, hi⟩ := hs
  rw [frame_dir (j * ang k), show (i : ℝ) * ang k - j * ang k = ((i - j : ℤ) : ℝ) * ang k by push_cast; ring] at hi
  have hcm := cos_multiple hk (i - j)
  have hsm := abs_sin_le_one (((i - j : ℤ) : ℝ) * ang k)
  generalize cos (((i - j : ℤ) : ℝ) * ang k) = α at *
  generalize sin (((i - j : ℤ) : ℝ) * ang k) = β at *
  generalize dot (unit (j * ang k)) G = z at *
  generalize det (unit (j * ang k)) G = w at *
  have l1 : 1 ≤ |z| + |w| := by
    have := mul_nonneg (abs_nonneg z) (abs_nonneg w)
    rw [← sq_abs z, ← sq_abs w] at len
    nlinarith [abs_nonneg z, abs_nonneg w]
  refine opp_num hr s0 c0 f1 f2 f4 n1 n2 l1 fun h1' hz hw' => ?_
  rcases hcm with ⟨rfl, rfl⟩ | a1
  · linarith
  · have h3 : β * w ≤ |w| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hsm)
    have h4 := mul_le_mul_of_nonneg_right a1 hz
    have h5 := mul_le_mul_of_nonneg_left h1'.le (show 0 ≤ cos (ang k) by linarith)
    linarith

theorem shoelace_split (y y' w w' : Point) : det (y + w) (y' + w') =
    det y y' + (det y' w' - det y w) + det (w + w') (y' - y) + det w w' := by
  simp [det]; ring

theorem half_sum (a t : ℝ) (G : Point) : det (unit a + unit (a + t)) G = 2 * cos (t / 2) * dot (unit (a + t / 2 + π / 2)) G := by
  have e1 : unit a = unit (a + t / 2 - t / 2) := by congr 1; ring
  have e2 : unit (a + t) = unit (a + t / 2 + t / 2) := by congr 1; ring
  rw [e1, e2]
  simp only [det, dot, unit, Prod.fst_add, Prod.snd_add, cos_add_pi_div_two, sin_add_pi_div_two]
  rw [cos_sub, sin_sub, cos_add (a + t / 2) (t / 2), sin_add (a + t / 2) (t / 2)]; ring

theorem contact_types : Target.contact_types := by
  intro k n P σ M x p hk ho A C
  obtain ⟨ν, ℓ, q, -, -, -, hq, hqM, hν, -⟩ := normals hk C
  obtain ⟨h0, h1, s0, s1, c0, hcs, hsn, hr, hr1⟩ := ang_facts hk
  have hka := Chains.k_ang hk
  have hc : corner k P x p M = corner k P x p 0 := by unfold corner; rw [C.closed.1, C.closed.2]
  let w : ℕ → Point := fun g => rad k • unit (q g * ang k)
  have hQ : ∀ g ≤ M, corner k P x p g = P (x g) + w g := fun g hg => by
    simp only [corner, w]; rw [unit_period hk (hq g hg)]
  have par : ∀ g ≤ M, (q g - σ (x g)) % 2 = 1 := fun g hg => by
    obtain ⟨i, hi⟩ := (hq g hg).dvd
    have := C.index g hg
    have : 2 * (k : ℤ) * i = 2 * (k * i) := by ring
    omega
  have near : ∀ g < M, |q (g + 1) - q g| ≤ 2 := by
    intro g hg
    have h2 := abs_le.mp (hν g hg).1
    have h3 := abs_le.mp (hν g hg).2
    have : |((q (g + 1) - q g : ℤ) : ℝ)| ≤ 2 := by
      push_cast; rw [abs_le]; constructor <;> by_contra! h <;> nlinarith
    exact_mod_cast this
  let G : ℕ → Point := fun g => P (x (g + 1)) - P (x g)
  let N : ℕ → ℝ := fun g => if (σ (x (g + 1)) - σ (x g)) % 2 = 0 then contactSame k (σ (x g)) (G g) else contactNorm k (G g)
  have one : ∀ g < M, det (w g + w (g + 1)) (G g) + det (w g) (w (g + 1)) ≤
      N g + ((q (g + 1) : ℝ) - q g) / 2 * (rad k ^ 2 * sin (2 * ang k)) := by
    intro g hg
    have hd := abs_le.mp (near g hg)
    have p0 := par g hg.le
    have p1 := par (g + 1) hg
    have e1 : det (w g + w (g + 1)) (G g) = rad k * det (unit (q g * ang k) + unit (q (g + 1) * ang k)) (G g) := by
      simp [w, det]; ring
    have e2 : det (w g) (w (g + 1)) = rad k ^ 2 * sin (((q (g + 1) - q g : ℤ) : ℝ) * ang k) := by
      simp only [w]; rw [det_smul_unit]; push_cast; ring_nf
    rw [e1, e2]
    by_cases ht : (σ (x (g + 1)) - σ (x g)) % 2 = 0
    · have a1 := same_ge hk (G g) p0
      have a2 := same_ge hk (G g) (show (q (g + 1) - σ (x g)) % 2 = 1 by omega)
      have e3 : det (unit (q g * ang k) + unit (q (g + 1) * ang k)) (G g) =
          det (unit (q g * ang k)) (G g) + det (unit (q (g + 1) * ang k)) (G g) := by simp [det]; ring
      have e4 : sin (((q (g + 1) - q g : ℤ) : ℝ) * ang k) = ((q (g + 1) : ℝ) - q g) / 2 * sin (2 * ang k) := by
        rcases (show q (g + 1) - q g = 0 ∨ q (g + 1) - q g = 2 ∨ q (g + 1) - q g = -2 by omega) with h | h | h <;>
          rw [show (q (g + 1) : ℝ) - q g = ((q (g + 1) - q g : ℤ) : ℝ) by push_cast; ring, h] <;> push_cast
        · simp
        · ring
        · rw [show -2 * ang k = -(2 * ang k) by ring, sin_neg]; ring
      simp only [N, ht, ite_true]; rw [e3, e4]; linarith
    · have hne : x (g + 1) ≠ x g := fun h => ht (by rw [h]; simp)
      have dist : 1 ≤ dot (G g) (G g) := Animal.dist hk A hne
      obtain ⟨i, -, hi⟩ := side_apart hk ho (show (σ (x (g + 1)) - σ (x g)) % 2 = 1 by omega) (A.disjoint _ _ hne.symm)
      obtain ⟨l, hl⟩ := id ho
      have key : ∀ a : ℤ, rad k * det (unit (a * ang k) + unit (((a + 1 : ℤ) : ℝ) * ang k)) (G g) +
          rad k ^ 2 * (sin (ang k) - sin (2 * ang k) / 2) ≤ contactNorm k (G g) := by
        intro a
        have := opposite hk (a + l + 1) dist ⟨i, hi⟩
        rw [show ((a + 1 : ℤ) : ℝ) * ang k = a * ang k + ang k by push_cast; ring, half_sum,
          show a * ang k + ang k / 2 + π / 2 = ((a + l + 1 : ℤ) : ℝ) * ang k by
            rw [← hka, hl]; push_cast; ring, sin_two_mul]
        unfold co at this; linarith
      have small : 0 ≤ rad k ^ 2 * (sin (ang k) - sin (2 * ang k) / 2) := by
        have : 0 ≤ sin (ang k) := by rw [hsn]; positivity
        rw [sin_two_mul]
        have := mul_nonneg this (sub_nonneg.mpr (cos_le_one (ang k)))
        have := mul_nonneg (sq_nonneg (rad k)) this
        linarith
      simp only [N, ht, ite_false]
      rcases (show q (g + 1) = q g + 1 ∨ q g = q (g + 1) + 1 by omega) with h | h
      · have := key (q g)
        rw [h, show ((q g + 1 - q g : ℤ) : ℝ) * ang k = ang k by push_cast; ring]
        push_cast at this ⊢; linarith
      · have := key (q (g + 1))
        rw [h, show ((q (g + 1) - (q (g + 1) + 1) : ℤ) : ℝ) * ang k = -ang k by push_cast; ring, sin_neg,
          add_comm (unit _)]
        push_cast at this ⊢; linarith
  have total := Finset.sum_le_sum fun g (hg : g ∈ Finset.range M) => one g (Finset.mem_range.mp hg)
  rw [Finset.sum_add_distrib (g := fun g => ((q (g + 1) : ℝ) - q g) / 2 * (rad k ^ 2 * sin (2 * ang k))),
    ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_range_sub (fun g => (q g : ℝ)), hqM] at total
  have area : ∑ g ∈ Finset.range M, det (corner k P x p g) (corner k P x p (g + 1)) =
      ∑ g ∈ Finset.range M, det (P (x g)) (P (x (g + 1))) +
        ∑ g ∈ Finset.range M, (det (w g + w (g + 1)) (G g) + det (w g) (w (g + 1))) := by
    have t0 : ∑ g ∈ Finset.range M, (det (P (x (g + 1))) (w (g + 1)) - det (P (x g)) (w g)) = 0 := by
      rw [Finset.sum_range_sub (fun g => det (P (x g)) (w g))]
      simp only [w, C.closed.1]; rw [unit_period hk (show q M ≡ q 0 [ZMOD 2 * k] by rw [hqM]; simp [Int.ModEq])]; ring
    rw [← add_zero (∑ g ∈ Finset.range M, det (P (x g)) (P (x (g + 1)))), ← t0, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg := Finset.mem_range.mp hg
    rw [hQ g hg.le, hQ (g + 1) hg, shoelace_split]; ring
  have shoe := EvenHulls.gap_shoelace (fun g => P (x g)) G M (by simp only [C.closed.1]) fun _ _ => rfl
  have cell : k * (rad k ^ 2 * sin (2 * ang k)) = cell2 k := by
    have hc0 : cos (ang k) ≠ 0 := by intro h; rw [h] at hr1; norm_num at hr1
    rw [cell2, tan_eq_sin_div_cos, rad, sin_two_mul]; field_simp
  rw [hull2, ← C.hull, EvenHulls.Fan.closed_area C.three C.convex hc, area, shoe]
  have e : ((q 0 + 2 * k : ℤ) : ℝ) - q 0 = 2 * k := by push_cast; ring
  rw [e, show 2 * (k : ℝ) / 2 = k by ring, cell] at total
  change _ ≤ cell2 k + (∑ g ∈ Finset.range M, N g) + gapCross M G G
  unfold gapCross
  linarith

end OddHulls.A
