module

public import EvenHulls.CloneGap
public import EvenHulls.ClonePath
public import EvenHulls.Normalize

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset Real
variable {m n s : ℕ} {ι : Type*}

private lemma star_radius_nn (hm : 4 ≤ m) : 0 ≤ radius m := by
  obtain ⟨h, h'⟩ := alpha_bounds hm
  have hc : 0 < cos (alpha m) := cos_pos_of_mem_Ioo ⟨by linarith, h'⟩
  unfold radius
  positivity

private lemma star_proj_nn (hm : 4 ≤ m) (i : Fin m) : 0 ≤ projSin i := by
  have ha := (alpha_bounds hm).1
  have hi : 2 * (i.val : ℝ) + 1 ≤ 2 * m := by
    exact_mod_cast (show 2*i.val+1 ≤ 2*m by omega)
  apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
  apply (mul_le_mul_of_nonneg_right hi ha.le).trans
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold alpha
  field_simp
  exact le_rfl

/-- Pad unused steps in one direction. All entries of the quadratic and linear
parts of the score are nonnegative. -/
theorem score_extend (hm : 4 ≤ m) (c : Fin m → ℕ) (hs : (∑ i, c i) ≤ s)
    {q : ℝ} (hq : IsGreatest (scores m s) q) :
    base m * ↑(∑ i, c i) + score m c ≤ base m * s + q := by
  have hr := star_radius_nn hm
  have hb : 0 ≤ base m := by unfold base; split <;> positivity
  refine add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hb) ?_
  let j : Fin m := ⟨0, by omega⟩
  let d (i : Fin m) := c i + if i = j then s - ∑ k, c k else 0
  have hd : ∑ i, d i = s := by
    simp only [d, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    omega
  have hle (i) : (c i : ℝ) ≤ d i := Nat.cast_le.mpr (Nat.le_add_right ..)
  refine le_trans ?_ (hq.2 (show score m d ∈ scores m s from ⟨d, hd, rfl⟩))
  unfold score
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hle i) (hle k) (by positivity) (by positivity)) (abs_nonneg _)
  · refine sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle i) hr)
      (star_proj_nn hm i)

theorem scores_extend (hm : 4 ≤ m) {l : ℕ} (hs : l ≤ s)
    {p q : ℝ} (hp : p ∈ scores m l) (hq : IsGreatest (scores m s) q) :
    base m * l + p ≤ base m * s + q := by
  obtain ⟨c,rfl,rfl⟩ := hp
  exact score_extend hm c hs hq

def starCounts (T : Finset ι) (d : ι → ℕ) (f : ι → Fin m) (j : Fin m) : ℕ :=
  ∑ i ∈ T with f i = j, d i

private lemma star_weight (T : Finset ι) (d : ι → ℕ) (f : ι → Fin m) (g : Fin m → ℝ) :
    ∑ j, (starCounts T d f j : ℝ) * g j = ∑ i ∈ T, (d i : ℝ) * g (f i) := by
  unfold starCounts
  simp_rw [Nat.cast_sum, sum_mul]
  rw [← sum_fiberwise T f (fun i => (d i : ℝ) * g (f i))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma score_starCounts (T : Finset ι) (d : ι → ℕ) (f : ι → Fin m) :
    score m (starCounts T d f) =
    (∑ i ∈ T, ∑ j ∈ T, (d i : ℝ) * d j * lineSin (f i) (f j)) / 4 +
    ∑ i ∈ T, (d i : ℝ) * radius m * projSin (f i) := by
  let c := starCounts T d f
  change (∑ i, ∑ j, (c i : ℝ) * c j * lineSin i j) / 4 +
    (∑ i, (c i : ℝ) * radius m * projSin i) = _
  unfold c
  simp_rw [mul_assoc, ← mul_sum, star_weight]

def ray (k : ℕ) (i : Fin m) := unit (k * (π / m) + i.val * (π / m))

lemma star_line (hm : 4 ≤ m) (k : ℕ) {v : Point} (hv : v ∈ grid m 0 0) :
    ∃ i : Fin m, v = ray k i ∨ v = -ray k i := by
  rw [← grid_shift hm 0 0 k, zero_add] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  change i < 2*m at hi
  simp only [add_zero]
  by_cases h : i < m
  · exact ⟨⟨i,h⟩, Or.inl rfl⟩
  refine ⟨⟨i-m,by omega⟩,Or.inr ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  change unit _ = -unit (k * (π / m) + ((i-m : ℕ) : ℝ) * (π / m))
  rw [Nat.cast_sub (by omega), sub_mul, mul_div_cancel₀ _ hm', ← unit_pi]
  congr 1
  ring

lemma star_pair {k : ℕ} {i j : Fin m} {v w : Point}
    (hi : v = ray k i ∨ v = -ray k i) (hj : w = ray k j ∨ w = -ray k j) :
    |det v w| = lineSin i j := by
  have he : det (ray k i) (ray k j) = sin (((j.val : ℝ) - i.val) * (π / m)) := by
    rw [show ((j.val : ℝ) - i.val) * (π / m) =
       (k * (π / m) + j.val * (π / m)) - (k * (π / m) + i.val * (π / m)) by ring,
      sin_sub]
    simp [ray, unit, det, mul_comm]
  have hn : ∀ x y : Point, det (-x) y = -det x y := by intros; simp [det]; ring
  have hn' : ∀ x y : Point, det x (-y) = -det x y := by intros; simp [det]; ring
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [hn, hn', abs_neg, he, lineSin]

lemma star_projection (hm : 4 ≤ m) {k : ℕ} {i : Fin m} {v : Point}
    (hi : v = ray k i ∨ v = -ray k i) :
    |det v (vertex m (radius m) 0 (-alpha m) k)| = radius m * projSin i := by
  have he : det (ray k i) (vertex m (radius m) 0 (-alpha m) k) =
      -(radius m * projSin i) := by
    have ha : π / m = 2 * alpha m := by unfold alpha; ring
    have h : (2 * (i.val : ℝ) + 1) * alpha m =
        (k * (π / m) + i.val * (π / m)) - (-alpha m + k * (π / m)) := by
      rw [ha]; ring
    unfold projSin
    rw [h, sin_sub]
    simp [ray, vertex, det, unit]; ring
  have hn : ∀ x y : Point, det (-x) y = -det x y := by intros; simp [det]; ring
  rcases hi with rfl|rfl <;> simp only [hn, he, abs_neg,
    abs_of_nonneg (mul_nonneg (star_radius_nn hm) (star_proj_nn hm i))]

/-- A pair of labels sharing a gap contributes at most one unsigned
determinant in the symmetrized double sum, irrespective of the gap order. -/
theorem gapKernel_star {a b c d g : ℕ} (hab : a < b) (hcd : c < d)
    (hb : b < n) (hd : d < n)
    (h₁ : g = a ∨ g = b) (h₂ : g = c ∨ g = d) (v w : Point) :
    gapKernel n (gapAtom a b v) (gapAtom c d w) ≤ |det v w| / 4 := by
  unfold gapKernel
  rw [gapCross_atom (hcd.trans hd) hd, gapCross_atom (hab.trans hb) hb,
      show det w v = -det v w by unfold det; ring]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  split_ifs <;> first | omega |
    linarith only [le_abs_self (det v w), neg_le_abs (det v w)]

private def starForm (p : Point) : Point →ₗ[ℝ] ℝ where
  toFun x := det x p
  map_add' := by intros; simp [det]; ring
  map_smul' := by intros; simp [det]; ring

theorem cell_support_linear {r t : ℝ} {B : Point → ℝ}
    (hB : ∀ x, ∃ k < 2*m, det x (vertex m r 0 t k) = B x ∧
      ∀ y, det y (vertex m r 0 t k) ≤ B y) (x : Point) :
    ∃ f : Point →ₗ[ℝ] ℝ, f x = B x ∧ ∀ y, f y ≤ B y := by
  obtain ⟨k,_,hk⟩ := hB x
  exact ⟨starForm (vertex m r 0 t k), hk⟩

private lemma star_sum {a b : ℕ} (ha : a < n) (hb : b < n)
    (v : Point) (L : ℕ → Point →ₗ[ℝ] ℝ) :
    (∑ j ∈ range n, L j (gapAtom a b v j)) = L a v - L b v := by
  simp [gapAtom, map_sub, apply_ite (L _), sum_sub_distrib, ha, hb]

lemma grid_neg_mem (hm : 4 ≤ m) {v : Point} (hv : v ∈ grid m 0 0) :
    -v ∈ grid m 0 0 := by
  obtain ⟨i, hi, rfl⟩ := hv
  rw [← grid_shift hm 0 0 m]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨i, hi, ?_⟩
  simp only [zero_add, add_zero, mul_div_cancel₀ _ hm', add_comm π, unit_pi]

private lemma star_linear (hm : 4 ≤ m)
    (B : Point → ℝ) (hstep : ∀ v ∈ grid m 0 0, B v ≤ base m)
    (L : ℕ → Point →ₗ[ℝ] ℝ) (hL : ∀ j x, L j x ≤ B x)
    {g a b : ℕ} {v : Point} (hv : v ∈ grid m 0 0)
    (ha : a < n) (hb : b < n) (hg : g = a ∨ g = b) :
    (∑ j ∈ range n, L j (gapAtom a b v j)) ≤ base m + |L g v| := by
  rw [star_sum ha hb]
  rcases hg with rfl|rfl
  · have h := (hL b (-v)).trans (hstep _ (grid_neg_mem hm hv))
    rw [map_neg] at h
    linarith only [h, le_abs_self (L g v)]
  · linarith only [(hL a v).trans (hstep _ hv), neg_le_abs (L g v)]

/-- A common-gap assignment is bounded by the score obtained from line counts,
rotated so the common gap's supporting vertex has index zero. -/
theorem gap_star (hm : 4 ≤ m) {B : Point → ℝ}
    (hB : ∀ x, ∃ k < 2*m, det x (vertex m (radius m) 0 (-alpha m) k) = B x ∧
      ∀ y, det y (vertex m (radius m) 0 (-alpha m) k) ≤ B y)
    (hstep : ∀ v ∈ grid m 0 0, B v ≤ base m)
    {a b : ι → ℕ} {v : ι → Point} {T : Finset ι} {d : ι → ℕ}
    (hab : ∀ i, a i ≤ b i ∧ b i < n)
    (hv : ∀ i, v i ∈ grid m 0 0)
    (ht : ∀ i ∈ T, a i < b i ∧ 0 < d i)
    (hd : (∑ i ∈ T, d i) ≤ s)
    {g : ℕ} (hg : ∀ i ∈ T, g = a i ∨ g = b i)
    {q : ℝ} (hq : IsGreatest (scores m s) q) :
    gapObjective n B (gapTotal T d (fun i => gapAtom (a i) (b i) (v i))) ≤
      base m * s + q := by
  let u := fun i => gapAtom (a i) (b i) (v i)
  let U := gapTotal T d u
  choose k _ hk using fun j => hB (U j)
  let L := fun j => starForm (vertex m (radius m) 0 (-alpha m) (k j))
  have hL (j) : L j (U j) = B (U j) := (hk j).1
  have hL' (j x) : L j x ≤ B x := (hk j).2 x
  choose f hf using fun i => star_line hm (k g) (hv i)
  have hc : ∑ i, starCounts T d f i = ∑ i ∈ T, d i := sum_fiberwise T f d
  have h := score_extend hm (starCounts T d f) (hc.trans_le hd) hq
  rw [hc, score_starCounts] at h
  refine le_trans ?_ h
  have he : gapObjective n B U = cloneScore (fun i => ∑ j ∈ range n, L j (u i j))
      (fun i j => gapKernel n (u i) (u j)) T d := by
    rw [gapScore_eq]
    unfold gapObjective
    simp_rw [← hL]
    rfl
  rw [show gapTotal T d (fun i => gapAtom (a i) (b i) (v i)) = U from rfl, he]
  calc
    _ ≤ ∑ i ∈ T, (d i : ℝ) * ((base m + radius m * projSin (f i)) +
        ∑ j ∈ T, (d j : ℝ) * (lineSin (f i) (f j) / 4)) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · have hp : |L g (v i)| = radius m * projSin (f i) := star_projection hm (hf i)
        rw [← hp]
        exact star_linear hm B hstep L hL' (hv i) ((hab i).1.trans_lt (hab i).2)
          (hab i).2 (hg i hi)
      · refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← star_pair (hf i) (hf j)]
        exact gapKernel_star (ht i hi).1 (ht j hj).1 (hab i).2 (hab j).2
          (hg i hi) (hg j hj) _ _
    _ = _ := by
      rw [Nat.cast_sum, mul_sum]
      simp only [mul_add, sum_add_distrib, mul_sum, ← mul_div_assoc,
        ← sum_div, mul_assoc, mul_comm (base m)]
      ring

/-- Three grid lines, counted with multiplicity and measured from one vertex. -/
theorem three_score (hm : 4 ≤ m) (a b c : ℕ) {u v w : Point}
    (hu : u ∈ grid m 0 0) (hv : v ∈ grid m 0 0) (hw : w ∈ grid m 0 0) (k : ℕ) :
    ∃ q ∈ scores m (a+b+c),
      q = ((a : ℝ)*b*|det u v| + (b : ℝ)*c*|det v w| + (c : ℝ)*a*|det w u|)/2 +
        (a : ℝ)*|det u (vertex m (radius m) 0 (-alpha m) k)| +
        (b : ℝ)*|det v (vertex m (radius m) 0 (-alpha m) k)| +
        (c : ℝ)*|det w (vertex m (radius m) 0 (-alpha m) k)| := by
  obtain ⟨i, hi⟩ := star_line hm k hu
  obtain ⟨j, hj⟩ := star_line hm k hv
  obtain ⟨l, hl⟩ := star_line hm k hw
  let d : Fin 3 → ℕ := ![a,b,c]
  let f : Fin 3 → Fin m := ![i,j,l]
  have hc : ∑ t, starCounts univ d f t = a+b+c := by
    rw [show ∑ t, starCounts univ d f t = ∑ x, d x from sum_fiberwise univ f d,
      Fin.sum_univ_three]
    rfl
  refine ⟨_, ⟨_, hc, rfl⟩, ?_⟩
  rw [score_starCounts, star_pair hi hj, star_pair hj hl, star_pair hl hi,
    star_projection hm hi, star_projection hm hj, star_projection hm hl]
  have hd (x : Fin m) : lineSin x x = 0 := by simp [lineSin]
  simp only [Fin.sum_univ_three, show f 0 = i from rfl, show f 1 = j from rfl,
    show f 2 = l from rfl, show d 0 = a from rfl, show d 1 = b from rfl,
    show d 2 = c from rfl, hd]
  rw [lineSin_symm j i, lineSin_symm l j, lineSin_symm i l]
  ring

end EvenHulls
