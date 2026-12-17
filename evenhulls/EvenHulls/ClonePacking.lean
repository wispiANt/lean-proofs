module

public import EvenHulls.CloneCenter
public import EvenHulls.Side

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set
variable {m : ℕ}

private theorem grid_cos (hm : 4 ≤ m) {i j : ℕ} (hi : i < 2*m) (hj : j < 2*m) :
    cos ((j : ℝ) * (π/m) - alpha m - i * (π/m)) ≤ cos (alpha m) := by
  obtain ⟨hp, _⟩ := alpha_bounds hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : π / m = 2 * alpha m := by unfold alpha; field_simp
  have he' : 2 * (m : ℝ) * alpha m = π := by unfold alpha; field_simp
  let x := (j : ℝ) * (π/m) - alpha m - i * (π/m)
  have h₁ : alpha m ≤ |x| := by
    unfold x
    rw [he]
    rcases le_or_gt j i with hij|hij
    · have h : (j : ℝ) ≤ i := by exact_mod_cast hij
      exact le_trans (by linarith [mul_le_mul_of_nonneg_right h hp.le]) (neg_le_abs _)
    · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
      exact le_trans (by linarith [mul_le_mul_of_nonneg_right h hp.le]) (le_abs_self _)
  have h₂ : |x| ≤ 2*π - alpha m := by
    unfold x
    rw [he]
    have h : (i : ℝ)+1 ≤ 2*m := by exact_mod_cast (show i+1 ≤ 2*m from hi)
    have h' : (j : ℝ)+1 ≤ 2*m := by exact_mod_cast (show j+1 ≤ 2*m from hj)
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_right h hp.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hp.le]
    · linarith [mul_le_mul_of_nonneg_right h' hp.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le]
  change cos x ≤ _
  rw [← cos_abs]
  by_cases h : |x| ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi hp.le h h₁
  rw [← cos_two_pi_sub]
  exact cos_le_cos_of_nonneg_of_le_pi hp.le (by linarith) (by linarith)

private theorem cos_alpha_pos (hm : 4 ≤ m) : 0 < cos (alpha m) := by
  obtain ⟨h,h'⟩ := alpha_bounds hm
  exact cos_pos_of_mem_Ioo ⟨by linarith, h'⟩

theorem normal_outer (hm : 4 ≤ m) {i : ℕ} (hi : i < 2*m) (p : Point)
    {x : Point} (hx : x ∈ cell m (radius m) p (-alpha m)) :
    dot (unit (i * (π/m))) x ≤ dot (unit (i * (π/m))) p + 1/2 := by
  let v := unit (i * (π/m))
  have hl : IsLinearMap ℝ (dot v) := by
    constructor <;> intros <;> simp [dot] <;> ring
  refine convexHull_min ?_ (convex_halfSpace_le hl (dot v p + 1/2)) hx
  rintro _ ⟨j, hj, rfl⟩
  change dot v (vertex ..) ≤ _
  have h : dot v (vertex m (radius m) p (-alpha m) j) = dot v p +
      radius m * cos ((j : ℝ) * (π/m) - alpha m - i * (π/m)) := by
    rw [show (j : ℝ) * (π/m) - alpha m = -alpha m + j * (π/m) by ring, cos_sub]
    simp [vertex, v, unit, dot]; ring
  rw [h]
  apply add_le_add (le_refl _)
  have hp := cos_alpha_pos hm
  unfold radius
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith [grid_cos hm hi (show j < 2*m from hj)]

theorem normal_inner (hm : 4 ≤ m) {i : ℕ} (hi : i < 2*m) (p : Point)
    {x : Point} (hx : x ∈ interior (cell m (radius m) p (-alpha m))) :
    dot (unit (i * (π/m))) x < dot (unit (i * (π/m))) p + 1/2 := by
  let v := unit (i * (π/m))
  let f := fun r : ℝ => x + r • v
  have hc : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior (cell m (radius m) p (-alpha m))) := isOpen_interior.preimage hc
  have h₀ : (0 : ℝ) ∈ f ⁻¹' interior (cell m (radius m) p (-alpha m)) := by simpa [f] using hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 h₀
  have h : r/2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hh := normal_outer hm hi p (interior_subset (hs h))
  have he : dot v (f (r/2)) = dot v x + r/2 := by
    simp [dot, f, v, unit]
    nlinarith [congrArg (fun t : ℝ => (r/2)*t) (sin_sq_add_cos_sq (i*(π/m)))]
  change dot v (f (r/2)) ≤ dot v p + 1/2 at hh
  change dot v x < dot v p + 1/2
  linarith

private theorem opposite_dir (i : Fin m) :
    unit (((i.val + m : ℕ) : ℝ) * (π/m)) = -stepDir i := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  rw [Nat.cast_add, add_mul, mul_div_cancel₀ _ hm, unit_pi]
  rfl

theorem separated_cells (hm : 4 ≤ m) {p q : Point} (i : Fin m)
    (h : 1 ≤ dot (stepDir i) (q-p)) :
    Disjoint (interior (cell m (radius m) p (-alpha m)))
      (interior (cell m (radius m) q (-alpha m))) := by
  rw [disjoint_left]
  intro x hx hy
  have hp := normal_inner hm (i := i.val) (by omega) p hx
  have hq := normal_inner hm (i := i.val + m) (by omega) q hy
  rw [opposite_dir] at hq
  change dot (stepDir i) x < dot (stepDir i) p + 1/2 at hp
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h hp hq
  linarith

private theorem ends (a b c d p q t : Point) (h₁ : a+b = p+p+(q-p)) (h₂ : b-a = t)
    (h₃ : c+d = q+q+ -(q-p)) (h₄ : d-c = -t) : a = d ∧ b = c := by
  have hx := congrArg Prod.fst h₁
  have hy := congrArg Prod.fst h₂
  have hz := congrArg Prod.fst h₃
  have hw := congrArg Prod.fst h₄
  have x := congrArg Prod.snd h₁
  have y := congrArg Prod.snd h₂
  have z := congrArg Prod.snd h₃
  have w := congrArg Prod.snd h₄
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
    at hx hy hz hw x y z w
  constructor <;> ext <;> linarith

theorem adjacent_cells (hm : 4 ≤ m) {p q : Point} (i : Fin m)
    (h : q-p = stepDir i) :
    side m (radius m) p (-alpha m) i.val = side m (radius m) q (-alpha m) (i.val + m) := by
  obtain ⟨ha,hb⟩ := side_formula hm (radius m) p (-alpha m) (i := i.val) (by omega)
  obtain ⟨hc,hd⟩ := side_formula hm (radius m) q (-alpha m) (i := i.val + m) (by omega)
  have he : 2 * radius m * cos (alpha m) = 1 := by
    have hp := cos_alpha_pos hm
    unfold radius
    field_simp
  have hu : ∀ j, normal m (-alpha m) j = unit (j * (π/m)) := by
    intro j; unfold normal; congr 1; ring
  rw [he, one_smul, hu, ← show stepDir i = unit (i.val * (π/m)) from rfl, ← h] at ha
  rw [he, one_smul, hu, opposite_dir, ← h] at hc
  rw [hu, opposite_dir, show turn (-stepDir i) = -turn (stepDir i) by
    ext <;> simp [turn], smul_neg] at hd
  rw [hu] at hb
  exact pair_eq_pair_iff.mpr (.inr (ends _ _ _ _ _ _ _ ha hb hc hd))

theorem sorted_packing (hm : 4 ≤ m) {s : ℕ} {f : Fin s → Fin m} (hmono : Monotone f)
    (hgap : ∀ i j, i.val + 1 = j.val → 2 * (f j).val ≤ 2 * (f i).val + m) :
    packing m (radius m) (fun j : Fin (s+1) => pathCenter f j.val) (fun _ => -alpha m) := by
  have hp := cos_alpha_pos hm
  refine ⟨by unfold radius; positivity, ?_, ?_⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · obtain ⟨g,hg⟩ := pathCenter_separated hmono hgap (show i.val < j.val from h) (by omega)
      exact separated_cells hm g hg
    · obtain ⟨g,hg⟩ := pathCenter_separated hmono hgap (show j.val < i.val from h) (by omega)
      exact (separated_cells hm g hg).symm
  · let R := fun a b : Fin (s+1) => ∃ u < 2*m, ∃ v < 2*m,
      side m (radius m) (pathCenter f a.val) (-alpha m) u =
      side m (radius m) (pathCenter f b.val) (-alpha m) v
    have step : ∀ i : Fin s, R i.castSucc i.succ := fun i =>
      ⟨(f i).val, by omega, (f i).val + m, by omega, adjacent_cells hm (f i) (pathCenter_next f i)⟩
    have h : ∀ j, Relation.ReflTransGen R 0 j ∧ Relation.ReflTransGen R j 0 := by
      intro j
      induction j using Fin.induction with
      | zero => exact ⟨.refl,.refl⟩
      | succ i ih =>
        refine ⟨ih.1.tail (step i), .head ?_ ih.2⟩
        obtain ⟨u,hu,v,hv,he⟩ := step i
        exact ⟨v,hv,u,hu,he.symm⟩
    intro i j
    exact (h i).2.trans (h j).1

end EvenHulls
