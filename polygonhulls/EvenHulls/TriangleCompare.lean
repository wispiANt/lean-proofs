module

public import EvenHulls.TriangleChord

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real Finset

variable {n m : ℕ}

theorem radius_32 (hm : 32 ≤ m) :
    1/2 ≤ radius m ∧ radius m ≤ 0.501 ∧ 1/2 ≤ base m := by
  have hc := cosine_32 hm
  have hp : 0 < 2*cos (alpha m) := by linarith
  have hr : 1/2 ≤ radius m := by
    unfold radius
    rw [le_div_iff₀ hp]
    linarith [cos_le_one (alpha m)]
  refine ⟨hr, ?_, ?_⟩
  · unfold radius
    rw [div_le_iff₀ hp]
    linarith
  unfold base
  split <;> first | exact hr | exact le_rfl

theorem chord_lower {C : ℝ} (hc : 0 < C) (hC : C ≤ cos (alpha m))
    (c : Fin n → ℕ) (r : Fin n → ℝ) (hr : ∀ i, cos (alpha m) ≤ r i) :
    C^2 * pairScore c c + projIdeal c ≤
      chordScore (radius m) c (fun i => r i • unit (ideal i)) := by
  rw [ideal_form, chordScore, ← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : det (r i • unit (ideal i)) (r j • unit (ideal j)) =
        r i * r j * sin (ideal j - ideal i) := by
      simp [det,unit,sin_sub]
      ring
    have hi : 0 ≤ r i := by linarith [hr i]
    have hj : 0 ≤ r j := by linarith [hr j]
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg hi hj)]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul (hC.trans (hr i)) (hC.trans (hr j)) hc.le hi]) (abs_nonneg _)
  rw [projIdeal]
  refine sum_le_sum fun i _ => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Prod.smul_snd,unit,smul_eq_mul,abs_mul]
  rw [← mul_assoc]
  have hp : 0 < cos (alpha m) := hc.trans_le hC
  have hh : 1/2 ≤ radius m * |r i| := by
    unfold radius
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*cos (alpha m))]
    linarith [hr i,le_abs_self (r i)]
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (sin (ideal i))), le_abs_self (sin (ideal i))]

theorem det_angle {i j : Fin m} {u v : Point}
    (hu : u = unit (angle i) ∨ u = -unit (angle i))
    (hv : v = unit (angle j) ∨ v = -unit (angle j)) :
    |det u v| = |sin (angle j - angle i)| := by
  have he : det (unit (angle i)) (unit (angle j)) = sin (angle j - angle i) := by
    simp [det,unit,sin_sub]
    ring
  rw [← he]
  have h₁ (x y : Point) : det (-x) y = -det x y := by simp [det]; ring
  have h₂ (x y : Point) : det x (-y) = -det x y := by simp [det]; ring
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [h₁,h₂,abs_neg]

theorem angle_nonneg (i : Fin m) : 0 ≤ sin (angle i) := by
  have hj : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hm' : 0 < m := Nat.zero_lt_of_lt i.isLt
  apply sin_nonneg_of_nonneg_of_le_pi
  · unfold angle alpha
    positivity
  unfold angle alpha
  field_simp
  linarith

theorem grid_score (c : Fin n → ℕ) (v : Fin n → Point)
    (hv : ∀ i, Grid m (v i)) :
    ∃ t ∈ scores m (∑ i, c i), chordScore (radius m) c v ≤ t := by
  unfold Grid at hv
  choose p hp using hv
  refine ⟨_,⟨transport p c, transport_sum p c,rfl⟩,?_⟩
  change chordScore (radius m) c v ≤ pairScore (transport p c) (transport p c) + projection _
  apply add_le_add
  · rw [pair_form, weighted]
    simp_rw [weighted]
    have h (i j : Fin n) : |det (v i) (v j)| = |sin (angle (p j) - angle (p i))| :=
      det_angle (hp i) (hp j)
    simp only [h,le_refl]
  have he : projection (transport p c) =
      ∑ j, (transport p c j:ℝ)*(radius m * sin (angle j)) := by
    simp only [projection, angle, mul_assoc]
  rw [he, weighted]
  refine sum_le_sum fun i _ => ?_
  have h : |(v i).2| = sin (angle (p i)) := by
    rcases hp i with h|h <;> simp [h,unit,abs_of_nonneg (angle_nonneg _)]
  rw [h]


/-- Select one endpoint at a time, preserving the objective by convexity. -/
theorem chord_bound {C : ℝ} (hm : 4 ≤ m) (hc : 0 < C) (hC : C ≤ cos (alpha m))
    (c : Fin n → ℕ) :
    ∃ t ∈ scores m (∑ i, c i), C^2 * pairScore c c + projIdeal c ≤ t := by
  choose r hr hp using chord_point (n := n) hm
  obtain ⟨v,hv,hg,_⟩ := chord_select (radius_bounds hm).1 c _ hp univ
  obtain ⟨t,ht,hu⟩ := grid_score c v (fun i => hg i (mem_univ i))
  exact ⟨t,ht,(chord_lower hc hC c r hr).trans (hv.trans hu)⟩

theorem comparison_32 {s : ℕ} (hm : 32 ≤ m) (hs : 3 ≤ s) :
    ∃ t ∈ scores m s, √3*((s:ℝ)^2/12 + radius m*s) ≤ base m*s + t := by
  obtain ⟨n,c,hc,hi⟩ := ideal_bound hs
  obtain ⟨t,ht,hu⟩ := chord_bound (by omega : 4 ≤ m) (by norm_num) (cosine_32 hm) c
  rw [hc] at ht
  refine ⟨t,ht,?_⟩
  have hq : 0 ≤ pairScore c c := by unfold pairScore; positivity
  have ha : 0 ≤ projIdeal c := by
    apply sum_nonneg
    intro i _
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    apply mul_nonneg (by positivity)
    apply div_nonneg _ (by norm_num)
    apply sin_nonneg_of_nonneg_of_le_pi
    · unfold ideal; positivity
    unfold ideal
    field_simp
    linarith
  have h : 0.996*(0.14537 * (s:ℝ)^2 + 0.36811 * s) ≤ t := by linarith only [hi,hq,ha,hu]
  obtain ⟨_, hr',hb⟩ := radius_32 hm
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ := mul_le_mul_of_nonneg_right Six.root_bounds.2.le (sq_nonneg (s:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul Six.root_bounds.2.le hr' (radius_bounds (show 4 ≤ m by omega)).1
    (by norm_num)) (Nat.cast_nonneg (α := ℝ) s)
  linarith only [h,h₁,h₂, mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg s),
    Nat.cast_nonneg (α := ℝ) s, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg s)]

theorem triangle_32 {a b c : ℕ} (hm : 32 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Point → ℝ} {t : ℝ}
    (hf : ∀ u, ∃ p ∈ cell m (radius m) 0 t, f u ≤ det u p)
    {x y z : Point} (hx : dot x x = (a:ℝ)^2) (hy : dot y y = (b:ℝ)^2)
    (hz : dot z z = (c:ℝ)^2) :
    ∃ q ∈ scores m (a+b+c), det (x-y) (y-z) / 2 + f (x-y) + f (y-z) + f (z-x) ≤
      base m * ↑(a+b+c) + q := by
  obtain ⟨q,hq,h⟩ := comparison_32 hm (show 3 ≤ a+b+c by omega)
  exact ⟨q,hq,(integral_bound (by omega) ha hb hc hf hx hy hz).trans h⟩

end EvenHulls.Triangle
