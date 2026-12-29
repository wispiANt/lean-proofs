module

public import Myers.ContinuumEven
public import Myers.ContinuumOdd

@[expose] public section

/-! Continuum comparison. The sharp error (delta1) is enough for both parities. -/
namespace Myers.K7.Limit

theorem continuum_tail (o : Bool) (s : ℕ) (hs : 2 ≤ s) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : A0 o s x y ≤ D0 o s - U0 o s y := by
  let a := max x (2^s)
  have ha : x ≤ a := le_max_left _ _
  have hr : 2 ≤ rt s a := by
    have he := rt_mono s (show (0:ℝ) ≤ 2^s by positivity) (show 2^s ≤ a from le_max_right _ _)
    rwa [pow_rt (by omega) (by norm_num)] at he
  refine ((continuumProps o s hs).A_mono x a y hx ha hy).trans_eq ?_
  rw [A0_eq,Z0_out o s (by omega) (hx.trans ha) hy (by linarith [rt_nonneg s hy])]
  ring

theorem odd_sharp (s h : ℕ) (hs : 2 ≤ s) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A0 true s (x / (X true s h:ℝ)) (y / (X true s h:ℝ)) - delta1 true s (N true s h) ≤
      (A true s h x y:ℝ) / ((X true s h:ℝ)*Y true s h) := by
  obtain ⟨i,hi⟩ := step_exists s h x
  obtain ⟨j,hj⟩ := step_exists s h y
  rcases le_or_gt (i+j) h with hle|hgt
  · rw [A0,ite_eq_left (odd_region s h hs hx hy hi hj hle),A,Rat.cast_sub,sub_div]
    linarith only [(U_sharp true s h hs hx).1,odd_inside s h hs hx hy hi hj hle]
  · have hX : (0:ℝ) < X true s h := by rw [castX];exact scale_pos (norm_pos _ _ _) _
    have hA := continuum_tail true s hs (show 0 ≤ x / (X true s h:ℝ) by positivity)
      (show 0 ≤ y / (X true s h:ℝ) by positivity)
    rw [A_tail true s h hi hj hgt,← U_top,top_eq,Rat.cast_sub,Rat.cast_natCast,sub_div]
    linarith only [hA,(U_sharp true s h hs hy).2,total_bound true s h]

theorem A_sharp (o : Bool) (s h : ℕ) (hs : 2 ≤ s) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A0 o s (x / (X o s h:ℝ)) (y / (X o s h:ℝ)) - delta1 o s (N o s h) ≤
      (A o s h x y:ℝ) / ((X o s h:ℝ)*Y o s h) := by
  cases o
  · exact even_sharp s h hs hx hy
  · exact odd_sharp s h hs hx hy

theorem A_bound (o : Bool) (s h : ℕ) (hs : 2 ≤ s) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A0 o s (x / (X o s h:ℝ)) (y / (X o s h:ℝ)) - delta o s (N o s h) ≤
      (A o s h x y:ℝ) / ((X o s h:ℝ)*Y o s h) :=
  (sub_le_sub_left (delta_ge _ _ _) _).trans (A_sharp o s h hs hx hy)

end Myers.K7.Limit
