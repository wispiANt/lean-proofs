module
public import OneSixteenth.Walk
public import OneSixteenth.Grid

@[expose] public section


/-! Kernel-checked trigonometric majorants of `12 (|x| - 3)_+`. -/
namespace FangHuang
open Real

/-- Slack needed between grid points, plus table error, at scale `10^5 * 10^12 * 16384`. -/
def slack (c1 c2 c3 c4 c5 c6 : ℤ) : ℤ :=
  12500000000 * (2000000 + 11 * (|c1| + 4*|c2| + 9*|c3| + 16*|c4| + 25*|c5| + 36*|c6|)) +
    310000 * 16384 * (|c1| + |c2| + |c3| + |c4| + |c5| + |c6|)

def rowGo (S c0 c1 c2 c3 c4 c5 c6 : ℤ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | n+1, m, a1::l1, a2::l2, a3::l3, a4::l4, a5::l5, a6::l6 =>
    decide (S ≤ (c0*1000000000000 + c1*a1 + c2*a2 + c3*a3 + c4*a4 + c5*a5 + c6*a6) * 16384 + (m*m:ℕ) * 100000000000000000)
      && fN (m+1) fun m' => rowGo S c0 c1 c2 c3 c4 c5 c6 n m' l1 l2 l3 l4 l5 l6
  | _+1, _, _, _, _, _, _, _ => false

theorem rowGo_spec (S c0 c1 c2 c3 c4 c5 c6 : ℤ) : ∀ (n m : ℕ) (l1 l2 l3 l4 l5 l6 : List ℤ),
    rowGo S c0 c1 c2 c3 c4 c5 c6 n m l1 l2 l3 l4 l5 l6 = true → ∀ i, i < n →
      ∃ a1 a2 a3 a4 a5 a6, l1[i]? = some a1 ∧ l2[i]? = some a2 ∧ l3[i]? = some a3 ∧ l4[i]? = some a4 ∧
        l5[i]? = some a5 ∧ l6[i]? = some a6 ∧
        S ≤ (c0*1000000000000 + c1*a1 + c2*a2 + c3*a3 + c4*a4 + c5*a5 + c6*a6) * 16384 + ((m+i)*(m+i):ℕ) * 100000000000000000 := by
  intro n
  induction n with
  | zero => intro m _ _ _ _ _ _ _ i hi; omega
  | succ n ih =>
    intro m l1 l2 l3 l4 l5 l6 h i hi
    rcases l1 with _ | ⟨a1, l1⟩ <;> rcases l2 with _ | ⟨a2, l2⟩ <;> rcases l3 with _ | ⟨a3, l3⟩ <;>
      rcases l4 with _ | ⟨a4, l4⟩ <;> rcases l5 with _ | ⟨a5, l5⟩ <;> rcases l6 with _ | ⟨a6, l6⟩ <;>
      first
        | (exfalso; revert h; simp [rowGo]; done)
        | skip
    rw [rowGo] at h
    simp only [fN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact ⟨a1, a2, a3, a4, a5, a6, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using h.1⟩
    | succ i =>
      obtain ⟨b1, b2, b3, b4, b5, b6, h1, h2, h3, h4, h5, h6, h7⟩ := ih (m+1) _ _ _ _ _ _ h.2 i (by omega)
      exact ⟨b1, b2, b3, b4, b5, b6, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
        by simpa using h5, by simpa using h6, by rwa [show m + (i+1) = m+1+i by ring]⟩

/-- Coefficients of a majorant, scale `10^5`. -/
abbrev RowD := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def rowOK (r : RowD) : Bool :=
  match r with
  | (c0, c1, c2, c3, c4, c5, c6) =>
    fZ (slack c1 c2 c3 c4 c5 c6) fun S => rowGo S c0 c1 c2 c3 c4 c5 c6 385 0
      (cosGrid 1) (cosGrid 2) (cosGrid 3) (cosGrid 4) (cosGrid 5) (cosGrid 6)

theorem convex_cos (e : ℝ) (he : |e| ≤ 1) : ConvexOn ℝ Set.univ fun x : ℝ => x^2/2 + e * cos x := by
  have d1 (x : ℝ) : HasDerivAt (fun x : ℝ => x^2/2 + e * cos x) (x - e * sin x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_cos x).const_mul e)
    convert this using 1; push_cast; ring
  have e1 : deriv (fun x : ℝ => x^2/2 + e * cos x) = fun x => x - e * sin x := funext fun x => (d1 x).deriv
  have d2 (x : ℝ) : HasDerivAt (fun x : ℝ => x - e * sin x) (1 - e * cos x) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_sin x).const_mul e)
  refine convexOn_univ_of_deriv2_nonneg (fun x => (d1 x).differentiableAt) ?_ ?_
  · rw [e1]; exact fun x => (d2 x).differentiableAt
  · intro x
    rw [Function.iterate_succ, Function.comp_apply, Function.iterate_one, e1, (d2 x).deriv]
    have : |e * cos x| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ he (abs_nonneg _) (abs_cos_le_one x)
    linarith [(abs_le.mp this).2]

/-- Chord estimate for one cosine term. -/
theorem chord_cos (c s t l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (1-l) * (c * cos s) + l * (c * cos t) - |c| * (t-s)^2/8 ≤ c * cos ((1-l)*s + l*t) := by
  have key (e : ℝ) (he : |e| ≤ 1) : (1-l) * (-e * cos s) + l * (-e * cos t) - (t-s)^2/8 ≤ -e * cos ((1-l)*s + l*t) := by
    have := (convex_cos e he).2 (Set.mem_univ s) (Set.mem_univ t) (sub_nonneg.mpr h1) h0 (by ring)
    simp only [smul_eq_mul] at this
    nlinarith [mul_nonneg (sq_nonneg (t-s)) (sq_nonneg (2*l-1))]
  rcases le_total 0 c with hc | hc
  · have := mul_le_mul_of_nonneg_left (key (-1) (by norm_num)) hc
    rw [abs_of_nonneg hc]; linarith
  · have := mul_le_mul_of_nonneg_left (key 1 (by norm_num)) (neg_nonneg.mpr hc)
    rw [abs_of_nonpos hc]; linarith

noncomputable def rowTrig (r : RowD) (x : ℝ) : ℝ :=
  r.1 + r.2.1 * cos (1 * π * x / 3) + r.2.2.1 * cos (2 * π * x / 3) + r.2.2.2.1 * cos (3 * π * x / 3) +
    r.2.2.2.2.1 * cos (4 * π * x / 3) + r.2.2.2.2.2.1 * cos (5 * π * x / 3) + r.2.2.2.2.2.2 * cos (6 * π * x / 3)

theorem row_base (r : RowD) (h : rowOK r = true) (y : ℝ) (h0 : 0 ≤ y) (h3 : y ≤ 3) :
    0 ≤ y^2 + rowTrig r y / 10^5 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := r
  simp only [rowOK, fZ_eq] at h
  have grid (i : ℕ) (hi : i ≤ 384) : ((2 + 11/10*(|(c1:ℝ)| + 4*|(c2:ℝ)| + 9*|(c3:ℝ)| + 16*|(c4:ℝ)| + 25*|(c5:ℝ)| + 36*|(c6:ℝ)|)/10^5))/131072
      ≤ ((i:ℝ)/128)^2 + rowTrig (c0, c1, c2, c3, c4, c5, c6) (i/128) / 10^5 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, h1, h2, h3, h4, h5, h6, h7⟩ := rowGo_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h i (by omega)
    have t1 := cosGrid_spec 1 (by norm_num) (by norm_num) i a1 h1
    have t2 := cosGrid_spec 2 (by norm_num) (by norm_num) i a2 h2
    have t3 := cosGrid_spec 3 (by norm_num) (by norm_num) i a3 h3
    have t4 := cosGrid_spec 4 (by norm_num) (by norm_num) i a4 h4
    have t5 := cosGrid_spec 5 (by norm_num) (by norm_num) i a5 h5
    have t6 := cosGrid_spec 6 (by norm_num) (by norm_num) i a6 h6
    have m (c : ℤ) (a u : ℝ) (h : |a/10^12 - u| ≤ 31/10^8) : (c:ℝ)*(a/10^12) - |(c:ℝ)| * (31/10^8) ≤ c*u := by
      have : |(c:ℝ)*(a/10^12 - u)| ≤ |(c:ℝ)| * (31/10^8) := by rw [abs_mul]; gcongr
      linarith [(abs_le.mp this).2]
    have u1 := m c1 _ _ t1
    have u2 := m c2 _ _ t2
    have u3 := m c3 _ _ t3
    have u4 := m c4 _ _ t4
    have u5 := m c5 _ _ t5
    have u6 := m c6 _ _ t6
    have h8 : ((slack c1 c2 c3 c4 c5 c6 : ℤ):ℝ) ≤ (((c0*1000000000000 + c1*a1 + c2*a2 + c3*a3 + c4*a4 + c5*a5 + c6*a6) * 16384 + (((0+i)*(0+i):ℕ):ℤ) * 100000000000000000 : ℤ):ℝ) := by
      exact_mod_cast h7
    unfold slack at h8
    push_cast at h8 u1 u2 u3 u4 u5 u6
    unfold rowTrig
    simp only
    rw [show ((i:ℝ)/128)^2 = (i:ℝ)*i/16384 by ring]
    simp only [zero_add] at h8
    linarith
  -- the cell of `y`
  obtain ⟨i, hi, hl0, hl1⟩ : ∃ i : ℕ, i < 384 ∧ (i:ℝ) ≤ 128*y ∧ 128*y ≤ i+1 := by
    rcases Nat.lt_or_ge ⌊128*y⌋₊ 384 with hf | hf
    · exact ⟨_, hf, Nat.floor_le (by linarith), (Nat.lt_floor_add_one _).le⟩
    · refine ⟨383, by norm_num, ?_, by norm_num; linarith⟩
      have : ((384:ℕ):ℝ) ≤ 128*y := (Nat.cast_le.mpr hf).trans (Nat.floor_le (by linarith))
      norm_num at this ⊢; linarith
  set l : ℝ := 128*y - i with hl
  have g1 := grid i (by omega)
  have g2 := grid (i+1) (by omega)
  have hy : y = (1-l)*((i:ℝ)/128) + l*(((i+1:ℕ):ℝ)/128) := by rw [hl]; push_cast; ring
  have ch (k : ℝ) (hk : 0 ≤ k) (c : ℤ) : (1-l) * (c * cos (k*π*((i:ℝ)/128)/3)) + l * (c * cos (k*π*(((i+1:ℕ):ℝ)/128)/3))
      - |(c:ℝ)| * (11/10*k^2)/131072 ≤ c * cos (k*π*y/3) := by
    have := chord_cos c (k*π*((i:ℝ)/128)/3) (k*π*(((i+1:ℕ):ℝ)/128)/3) l (by linarith) (by linarith)
    rw [show (1-l)*(k*π*((i:ℝ)/128)/3) + l*(k*π*(((i+1:ℕ):ℝ)/128)/3) = k*π*y/3 by rw [hy]; ring] at this
    refine le_trans ?_ this
    have e : (k*π*(((i+1:ℕ):ℝ)/128)/3 - k*π*((i:ℝ)/128)/3)^2 = k^2*(π^2/9)/16384 := by push_cast; ring
    rw [e]
    have p : π^2/9 ≤ 11/10 := by
      have h := pi_lt_d4
      have h0 := pi_pos
      have : π^2 ≤ 3.1416^2 := by nlinarith
      norm_num at this ⊢; linarith
    have : |(c:ℝ)| * (k^2*(π^2/9)/16384)/8 ≤ |(c:ℝ)| * (k^2*(11/10)/16384)/8 := by gcongr
    linarith
  have k1 := ch 1 (by norm_num) c1
  have k2 := ch 2 (by norm_num) c2
  have k3 := ch 3 (by norm_num) c3
  have k4 := ch 4 (by norm_num) c4
  have k5 := ch 5 (by norm_num) c5
  have k6 := ch 6 (by norm_num) c6
  have g1' := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 1-l by linarith)
  have g2' := mul_le_mul_of_nonneg_left g2 (show 0 ≤ l by linarith)
  have sqb : (1-l)*((i:ℝ)/128)^2 + l*(((i+1:ℕ):ℝ)/128)^2 - 2/131072 ≤ y^2 := by
    rw [hy]; push_cast
    nlinarith [sq_nonneg (2*l-1)]
  unfold rowTrig at *
  simp only at *
  linarith

theorem rowTrig_neg (r : RowD) (x : ℝ) : rowTrig r (-x) = rowTrig r x := by
  unfold rowTrig
  simp only [mul_neg, neg_div, cos_neg]

theorem rowTrig_period (r : RowD) (x : ℝ) (m : ℤ) : rowTrig r (x - 6*m) = rowTrig r x := by
  unfold rowTrig
  have (k : ℤ) : cos (k * π * (x - 6*m) / 3) = cos (k * π * x / 3) := by
    rw [show (k:ℝ) * π * (x - 6*m) / 3 = k*π*x/3 - ((k*m:ℤ):ℝ) * (2*π) by push_cast; ring, cos_sub_int_mul_two_pi]
  have h1 := this 1
  have h2 := this 2
  have h3 := this 3
  have h4 := this 4
  have h5 := this 5
  have h6 := this 6
  push_cast at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]

theorem row_spec (r : RowD) (h : rowOK r = true) (x : ℝ) :
    12 * max (|x| - 3) 0 ≤ x^2 + rowTrig r x / 10^5 := by
  -- reduce to the nearest multiple of six
  have all (y : ℝ) (hy : |y| ≤ 3) : 0 ≤ y^2 + rowTrig r y / 10^5 := by
    have := row_base r h |y| (abs_nonneg _) hy
    rw [sq_abs] at this
    rcases abs_choice y with e | e <;> rw [e] at this
    · exact this
    · rwa [rowTrig_neg] at this
  wlog h0 : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rwa [abs_neg, neg_sq, rowTrig_neg] at this
  rw [abs_of_nonneg h0]
  rcases le_total x 3 with h3 | h3
  · rw [max_eq_right (by linarith), mul_zero]
    exact all x (by rwa [abs_of_nonneg h0])
  · rw [max_eq_left (by linarith)]
    obtain ⟨m, hm1, hr⟩ : ∃ m : ℤ, 1 ≤ m ∧ |x - 6*m| ≤ 3 := by
      refine ⟨⌊(x+3)/6⌋, Int.le_floor.mpr (by push_cast; linarith), ?_⟩
      have a := Int.floor_le ((x+3)/6)
      have b := Int.lt_floor_add_one ((x+3)/6)
      rw [abs_le]; constructor <;> linarith
    have hb := all _ hr
    rw [rowTrig_period] at hb
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
    have : (x - 6*m)^2 ≤ (x-6)^2 := by
      have e := abs_le.mp hr
      rcases le_or_gt (m:ℝ) 1 with hm | hm
      · have : (m:ℝ) = 1 := le_antisymm hm hm1
        rw [this]; ring_nf; exact le_refl _
      · have hm2 : (2:ℝ) ≤ m := by
          have : (1:ℤ) < m := by exact_mod_cast hm
          exact_mod_cast (show (2:ℤ) ≤ m by omega)
        have q1 : (x - 6*m)^2 ≤ 9 := by nlinarith
        have q2 : 3 ≤ x - 6 := by linarith
        nlinarith
    nlinarith

end FangHuang
