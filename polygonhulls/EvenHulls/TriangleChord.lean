module

public import EvenHulls.TriangleLarge

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real Finset

variable {n m : ℕ}

def Grid (m : ℕ) (v : Point) := ∃ j : Fin m, v = unit (angle j) ∨ v = -unit (angle j)

def chordScore (R : ℝ) (c : Fin n → ℕ) (p : Fin n → Point) :=
  (∑ i, (c i:ℝ) * ∑ j, (c j:ℝ) * |det (p i) (p j)|) / 4 +
    (∑ i, (c i:ℝ)*(R*|(p i).2|))

lemma weighted_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    |a*x+b*y| ≤ a*|x|+b*|y| := by
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

lemma chord_convex {R : ℝ} (hR : 0 ≤ R) (c : Fin n → ℕ) (p : Fin n → Point) (k : Fin n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (x y : Point) :
    chordScore R c (Function.update p k (a • x + b • y)) ≤
      a*chordScore R c (Function.update p k x) + b*chordScore R c (Function.update p k y) := by
  let f := fun v => Function.update p k v
  have hd (i j : Fin n) : det (f (a • x + b • y) i) (f (a • x + b • y) j) =
      a*det (f x i) (f x j) + b*det (f y i) (f y j) := by
    by_cases hi : i=k <;> by_cases hj : j=k
    · simp [f,hi,hj,det,mul_comm]
    · simp [f,hi,hj,det]
      ring
    · simp [f,hi,hj,det]
      ring
    simp [f,hi,hj]
    rw [← add_mul, hab, one_mul]
  have hy (i : Fin n) : (f (a • x + b • y) i).2 =
      a*(f x i).2 + b*(f y i).2 := by
    by_cases hi : i=k
    · simp [f,hi]
    simp [f,hi]
    rw [← add_mul, hab, one_mul]
  unfold chordScore
  rw [mul_add a, mul_add b, add_add_add_comm, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hd]
    exact weighted_abs ha hb _ _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hR
  rw [hy]
  exact weighted_abs ha hb _ _

def OnChord (m : ℕ) (v : Point) :=
  ∃ x y : Point, Grid m x ∧ Grid m y ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ v = a • x + b • y

lemma chord_select {R : ℝ} (hR : 0 ≤ R) (c : Fin n → ℕ) (p : Fin n → Point) (hp : ∀ i, OnChord m (p i))
    (S : Finset (Fin n)) :
    ∃ v, chordScore R c p ≤ chordScore R c v ∧
      (∀ i ∈ S, Grid m (v i)) ∧ (∀ i ∉ S, v i = p i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,by simp,by simp⟩
  | @insert k S hk ih =>
    obtain ⟨v,hv,hg,he⟩ := ih
    obtain ⟨x,y,hx,hy,a,b,ha,hb,hab,h⟩ := hp k
    have ht := chord_convex hR c v k ha hb hab x y
    rw [← h, ← he k hk, Function.update_eq_self] at ht
    have hw : ∃ w, Grid m w ∧ chordScore R c v ≤ chordScore R c (Function.update v k w) := by
      by_cases h₁ : chordScore R c v ≤ chordScore R c (Function.update v k x)
      · exact ⟨x,hx,h₁⟩
      refine ⟨y,hy,?_⟩
      by_contra h₂
      have h₃ := max_lt (lt_of_not_ge h₁) (lt_of_not_ge h₂)
      apply (not_le_of_gt h₃)
      apply ht.trans
      exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)).trans
        (by rw [← add_mul, hab, one_mul])
    obtain ⟨w,hw,hle⟩ := hw
    refine ⟨_,hv.trans hle, ?_, ?_⟩
    · intro i hi
      by_cases h : i=k
      · simpa [h] using hw
      rw [Function.update_of_ne h]
      exact hg i ((mem_insert.mp hi).resolve_left h)
    intro i hi
    simp only [mem_insert, not_or] at hi
    rw [Function.update_of_ne hi.1, he i hi.2]

lemma cosine_32 (hm : 32 ≤ m) : 0.99801 ≤ cos (alpha m) := by
  have h : (32:ℝ) ≤ m := by exact_mod_cast hm
  have ha : |alpha m| ≤ 1/16 := by
    rw [abs_of_nonneg (by unfold alpha; positivity : 0 ≤ alpha m)]
    unfold alpha
    rw [div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))]
    linarith [pi_le_four]
  have hc := cos_bound (show |alpha m| ≤ 1 by linarith)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) ha 4
  rw [sq_abs] at h₂
  rw [abs_le] at hc
  linarith

lemma endpoint_grid (hm : 4 ≤ m) {k : ℕ} (hk : k ≤ m) :
    Grid m (unit ((2*(k:ℝ)-1)*alpha m)) ∧ Grid m (unit ((2*(k:ℝ)+1)*alpha m)) := by
  have hm' : 0 < m := by omega
  have h : 2*(m:ℝ)*alpha m = π := by unfold alpha; field_simp
  constructor
  · cases k with
    | zero =>
      refine ⟨⟨m-1,by omega⟩, .inr ?_⟩
      have he : angle (⟨m-1,by omega⟩ : Fin m) = (2*(↑(0:ℕ):ℝ)-1)*alpha m + π := by
        simp only [angle,Nat.cast_sub hm',Nat.cast_one,Nat.cast_zero]
        linarith
      rw [he]
      simp [unit]
    | succ k =>
      refine ⟨⟨k,by omega⟩, .inl ?_⟩
      congr 1
      simp only [angle, Nat.cast_succ]
      ring
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact ⟨⟨k,hk⟩,.inl rfl⟩
  refine ⟨⟨0,hm'⟩, .inr ?_⟩
  rw [show (2*(k:ℝ)+1)*alpha k = angle (⟨0,hm'⟩ : Fin k)+π by
    simp only [angle,Nat.cast_zero]; linarith]
  simp [unit]

lemma bracket (hm : 4 ≤ m) (i : Fin n) :
    ∃ x y : ℝ, Grid m (unit x) ∧ Grid m (unit y) ∧
      x ≤ ideal i ∧ ideal i ≤ y ∧ y-x=2*alpha m := by
  have hm' : 0 < m := by omega
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let k := (2*i.val*m+n)/(2*n)
  have h₁ : k*(2*n) ≤ 2*i.val*m+n := Nat.div_mul_le_self _ _
  have h₂ : 2*i.val*m+n < (k+1)*(2*n) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n)).mp (Nat.lt_succ_self k)
  have hk : k ≤ m := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n)).mpr
    nlinarith only [hn,Nat.mul_le_mul_right m i.isLt.le]
  have h₃ : (k:ℝ)*(2*n) ≤ 2*i.val*(m:ℝ)+n := by exact_mod_cast h₁
  have h₄ : 2*i.val*(m:ℝ)+n < ((k:ℝ)+1)*(2*n) := by exact_mod_cast h₂
  obtain ⟨hl,hu⟩ := endpoint_grid hm hk
  refine ⟨_,_,hl,hu,?_,?_,by ring⟩
  · unfold alpha ideal
    field_simp
    linarith
  unfold alpha ideal
  field_simp
  linarith

lemma chord_identity (x y t : ℝ) :
    sin (y-x) • unit t = sin (y-t) • unit x + sin (t-x) • unit y := by
  ext <;> simp [unit,sin_sub] <;> ring

lemma chord_point (hm : 4 ≤ m) (i : Fin n) :
    ∃ r : ℝ, cos (alpha m) ≤ r ∧ OnChord m (r • unit (ideal i)) := by
  obtain ⟨x,y,hx,hy,hl,hu,he⟩ := bracket hm i
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < 2*alpha m := by unfold alpha; positivity
  have hp : 2*alpha m < π := by unfold alpha; field_simp; linarith
  have ha := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu) (by linarith)
  have hb := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl) (by linarith)
  let d := sin (y-ideal i) + sin (ideal i-x)
  have hd : 0 < d := by
    unfold d
    rcases lt_or_eq_of_le hu with h | h
    · exact add_pos_of_pos_of_nonneg (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hb
    exact add_pos_of_nonneg_of_pos ha (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hd' : d ≤ 2*sin (alpha m) := by
    unfold d
    rw [sin_add_sin, show (y-ideal i + (ideal i-x))/2 = alpha m by linarith]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) (cos_le_one _)
  refine ⟨sin (y-x)/d, ?_, unit x,unit y,hx,hy,
    sin (y-ideal i)/d, sin (ideal i-x)/d,div_nonneg ha hd.le,
    div_nonneg hb hd.le, ?_, ?_⟩
  · rw [le_div_iff₀ hd,he,sin_two_mul]
    rw [mul_comm (cos (alpha m))]
    exact mul_le_mul_of_nonneg_right hd' (cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [pi_pos]) (by linarith))
  · rw [← add_div]
    exact div_self hd.ne'
  simp only [div_eq_inv_mul,mul_smul,← smul_add]
  rw [chord_identity x y (ideal i)]

end EvenHulls.Triangle
