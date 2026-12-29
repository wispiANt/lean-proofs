module

public import Myers.ContinuumUpper
public import Myers.ScalarIntercept
public import Myers.LimitRectChord

@[expose] public section

/-! Inside the odd kernel, subtract the two rank corrections separately.
On each rank interval it suffices to compare a convex function with an
affine function at its two endpoints. -/
noncomputable section
namespace Myers.K7.Limit

theorem convex_rad (s : ℕ) {a b X p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 < X)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Rect.mix p a b * rt s (Rect.mix p a b / X) ≤
    (1-p)*(a*rt s (a/X)) + p*(b*rt s (b/X)) := by
  have eq {x : ℝ} (hx : 0 ≤ x) : x^(1+(s:ℝ)⁻¹) = x * rt s x := by
    rw [Real.rpow_add_of_nonneg hx (by norm_num) (by positivity),Real.rpow_one,rt]
  have h0 := sub_nonneg.mpr hp'
  have h := (convexOn_rpow (show (1:ℝ) ≤ 1+(s:ℝ)⁻¹ by simp)).2
    (show a/X ∈ Set.Ici 0 from div_nonneg ha hX.le)
    (show b/X ∈ Set.Ici 0 from div_nonneg hb hX.le) h0 hp (by ring)
  simp only [smul_eq_mul,show (1-p)*(a/X)+p*(b/X)=Rect.mix p a b/X by unfold Rect.mix;ring] at h
  rw [eq (by unfold Rect.mix; positivity),eq (by positivity),eq (by positivity)] at h
  field_simp at h
  simpa only [mul_assoc] using h

variable (s h : ℕ) (hs : 2 ≤ s)
def line (i : ℕ) (x : ℝ) := ((s:ℝ)+1)*(2*i+s)*x-2*(s+1)*(Myers.Rect.C s i)

theorem line_eq (i : ℕ) :
    line s i (R s i) = (s:ℝ)*R s i*(2*i+s+1) := by
  have he := congrArg (fun x:ℚ => (x:ℝ)) (C_eq s i)
  simp only [B,Rat.cast_natCast,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one] at he
  rw [line,he]
  field_simp
  ring

include hs

theorem line_rank (i : ℕ) :
    (s:ℝ)*N true s h * R s i * rt s ((R s i:ℝ)/X true s h) ≤ line s i (R s i) := by
  have hr := radius true s h hs (by positivity) i le_rfl
  rw [Rat.cast_natCast] at hr
  rw [line_eq]
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (norm_pos _ _ _)).mp hr)
    (show (0:ℝ) ≤ s * (R s i:ℝ) by positivity)]

theorem line_step {i : ℕ} {x : ℚ} (hx : 0 ≤ x) (hi : Myers.Rect.Step s h x i) (ih : i ≤ h) :
    (s:ℝ)*N true s h * x * rt s (x/(X true s h:ℝ)) ≤ line s i x := by
  · have hX : (0:ℝ) < X true s h := by rw [castX]; exact scale_pos (norm_pos _ _ _) _
    have hl : endpointR s i ≤ x := by
      cases i with
      | zero => rw [endpointR];positivity
      | succ i => rw [endpointR];exact_mod_cast hi.2.1 i (by omega)
    have hu : (x:ℝ) ≤ R s i := by exact_mod_cast (hi.2.2 i le_rfl ih).le
    obtain ⟨p,hp,hp',he⟩ := Rect.mix_exists hl hu
    have h₁ : (s:ℝ)*N true s h * endpointR s i * rt s (endpointR s i/(X true s h:ℝ)) ≤
        line s i (endpointR s i) := by
      cases i with
      | zero => simp [line,endpointR,Myers.Rect.C]
      | succ i =>
        rw [endpointR]
        have hc : Myers.Rect.C s (i+1) = Myers.Rect.C s i + R s i := Finset.sum_range_succ _ _
        refine (line_rank s h hs i).trans_eq ?_
        rw [line,line,hc];push_cast;ring
    have h₂ := line_rank s h hs i
    have hc := convex_rad s (end_nonneg s i) (Nat.cast_nonneg (R s i)) hX hp hp'
    have h₃ := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ s*(N true s h:ℝ)
      from mul_nonneg (by positivity) (norm_pos _ _ _).le)
    rw [he]
    unfold line Rect.mix at *
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left h₂ hp]

omit hs in
theorem odd_scale :
    (Y true s h:ℝ) = (X true s h:ℝ)*N true s h/(2*((s:ℝ)+1)) := by
  rw [castX,castY,scale,scale,Bool.toNat_true,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have := Nat.factorial_pos s;field_simp

theorem odd_inside {i j : ℕ} {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : Myers.Rect.Step s h x i) (hj : Myers.Rect.Step s h y j) (hij : i+j ≤ h) :
    (Z true s h x y:ℝ) / ((X true s h:ℝ)*Y true s h) ≤
      insideZ true s (x / (X true s h : ℝ)) (y / (X true s h : ℝ)) := by
  have h1 := mul_le_mul_of_nonneg_left (line_step s h hs hx hi (by omega)) (show (0:ℝ) ≤ y by positivity)
  have h2 := mul_le_mul_of_nonneg_left (line_step s h hs hy hj (by omega)) (show (0:ℝ) ≤ x by positivity)
  have hn : (N true s h:ℝ) = h+s+1 := by rw [norm_eq];simp
  have hX : (0:ℝ) < X true s h := by rw [castX]; exact scale_pos (norm_pos _ _ _) _
  have hY : (0:ℝ) < Y true s h := by rw [castY]; exact scale_pos (norm_pos _ _ _) _
  rw [div_le_iff₀ (mul_pos hX hY),odd_scale,Z_step true s h hi hj hij,insideZ]
  simp only [ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Nat.cast_sub
    (show j ≤ h+1-i by omega),Nat.cast_sub (show i ≤ h+1 by omega),Nat.cast_add,Nat.cast_one]
  push_cast
  field_simp
  unfold line at h1 h2
  rw [hn] at h1 h2 ⊢
  linarith only [h1,h2]

theorem odd_region {i j : ℕ} {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : Myers.Rect.Step s h x i) (hj : Myers.Rect.Step s h y j) (hij : i+j ≤ h) :
    rt s (x / (X true s h : ℝ)) + rt s (y / (X true s h : ℝ)) ≤ 2 := by
  have hr := add_le_add (radius true s h hs hx i (hi.2.2 i le_rfl (by omega)).le)
    (radius true s h hs hy j (hj.2.2 j le_rfl (by omega)).le)
  apply hr.trans
  rw [← add_div,div_le_iff₀ (norm_pos _ _ _),norm_eq,Bool.toNat_true,Nat.cast_one]
  have e := (Nat.cast_le (α:=ℝ)).mpr hij
  rw [Nat.cast_add] at e
  linarith

end Myers.K7.Limit
end
