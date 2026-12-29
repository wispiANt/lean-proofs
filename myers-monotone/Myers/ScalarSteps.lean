module

public import Myers.ScalarProps
public import Myers.RectFormula

@[expose] public section

/-! Right derivatives and affine formulas on the steps of the kernel. -/
namespace Myers.K7
open Finset Rect
variable (o : Bool) (s h : ℕ)

theorem coeff_top {i : ℕ} {x : ℚ} (hi : (R s i : ℚ) ≤ x) :
    coeff o s x i = (w (s+o.toNat) i : ℚ) := by
  cases o
  · change dl s x i = (w s i : ℚ)
    cases i with
    | zero =>
      rw [dl,min_eq_right hi]
      simp [R,w_succ,P_zero]
    | succ i =>
      have hi' : (R s i : ℚ) ≤ x :=
        le_trans (by exact_mod_cast R_mono s (Nat.le_succ _)) hi
      rw [dl,min_eq_right hi,min_eq_right hi',R_sub,Nat.cast_add]
      ring
  · exact min_eq_right hi

theorem sigma_step_sum {y : ℚ} {j : ℕ} (hy : Step s h y j) (x : ℚ) :
    σ o s h x y = ∑ p ∈ range (h+1-j), coeff o s x p := by
  rw [σ, ← sum_filter]
  congr 1
  ext p
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨hp,he⟩
    by_contra! hn
    exact he.not_ge (hy.2.1 _ (by omega))
  · intro hp
    exact ⟨by omega,hy.2.2 _ (by omega) (by omega)⟩

theorem slope_step {x : ℚ} {i : ℕ} (hx : Step s h x i) :
    slope o s h x = Q o s h i := by
  rw [slope,sigma_step_sum o s h hx,Q]
  split
  next hi =>
    rw [show h+1-i=h-i+1 by omega]
    conv_rhs => rw [R,w_succ,P,Nat.cast_sum]
    apply sum_congr rfl
    intro p hp
    have := mem_range.mp hp
    exact coeff_top o s (by exact_mod_cast R_mono s (show p ≤ h by omega))
  next hi => simp [show h+1-i=0 by omega]

theorem affine {y : ℚ} {j : ℕ} (hy : Step s h y j) (x : ℚ) :
    Z o s h x y = (∑ p ∈ range j, (R s p : ℚ)*coeff o s x (h-p)) + y*σ o s h x y := by
  rw [← sub_eq_iff_eq_add,Z_sum,σ,mul_sum,← sum_sub_distrib,← sum_range_reflect]
  refine (sum_subset (range_mono hy.1) ?_).symm.trans ?_
  · intro p hp hn
    have hp := mem_range.mp hp
    have ht := hy.2.2 p (not_lt.mp (mt mem_range.mpr hn)) (by omega)
    rw [show h-(h+1-1-p)=p by omega,min_eq_left ht.le,ite_eq_left ht,mul_comm,sub_self]
  · apply sum_congr rfl
    intro p hp
    have hp := mem_range.mp hp
    have := hy.1
    rw [show h+1-1-p=h-p by omega,show h-(h-p)=p by omega,min_eq_right (hy.2.1 p hp),
      ite_eq_right (hy.2.1 p hp).not_gt,mul_zero,sub_zero,mul_comm]

theorem U_step {x : ℚ} {i : ℕ} (hx : Step s h x i) :
    U o s h x = I o s h i + x * Q o s h i := by
  rw [U,Z_symm,affine o s h hx,← slope_step o s h hx]
  unfold slope I
  rw [Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_mul,coeff_top o s (by exact_mod_cast R_mono s (Nat.sub_le h p) :
    (R s (h-p) : ℚ) ≤ R s h)]

theorem sigma_step {x y : ℚ} {i j : ℕ} (hx : Step s h x i) (hy : Step s h y j)
    (hij : i+j ≤ h) :
    σ o s h x y = if o then (C s i : ℚ) + ((h+1-i-j : ℕ) : ℚ)*x else x := by
  rw [sigma_step_sum o s h hy]
  cases o
  · change ∑ p ∈ range (h+1-j), dl s x p = x
    rw [show h+1-j=h-j+1 by omega,dl_sum,min_eq_left (hx.2.2 _ (by omega) (by omega)).le]
  · change ∑ p ∈ range (h+1-j), min x (R s p) =
      (C s i : ℚ) + ((h+1-i-j : ℕ) : ℚ)*x
    rw [← sum_range_add_sum_Ico _ (show i ≤ h+1-j by omega),C,Nat.cast_sum]
    congr 1
    · exact sum_congr rfl fun p hp => min_eq_right (hx.2.1 p (mem_range.mp hp))
    · calc
        _ = ∑ _p ∈ Ico i (h+1-j), x := by
          apply sum_congr rfl
          intro p hp
          obtain ⟨hl,hr⟩ := mem_Ico.mp hp
          exact min_eq_left (hx.2.2 p hl (by omega)).le
        _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show h+1-j-i=h+1-i-j by omega]

theorem Z_step {x y : ℚ} {i j : ℕ} (hx : Step s h x i) (hy : Step s h y j)
    (hij : i+j ≤ h) :
    Z o s h x y = if o then y * C s i + ((h+1-i-j : ℕ) : ℚ)*x*y + x*C s j else x*y := by
  rw [affine o s h hy, sigma_step o s h hx hy hij]
  have he : ∀ p ∈ range j, coeff o s x (h-p) = if o then x else 0 := by
    intro p hp
    have hp := mem_range.mp hp
    have h1 := hx.2.2 (h-p) (by omega) (by omega)
    unfold coeff
    split
    · exact min_eq_left h1.le
    have h2 := hx.2.2 (h-p-1) (by omega) (by omega)
    have hpos : 0 < h-p := by omega
    generalize h-p = k at hpos h1 h2 ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [show k+1-1=k by omega] at h2
      rw [dl,min_eq_left h1.le,min_eq_left h2.le,sub_self]
  rw [sum_congr rfl (fun p hp => congrArg ((R s p : ℚ) * ·) (he p hp)),← sum_mul]
  cases o <;> simp [C] <;> ring

theorem sigma_tail {x y : ℚ} {i j : ℕ} (hx : Step s h x i) (hy : Step s h y j)
    (hij : h < i+j) : σ o s h x y = Q o s h j := by
  rw [← slope_step o s h hy,slope,sigma_step_sum o s h hy,sigma_step_sum o s h hy]
  apply sum_congr rfl
  intro p hp
  have hp := mem_range.mp hp
  rw [coeff_top o s (hx.2.1 p (by omega)),
    coeff_top o s (by exact_mod_cast R_mono s (show p ≤ h by omega) : (R s p : ℚ) ≤ R s h)]

theorem top_step : Step s h (R s h) (h+1) := by
  refine ⟨le_rfl,fun p hp => ?_,fun p hp hp' => by omega⟩
  exact_mod_cast R_mono s (show p ≤ h by omega)

theorem U_top : U o s h (R s h) = I o s h (h+1) := by
  rw [U_step o s h (top_step s h)]
  simp [Q]

theorem A_tail {x y : ℚ} {i j : ℕ} (hx : Step s h x i) (hy : Step s h y j)
    (hij : h < i+j) : A o s h x y = I o s h (h+1) - U o s h y := by
  rw [← U_top o s h,A_sum,← show A o s h (R s h) y =
    U o s h (R s h) - U o s h y by rw [A,Z_symm]; rfl,A_sum]
  apply sum_congr rfl
  intro p hp
  have hp := mem_range.mp hp
  by_cases hpy : p < j
  · rw [coeff_top o s (hy.2.1 p hpy),coeff_top o s
      (by exact_mod_cast R_mono s (show p ≤ h by omega) : (R s p : ℚ) ≤ R s h),
      sub_self,zero_mul,zero_mul]
  rw [min_eq_right (hx.2.1 (h-p) (by omega)), min_eq_right
    (by exact_mod_cast R_mono s (Nat.sub_le h p) : (R s (h-p) : ℚ) ≤ R s h)]

def T := slope false

theorem formula : Formula o s h (U o s h) (A o s h) (Z o s h) (slope o s h)
    (σ o s h) (T s h) where
  toProps := props o s h
  U_step _ _ _ hx := U_step o s h hx
  l_step _ _ _ hx := slope_step o s h hx
  T_step x i _ hx := by
    rw [T,slope_step false s h hx,Q]
    split <;> rfl
  Z_step _ _ _ _ _ _ hx hy hij := Z_step o s h hx hy hij
  σ_step _ _ _ _ _ _ hx hy hij := sigma_step o s h hx hy hij
  A_tail _ _ _ _ _ _ hx hy hij := A_tail o s h hx hy hij
  σ_tail _ _ _ _ _ _ hx hy hij := sigma_tail o s h hx hy hij
  T_anti := (props false s h).l_anti
end Myers.K7
