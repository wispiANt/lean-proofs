module
public import CrossMany.Chord
@[expose] public section
noncomputable section
open Real
namespace CrossMany.Heights
variable {H b l f₀ f₁ d₀ d₁ u x y t : ℝ}

def tent (u x : ℝ) := max 0 (min x (2*u-x))
def width (b H : ℝ) := min b (1-b)/H^3

theorem lip (h : |x-y| ≤ t) : tent u x ≤ tent u y+t := by
  have e := (abs_nonneg _).trans h
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold tent
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem tent_mix (b0 : 0 < b) (b1 : b < 1) (g0 : 0 ≤ y) (g1 : y ≤ 1)
    (dist : |d₁-d₀| ≤ t) :
    tent u (mix b d₀ d₁) ≤ mix y (tent u d₀) (tent u d₁)+
      ((1-y)*b+y*(1-b))*t := by
  have a : |mix b d₀ d₁-d₀| ≤ b*t := by
    rw [show mix b d₀ d₁-d₀ = b*(d₁-d₀) by unfold mix; ring,abs_mul,abs_of_pos b0]
    exact mul_le_mul_of_nonneg_left dist b0.le
  have c : |mix b d₀ d₁-d₁| ≤ (1-b)*t := by
    rw [show mix b d₀ d₁-d₁ = (1-b)*(d₀-d₁) by unfold mix; ring,abs_mul,
      abs_of_pos (sub_pos.mpr b1),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left dist (sub_nonneg.mpr b1.le)
  unfold mix
  unfold mix at a c
  linarith only [mul_le_mul_of_nonneg_left (lip (u := u) a) (sub_nonneg.mpr g1),
    mul_le_mul_of_nonneg_left (lip (u := u) c) g0]

theorem comp (b0 : 0 < b) (b1 : b < 1) (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l) :
    0 ≤ gamma b l ∧ gamma b l ≤ 1 ∧
      ((1-gamma b l)*b+gamma b l*(1-b))/H^2 ≤ (gamma b l-b)/4 := by
  have h : 0 < H := by linarith
  have e := gamma_gap b0 b1 big hl
  have y := (div_le_iff₀ (by positivity)).mp e
  have p := (div_pos (mul_pos b0 (sub_pos.mpr b1)) (by positivity : 0 < 12*H)).trans_le e
  refine ⟨by linarith,gamma_upper b0 b1 ((by positivity : 0 < 1/(2*H)).trans_le hl),?_⟩
  rw [div_le_iff₀ (by positivity)]
  have q : 24*H+1 ≤ H^2/4 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right q p.le,y,mul_pos b0 p]

theorem small_mix (b0 : 0 < b) (b1 : b < 1) (big : 3200 ≤ H)
    (a : |f₀-1| ≤ d₀) (c : |f₁-1| ≤ d₁) (small : mix b d₀ d₁ ≤ 2*width b H) :
    1/2 ≤ f₀ ∧ f₁ ≤ 2 ∧ f₁/f₀-1 ≤ 1/(24*H) := by
  have h : 0 < H := by linarith
  have i := (abs_nonneg _).trans a
  have j := (abs_nonneg _).trans c
  unfold mix width at small
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at small
  have v : 2/H^3 ≤ 1/(96*H) := by field_simp; nlinarith
  have w : 1/(96*H) ≤ 1/2 := by field_simp; linarith
  have x : d₀ ≤ 1/(96*H) := by
    apply le_trans _ v
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr b1)
    linarith only [small,min_le_right b (1-b),mul_nonneg (mul_nonneg b0.le j) (pow_pos h 3).le]
  have y : d₁ ≤ 1/(96*H) := by
    apply le_trans _ v
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ b0
    linarith only [small,min_le_left b (1-b),
      mul_nonneg (mul_nonneg (sub_pos.mpr b1).le i) (pow_pos h 3).le]
  obtain ⟨u,_⟩ := abs_le.mp a
  obtain ⟨_,t⟩ := abs_le.mp c
  have f : 1/2 ≤ f₀ := by linarith
  refine ⟨f,by linarith,?_⟩
  rw [div_sub_one (by linarith : f₀ ≠ 0),div_le_iff₀ (by linarith : 0 < f₀)]
  linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1/(24*H)),
    x,y,u,t,show 1/(24*H) = 4*(1/(96*H)) by ring]

theorem mix_gap (b0 : 0 < b) (b1 : b < 1) (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l)
    (p : 0 < f₀) (le : f₀ ≤ f₁) (hi : f₁ ≤ exp l*f₀)
    (a : |f₀-1| ≤ d₀) (c : |f₁-1| ≤ d₁) (dist : |d₁-d₀| ≤ f₁-f₀) :
    log (mix b f₀ f₁)+tent (width b H) (mix b d₀ d₁)/H^2 ≤
      mix (gamma b l) (log f₀+tent (width b H) d₀/H^2) (log f₁+tent (width b H) d₁/H^2) := by
  have hp : 0 < H := by linarith
  have p' := p.trans_le le
  let z := log (f₁/f₀)
  have zp : 0 ≤ z := log_nonneg ((one_le_div p).mpr le)
  have zl : z ≤ l := (log_le_iff_le_exp (div_pos p' p)).mpr ((div_le_iff₀ p).mpr hi)
  have ez : exp z = f₁/f₀ := exp_log (div_pos p' p)
  have zf : z = log f₁-log f₀ := log_div p'.ne' p.ne'
  have fm : log (mix b f₀ f₁) = log f₀+g b z := by
    rw [g,← log_mul p.ne' (mix_pos b0 b1 z).ne',ez]
    congr 1
    unfold mix
    field_simp
  obtain ⟨u,v,y⟩ := comp b0 b1 big hl
  have w : tent (width b H) (mix b d₀ d₁)/H^2 ≤
      mix (gamma b l) (tent (width b H) d₀) (tent (width b H) d₁)/H^2+
        gamma b l*z-g b z := by
    by_cases s : mix b d₀ d₁ ≤ 2*width b H
    · obtain ⟨_,f,r⟩ := small_mix b0 b1 big a c s
      have gap := gamma_gap b0 b1 big hl
      have q := (div_pos (mul_pos b0 (sub_pos.mpr b1)) (by positivity : 0 < 12*H)).trans_le gap
      have t : f₁-f₀ ≤ 2*z := by
        have i := log_le_sub_one_of_pos (div_pos p p')
        rw [log_div p.ne' p'.ne',div_sub_one p'.ne',le_div_iff₀ p'] at i
        rw [← neg_sub,← zf] at i
        nlinarith
      have g1 : b*(1-b)*(exp z-1) ≤ (gamma b l-b)/2 := by
        rw [ez]
        apply (mul_le_mul_of_nonneg_left r (mul_pos b0 (sub_pos.mpr b1)).le).trans
        convert div_le_div_of_nonneg_right gap (by norm_num : (0:ℝ) ≤ 2) using 1
        ring
      have tm := div_le_div_of_nonneg_right (tent_mix (u := width b H) b0 b1 u v dist) (sq_nonneg H)
      rw [add_div,mul_div_right_comm _ (f₁-f₀)] at tm
      linarith only [tm,mul_le_mul_of_nonneg_right y (sub_nonneg.mpr le),
        mul_le_mul_of_nonneg_left t q.le,mul_le_mul_of_nonneg_right g1 zp,upper b0 b1 zp]
    have e : tent (width b H) (mix b d₀ d₁) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    have n (x : ℝ) : 0 ≤ tent (width b H) x := le_max_left _ _
    have nn := div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr v) (n d₀))
      (mul_nonneg u (n d₁))) (sq_nonneg H)
    rw [e,zero_div]
    unfold mix
    linarith only [nn,chord b0 b1 ((by positivity : 0 < 1/(2*H)).trans_le hl) zp zl]
  rw [fm]
  rw [zf] at w ⊢
  unfold mix at *
  simp only [div_eq_mul_inv] at w ⊢
  linarith only [w]
end CrossMany.Heights
