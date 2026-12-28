module

public import Chord.MeanBoxTest

@[expose] public section

/-! The rounding steps of `test`, one lemma for each intermediate integer. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

theorem part_A {A₀ A₁ a₀ : ℕ} {a : ℝ} (h : (a₀ : ℝ)/1024 ≤ a) :
    ((A₀+A₁*a₀/1024 : ℕ) : ℝ) ≤ 1048576*((A₀ : ℝ)/1048576+(A₁ : ℝ)/1048576*a) := by
  have := fl (A₁*a₀) 1024; have h' := mul_le_mul_of_nonneg_left h (c A₁)
  push_cast at this ⊢; linarith

theorem part_A' {A₀ A₁ a₁ : ℕ} {a : ℝ} (h : a ≤ (a₁ : ℝ)/1024) :
    1048576*((A₀ : ℝ)/1048576+(A₁ : ℝ)/1048576*a) ≤ ((A₀+Nat.succ (A₁*a₁/1024) : ℕ) : ℝ) := by
  have := cl (A₁*a₁) (d := 1024) (by norm_num); have h' := mul_le_mul_of_nonneg_left h (c A₁)
  push_cast at this ⊢; linarith

theorem part_V {v₀ v₁ m₁ : ℕ} {V : ℝ} (h : (v₀ : ℝ)-v₁*(m₁/16384) ≤ 1048576*V)
    (h₀ : Nat.succ (v₁*m₁/16384) < v₀) : ((v₀-Nat.succ (v₁*m₁/16384) : ℕ) : ℝ) ≤ 1048576*V := by
  have := cl (v₁*m₁) (d := 16384) (by norm_num); rw [Nat.cast_sub h₀.le]
  push_cast at this ⊢; linarith

theorem part_cap {y : ℕ} {x : ℝ} (hy : y ≤ 1048576) (h : 1048576*(1048576*x) ≤ (y : ℝ)*(1048576-y)) :
    x ≤ ((Nat.succ (y*(1048576-y)/1048576) : ℕ) : ℝ)/1048576 := by
  have := cl (y*(1048576-y)) (d := 1048576) (by norm_num)
  rw [Nat.cast_mul,Nat.cast_sub hy] at this
  rw [le_div_iff₀ hH]; push_cast at this ⊢; rw [div_le_iff₀ hH] at this; linarith

theorem part_sat {p₀ q₀ ν : ℕ} {g x : ℝ} (hq₀ : 0 < q₀) (hp : (p₀ : ℝ) ≤ q₀*g) (hx : 0 ≤ x) (hν : x ≤ ν/1048576) :
    ((p₀*1048576/Nat.succ (q₀+ν*p₀/1048576) : ℕ) : ℝ)/1048576 ≤ g/(1+x*g) := by
  have hq : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  refine le_trans ?_ (sat_le hq (c p₀) hp hx hν)
  have h₁ := fl (p₀*1048576) (Nat.succ (q₀+ν*p₀/1048576))
  have h₂ := cl (ν*p₀) (d := 1048576) (by norm_num)
  push_cast at h₁ h₂ ⊢
  have h₃ : (0 : ℝ) < q₀+ν/1048576*p₀ := by
    have := mul_nonneg (div_nonneg (c ν) hH.le) (c p₀); linarith
  have h₄ : (p₀ : ℝ)*1048576/((q₀ : ℝ)+(ν*p₀/1048576 : ℕ)+1) ≤ p₀*1048576/(q₀+ν/1048576*p₀) :=
    div_le_div_of_nonneg_left (mul_nonneg (c p₀) hH.le) h₃ (by linarith)
  rw [div_le_iff₀ hH]
  exact h₁.trans (h₄.trans_eq (by ring))

theorem part_AV {Al Vn : ℕ} {A V : ℝ} (hA : (Al : ℝ) ≤ 1048576*A) (hV : (Vn : ℝ) ≤ 1048576*V) :
    ((Al*Vn/1048576 : ℕ) : ℝ)/1048576 ≤ A*V := by
  have := fl (Al*Vn) 1048576; push_cast at this ⊢
  have h₂ := mul_le_mul hA hV (c Vn) ((c Al).trans hA)
  rw [div_le_iff₀ hH]; rw [le_div_iff₀ hH] at this; linarith

theorem part_bV {b Vn : ℕ} {V : ℝ} (h₀ : 0 < Vn) (hV : (Vn : ℝ) ≤ 1048576*V) :
    (b : ℝ)/1048576/V ≤ ((Nat.succ (b*1048576/Vn) : ℕ) : ℝ)/1048576 := by
  have hr : (0 : ℝ) < Vn := by exact_mod_cast h₀
  have hV₀ : 0 < V := by linarith
  have := cl (b*1048576) h₀
  rw [Nat.cast_mul,div_le_iff₀ hr] at this
  rw [div_div,div_le_div_iff₀ (mul_pos hH hV₀) hH]
  have := mul_le_mul_of_nonneg_left hV (c (Nat.succ (b*1048576/Vn)))
  push_cast at *; linarith

/-- j⁺ from below, j⁻ and j⁺ from above. -/
theorem part_j {fp fn rl rh kl kh : ℕ} {f r k : ℝ} (hf : 1048576*f = fp-fn) (hrl : (rl : ℝ) ≤ 1048576*r)
    (hrh : 1048576*r ≤ rh) (hkl : (kl : ℝ) ≤ 1048576*k) (hkh : 1048576*k ≤ kh) :
    ((kl+fp*rl/1048576-Nat.succ (fn*rh/1048576) : ℕ) : ℝ) ≤ max (1048576*(f*r+k)) 0 ∧
    max (-(1048576*(f*r+k))) 0 ≤ ((Nat.succ (fn*rh/1048576)-(kl+fp*rl/1048576) : ℕ) : ℝ) ∧
    max (1048576*(f*r+k)) 0 ≤ ((Nat.succ (kh+fp*rh/1048576)-fn*rl/1048576 : ℕ) : ℝ) := by
  have hjr : 1048576*(f*r+k) = fp*r-fn*r+1048576*k := by linear_combination r*hf
  have q₁ := mul_le_mul_of_nonneg_left hrl (c fp); have q₂ := mul_le_mul_of_nonneg_left hrh (c fp)
  have q₃ := mul_le_mul_of_nonneg_left hrl (c fn); have q₄ := mul_le_mul_of_nonneg_left hrh (c fn)
  have h₁ : ((kl+fp*rl/1048576 : ℕ) : ℝ) ≤ fp*r+1048576*k := by
    have := fl (fp*rl) 1048576; push_cast at this ⊢; linarith
  have h₂ : fn*r ≤ ((Nat.succ (fn*rh/1048576) : ℕ) : ℝ) := by
    have := cl (fn*rh) (d := 1048576) (by norm_num); push_cast at this ⊢; linarith
  have h₃ : fp*r+1048576*k ≤ ((Nat.succ (kh+fp*rh/1048576) : ℕ) : ℝ) := by
    have := cl (fp*rh) (d := 1048576) (by norm_num); push_cast at this ⊢; linarith
  have h₄ : ((fn*rl/1048576 : ℕ) : ℝ) ≤ fn*r := by
    have := fl (fn*rl) 1048576; push_cast at this ⊢; linarith
  have J₁ := sub_le_max h₁ h₂; have J₂ := max_le_sub h₂ h₁; have J₃ := max_le_sub h₃ h₄
  rw [show fp*r+1048576*k-fn*r = 1048576*(f*r+k) by linarith] at J₁ J₃
  rw [show fn*r-(fp*r+1048576*k) = -(1048576*(f*r+k)) by linarith] at J₂
  exact ⟨J₁,J₂,J₃⟩

/-- The slope of j enters with weight β/V. -/
theorem part_eta {p n x y Dn bv b : ℕ} {f ra D V : ℝ} (hbv : (b : ℝ)/1048576/V ≤ bv/1048576) (hV : 0 < V)
    (hf : 1048576*f = (p : ℝ)-n) (hx : 1048576*ra ≤ x) (hy : (y : ℝ) ≤ 1048576*ra) (hD : (Dn : ℝ) ≤ 1048576*D) :
    -((bv*(Nat.succ (p*x/1048576)-(n*y/1048576+Dn)) : ℕ) : ℝ) ≤
      -(1048576*1048576*((b : ℝ)/1048576/V*(f*ra-D))) := by
  have hx' := cl (p*x) (d := 1048576) (by norm_num); have hy' := fl (n*y) 1048576
  have q₁ := mul_le_mul_of_nonneg_left hx (c p); have q₂ := mul_le_mul_of_nonneg_left hy (c n)
  have hfr : 1048576*(f*ra) = p*ra-n*ra := by linear_combination ra*hf
  have m := (le_max_left _ _).trans (max_le_sub (n := Nat.succ (p*x/1048576)) (m := n*y/1048576+Dn)
    (x := p*ra) (y := n*ra+1048576*D) (by push_cast at hx' ⊢; linarith) (by push_cast at hy' ⊢; linarith))
  have h := c (Nat.succ (p*x/1048576)-(n*y/1048576+Dn))
  rw [Nat.cast_mul]
  set z := ((Nat.succ (p*x/1048576)-(n*y/1048576+Dn) : ℕ) : ℝ)
  have hβ : 0 ≤ (b : ℝ)/1048576/V := div_nonneg (div_nonneg (c b) hH.le) hV.le
  have h₁ := mul_le_mul_of_nonneg_left (show 1048576*(f*ra-D) ≤ z by linarith) hβ
  have h₂ := mul_le_mul_of_nonneg_right hbv h
  linarith

theorem part_eta' {p n x y Dn bv b : ℕ} {f ra D V : ℝ} (hbv : (b : ℝ)/1048576/V ≤ bv/1048576) (hV : 0 < V)
    (hf : 1048576*f = (p : ℝ)-n) (hx : 1048576*ra ≤ x) (hy : (y : ℝ) ≤ 1048576*ra) (hD : 1048576*D ≤ (Dn : ℝ)) :
    -((bv*(Nat.succ (n*x/1048576)+Dn-p*y/1048576) : ℕ) : ℝ) ≤
      1048576*1048576*((b : ℝ)/1048576/V*(f*ra-D)) := by
  have hx' := cl (n*x) (d := 1048576) (by norm_num); have hy' := fl (p*y) 1048576
  have q₁ := mul_le_mul_of_nonneg_left hx (c n); have q₂ := mul_le_mul_of_nonneg_left hy (c p)
  have hfr : 1048576*(f*ra) = p*ra-n*ra := by linear_combination ra*hf
  have m := (le_max_left _ _).trans (max_le_sub (n := Nat.succ (n*x/1048576)+Dn) (m := p*y/1048576)
    (x := n*ra+1048576*D) (y := p*ra) (by push_cast at hx' ⊢; linarith) (by push_cast at hy' ⊢; linarith))
  have h := c (Nat.succ (n*x/1048576)+Dn-p*y/1048576)
  rw [Nat.cast_mul]
  set z := ((Nat.succ (n*x/1048576)+Dn-p*y/1048576 : ℕ) : ℝ)
  have hβ : 0 ≤ (b : ℝ)/1048576/V := div_nonneg (div_nonneg (c b) hH.le) hV.le
  have h₁ := mul_le_mul_of_nonneg_left (show 1048576*(D-f*ra) ≤ z by linarith) hβ
  have h₂ := mul_le_mul_of_nonneg_right hbv h
  linarith

section
variable {a A V g h : ℝ} {b av sat a₀ a₁ : ℕ}

theorem part_plus (ha : 0 < a) (ha₁ : a ≤ (a₁ : ℝ)/1024) (hh : 0 ≤ h) (hV : 0 < V)
    (hs : (sat : ℝ)/1048576 ≤ g/(1+h*V*g)) (hav : (av : ℝ)/1048576 ≤ A*V) :
    (((av+b*1024/a₁)*sat : ℕ) : ℝ) ≤
      1048576*1048576*((A+(b : ℝ)/1048576/a/V)*((1+h)*(V*(g/(1+h*V*g))))) := by
  have ha₁' : (0 : ℝ) < a₁ := by linarith
  have hb : ((b*1024/a₁ : ℕ) : ℝ)/1048576 ≤ (b : ℝ)/1048576/a := by
    have := fl (b*1024) a₁; push_cast at this ⊢
    rw [div_le_iff₀ hH]
    refine this.trans ?_
    rw [show (b : ℝ)/1048576/a*1048576 = b/a by ring,div_le_div_iff₀ ha₁' ha]
    linarith [mul_le_mul_of_nonneg_left ha₁ (c b)]
  have w := weight_plus (A := A) (V₀ := 1) (A' := (av : ℝ)/1048576) hh (div_nonneg (c sat) hH.le) hs hV (div_nonneg (div_nonneg (c b) hH.le) ha.le)
    (by linarith) (by linarith [div_nonneg (c av) hH.le]) hb
  rw [mul_one] at w; push_cast at w ⊢; linarith

theorem part_minus (ha : 0 < a) (ha₀ : (a₀ : ℝ)/1024 ≤ a) (hh : 0 ≤ h) (hV : 0 < V)
    (hs : (sat : ℝ)/1048576 ≤ g/(1+h*V*g)) (hav : (av : ℝ)/1048576 ≤ A*V) (hc : b*1024 ≤ av*a₀) :
    (((av-Nat.succ (b*1024/a₀))*sat : ℕ) : ℝ) ≤
      1048576*1048576*((A-(b : ℝ)/1048576/a/V)*((1+h)*(V*(g/(1+h*V*g))))) := by
  have hav₀ := div_nonneg (c av) hH.le
  rcases Nat.eq_zero_or_pos a₀ with h0 | h0
  · have hb0 : b = 0 := by subst h0; omega
    subst hb0
    have w := weight_plus (β := 0) (β' := 0) (A := A) (V₀ := 1) (A' := (av : ℝ)/1048576) hh (div_nonneg (c sat) hH.le) hs hV le_rfl
      (by linarith) (by linarith) le_rfl
    rw [mul_one,zero_div,add_zero,add_zero] at w
    have hn : ((av-Nat.succ (0*1024/a₀) : ℕ) : ℝ) ≤ av := by exact_mod_cast Nat.sub_le _ _
    have := mul_le_mul_of_nonneg_right hn (c sat)
    rw [Nat.cast_mul]; simp only [Nat.cast_zero,zero_div,sub_zero]; linarith
  · have ha₀' : (0 : ℝ) < a₀ := by exact_mod_cast h0
    have hb : (b : ℝ)/1048576/a ≤ (b*1024/a₀ : ℝ)/1048576 := by
      rw [div_right_comm,div_le_div_iff_of_pos_right hH,div_le_div_iff₀ ha ha₀']
      linarith [mul_le_mul_of_nonneg_left ha₀ (c b)]
    have hC' : (b*1024/a₀ : ℝ) ≤ av := by rw [div_le_iff₀ ha₀']; exact_mod_cast hc
    have hC : (b*1024/a₀ : ℝ)/1048576 ≤ (av : ℝ)/1048576 := (div_le_div_iff_of_pos_right hH).mpr hC'
    have w := weight_minus (A := A) (V₀ := 1) (A' := (av : ℝ)/1048576) hh (div_nonneg (c sat) hH.le) hs hV (by linarith) hb (by linarith)
    rw [mul_one] at w
    have hn : ((av-Nat.succ (b*1024/a₀) : ℕ) : ℝ) ≤ av-b*1024/a₀ := by
      have := sub_le_max (le_refl (av : ℝ)) (cl (b*1024) h0)
      rw [Nat.cast_mul,max_eq_left (by push_cast; linarith)] at this; exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hn (c sat)
    rw [Nat.cast_mul]; linarith

theorem part_small {p₀ q₀ gah hm : ℕ} (ha : 0 < a) (hh : 0 ≤ h) (hhm : 1048576*h ≤ hm) (hV : 0 < V) (hg : 0 ≤ g)
    (hav : (av : ℝ)/1048576 ≤ A*V) (hq₀ : 0 < q₀) (hp : (p₀ : ℝ) ≤ q₀*g) (hgah : 1048576*g ≤ gah*a) :
    -(((1048576+hm)*(Nat.succ (b*gah/1048576)-av*p₀/q₀) : ℕ) : ℝ) ≤
      1048576*1048576*((A-(b : ℝ)/1048576/a/V)*((1+h)*(V*(g/(1+h*V*g))))) := by
  have hq : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hX : ((av*p₀/q₀ : ℕ) : ℝ)/1048576 ≤ A*V*g := by
    have := fl (av*p₀) q₀; push_cast at this
    have h₁ : (av : ℝ)*p₀/q₀ ≤ av*g := by rw [div_le_iff₀ hq]; linarith [mul_le_mul_of_nonneg_left hp (c av)]
    have h₂ := mul_le_mul_of_nonneg_right hav hg
    rw [div_le_iff₀ hH]; linarith
  have hbg : (b : ℝ)/1048576/a*g ≤ ((Nat.succ (b*gah/1048576) : ℕ) : ℝ)/1048576 := by
    rw [le_div_iff₀ hH]
    refine le_trans ?_ (cl (b*gah) (d := 1048576) (by norm_num))
    push_cast
    rw [show (b : ℝ)/1048576/a*g*1048576 = b*g/a by ring,div_le_div_iff₀ ha hH]
    linarith [mul_le_mul_of_nonneg_left hgah (c b)]
  have h₀ := c (Nat.succ (b*gah/1048576)-av*p₀/q₀)
  have m := (le_max_left _ _).trans (max_le_sub (le_refl ((Nat.succ (b*gah/1048576) : ℕ) : ℝ)) (le_refl ((av*p₀/q₀ : ℕ) : ℝ)))
  rw [Nat.cast_mul]
  set z := ((Nat.succ (b*gah/1048576)-av*p₀/q₀ : ℕ) : ℝ)
  have hz : 0 ≤ z/1048576 := div_nonneg h₀ hH.le
  have w := weight_small (β := (b : ℝ)/1048576/a) hh hg hV hX (c := z/1048576) (by linarith) hz
  have := mul_le_mul_of_nonneg_right hhm h₀
  push_cast; linarith
end

end Chord.AnalyticKernel.MeanBox
