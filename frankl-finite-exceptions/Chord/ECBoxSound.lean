module

public import Chord.ECBoxTest
public import Chord.MeanBoxTestParts

@[expose] public section

/-! A passed test gives the real inequality. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

structure EFits (T : ETest) (m₁ : ℕ) (μ f A₀ A₁ C E V p : ℝ) : Prop where
  slope : IsLin T.f f μ
  coef₀ : IsLin T.A₀ A₀ μ
  coef₁ : IsLin T.A₁ A₁ μ
  const : IsLin T.C C μ
  rate : IsLin T.E E μ
  nonneg₀ : 0 ≤ A₀
  nonneg₁ : 0 ≤ A₁
  nonnegV : 0 ≤ V
  level : (T.v₀ : ℝ)+T.v₂*(m₁/16384)^2-T.v₁*(m₁/16384) ≤ 1048576*V
  small : T.n₀+(T.n₁*m₁+16383)/16384 ≤ 1048576
  cap : 1048576*(1048576*p) ≤ (T.n₀+(T.n₁*m₁+16383)/16384 : ℕ)*(1048576-(T.n₀+(T.n₁*m₁+16383)/16384 : ℕ))
  nonnegp : 0 ≤ p

/-- The common expression. `γ` is 0, 1 or -1. -/
noncomputable def Zec (γ τ f A₀ A₁ C E V p a ra k g : ℝ) : ℝ :=
  γ*(f*ra-(1/2-k)/a)+(τ-(A₀+A₁*a))*(1+ra-(f*(a*ra)+k))+(A₀+A₁*a)*(V*(g/(1+p*g)))-A₁*(a*ra)+C+a*E

def sign : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => -1

private theorem fl_le (x y : ℕ) : ((x*y/1048576 : ℕ) : ℝ)*1048576 ≤ (x : ℝ)*y := by
  have := fl (x*y) 1048576; push_cast at this; linarith
private theorem le_cl (x y : ℕ) : (x : ℝ)*y ≤ ((Nat.succ (x*y/1048576) : ℕ) : ℝ)*1048576 := by
  have := cl (x*y) (d := 1048576) (by norm_num); push_cast at this ⊢; linarith

/-- j between its rounded bounds -/
theorem jay {l u l' u' rl rh kl kh : ℕ} {f r k : ℝ} (h₁ : (l : ℝ)-u' ≤ 1048576*f) (h₂ : 1048576*f ≤ (u : ℝ)-l')
    (hr : 0 ≤ r) (hrl : (rl : ℝ) ≤ 1048576*r) (hrh : 1048576*r ≤ rh) (hkl : (kl : ℝ) ≤ 1048576*k) (hkh : 1048576*k ≤ kh) :
    ((kl+l*rl/1048576 : ℕ) : ℝ)-(Nat.succ (u'*rh/1048576) : ℕ) ≤ 1048576*(f*r+k) ∧
    1048576*(f*r+k) ≤ (Nat.succ (kh+u*rh/1048576) : ℕ)-((l'*rl/1048576 : ℕ) : ℝ) := by
  have a₁ := mul_le_mul_of_nonneg_right h₁ hr; have a₂ := mul_le_mul_of_nonneg_right h₂ hr
  have b₁ := mul_le_mul_of_nonneg_left hrl (c l); have b₂ := mul_le_mul_of_nonneg_left hrh (c u')
  have b₃ := mul_le_mul_of_nonneg_left hrh (c u); have b₄ := mul_le_mul_of_nonneg_left hrl (c l')
  have d₁ := fl_le l rl; have d₂ := le_cl u' rh; have d₃ := le_cl u rh; have d₄ := fl_le l' rl
  push_cast at d₁ d₂ d₃ d₄ ⊢
  constructor <;> linarith

theorem level_part {v₀ v₁ v₂ m₁ : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (h : (v₀ : ℝ)+v₂*(m₁/16384)^2-v₁*(m₁/16384) ≤ 1048576*V) :
    ((v₀+v₂*(m₁*m₁/16384)/16384-Nat.succ (v₁*m₁/16384) : ℕ) : ℝ) ≤ 1048576*V := by
  have h₁ := fl (m₁*m₁) 16384
  have h₂ := fl (v₂*(m₁*m₁/16384)) 16384
  have h₃ := cl (v₁*m₁) (d := 16384) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (c v₂)
  refine (sub_le_max (x := (v₀ : ℝ)+v₂*(m₁/16384)^2) (y := v₁*(m₁/16384)) ?_ ?_).trans (max_le h (mul_nonneg hH.le hV))
  · push_cast at h₂ h₄ ⊢; linarith
  · push_cast at h₃ ⊢; linarith

private theorem final {γ : ℝ} {w b₁ b₂ x y z t : ℕ} {W X J Cr aE Ar : ℝ} (hW : (w : ℝ) ≤ 1048576*1048576*W)
    (hX : (b₁ : ℝ)-b₂ ≤ 1048576*1048576*X) (hC : (x : ℝ)-y ≤ 1048576*Cr) (hE : (z : ℝ)-t ≤ 1048576*aE)
    {A₁r : ℕ} (hA : 1048576*1048576*Ar ≤ A₁r) {n p : ℕ} (hJ : (p : ℝ)-n ≤ 1048576*1048576*(γ*J))
    (h : b₂+A₁r+1048576*(y+t)+n ≤ w+b₁+1048576*(x+z)+p) :
    0 ≤ γ*J+X+W-Ar+Cr+aE := by
  have h' : ((b₂+A₁r+1048576*(y+t)+n : ℕ) : ℝ) ≤ (w+b₁+1048576*(x+z)+p : ℕ) := Nat.cast_le.mpr h
  push_cast at h'; linarith

theorem product_part {τ Al Ah ral rah i₁ i₂ i₃ i₄ : ℕ} {A ra j : ℝ} (hAl : (Al : ℝ) ≤ 1048576*A) (hAh : 1048576*A ≤ Ah)
    (hral : (ral : ℝ) ≤ 1048576*ra) (hrah : 1048576*ra ≤ rah) (j₁ : (i₁ : ℝ)-i₂ ≤ 1048576*j) (j₂ : 1048576*j ≤ (i₃ : ℝ)-i₄) :
    (((τ-Ah)*(1048576+ral+i₄-i₃) : ℕ) : ℝ)-(((Ah-τ)*(1048576+rah+i₂-i₁)+(τ-Al)*(i₃-(1048576+ral+i₄)) : ℕ) : ℝ) ≤
      1048576*1048576*(((τ : ℝ)/1048576-A)*(1+ra-j)) := by
  have eτ : 1048576*((τ : ℝ)/1048576) = τ := by field_simp
  have b₁ : ((1048576+ral+i₄-i₃ : ℕ) : ℝ) ≤ max (1048576*(1+ra-j)) 0 :=
    (sub_le_max (x := 1048576+1048576*ra+i₄) (y := 1048576*j+i₄) (by push_cast; linarith) (by linarith)).trans
      (max_le_max_right _ (by linarith))
  have b₂ : max (1048576*(1+ra-j)) 0 ≤ ((1048576+rah+i₂-i₁ : ℕ) : ℝ) :=
    (max_le_max_right _ (by linarith)).trans
      (max_le_sub (x := 1048576+1048576*ra+i₂) (y := 1048576*j+i₂) (by push_cast; linarith) (by linarith))
  have b₃ : max (-(1048576*(1+ra-j))) 0 ≤ ((i₃-(1048576+ral+i₄) : ℕ) : ℝ) :=
    (max_le_max_right _ (by linarith)).trans
      (max_le_sub (x := 1048576*j+i₄) (y := 1048576+1048576*ra+i₄) (by linarith) (by push_cast; linarith))
  have h₁ := prod_lower (sub_le_max eτ.ge hAh) b₁ (c _) (s := ((Ah-τ : ℕ) : ℝ))
    (by rw [neg_sub]; exact max_le_sub hAh eτ.ge) b₂
    (max_le_sub eτ.le hAl) b₃
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]; linarith

/-! Rewriting with these keeps the kernel from unfolding products with large literals. -/
theorem nat_div_eq (n d : ℕ) : Nat.div n d = n/d := (Eq.refl (n/d)).trans (Eq.refl _)
theorem nat_mul_eq (n d : ℕ) : Nat.mul n d = n*d := (Eq.refl (n*d)).trans (Eq.refl _)
theorem nat_add_eq (n d : ℕ) : Nat.add n d = n+d := (Eq.refl (n+d)).trans (Eq.refl _)
theorem nat_sub_eq (n d : ℕ) : Nat.sub n d = n-d := (Eq.refl (n-d)).trans (Eq.refl _)

theorem etest_sound {top a₀ a₁ m₀ m₁ : ℕ} {B : Bounds} {T : ETest} {a μ ra R k g f A₀ A₁ C E V p : ℝ}
    (ha : 0 < a) (h : Around top a₀ a₁ m₀ m₁ a μ) (hE : Encloses B a ra R k g)
    (F : EFits T m₁ μ f A₀ A₁ C E V p) (ht : etest a₀ a₁ m₀ m₁ B T = true) :
    0 ≤ Zec (sign T.kind) (T.τ/1048576) f A₀ A₁ C E V p a ra k g := by
  obtain ⟨ral,rah,Rl,Rh,rl,rh,kl,kh,Dl,Dh,q₀,p₀,gah⟩ := B
  obtain ⟨kind,τ,Lf,LA₀,LA₁,LC,LE,v₀,v₁,v₂,n₀,n₁⟩ := T
  obtain ⟨hral,hrah,-,-,hrl,hrh,hkl,hkh,hDl,hDh,hq₀,hp₀,-⟩ := hE
  obtain ⟨hf,hA₀,hA₁,hC,hE,nA₀,nA₁,nV,hV,hy,hcap,hp⟩ := F
  simp only at hral hrah hrl hrh hkl hkh hDl hDh hq₀ hp₀ hf hA₀ hA₁ hC hE hV hy hcap ⊢
  obtain ⟨l,u,l',u',e₁,e₂,e₃,e₄,f₁,f₂,-,-⟩ := lo_hi_sound hf h.low h.high
  obtain ⟨A₀l,A₀h,w₀,_,e₅,e₆,-,-,-,g₁,g₂,-⟩ := lo_hi_sound hA₀ h.low h.high
  obtain ⟨A₁l,A₁h,w₁,_,e₇,e₈,-,-,-,g₃,g₄,-⟩ := lo_hi_sound hA₁ h.low h.high
  obtain ⟨Cl,_,_,Ch,e₉,-,-,e₁₀,i₁,-,-,-⟩ := lo_hi_sound hC h.low h.high
  obtain ⟨El,_,_,Eh,e₁₁,-,-,e₁₂,i₂,-,-,-⟩ := lo_hi_sound hE h.low h.high
  unfold etest at ht
  simp only [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁,e₁₂,seq_eq,nat_add_eq,nat_mul_eq,nat_sub_eq,nat_div_eq] at ht
  clear e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ hf hA₀ hA₁ hC hE
  rw [max_eq_left (mul_nonneg hH.le nA₀)] at g₂
  rw [max_eq_left (mul_nonneg hH.le nA₁)] at g₄
  have ha₀ := h.left; have ha₁ := h.right
  have hra : 0 ≤ ra := by have := c ral; linarith
  have hr : 0 ≤ a*ra := mul_nonneg ha.le hra
  obtain ⟨j₁,j₂⟩ := jay f₁ f₂ hr hrl hrh hkl hkh
  generalize kl+l*rl/1048576 = J₁ at j₁ ht
  generalize Nat.succ (u'*rh/1048576) = J₂ at j₁ ht
  generalize Nat.succ (kh+u*rh/1048576) = J₃ at j₂ ht
  generalize l'*rl/1048576 = J₄ at j₂ ht
  have hA₁h : 1048576*A₁ ≤ A₁h := by linarith [c w₁]
  -- A
  have hAl : ((A₀l+A₁l*a₀/1024 : ℕ) : ℝ) ≤ 1048576*(A₀+A₁*a) := by
    have h₁ := fl (A₁l*a₀) 1024
    have h₂ := mul_le_mul g₄ ha₀ (by positivity) (mul_nonneg hH.le nA₁)
    push_cast at h₁ ⊢; linarith
  have hAh : 1048576*(A₀+A₁*a) ≤ ((A₀h+Nat.succ (A₁h*a₁/1024) : ℕ) : ℝ) := by
    have h₁ := cl (A₁h*a₁) (d := 1024) (by norm_num)
    have h₂ := mul_le_mul hA₁h ha₁ ha.le (c A₁h)
    push_cast at h₁ ⊢; linarith [c w₀]
  generalize A₀l+A₁l*a₀/1024 = Al at hAl ht
  generalize A₀h+Nat.succ (A₁h*a₁/1024) = Ah at hAh ht
  -- the weight
  have hs := part_sat (g := g) hq₀ hp₀ hp (part_cap hy hcap)
  have hV' := level_part nV hV
  generalize v₀+v₂*(m₁*m₁/16384)/16384-Nat.succ (v₁*m₁/16384) = Vn at hV' ht
  generalize p₀*1048576/Nat.succ (q₀+Nat.succ ((n₀+(n₁*m₁+16383)/16384)*(1048576-(n₀+(n₁*m₁+16383)/16384))/1048576)*p₀/1048576) = sat at hs ht
  have hW : ((Al*(Vn*sat/1048576) : ℕ) : ℝ) ≤ 1048576*1048576*((A₀+A₁*a)*(V*(g/(1+p*g)))) := by
    rw [div_le_iff₀ hH] at hs
    have h₂ := mul_le_mul hV' hs (c _) (mul_nonneg hH.le nV)
    have h₃ := mul_le_mul hAl (le_of_mul_le_mul_right (((fl_le Vn sat).trans h₂).trans_eq
      (by ring : _ = (1048576*(V*(g/(1+p*g))))*1048576)) hH) (c _) ((c _).trans hAl)
    rw [Nat.cast_mul]; linarith
  have hX := product_part hAl hAh hral hrah j₁ j₂ (τ := τ)
  have hAr : 1048576*1048576*(A₁*(a*ra)) ≤ ((A₁h*rh : ℕ) : ℝ) := by
    have := mul_le_mul hA₁h hrh (mul_nonneg hH.le hr) (c _); push_cast; linarith
  have hEE : ((El*a₀/1024 : ℕ) : ℝ)-(Nat.succ (Eh*a₁/1024) : ℕ) ≤ 1048576*(a*E) := by
    have h₁ := fl (El*a₀) 1024
    have h₂ := cl (Eh*a₁) (d := 1024) (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left ha₀ (c El)
    have h₄ := mul_le_mul_of_nonneg_left ha₁ (c Eh)
    have h₅ := mul_le_mul_of_nonneg_right i₂ ha.le
    push_cast at h₁ h₂ ⊢; linarith
  have hfr₁ : (l : ℝ)*ral-(u' : ℝ)*rah ≤ 1048576*1048576*(f*ra) := by
    have h₁ := mul_le_mul_of_nonneg_right f₁ hra
    have h₂ := mul_le_mul_of_nonneg_left hral (c l); have h₃ := mul_le_mul_of_nonneg_left hrah (c u')
    linarith
  have hfr₂ : 1048576*1048576*(f*ra) ≤ (u : ℝ)*rah-(l' : ℝ)*ral := by
    have h₁ := mul_le_mul_of_nonneg_right f₂ hra
    have h₂ := mul_le_mul_of_nonneg_left hrah (c u); have h₃ := mul_le_mul_of_nonneg_left hral (c l')
    linarith
  generalize El*a₀/1024 = z at hEE ht
  generalize Nat.succ (Eh*a₁/1024) = t at hEE ht
  generalize Al*(Vn*sat/1048576) = w at hW ht
  generalize (τ-Ah)*(1048576+ral+J₄-J₃) = b₁ at hX ht
  generalize (Ah-τ)*(1048576+rah+J₂-J₁)+(τ-Al)*(J₃-(1048576+ral+J₄)) = b₂ at hX ht
  unfold Zec
  generalize (1/2-k)/a = Dd at *
  rcases kind with _ | _ | k'
  · refine final (n := 0) (p := 0) hW hX i₁ hEE hAr (by simp [sign]) (by exact le_trans (le_of_eq (by ring)) (le_trans (Nat.le_of_ble_eq_true ht) (le_of_eq (by ring))))
  · refine final (n := u'*rah+Dh*1048576) (p := l*ral) hW hX i₁ hEE hAr ?_ ?_
    · simp only [sign]; push_cast; linarith
    · exact le_trans (le_of_eq (by ring)) (le_trans (Nat.le_of_ble_eq_true ht) (le_of_eq (by ring)))
  · refine final (n := u*rah) (p := l'*ral+Dl*1048576) hW hX i₁ hEE hAr ?_ ?_
    · simp only [sign]; push_cast; linarith
    · exact le_trans (le_of_eq (by ring)) (le_trans (Nat.le_of_ble_eq_true ht) (le_of_eq (by ring)))

end Chord.AnalyticKernel.MeanBox
