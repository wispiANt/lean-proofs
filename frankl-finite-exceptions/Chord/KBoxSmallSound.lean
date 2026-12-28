module

public import Chord.KBoxSmall
public import Chord.ECBoxFits

@[expose] public section

/-! Soundness of the origin test. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

/-- With s = 2D-m·ra = δ/2+a·σ, q = ra-D and e = J a, the terms without the weight are a multiple of a. -/
theorem small_identity {a m ra k e σ : ℝ} (ha : a ≠ 0) (hy : 1-a*e ≠ 0) (hσ : 2*((1/2-k)/a)-m*ra = (2-m)/6+a*σ) (G b : ℝ) :
    let δ := (2-m)/3
    let y := 1-a*e
    let s := 2*((1/2-k)/a)-m*ra
    let q := ra-(1/2-k)/a
    let Q := a*ra+k
    (a/(a*y)*s*(G*(1-δ*(a*y))-2*(Q*kH m δ (a*y)))+(1-a*y)*Q*(Q*(3*δ+2-m-2*(δ*(δ+1-m)*(a*y)))-G*δ)+
      2*(a*b*(-2+m*(a*ra)+k+((1-δ)*(a*ra)+k)))-2*(b*(a*ra)))*y =
    a*(y*(2*(b*((1-δ)*(a*ra)+m*(a*ra)+2*k-ra-2)))+Q*y*(6*(s*δ)-2*(δ*(4*δ-1)*(s*(a*y)+Q*(1-a*y)*y)))-
      (6*Q-G)*((1-δ*(a*y))*σ+δ/2*(e+y*(1-δ-2*q)-a*y*(e-2*(q*y))))) := by
  intro δ y s q Q
  have hk : k = 1/2-a*(((2-m)/6+a*σ+m*ra)/2) := by field_simp at hσ ⊢; linarith
  have hD : (1/2-k)/a = ((2-m)/6+a*σ+m*ra)/2 := by linarith
  have h₁ : a/(a*y) = 1/y := by rw [← div_div,div_self ha]
  rw [h₁]
  have hs : s = (2-m)/6+a*σ := hσ
  have hq : q = ra-((2-m)/6+a*σ+m*ra)/2 := by unfold q; rw [hD]
  have hQ : Q = a*ra+(1/2-a*(((2-m)/6+a*σ+m*ra)/2)) := by unfold Q; rw [← hk]
  clear_value s q Q
  subst hs hq hQ
  rw [hk]
  unfold kH δ
  have hy' : 1/y*y = 1 := by rw [one_div,inv_mul_cancel₀ hy]
  generalize 1/y = z at hy' ⊢
  have e₁ (A B x : ℝ) : (z*A*B+x)*y = A*B+x*y := by linear_combination A*B*hy'
  simp only [add_sub_assoc,add_assoc] at *
  rw [e₁]
  unfold y; ring

structure SmallFacts (a m ra k σ q : ℝ) : Prop where
  s : 2*((1/2-k)/a)-m*ra = (2-m)/6+a*σ
  qeq : ra-(1/2-k)/a = q
  sl : -(m*(2-m)/12)-a/16 ≤ σ
  su : σ ≤ -(m*(2-m)/12)+a/16
  ql : (2-m)/6+a*(1/12-m/6)-a^2/20 ≤ q
  qu : q ≤ (2-m)/6+a/12+a^2/20
  kl : 1/2-a*((1+m)/6)-a^2/160 ≤ k
  ku : k ≤ 1/2-a*((1+m)/6)+3*a^2/80

theorem small_facts {a m ra k : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1/2)
    (r₁ : 1/2+a*(1/12-m/6)-a^2/40 ≤ ra) (r₂ : ra ≤ 1/2+a*(1/12-m/6)+a^2/40)
    (k₁ : 1/2-a*(1+m)/6+a^2*(m*(1+m))/24-a^3/40 ≤ k) (k₂ : k ≤ 1/2-a*(1+m)/6+a^2*(m*(1+m))/24+a^3/40) :
    ∃ σ q, SmallFacts a m ra k σ q := by
  have hD : a*((1/2-k)/a) = 1/2-k := mul_div_cancel₀ _ ha.ne'
  have a2 := sq_nonneg a
  have a3 : a^3 ≤ a^2/4 := by nlinarith
  have hmm : m*(1+m) ≤ 3/4 := by nlinarith
  have hmm₀ : 0 ≤ m*(1+m) := by positivity
  have p₁ := mul_le_mul_of_nonneg_left hmm a2
  have p₂ := mul_nonneg a2 hmm₀
  have hσ : a*((2*((1/2-k)/a)-m*ra-(2-m)/6)/a) = 2*((1/2-k)/a)-m*ra-(2-m)/6 := mul_div_cancel₀ _ ha.ne'
  refine ⟨(2*((1/2-k)/a)-m*ra-(2-m)/6)/a,ra-(1/2-k)/a,by linarith,rfl,?_,?_,?_,?_,by linarith,by linarith⟩
  · refine le_of_mul_le_mul_left ?_ (pow_pos ha 2)
    rw [show a^2*((2*((1/2-k)/a)-m*ra-(2-m)/6)/a) = 2*(1/2-k)-m*(a*ra)-a*((2-m)/6) by linear_combination a*hσ+2*hD]
    have h := mul_le_mul_of_nonneg_left r₂ (mul_nonneg hm₀ ha.le)
    have h' := mul_le_mul_of_nonneg_right hm₁ (pow_nonneg ha.le 3)
    linarith
  · refine le_of_mul_le_mul_left ?_ (pow_pos ha 2)
    rw [show a^2*((2*((1/2-k)/a)-m*ra-(2-m)/6)/a) = 2*(1/2-k)-m*(a*ra)-a*((2-m)/6) by linear_combination a*hσ+2*hD]
    have h := mul_le_mul_of_nonneg_left r₁ (mul_nonneg hm₀ ha.le)
    have h' := mul_le_mul_of_nonneg_right hm₁ (pow_nonneg ha.le 3)
    linarith
  · refine le_of_mul_le_mul_left ?_ ha
    rw [mul_sub a ra,hD]; have h := mul_le_mul_of_nonneg_left r₁ ha.le; linarith
  · refine le_of_mul_le_mul_left ?_ ha
    rw [mul_sub a ra,hD]; have h := mul_le_mul_of_nonneg_left r₂ ha.le; have h' := mul_nonneg a2 hm₀
    have h'' : a^2*(m*(1+m)) ≤ a^2*(3/2*m) := mul_le_mul_of_nonneg_left (by nlinarith) a2
    linarith

set_option maxHeartbeats 4000000 in
theorem k₀test_sound {top a₀ a₁ m₀ m₁ : ℕ} {B : Bounds} {a m V p ra k g : ℝ} (ha : 0 < a) (htop : top ≤ 8192)
    (hA : Around top a₀ a₁ m₀ m₁ a m) (hm : m ∈ Icc (0 : ℝ) (1/2))
    (T : a ≤ 1/4 → (1/2+a*(1/12-m/6)-a^2/40 ≤ ra ∧ ra ≤ 1/2+a*(1/12-m/6)+a^2/40) ∧
      1/2-a*(1+m)/6+a^2*(m*(1+m))/24-a^3/40 ≤ k ∧ k ≤ 1/2-a*(1+m)/6+a^2*(m*(1+m))/24+a^3/40)
    (hV : lowerEOriginVariance m ((2-m)/3) ≤ V) (hV₀ : 0 ≤ V) (hw₀ : 0 ≤ g/(1+p*g))
    (hw : a ≤ 1/4 → a*I a ≤ g/(1+p*g)/(a*ra)/(1+p*g)) (h : k₀test a₀ a₁ m₀ m₁ B () = true) :
    0 ≤ K₂r m ((2-m)/3) V p a ra k g := by
  unfold k₀test at h
  rw [ite'_eq] at h
  split_ifs at h with h16
  have h16 : (a₁ : ℝ) ≤ 256 := by exact_mod_cast Nat.le_of_ble_eq_true h16
  have hA₀ := hA.left; have hA₁ := hA.right; have hM₀ := hA.low; have hM₁ := hA.high
  have hm₁ : (m₁ : ℝ) ≤ 8192 := by exact_mod_cast hA.le_top.trans htop
  have ha₁ : a ≤ 1/4 := by linarith
  obtain ⟨⟨r₁,r₂⟩,k₁,k₂⟩ := T ha₁
  have hw := hw ha₁
  obtain ⟨m0,m2⟩ := hm
  obtain ⟨σ,q,F⟩ := small_facts ha ha₁ m0 m2 r₁ r₂ k₁ k₂
  obtain ⟨hs,hq,sl,su,ql,qu,kl,ku⟩ := F
  obtain ⟨d₀,e₁,h⟩ := seq_elim h
  obtain ⟨d₁,e₂,h⟩ := seq_elim h
  obtain ⟨aa,e₃,h⟩ := seq_elim h
  obtain ⟨v₀,e₄,h⟩ := seq_elim h
  obtain ⟨v₁,e₅,h⟩ := seq_elim h
  obtain ⟨y₀,e₆,h⟩ := seq_elim h
  obtain ⟨y₁,e₇,h⟩ := seq_elim h
  obtain ⟨Y₀,e₈,h⟩ := seq_elim h
  obtain ⟨Y₁,e₉,h⟩ := seq_elim h
  obtain ⟨E₁,f₁,h⟩ := seq_elim h
  obtain ⟨t₀,f₂,h⟩ := seq_elim h
  obtain ⟨t₁,f₃,h⟩ := seq_elim h
  obtain ⟨s₀,f₄,h⟩ := seq_elim h
  obtain ⟨s₁,f₅,h⟩ := seq_elim h
  obtain ⟨w₀,f₆,h⟩ := seq_elim h
  obtain ⟨ra₀,f₇,h⟩ := seq_elim h
  obtain ⟨ra₁,f₈,h⟩ := seq_elim h
  obtain ⟨κ₀,f₉,h⟩ := seq_elim h
  obtain ⟨κ₁,g₁,h⟩ := seq_elim h
  obtain ⟨ρ₀,g₂,h⟩ := seq_elim h
  obtain ⟨Q₀,g₃,h⟩ := seq_elim h
  obtain ⟨Q₁,g₄,h⟩ := seq_elim h
  obtain ⟨q₀,g₅,h⟩ := seq_elim h
  obtain ⟨q₁,g₆,h⟩ := seq_elim h
  obtain ⟨β₀,g₇,h⟩ := seq_elim h
  obtain ⟨β₁,g₈,h⟩ := seq_elim h
  obtain ⟨F₀,g₉,h⟩ := seq_elim h
  obtain ⟨F₁,h₁,h⟩ := seq_elim h
  obtain ⟨Vn,h₂,h⟩ := seq_elim h
  obtain ⟨br,h₃,h⟩ := seqI_elim h
  obtain ⟨j,h₄,h⟩ := seqI_elim h
  obtain ⟨L₀,h₅,h⟩ := seqI_elim h
  obtain ⟨L,h₆,h⟩ := seqI_elim h
  obtain ⟨A,h₇,h⟩ := seqI_elim h
  obtain ⟨γ,h₈,h⟩ := seq_elim h
  obtain ⟨K,h₉,h⟩ := seqI_elim h
  clear T
  have asq : a^2 ≤ 1/16 := by nlinarith only [ha,ha₁]
  have am₀ : 0 ≤ a*m := mul_nonneg ha.le m0
  have am₁ : a*m ≤ 1/8 := by nlinarith only [ha,ha₁,m0,m2]
  have a2 := sq_nonneg a
  have hra : 0 ≤ ra := by linarith only [r₁,asq,am₁,ha]
  have hra' : 49/100 ≤ ra := by nlinarith only [r₁,ha,ha₁,m2,m0]
  have hk : 0 ≤ k := by linarith only [kl,asq,am₁,ha₁]
  have hq0 : 0 ≤ q := by linarith only [ql,asq,am₁,ha,m2]
  set δ := (2-m)/3 with hδe
  have hδ : 0 ≤ δ := by linarith
  have hδ₁ : δ ≤ 2/3 := by linarith
  have iδ : IsDn 699051 349525 δ m := by unfold IsDn; push_cast; constructor <;> linarith
  have D₀ : (d₀ : ℝ) ≤ 1048576*δ := e₁ ▸ iδ.lo hδ hM₁
  have D₁ : 1048576*δ ≤ d₁ := e₂ ▸ iδ.hi hM₀
  clear e₁ e₂ iδ
  have sq₀ : ((a₀ : ℝ)/1024)^2 ≤ a^2 := pow_le_pow_left₀ (by positivity) hA₀ 2
  have A₁ : 1048576*a^2 ≤ aa := by
    rw [e₃,cast_nmul]; linarith [pow_le_pow_left₀ ha.le hA₁ 2]
  clear e₃ sq₀
  have aap := c aa
  -- J a, I a, Y a
  have Jl := J_ge ha.le
  have Ju := J_le₂ ha.le
  have hJ : 0 ≤ J a := by linarith
  have V₀ : (v₀ : ℝ) ≤ 1048576*J a := by
    have t := cl (a₁*1024) (d := 6) (by norm_num)
    rw [e₄]; refine nsub_le (by positivity) ?_
    rw [nat_mul_eq,nat_div_eq,cast_nsucc]; push_cast at t ⊢; linarith
  have V₁ : 1048576*J a ≤ v₁ := by
    have t := fl (a₀*1024) 6
    have t' := le_nsub 524288 (Nat.div (Nat.mul a₀ 1024) 6)
    have t₂ := cl aa (d := 24) (by norm_num)
    rw [e₅,cast_nadd]; rw [nat_div_eq (Nat.mul a₀ 1024),nat_mul_eq] at t' ⊢; rw [nat_div_eq aa]; push_cast at t t' t₂ ⊢; linarith
  clear e₄ e₅ Jl Ju
  have hy : I a = 1-a*J a := by linarith [mul_J a]
  have hyp := (I_pos ha).le
  have y0 : (y₀ : ℝ) ≤ 1048576*I a := by
    have t := le_ah hJ hA₁ V₁
    rw [e₆]; refine nsub_le (by positivity) ?_; push_cast; linarith
  have y1 : 1048576*I a ≤ y₁ := by
    have t := al_le ha.le hA₀ V₀
    have t' := le_nsub 1048576 (al a₀ v₀); rw [e₇]; push_cast at t'; linarith
  clear e₆ e₇
  have hYp : 0 ≤ a*I a := by positivity
  have Y0 : (Y₀ : ℝ) ≤ 1048576*(a*I a) := e₈ ▸ al_le ha.le hA₀ y0
  have Y1 : 1048576*(a*I a) ≤ Y₁ := e₉ ▸ le_ah hyp hA₁ y1
  clear e₈ e₉
  have hYl : a*I a ≤ 1 := by rw [← Y_eq]; unfold Y; linarith [Real.exp_pos (-a)]
  have hE₁ : 1048576*(1-a*I a) ≤ E₁ := by
    have t' := le_nsub 1048576 Y₀; rw [f₁]; push_cast at t'; linarith
  clear f₁
  -- σ and s
  have T₀ : (t₀ : ℝ) ≤ 1048576*(m*(2-m)/12) := by
    have t := fl (Nat.mul m₀ (Nat.sub 32768 m₀)) 3072
    have t' : ((Nat.sub 32768 m₀ : ℕ) : ℝ) ≤ 32768-m₀ := nsub_le (by linarith) (by push_cast; linarith)
    have t₂ := mul_le_mul_of_nonneg_left t' (c m₀)
    have t₃ : (m₀ : ℝ)/16384*(2-m₀/16384) ≤ m*(2-m) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hM₀) (by linarith : 0 ≤ 2-m-(m₀ : ℝ)/16384)]
    rw [f₂,nat_div_eq]; rw [cast_nmul] at t; push_cast at t ⊢; linarith
  have T₁ : 1048576*(m*(2-m)/12) ≤ t₁ := by
    have t := cl (Nat.mul m₁ (Nat.sub 32768 m₁)) (d := 3072) (by norm_num)
    have t₂ := mul_le_mul_of_nonneg_left (le_nsub 32768 m₁) (c m₁)
    have t₃ : m*(2-m) ≤ (m₁ : ℝ)/16384*(2-m₁/16384) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hM₁) (by linarith : 0 ≤ 2-m-(m₁ : ℝ)/16384)]
    rw [f₃,cast_nsucc,nat_div_eq]; rw [cast_nmul] at t; push_cast at t t₂ ⊢; linarith
  clear f₂ f₃
  have hdh := fl d₀ 2
  have hdh' := cl d₁ (d := 2) (by norm_num)
  push_cast at hdh hdh'
  have hτ : 0 ≤ m*(2-m)/12 := by have := mul_nonneg m0 (by linarith : 0 ≤ 2-m); linarith
  have hτ₁ : m*(2-m)/12 ≤ 1/16 := by linarith [sq_nonneg (m-1/2)]
  have aσl := mul_le_mul_of_nonneg_left sl ha.le
  have aσu := mul_le_mul_of_nonneg_left su ha.le
  set s := 2*((1/2-k)/a)-m*ra with hse
  have hs0 : 0 ≤ s := by
    have := mul_le_mul_of_nonneg_left hτ₁ ha.le
    have := mul_le_mul_of_nonneg_left ha₁ ha.le
    linarith
  have S₀ : (s₀ : ℝ) ≤ 1048576*s := by
    have t := le_ah (Y := m*(2-m)/12+a/16) (y := Nat.add t₁ (Nat.mul a₁ 64)) (by linarith) hA₁
      (by rw [cast_nadd,cast_nmul]; push_cast; linarith)
    rw [f₄]; refine nsub_le (by positivity) ?_
    rw [nat_div_eq]; linarith
  have S₁ : 1048576*s ≤ s₁ := by
    have t := al_le ha.le hA₀ T₀
    have t' := le_nsub (Nat.succ (Nat.div d₁ 2)) (al a₀ t₀)
    have t₂ := cl aa (d := 16) (by norm_num)
    rw [f₅,cast_nadd,cast_nsucc (Nat.div aa 16)]; rw [cast_nsucc,nat_div_eq] at t'; rw [nat_div_eq aa,nat_div_eq d₁]; push_cast at t₂; linarith
  clear f₄ f₅ aσl aσu hτ₁
  -- ratio, excess, q
  have aah := cl aa (d := 40) (by norm_num)
  have aah₂ := cl aa (d := 160) (by norm_num)
  have aah₃ := cl (3*aa) (d := 80) (by norm_num)
  have aah₄ := cl aa (d := 20) (by norm_num)
  push_cast at aah aah₂ aah₃ aah₄
  have W₀ : (w₀ : ℝ) ≤ 1048576*(1/12-m/6) := by
    have t := cl (m₁*64) (d := 6) (by norm_num)
    rw [f₆]; refine nsub_le (by linarith) ?_
    rw [cast_nsucc,nat_mul_eq,nat_div_eq]; push_cast at t ⊢; linarith
  have aW := al_le ha.le hA₀ W₀
  have R₀ : (ra₀ : ℝ) ≤ 1048576*ra := by
    rw [f₇]; refine nsub_le ?_ ?_
    · positivity
    · rw [cast_nadd,cast_nsucc,nat_div_eq]; push_cast; linarith
  have R₁ : 1048576*ra ≤ ra₁ := by
    have t := fl (m₀*64) 6
    have t' := le_nsub 87382 (Nat.div (Nat.mul m₀ 64) 6)
    rw [nat_div_eq,nat_mul_eq] at t'; push_cast at t t'
    have t₂ := le_ah (Y := 1/12-m/6) (y := Nat.sub 87382 (Nat.div (Nat.mul m₀ 64) 6)) (by linarith) hA₁
      (by rw [nat_div_eq,nat_mul_eq]; push_cast; linarith)
    rw [f₈,cast_nadd,cast_nadd,cast_nsucc,nat_div_eq aa]; push_cast; linarith
  clear f₆ f₇ f₈ r₂
  have K₀ : (κ₀ : ℝ) ≤ 1048576*k := by
    have t := cl ((16384+m₁)*64) (d := 6) (by norm_num)
    have t₂ := le_ah (Y := (1+m)/6) (y := Nat.succ (Nat.div (Nat.mul (Nat.add 16384 m₁) 64) 6)) (by linarith) hA₁
      (by rw [cast_nsucc,nat_add_eq,nat_mul_eq,nat_div_eq]; push_cast at t ⊢; linarith)
    rw [f₉]; refine nsub_le (by positivity) ?_
    rw [cast_nadd,cast_nsucc (Nat.div aa 160),nat_div_eq aa]; push_cast; linarith
  have K₁ : 1048576*k ≤ κ₁ := by
    have t := fl ((16384+m₀)*64) 6
    have t₂ := al_le (y := Nat.div (Nat.mul (Nat.add 16384 m₀) 64) 6) (Y := (1+m)/6) ha.le hA₀
      (by rw [nat_add_eq,nat_mul_eq,nat_div_eq]; push_cast at t ⊢; linarith)
    have t₃ := le_nsub 524288 (al a₀ (Nat.div (Nat.mul (Nat.add 16384 m₀) 64) 6))
    rw [g₁,cast_nadd,cast_nsucc,nat_mul_eq 3,nat_div_eq (3*aa)]; push_cast at t₃ ⊢; linarith
  have kq : 5/12-1/8 ≤ k := by linarith only [kl,asq,am₁,ha₁]
  clear f₉ g₁ kl ku k₁ k₂ aah aah₂ aah₃
  have hr : 0 ≤ a*ra := by positivity
  have P₀ : (ρ₀ : ℝ) ≤ 1048576*(a*ra) := g₂ ▸ al_le ha.le hA₀ R₀
  have hQ : 0 ≤ a*ra+k := by positivity
  have hQ₀ : (Q₀ : ℝ) ≤ 1048576*(a*ra+k) := by rw [g₃,cast_nadd]; linarith
  have hQ₁ : 1048576*(a*ra+k) ≤ Q₁ := by have := le_ah hra hA₁ R₁; rw [g₄,cast_nadd]; linarith
  clear g₂ g₃ g₄
  have q0 : (q₀ : ℝ) ≤ 1048576*q := by
    rw [g₅]; refine nsub_le (by positivity) ?_
    rw [cast_nadd,cast_nsucc,nat_div_eq,nat_div_eq]; push_cast; linarith
  have q1 : 1048576*q ≤ q₁ := by
    have t := le_ah (Y := 1/12) (y := 87382) (by norm_num) hA₁ (by norm_num)
    rw [g₆,cast_nadd,cast_nadd,cast_nsucc,cast_nsucc,nat_div_eq,nat_div_eq]; linarith
  clear g₅ g₆ ql qu aah₄ aW W₀
  -- multipliers
  have i₂ : IsDn 10695 2097 (kb₂ m) m := by unfold IsDn kb₂; push_cast; constructor <;> linarith
  have n₂ : 0 ≤ kb₂ m := by unfold kb₂; linarith
  have n₀ : 0 ≤ kb₀ m := by unfold kb₀; linarith
  have i₀ : IsUp 110729 134217 (kb₀ m) m := by unfold IsUp kb₀; push_cast; constructor <;> linarith
  have ic : IsUp 419430 251658 (2-kκ m) m := by unfold IsUp kκ; push_cast; constructor <;> linarith
  have b₀ : (β₀ : ℝ) ≤ 1048576*kb₂ m := g₇ ▸ i₂.lo n₂ hM₁
  have b₁ : 1048576*kb₂ m ≤ β₁ := g₈ ▸ i₂.hi hM₀
  have bn := mul_nonneg n₂ a2
  have φ₀ : (F₀ : ℝ) ≤ 1048576*kb₀ m := g₉ ▸ i₀.lo hM₀
  have φ₁ : 1048576*(kb₀ m+kb₂ m*a^2) ≤ F₁ := by
    have t := i₀.hi hM₁; have t' := le_mh a2 b₁ A₁
    rw [h₁,cast_nadd]; linarith
  clear g₇ g₈ g₉ h₁ i₀ i₂
  have hVn : (Vn : ℝ) ≤ 1048576*V := by
    have t := level_part (m₁ := m₁) hV₀ ((level_first m0 hM₁ (by linarith)).trans (by linarith))
    rw [h₂]; simp only [nat_div_eq,nat_mul_eq,nat_sub_eq,nat_add_eq]; exact t
  have hVs : ((Nat.div (Nat.mul Vn 49) 50 : ℕ) : ℝ) ≤ 1048576*V := by
    have t := fl (Vn*49) 50; have := c Vn; rw [nat_div_eq,nat_mul_eq]; push_cast at t ⊢; linarith
  -- the bracket
  have hbr : 1048576*(J a+I a*(1-δ-2*q)-a*I a*(J a-2*(q*I a))) ≤ (br : ℝ) := by
    have t := le_ih (z := Int.subNatNat 1048576 (Nat.add d₀ (Nat.mul 2 q₀))) (Y := 1-δ-2*q) hyp y0 y1
      (by rw [cast_snn,cast_nadd,cast_nmul]; push_cast; linarith)
    have t' := le_mh hyp q1 y1
    have t₂ := il_le (z := Int.subNatNat v₀ (Nat.mul 2 (mh q₁ y₁))) (Y := J a-2*(q*I a)) hYp Y0 Y1
      (by rw [cast_snn,cast_nmul]; push_cast; linarith)
    rw [h₃,cast_sub',cast_add',cast_ofNat']; linarith
  have hδY : 0 ≤ 1-δ*(a*I a) := by linarith only [mul_le_mul hδ₁ hYl hYp (by norm_num)]
  have hj : 1048576*((1-δ*(a*I a))*σ+δ/2*(J a+I a*(1-δ-2*q)-a*I a*(J a-2*(q*I a)))) ≤ (j : ℝ) := by
    have x₁ := le_mh hYp D₁ Y1
    have x₀ := ml_le hδ D₀ Y0
    have x₂ := le_nsub 1048576 (ml d₀ Y₀)
    have t := le_ih (x₀ := Nat.sub 1048576 (mh d₁ Y₁)) (x₁ := Nat.sub 1048576 (ml d₀ Y₀))
      (z := Int.subNatNat (Nat.succ (Nat.mul a₁ 64)) t₀) (Y := σ) hδY
      (nsub_le (by positivity) (by push_cast; linarith)) (by push_cast at x₂; linarith)
      (by rw [cast_snn,cast_nsucc,cast_nmul]; push_cast; linarith)
    have t₂ := le_ih (x₀ := Nat.div d₀ 2) (x₁ := Nat.succ (Nat.div d₁ 2)) (X := δ/2) (by linarith)
      (by rw [nat_div_eq]; linarith) (by rw [cast_nsucc,nat_div_eq]; linarith) hbr
    rw [h₄,cast_add']; linarith
  have hL₀ : (L₀ : ℝ) ≤ 1048576*((1-δ)*(a*ra)+m*(a*ra)+2*k-ra-2) := by
    have t := ml_le (x := Nat.sub 1048576 d₁) (X := 1-δ) (by linarith) (nsub_le (by linarith) (by push_cast; linarith)) P₀
    have t₂ := ml_le (x := Nat.mul m₀ 64) m0 (by rw [cast_nmul]; push_cast; linarith) P₀
    rw [h₅,cast_snn,cast_nadd,cast_nadd,cast_nadd,cast_nmul]; push_cast; linarith
  have hL : (L : ℝ) ≤ 1048576*(kb₂ m*((1-δ)*(a*ra)+m*(a*ra)+2*k-ra-2)) := h₆ ▸ il_le n₂ b₀ b₁ hL₀
  have hA' : (A : ℝ) ≤ 1048576*(2*(kb₂ m*((1-δ)*(a*ra)+m*(a*ra)+2*k-ra-2))+kb₀ m*(V*I a)) := by
    have t := ml_le n₀ φ₀ (ml_le hV₀ hVs y0)
    rw [h₇,cast_add',cast_add',cast_ofNat']; linarith
  have h4 : 0 ≤ 4*δ-1 := by linarith
  have hγ : 1048576*(δ*(4*δ-1)) ≤ γ := by
    have t := le_nsub (Nat.mul 4 d₁) 1048576; rw [cast_nmul] at t; push_cast at t
    exact h₈ ▸ le_mh h4 D₁ (by linarith)
  have hK : (K : ℝ) ≤ 1048576*(6*(s*δ)-2*(δ*(4*δ-1)*(s*(a*I a)+(a*ra+k)*(1-a*I a)*I a))) := by
    have E0 : 0 ≤ 1-a*I a := by linarith
    have t := ml_le hs0 S₀ D₀
    have t₁ := le_mh hYp S₁ Y1
    have t₂ := le_mh hyp (le_mh E0 hQ₁ hE₁) y1
    have t₃ := le_mh (y := Nat.add (mh s₁ Y₁) (mh (mh Q₁ E₁) y₁)) (by positivity : 0 ≤ s*(a*I a)+(a*ra+k)*(1-a*I a)*I a) hγ
      (by rw [cast_nadd]; linarith)
    rw [h₉,cast_snn,cast_nmul,cast_nmul]; push_cast; linarith
  set G := 2-kκ m+(kb₀ m+kb₂ m*a^2) with hGe
  have hG₁ : 1048576*G ≤ ((Nat.add (uph 419430 251658 m₁) F₁ : ℕ) : ℝ) := by have := ic.hi hM₁; rw [cast_nadd]; linarith
  have hG₀ : ((Nat.add (upl 419430 251658 m₀) F₀ : ℕ) : ℝ) ≤ 1048576*G := by have := ic.lo hM₀; rw [cast_nadd]; linarith
  have hQG : 0 ≤ 6*(a*ra+k)-G := by
    have x' : kb₂ m*a^2 ≤ 1*(1/16) := mul_le_mul (by unfold kb₂; linarith only [m0]) asq a2 (by norm_num)
    have x₂ : a*ra ≥ a*(1/2-1/100) := mul_le_mul_of_nonneg_left (by linarith only [hra']) ha.le
    have x₃ := mul_le_mul_of_nonneg_left m2 ha.le
    have x₄ : G ≤ 1 := by rw [hGe]; unfold kκ kb₀; linarith only [x',m2]
    linarith only [x₂,x₄,kq,ha]
  have t₁ := il_le hyp y0 y1 hA'
  have t₂ := il_le (mul_nonneg hQ hyp) (ml_le hQ hQ₀ y0) (le_mh hyp hQ₁ y1) hK
  have t₃ := le_ih (x₀ := Nat.sub (Nat.mul 6 Q₀) (Nat.add (uph 419430 251658 m₁) F₁))
    (x₁ := Nat.sub (Nat.mul 6 Q₁) (Nat.add (upl 419430 251658 m₀) F₀)) hQG
    (nsub_le (by positivity) (by rw [cast_nmul]; push_cast; linarith))
    (by have t := le_nsub (Nat.mul 6 Q₁) (Nat.add (upl 419430 251658 m₀) F₀); rw [cast_nmul] at t; push_cast at t; linarith) hj
  replace h := isNN_nonneg h
  rw [cast_sub',cast_add'] at h
  have id := small_identity ha.ne' (by rw [← hy]; exact (I_pos ha).ne') hs G (kb₂ m)
  dsimp only at id
  rw [hq,← hy,← hδe,← hse] at id
  have hYe := Y_eq a
  have hEe : Real.exp (-a) = 1-a*I a := by rw [← hYe]; unfold Y; ring
  refine nonneg_of_mul_nonneg_left (b := I a) ?_ (I_pos ha)
  unfold K₂r
  rw [hYe,hEe]
  have x₁ : 0 ≤ a*kb₂ m*(V*(g/(1+p*g)))*I a := by positivity
  have x₂ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (kb₀ m+kb₂ m*a^2)*V*I a)
  have x₃ : 0 ≤ kb₂ m*a^2*V*I a*(a*I a) := by positivity
  have x₄ : V*(g/(1+p*g))/(a*ra)/(1+p*g) = V*(g/(1+p*g)/(a*ra)/(1+p*g)) := by ring
  rw [x₄]
  have x₅ : 0 ≤ a*(I a*(2*(kb₂ m*((1-δ)*(a*ra)+m*(a*ra)+2*k-ra-2))+kb₀ m*(V*I a))+
      (a*ra+k)*I a*(6*(s*δ)-2*(δ*(4*δ-1)*(s*(a*I a)+(a*ra+k)*(1-a*I a)*I a)))-
      (6*(a*ra+k)-G)*((1-δ*(a*I a))*σ+δ/2*(J a+I a*(1-δ-2*q)-a*I a*(J a-2*(q*I a))))) :=
    mul_nonneg ha.le (by linarith)
  linarith

end Chord.AnalyticKernel.MeanBox
