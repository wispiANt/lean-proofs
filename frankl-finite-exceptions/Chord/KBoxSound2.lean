module

public import Chord.KBoxSound

@[expose] public section

/-! The same for the derivative of the second curvature term. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

/-- a/Y increases -/
theorem Y_cross {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a*Y b ≤ b*Y a := by
  have h : I b ≤ I a := by simpa using I_neg_mono (neg_le_neg hab)
  rw [Y_eq,Y_eq]
  nlinarith [mul_nonneg ha (ha.trans hab),mul_le_mul_of_nonneg_left h (mul_nonneg ha (ha.trans hab))]

theorem exact_grid {n : ℕ} (hn : n ≤ 16384) : Exact (Nat.mul n 2097152) ((n : ℝ)/1024) := by
  refine ⟨?_,?_,?_⟩
  · rw [cast_nmul]; push_cast; ring
  · exact Dvd.dvd.mul_left (by norm_num) n
  · exact (Nat.mul_le_mul_right 2097152 hn).trans (by norm_num)

/-- δ(δ+1-m) and the bracket of the main term -/
noncomputable def kH (m δ y : ℝ) : ℝ := 3-(3*δ+2-m)*y+δ*(δ+1-m)*(y*y)

/-- the derivative of the second curvature term, with the weight at V and p = V/d -/
noncomputable def K₂r (m δ V p a ra k g : ℝ) : ℝ :=
  a/Y a*(2*((1/2-k)/a)-m*ra)*((2-kκ m+(kb₀ m+kb₂ m*a^2))*(1-δ*Y a)-2*((a*ra+k)*kH m δ (Y a)))+
    Real.exp (-a)*(a*ra+k)*((a*ra+k)*(3*δ+2-m-2*(δ*(δ+1-m)*Y a))-(2-kκ m+(kb₀ m+kb₂ m*a^2))*δ)+
    2*(a*kb₂ m*(V*(g/(1+p*g))-2+m*(a*ra)+k+((1-δ)*(a*ra)+k)))-2*(kb₂ m*(a*ra))+
    (kb₀ m+kb₂ m*a^2)*(V*(g/(1+p*g))/(a*ra)/(1+p*g))

private theorem kquot_le {n d : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hn : (n : ℝ) ≤ 1048576*x) (hd : 1048576*y ≤ d) :
    ((Nat.div (Nat.mul n 1048576) d : ℕ) : ℝ) ≤ 1048576*(x/y) := by
  have hd₀ : (0 : ℝ) < d := (mul_pos hH hy).trans_le hd
  have h := fl (n*1048576) d
  rw [nat_div_eq,nat_mul_eq]; push_cast at h
  refine h.trans ?_
  rw [div_le_iff₀ hd₀,mul_assoc,div_mul_eq_mul_div,mul_div_assoc']
  rw [le_div_iff₀ hy]
  nlinarith [mul_le_mul_of_nonneg_left hd hx,mul_le_mul_of_nonneg_right hn hy.le]

set_option maxHeartbeats 1600000 in
theorem k₂test_sound {top a₀ a₁ m₀ m₁ : ℕ} {B : Bounds} {T : KTest} {a m δ V p ra R k g : ℝ} (ha : 0 < a)
    (hA : Around top a₀ a₁ m₀ m₁ a m) (hE : Encloses B a ra R k g) (hm : m ∈ Icc (0 : ℝ) (1/2)) (hra₀ : 0 < ra) (hg : 0 ≤ g)
    (hk : 0 ≤ k) (hS : 0 ≤ 2*((1/2-k)/a)-m*ra) (F : KFits T m₁ m δ V p) (h : k₂test a₀ a₁ m₀ m₁ B T = true) :
    0 ≤ K₂r m δ V p a ra k g := by
  obtain ⟨ral,rah,Rl,Rh,rl,rh,kl,kh,Dl,Dh,q₀,p₀,gah⟩ := B
  obtain ⟨hral,hrah,-,-,hrl,hrh,hkl,hkh,hDl,hDh,hq₀,hp₀,hgah⟩ := hE
  simp only at hral hrah hrl hrh hkl hkh hDl hDh hq₀ hp₀ hgah
  have hra := hra₀.le
  have hr₀ : 0 < a*ra := mul_pos ha hra₀
  have hr := hr₀.le
  unfold k₂test at h; dsimp only at h
  rw [ite'_eq] at h
  split_ifs at h with h16
  have h16 : a₁ ≤ 16384 := Nat.le_of_ble_eq_true h16
  have h01 : a₀ ≤ a₁ := by
    have := hA.left.trans hA.right
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1024)).mp this
  obtain ⟨e₀,_,_,h,n₀,-,-⟩ := prim_sound (exact_grid (h01.trans h16)) h
  obtain ⟨e₁,_,_,h,n₁,-,-⟩ := prim_sound (exact_grid h16) h
  have n₀ := abs_le.mp n₀; have n₁ := abs_le.mp n₁
  obtain ⟨E₀,o₁,h⟩ := seq_elim h
  obtain ⟨E₁,o₂,h⟩ := seq_elim h
  obtain ⟨Y₀,o₃,h⟩ := seq_elim h
  obtain ⟨Y₁,o₄,h⟩ := seq_elim h
  obtain ⟨Ya,o₅,h⟩ := seq_elim h
  rw [ite'_eq] at h
  split_ifs at h with hYa
  obtain ⟨d₀,d₁,j,ν,W,β₀,β₁,F₀,F₁,c₀,c₁,h,hd₀,hd,hj,hν,hW,hβ₀,hβ₁,hF₀,hF,hc₀,hc⟩ :=
    kcommon_sound ha hA.left hA.right hA.low hA.high hm F hr hrl hrh hkl hq₀ hp₀ h
  obtain ⟨M₀,p₁,h⟩ := seq_elim h
  obtain ⟨M₁,p₂,h⟩ := seq_elim h
  obtain ⟨P₀,p₃,h⟩ := seq_elim h
  obtain ⟨P₁,p₄,h⟩ := seq_elim h
  obtain ⟨Q₀,p₅,h⟩ := seq_elim h
  obtain ⟨Q₁,p₆,h⟩ := seq_elim h
  obtain ⟨G₀,p₇,h⟩ := seq_elim h
  obtain ⟨G₁,p₈,h⟩ := seq_elim h
  obtain ⟨g₁,p₉,h⟩ := seq_elim h
  obtain ⟨g₂,r₁,h⟩ := seq_elim h
  obtain ⟨h₀,r₂,h⟩ := seqI_elim h
  obtain ⟨h₁,r₃,h⟩ := seqI_elim h
  obtain ⟨br,r₄,h⟩ := seqI_elim h
  obtain ⟨inn,r₅,h⟩ := seqI_elim h
  obtain ⟨L,r₆,h⟩ := seqI_elim h
  obtain ⟨t₃,r₇,h⟩ := seqI_elim h
  obtain ⟨den,r₈,h⟩ := seq_elim h
  have h := isNN_nonneg h
  obtain ⟨m0,m2⟩ := hm
  have hδ := F.nonnegδ; have hV := F.nonnegV; have hp := F.nonnegp
  -- the exponential
  have x₀ : Real.exp (-a) ≤ Real.exp (-((a₀ : ℝ)/1024)) := Real.exp_le_exp.mpr (neg_le_neg hA.left)
  have x₁ : Real.exp (-((a₁ : ℝ)/1024)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hA.right)
  have hE₀ : (E₀ : ℝ) ≤ 1048576*Real.exp (-((a₁ : ℝ)/1024)) := by
    have t := fl (Nat.sub e₁ 2048) 2048
    have t' : ((Nat.sub e₁ 2048 : ℕ) : ℝ) ≤ 2147483648*Real.exp (-((a₁ : ℝ)/1024)) :=
      nsub_le (by positivity) (by push_cast; linarith [n₁.2])
    rw [o₁,nat_div_eq]; push_cast at t ⊢; linarith
  have hE₁ : 1048576*Real.exp (-((a₀ : ℝ)/1024)) ≤ E₁ := by
    have t := cl e₀ (d := 2048) (by norm_num)
    rw [o₂,cast_nadd,nat_div_eq]; push_cast at t ⊢; linarith [n₀.1]
  have hY := Y_pos ha
  have hY₀ : (Y₀ : ℝ) ≤ 1048576*Y a := by
    rw [o₃]; refine nsub_le (by positivity) ?_; unfold Y; push_cast; linarith
  have hY₁ : 1048576*Y a ≤ Y₁ := by
    have := le_nsub 1048576 E₀; rw [← o₄] at this; unfold Y; push_cast at this; linarith
  -- a/Y
  have y₀ : 0 < Ya := Nat.pos_of_ne_zero fun e => hYa (by rw [e]; rfl)
  have hYa' : (Ya : ℝ) ≤ 1048576*Y ((a₁ : ℝ)/1024) := by
    have t := cl e₁ (d := 2048) (by norm_num)
    have hp : 0 < (a₁ : ℝ)/1024 := ha.trans_le hA.right
    rw [o₅]; refine nsub_le (mul_nonneg hH.le (Y_pos hp).le) ?_
    rw [cast_nadd,nat_div_eq]; unfold Y; push_cast at t ⊢; linarith [n₁.1]
  have hXu : 1048576*(a/Y a) ≤ ((Nat.succ (Nat.div (Nat.mul (Nat.mul a₁ 1024) 1048576) Ya) : ℕ) : ℝ) := by
    have y₁ : (0 : ℝ) < Ya := by exact_mod_cast y₀
    have t := cl (a₁*1024*1048576) y₀
    have t' := Y_cross ha.le hA.right
    rw [nat_div_eq,nat_mul_eq,nat_mul_eq]; refine le_trans ?_ t
    push_cast
    rw [mul_div_assoc',div_le_div_iff₀ hY y₁]
    nlinarith [mul_le_mul_of_nonneg_left hYa' ha.le]
  have hXl : ((Nat.div (Nat.mul (Nat.mul a₀ 1024) 1048576) (Nat.sub 1048576 (Nat.div (Nat.sub e₀ 2048) 2048)) : ℕ) : ℝ) ≤
      1048576*(a/Y a) := by
    rcases Nat.eq_zero_or_pos a₀ with z | z
    · subst z
      rw [nat_div_eq,nat_mul_eq,nat_mul_eq]; simp; positivity
    have z' : 0 < (a₀ : ℝ)/1024 := by positivity
    have t := fl (Nat.sub e₀ 2048) 2048
    have t' : ((Nat.sub e₀ 2048 : ℕ) : ℝ) ≤ 2147483648*Real.exp (-((a₀ : ℝ)/1024)) :=
      nsub_le (by positivity) (by push_cast; linarith [n₀.2])
    have t₂ := le_nsub 1048576 (Nat.div (Nat.sub e₀ 2048) 2048)
    rw [nat_div_eq] at t₂ ⊢
    rw [nat_div_eq (Nat.sub e₀ 2048)]
    generalize Nat.sub 1048576 (Nat.sub e₀ 2048/2048) = D at t₂ ⊢
    have t₃ : 1048576*Y ((a₀ : ℝ)/1024) ≤ D := by unfold Y; push_cast at t t₂ ⊢; linarith
    have hD : (0 : ℝ) < D := (mul_pos hH (Y_pos z')).trans_le t₃
    have t₄ := fl (Nat.mul (Nat.mul a₀ 1024) 1048576) D
    have t₅ := Y_cross z'.le hA.left
    refine t₄.trans ?_
    rw [cast_nmul,cast_nmul,mul_div_assoc',div_le_div_iff₀ hD hY]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left t₃ ha.le]
  have hX : 0 ≤ a/Y a := by positivity
  have hM₀ : (M₀ : ℝ) ≤ 1048576*m := by rw [p₁,cast_nmul]; push_cast; linarith [hA.low]
  have hM₁ : 1048576*m ≤ M₁ := by rw [p₂,cast_nmul]; push_cast; linarith [hA.high]
  have hS₀ : ((Nat.sub (Nat.mul 2 Dl) (mh M₁ rah) : ℕ) : ℝ) ≤ 1048576*(2*((1/2-k)/a)-m*ra) := by
    refine nsub_le (mul_nonneg hH.le hS) ?_
    have t := le_mh hra hM₁ hrah; rw [cast_nmul]; push_cast; linarith only [t,hDl]
  have hS₁ : 1048576*(2*((1/2-k)/a)-m*ra) ≤ ((Nat.sub (Nat.mul 2 Dh) (ml M₀ ral) : ℕ) : ℝ) := by
    refine le_trans ?_ (le_nsub _ _)
    have t := ml_le m0 hM₀ hral; rw [cast_nmul]; push_cast; linarith only [t,hDh]
  have hP₀ : (P₀ : ℝ) ≤ 1048576*(a/Y a*(2*((1/2-k)/a)-m*ra)) := p₃ ▸ ml_le hX hXl hS₀
  have hP₁ : 1048576*(a/Y a*(2*((1/2-k)/a)-m*ra)) ≤ P₁ := p₄ ▸ le_mh hS hXu hS₁
  have hQ : 0 ≤ a*ra+k := by linarith
  have hQ₀ : (Q₀ : ℝ) ≤ 1048576*(a*ra+k) := by rw [p₅,cast_nadd]; linarith
  have hQ₁ : 1048576*(a*ra+k) ≤ Q₁ := by rw [p₆,cast_nadd]; linarith
  have hG₀ : (G₀ : ℝ) ≤ 1048576*(2-kκ m+(kb₀ m+kb₂ m*a^2)) := by rw [p₇,cast_nadd]; linarith
  have hG₁ : 1048576*(2-kκ m+(kb₀ m+kb₂ m*a^2)) ≤ G₁ := by rw [p₈,cast_nadd]; linarith
  have b0 : 0 ≤ kb₀ m := by unfold kb₀; linarith
  have b2 : 0 ≤ kb₂ m := by unfold kb₂; linarith
  have hG : 0 ≤ 2-kκ m+(kb₀ m+kb₂ m*a^2) := by unfold kκ; nlinarith [mul_nonneg b2 (sq_nonneg a)]
  have hg₁ : (g₁ : ℝ) ≤ 1048576*(3*δ+2-m) := by
    rw [p₉]; refine nsub_le (mul_nonneg hH.le (by linarith)) ?_; rw [cast_nadd,cast_nmul]; push_cast; linarith
  have w₂ : 0 ≤ δ+1-m := by linarith
  have hg₂ : 1048576*(δ*(δ+1-m)) ≤ g₂ := by
    have := le_nsub (Nat.add d₁ 1048576) M₀; rw [cast_nadd] at this; push_cast at this
    exact r₁ ▸ le_mh w₂ hd (by linarith)
  have w₃ : 0 ≤ δ*(δ+1-m) := mul_nonneg hδ w₂
  have hh₀ : 1048576*kH m δ (Y a) ≤ (h₀ : ℝ) := by
    have t₁ := le_mh (mul_nonneg hY.le hY.le) hg₂ (le_mh hY.le hY₁ hY₁)
    have t₂ := ml_le (by linarith : 0 ≤ 3*δ+2-m) hg₁ hY₀
    rw [r₂,cast_snn,cast_nadd]; unfold kH; push_cast; linarith
  have hh₁ : 1048576*((a*ra+k)*kH m δ (Y a)) ≤ (h₁ : ℝ) := r₃ ▸ le_ih hQ hQ₀ hQ₁ hh₀
  have hbr : (br : ℝ) ≤ 1048576*((2-kκ m+(kb₀ m+kb₂ m*a^2))*(1-δ*Y a)-2*((a*ra+k)*kH m δ (Y a))) := by
    have t₁ := le_mh hY.le hd hY₁
    have t₂ := il_le (z := Int.subNatNat 1048576 (mh d₁ Y₁)) (Y := 1-δ*Y a) hG hG₀ hG₁ (by rw [cast_snn]; push_cast; linarith)
    rw [r₄,cast_sub',cast_add']; linarith
  have hin : (inn : ℝ) ≤ 1048576*((a*ra+k)*(3*δ+2-m-2*(δ*(δ+1-m)*Y a))-(2-kκ m+(kb₀ m+kb₂ m*a^2))*δ) := by
    have t₁ := le_mh hY.le hg₂ hY₁
    have t₂ := il_le (z := Int.subNatNat g₁ (Nat.mul 2 (mh g₂ Y₁))) (Y := 3*δ+2-m-2*(δ*(δ+1-m)*Y a)) hQ hQ₀ hQ₁
      (by rw [cast_snn,cast_nmul]; push_cast; linarith)
    have t₃ := le_mh hδ hG₁ hd
    rw [r₅,cast_sub',cast_ofNat']; linarith
  have hL : (L : ℝ) ≤ 1048576*(V*(g/(1+p*g))-2+m*(a*ra)+k+((1-δ)*(a*ra)+k)) := by
    have t₁ := ml_le m0 hM₀ hrl
    rw [r₆,cast_add',cast_snn,cast_nadd,cast_nadd]; push_cast; linarith
  have ht₃ : (t₃ : ℝ) ≤ 1048576*(a*kb₂ m*(V*(g/(1+p*g))-2+m*(a*ra)+k+((1-δ)*(a*ra)+k))) :=
    r₇ ▸ il_le (mul_nonneg ha.le b2) (al_le ha.le hA.left hβ₀) (le_ah b2 hA.right hβ₁) hL
  have hpg : 0 ≤ p*g := mul_nonneg hp hg
  have hden : 1048576*(1+p*g) ≤ den := by
    have t₁ := le_ah (Y := g/a) (div_nonneg hg ha.le) hA.right (y := gah) (by rw [mul_div_assoc',div_le_iff₀ ha]; exact hgah)
    rw [mul_div_cancel₀ g ha.ne'] at t₁
    have t₂ := le_mh hg hν t₁
    rw [r₈,cast_nadd]; push_cast; linarith
  have hWr : 0 ≤ V*(g/(1+p*g)) := by positivity
  have hw₁ := kquot_le hWr hr₀ hW (d := Nat.succ rh) (by rw [cast_nsucc]; linarith)
  have hw₂ := kquot_le (div_nonneg hWr hr) (by linarith : 0 < 1+p*g) hw₁ hden
  have hFn : 0 ≤ kb₀ m+kb₂ m*a^2 := by positivity
  have hw₃ := ml_le hFn hF₀ hw₂
  have hr₂ := le_mh hr hβ₁ hrh
  have hT₁ := il_le (mul_nonneg hX hS) hP₀ hP₁ hbr
  have hEn : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hT₂ := il_le (mul_nonneg hEn hQ) (ml_le hEn (hE₀.trans (by linarith)) hQ₀)
    (le_mh hQ (le_trans (by linarith) hE₁) hQ₁) hin
  rw [cast_add',cast_add',cast_add',cast_add',cast_snn,cast_nmul] at h
  push_cast at h
  refine nonneg_of_mul_nonneg_right (a := 1048576) ?_ hH
  unfold K₂r; linarith

end Chord.AnalyticKernel.MeanBox
