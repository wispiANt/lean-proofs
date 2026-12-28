module

public import Chord.KBoxTest

@[expose] public section

/-! A passed curvature test gives the real inequality. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num

/-- The multipliers. κ is as before, the other four are new. -/
noncomputable def kκ (m : ℝ) : ℝ := 8/5-(6/25)*m
noncomputable def kA₀ (m : ℝ) : ℝ := 1523/5000-(383/1000)*m
noncomputable def kA₁ (m : ℝ) : ℝ := 8/625-(29/2500)*m
noncomputable def kb₀ (m : ℝ) : ℝ := 66/625+(16/125)*m
noncomputable def kb₂ (m : ℝ) : ℝ := 51/5000-(1/500)*m

structure KFits (T : KTest) (m₁ : ℕ) (m δ V p : ℝ) : Prop where
  deficit : IsDn T.dp T.dq δ m
  nonnegδ : 0 ≤ δ
  nonnegV : 0 ≤ V
  level : (T.v₀ : ℝ)+T.v₂*(m₁/16384)^2-T.v₁*(m₁/16384) ≤ 1048576*V
  small : T.n₀+(T.n₁*m₁+16383)/16384 ≤ 1048576
  cap : 1048576*(1048576*p) ≤ (T.n₀+(T.n₁*m₁+16383)/16384 : ℕ)*(1048576-(T.n₀+(T.n₁*m₁+16383)/16384 : ℕ))
  nonnegp : 0 ≤ p

theorem cast_snn (x y : ℕ) : ((Int.subNatNat x y : ℤ) : ℝ) = x-y := by
  rw [Int.subNatNat_eq_coe]; push_cast; ring

theorem kcommon_sound {a₀ a₁ m₀ m₁ rl rh kl q₀ p₀ : ℕ} {T : KTest} {a m δ V p r k g : ℝ} (ha : 0 < a)
    (ha₀ : (a₀ : ℝ)/1024 ≤ a) (ha₁ : a ≤ (a₁ : ℝ)/1024) (hm₀ : (m₀ : ℝ)/16384 ≤ m) (hm₁ : m ≤ (m₁ : ℝ)/16384)
    (hm : m ∈ Icc (0 : ℝ) (1/2)) (F : KFits T m₁ m δ V p) (hr : 0 ≤ r) (hrl : (rl : ℝ) ≤ 1048576*r) (hrh : 1048576*r ≤ rh)
    (hkl : (kl : ℝ) ≤ 1048576*k) (hq₀ : 0 < q₀) (hp₀ : (p₀ : ℝ) ≤ q₀*g)
    {K : ℕ → ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (h : kcommon a₀ a₁ m₀ m₁ rl rh kl q₀ p₀ T K = true) :
    ∃ (d₀ d₁ : ℕ) (j : ℤ) (ν W β₀ β₁ F₀ F₁ c₀ c₁ : ℕ), K d₀ d₁ j ν W β₀ β₁ F₀ F₁ c₀ c₁ = true ∧
      (d₀ : ℝ) ≤ 1048576*δ ∧ 1048576*δ ≤ d₁ ∧ (j : ℝ) ≤ 1048576*((1-δ)*r+k) ∧ 1048576*p ≤ ν ∧
      (W : ℝ) ≤ 1048576*(V*(g/(1+p*g))) ∧ (β₀ : ℝ) ≤ 1048576*kb₂ m ∧ 1048576*kb₂ m ≤ β₁ ∧
      (F₀ : ℝ) ≤ 1048576*(kb₀ m+kb₂ m*a^2) ∧ 1048576*(kb₀ m+kb₂ m*a^2) ≤ F₁ ∧
      (c₀ : ℝ) ≤ 1048576*(2-kκ m) ∧ 1048576*(2-kκ m) ≤ c₁ := by
  obtain ⟨dp,dq,v₀,v₁,v₂,n₀,n₁⟩ := T
  obtain ⟨hd,nd,nV,hV,hy,hcap,hp⟩ := F
  simp only at hd hV hy hcap
  obtain ⟨m0,m2⟩ := hm
  unfold kcommon at h; dsimp only at h
  obtain ⟨d₀,e₁,h⟩ := seq_elim h
  obtain ⟨d₁,e₂,h⟩ := seq_elim h
  obtain ⟨j,e₃,h⟩ := seqI_elim h
  obtain ⟨Vn,e₄,h⟩ := seq_elim h
  obtain ⟨y,e₅,h⟩ := seq_elim h
  obtain ⟨ν,e₆,h⟩ := seq_elim h
  obtain ⟨W,e₇,h⟩ := seq_elim h
  obtain ⟨β₀,e₈,h⟩ := seq_elim h
  obtain ⟨β₁,e₉,h⟩ := seq_elim h
  obtain ⟨F₀,f₁,h⟩ := seq_elim h
  obtain ⟨F₁,f₂,h⟩ := seq_elim h
  obtain ⟨c₀,f₃,h⟩ := seq_elim h
  obtain ⟨c₁,f₄,h⟩ := seq_elim h
  have g₁ : (d₀ : ℝ) ≤ 1048576*δ := e₁ ▸ hd.lo nd hm₁
  have g₂ : 1048576*δ ≤ d₁ := e₂ ▸ hd.hi hm₀
  have i₂ : IsDn 10695 2097 (kb₂ m) m := by unfold IsDn kb₂; push_cast; constructor <;> linarith
  have n₂ : 0 ≤ kb₂ m := by unfold kb₂; linarith
  have g₃ : (β₀ : ℝ) ≤ 1048576*kb₂ m := e₈ ▸ i₂.lo n₂ hm₁
  have g₄ : 1048576*kb₂ m ≤ β₁ := e₉ ▸ i₂.hi hm₀
  have i₀ : IsUp 110729 134217 (kb₀ m) m := by unfold IsUp kb₀; push_cast; constructor <;> linarith
  have ic : IsUp 419430 251658 (2-kκ m) m := by unfold IsUp kκ; push_cast; constructor <;> linarith
  have sq₀ : ((Nat.mul a₀ a₀ : ℕ) : ℝ) ≤ 1048576*a^2 := by
    rw [cast_nmul]; nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (a₀ : ℝ)/1024) ha₀]
  have sq₁ : 1048576*a^2 ≤ ((Nat.mul a₁ a₁ : ℕ) : ℝ) := by
    rw [cast_nmul]; nlinarith [mul_self_le_mul_self ha.le ha₁]
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,h,g₁,g₂,?_,?_,?_,g₃,g₄,?_,?_,f₃ ▸ ic.lo hm₀,f₄ ▸ ic.hi hm₁⟩
  · have h₁ := il_le (z := Int.subNatNat 1048576 d₁) (Y := 1-δ) hr hrl hrh (by rw [cast_snn]; push_cast; linarith)
    rw [e₃,cast_add',cast_ofNat']; linarith
  · have h₁ := part_cap hy hcap
    rw [e₆,e₅]; simp only [nat_div_eq,nat_mul_eq,nat_sub_eq,nat_add_eq]; linarith
  · have hν : p ≤ (ν : ℝ)/1048576 := by
      rw [e₆,e₅]; simp only [nat_div_eq,nat_mul_eq,nat_sub_eq,nat_add_eq]; exact part_cap hy hcap
    have h₁ := part_sat hq₀ hp₀ hp hν
    have h₂ := level_part nV hV
    rw [e₇]
    refine ml_le nV ?_ ?_
    · rw [e₄]; simp only [nat_div_eq,nat_mul_eq,nat_sub_eq,nat_add_eq]; exact h₂
    · simp only [nat_div_eq,nat_mul_eq,nat_add_eq]; linarith
  · have h₁ := i₀.lo hm₀
    have h₂ := ml_le n₂ g₃ sq₀
    rw [f₁,cast_nadd]; linarith
  · have h₁ := i₀.hi hm₁
    have h₂ := le_mh (sq_nonneg a) g₄ sq₁
    rw [f₂,cast_nadd]; linarith

/-- K₁/a -/
noncomputable def K₁r (m δ V p a ra k g : ℝ) : ℝ :=
  ra*(kκ m-2+(2*(1-δ)+m)*(a*ra)+3*k-kA₀ m-2*(a*kA₁ m)-(kb₀ m+kb₂ m*a^2))+
    (kA₀ m+a*kA₁ m)*(V*(g/(1+p*g))-1+(1-δ)*(a*ra)+k)

theorem k₁test_sound {top a₀ a₁ m₀ m₁ : ℕ} {B : Bounds} {T : KTest} {a m δ V p ra R k g : ℝ} (ha : 0 < a)
    (hA : Around top a₀ a₁ m₀ m₁ a m) (hE : Encloses B a ra R k g) (hm : m ∈ Icc (0 : ℝ) (1/2))
    (F : KFits T m₁ m δ V p) (h : k₁test a₀ a₁ m₀ m₁ B T = true) : 0 ≤ K₁r m δ V p a ra k g := by
  obtain ⟨ral,rah,Rl,Rh,rl,rh,kl,kh,Dl,Dh,q₀,p₀,gah⟩ := B
  obtain ⟨hral,hrah,-,-,hrl,hrh,hkl,hkh,-,-,hq₀,hp₀,-⟩ := hE
  simp only at hral hrah hrl hrh hkl hkh hq₀ hp₀
  have hra : 0 ≤ ra := by have := c ral; linarith
  have hr : 0 ≤ a*ra := mul_nonneg ha.le hra
  unfold k₁test at h; dsimp only at h
  obtain ⟨d₀,d₁,j,ν,W,β₀,β₁,F₀,F₁,c₀,c₁,h,-,hd,hj,-,hW,-,-,-,hF,-,hc⟩ :=
    kcommon_sound ha hA.left hA.right hA.low hA.high hm F hr hrl hrh hkl hq₀ hp₀ h
  obtain ⟨A₀,e₁,h⟩ := seq_elim h
  obtain ⟨A₀',e₂,h⟩ := seq_elim h
  obtain ⟨A₁,e₃,h⟩ := seq_elim h
  obtain ⟨A₁',e₄,h⟩ := seq_elim h
  obtain ⟨x,e₅,h⟩ := seqI_elim h
  obtain ⟨L,e₆,h⟩ := seqI_elim h
  have h := isNN_nonneg h
  obtain ⟨m0,m2⟩ := hm
  have i₀ : IsDn 319396 401604 (kA₀ m) m := by unfold IsDn kA₀; push_cast; constructor <;> linarith
  have i₁ : IsDn 13421 12163 (kA₁ m) m := by unfold IsDn kA₁; push_cast; constructor <;> linarith
  have n₀ : 0 ≤ kA₀ m := by unfold kA₀; linarith
  have n₁ : 0 ≤ kA₁ m := by unfold kA₁; linarith
  have a₁ : (A₀ : ℝ) ≤ 1048576*kA₀ m := e₁ ▸ i₀.lo n₀ hA.high
  have a₂ : 1048576*kA₀ m ≤ A₀' := e₂ ▸ i₀.hi hA.low
  have a₃ : (A₁ : ℝ) ≤ 1048576*kA₁ m := e₃ ▸ i₁.lo n₁ hA.high
  have a₄ : 1048576*(a*kA₁ m) ≤ A₁' := e₄ ▸ le_ah n₁ hA.right (i₁.hi hA.low)
  have a₅ := al_le ha.le hA.left a₃
  have hM := hA.low
  have hL : (L : ℝ) ≤ 1048576*(V*(g/(1+p*g))-1+(1-δ)*(a*ra)+k) := by
    rw [e₆,cast_add',cast_snn]; push_cast; linarith
  have hx : (x : ℝ) ≤ 1048576*(kκ m-2+(2*(1-δ)+m)*(a*ra)+3*k-kA₀ m-2*(a*kA₁ m)-(kb₀ m+kb₂ m*a^2)) := by
    have b₁ := il_le (z := Int.add (Int.subNatNat 2097152 (Nat.mul 2 d₁)) (Int.ofNat (Nat.mul m₀ 64))) (Y := 2*(1-δ)+m) hr hrl hrh
      (by rw [cast_add',cast_snn,cast_ofNat',cast_nmul,cast_nmul]; push_cast; linarith)
    rw [e₅,cast_sub',cast_add',cast_ofNat',cast_ofNat',cast_nadd,cast_nadd,cast_nadd,cast_nmul,cast_nmul]
    push_cast; linarith
  have b₁ := il_le hra hral hrah hx
  have b₂ := il_le (x₀ := Nat.add A₀ (al a₀ A₁)) (x₁ := Nat.add A₀' A₁') (X := kA₀ m+a*kA₁ m) (by positivity)
    (by rw [cast_nadd]; linarith) (by rw [cast_nadd]; linarith) hL
  rw [cast_add'] at h
  refine nonneg_of_mul_nonneg_right (a := 1048576) ?_ hH
  unfold K₁r; linarith

end Chord.AnalyticKernel.MeanBox
