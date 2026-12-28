module

public import Chord.MeanBoxSeries

@[expose] public section

/-! The two corner evaluations enclose N₀, N₁, Y and e^{-u}. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- `X` is the exact fixed-point form of `x`, with five spare binary digits. -/
def Exact (X : ℕ) (x : ℝ) : Prop := (X : ℝ) = 2147483648*x ∧ 32 ∣ X ∧ X ≤ 34359738368

theorem Exact.nonneg {X : ℕ} {x : ℝ} (h : Exact X x) : 0 ≤ x := by
  have := h.1; have : (0 : ℝ) ≤ X := Nat.cast_nonneg _; linarith

private theorem exp_mem {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
theorem I_mem {x : ℝ} (hx : 0 ≤ x) : I x ∈ Icc (0 : ℝ) 1 := ⟨I_nonneg x,I_le_one hx⟩
theorem J_mem {x : ℝ} (hx : 0 ≤ x) : J x ∈ Icc (0 : ℝ) 1 := ⟨J_nonneg x,(J_le_half hx).trans (by norm_num)⟩

private theorem near_sq {e : ℕ} {x f : ℝ} (h : Near e (Real.exp (-x)) f) (hx : 0 ≤ x) (hf : f ≤ 32768) :
    Near (sq e) (Real.exp (-(2*x))) (2*f+2) := by
  have := h.mul' h (exp_mem hx) (exp_mem hx) hf hf
  rw [← Real.exp_add,show -x+-x = -(2*x) by ring] at this
  exact this.mono (by linarith)

/-- A small argument: x, then M, ψ and the exponential. -/
private theorem near_small {X : ℕ} {x : ℝ} (hX : (X : ℝ) = 2147483648*x) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    Near (horner X) (J x) 2 ∧
    Near (2147483648-X*horner X/2147483648) (I x) 3 ∧
    Near (2147483648-X*(2147483648-X*horner X/2147483648)/2147483648) (Real.exp (-x)) (7/2) := by
  have h₀ : Near X x 0 := by unfold Near; rw [hX]; simp
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.trans (by norm_num)⟩
  have h₁ := near_horner hX hx
  have h₂ := ((h₀.mul h₁ hx' (J_mem hx.1) (by norm_num) (by norm_num)).mono
    (f := 3) (by linarith [hx.2])).one_sub
    (by linarith [mul_J x,I_nonneg x])
  rw [show 1-x*J x = I x by linarith [mul_J x]] at h₂
  have h₃ := ((h₀.mul h₂ hx' (I_mem hx.1) (by norm_num) (by norm_num)).mono
    (f := 7/2) (by linarith [hx.2])).one_sub
    (by linarith [mul_I x,Real.exp_pos (-x)])
  rw [show 1-x*I x = Real.exp (-x) by linarith [mul_I x]] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem prim_sound {X : ℕ} {x : ℝ} (hX : Exact X x) {k : ℕ → ℕ → ℕ → Bool} (h : prim X k = true) :
    ∃ E s M, k E s M = true ∧ Near E (Real.exp (-x)) 174 ∧ Near s (I x) 349 ∧ Near M (J x) 699 := by
  have hx₀ := hX.nonneg
  unfold prim at h
  simp only [ite'_eq,seq_eq] at h
  split_ifs at h with hc
  · have hc' : X ≤ 1073741824 := Nat.le_of_ble_eq_true hc
    have : (X : ℝ) ≤ 1073741824 := by exact_mod_cast hc'
    have hs := near_small hX.1 ⟨hx₀,by linarith [hX.1]⟩
    exact ⟨_,_,_,h,hs.2.2.mono (by norm_num),hs.2.1.mono (by norm_num),hs.1.mono (by norm_num)⟩
  · have hc' : 1073741824 < X := lt_of_not_ge fun h => hc (Nat.ble_eq_true_of_le h)
    have hl : (1073741824 : ℝ) < X := by exact_mod_cast hc'
    have hu : (X : ℝ) ≤ 34359738368 := by exact_mod_cast hX.2.2
    have hx : 1/2 ≤ x := by linarith [hX.1]
    obtain ⟨y,rfl⟩ := hX.2.1
    have hy : (y : ℝ) = 2147483648*(x/32) := by have := hX.1; push_cast at this; linarith
    have he : Nat.div (32*y) 32 = y := Nat.mul_div_cancel_left y (by norm_num)
    rw [he] at h
    push_cast at hu
    have hs := (near_small hy ⟨by linarith,by linarith⟩).2.2
    have s₁ := near_sq hs (by linarith) (by norm_num)
    have s₂ := near_sq s₁ (by linarith) (by norm_num)
    have s₃ := near_sq s₂ (by linarith) (by norm_num)
    have s₄ := near_sq s₃ (by linarith) (by norm_num)
    have s₅ := near_sq s₄ (by linarith) (by norm_num)
    rw [show 2*(2*(2*(2*(2*(x/32))))) = x by ring] at s₅
    have hE := s₅.mono (f := 174) (by norm_num)
    have h₁ := hE.one_sub (exp_mem hx₀).2
    rw [← mul_I x] at h₁
    have h₂ := h₁.quot hX.1 hx
    have h₃ := h₂.one_sub (I_mem hx₀).2
    rw [← mul_J x] at h₃
    have h₄ := h₃.quot hX.1 hx
    exact ⟨_,_,_,h,hE.mono (by norm_num),h₂.mono (by norm_num),h₄.mono (by norm_num)⟩

theorem corner_sound {A U : ℕ} {a u : ℝ} (hA : Exact A a) (hU : Exact U u)
    {k : ℕ → ℕ → ℕ → ℕ → Bool} (h : corner A U k = true) :
    ∃ n₀ n₁ y e, k n₀ n₁ y e = true ∧ Near n₀ (N₀ a u) 2048 ∧ Near n₁ (N₁ a u) 2048 ∧
      Near y (Y a) 2048 ∧ Near e (Real.exp (-u)) 2048 := by
  unfold corner at h
  obtain ⟨E,s,M,h,hE,hs,hM⟩ := prim_sound hU h
  have ha := hA.nonneg; have hu := hU.nonneg
  have hN₀ : 0 ≤ N₀ a u := intervalIntegral.integral_nonneg zero_le_one fun t ht => weight_nonneg ha ht.1
  have hN₁ : 0 ≤ N₁ a u := intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg ht.1 (weight_nonneg ha ht.1)
  have mem {x : ℝ} (hx : 0 ≤ x) := exp_mem hx
  simp only [ite'_eq,seq_eq] at h
  split_ifs at h with hc
  · have hc' : U ≤ A := Nat.le_of_ble_eq_true hc
    have hV : Exact (A-U) (a-u) := ⟨by rw [Nat.cast_sub hc',hA.1,hU.1]; ring,Nat.dvd_sub hA.2.1 hU.2.1,
      (Nat.sub_le _ _).trans hA.2.2⟩
    have hv := hV.nonneg
    obtain ⟨Ev,sv,Mv,h,hEv,hsv,hMv⟩ := prim_sound hV h
    refine ⟨_,_,_,_,h,?_,?_,?_,hE.mono (by norm_num)⟩
    · have := hs.sub (hE.mul' hsv (mem hu) (I_mem hv) (by norm_num) (by norm_num)) (by linarith [N₀_eq a u])
      rw [← N₀_eq] at this; exact this.mono (by norm_num)
    · have hJ : J (a-u) ≤ I (a-u) := by
        have h : 0 ≤ ∫ t in (0 : ℝ)..1, t*Real.exp (-((a-u)*t)) := intervalIntegral.integral_nonneg zero_le_one
          fun t ht => mul_nonneg ht.1 (Real.exp_pos _).le
        linarith [I_sub_J (a-u)]
      have hd : I (a-u)-J (a-u) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hJ,by linarith [(I_mem hv).2,J_nonneg (a-u)]⟩
      have := hM.sub (hE.mul' (hsv.sub hMv hJ) (mem hu) hd (by norm_num) (by norm_num)) (by linarith [N₁_eq a u])
      rw [← N₁_eq] at this; exact this.mono (by norm_num)
    · have := hE.mul' hEv (mem hu) (mem hv) (by norm_num) (by norm_num)
      rw [← Real.exp_add,show -u+-(a-u) = -a by ring] at this
      exact (this.one_sub (mem ha).2).mono (by norm_num)
  · have hc' : A ≤ U := le_of_not_ge fun h => hc (Nat.ble_eq_true_of_le h)
    have hV : Exact (U-A) (u-a) := ⟨by rw [Nat.cast_sub hc',hA.1,hU.1]; ring,Nat.dvd_sub hU.2.1 hA.2.1,
      (Nat.sub_le _ _).trans hU.2.2⟩
    have hv := hV.nonneg
    obtain ⟨_,sw,Mw,h,_,hsw,hMw⟩ := prim_sound hV h
    obtain ⟨Ea,_,_,h,hEa,_,_⟩ := prim_sound hA h
    refine ⟨_,_,_,_,h,?_,?_,?_,hE.mono (by norm_num)⟩
    · have := hs.sub (hEa.mul' hsw (mem ha) (I_mem hv) (by norm_num) (by norm_num)) (by linarith [N₀_eq' a u])
      rw [← N₀_eq'] at this; exact this.mono (by norm_num)
    · have := hM.sub (hEa.mul' hMw (mem ha) (J_mem hv) (by norm_num) (by norm_num)) (by linarith [N₁_eq' a u])
      rw [← N₁_eq'] at this; exact this.mono (by norm_num)
    · exact (hEa.one_sub (mem ha).2).mono (by norm_num)

end Chord.AnalyticKernel.MeanBox
