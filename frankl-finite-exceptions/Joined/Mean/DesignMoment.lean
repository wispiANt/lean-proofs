module

public import Joined.Mean.SampleMoment
public import Joined.NodeDesignChoice

@[expose] public section

/-! Second moments of the sums over the designated labels, `O(r(1+αS²))` in norm, from the
exponential moments of the designs (33.1). -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

theorem DesignationData.scale {n k : ℕ} {m : ℕ} {w c : Fin m → ℝ} {β L D r S α : ℝ} {j i : ℕ}
    (h : DesignationData univ n k w c β L D r S α) (hj : j ≤ n) (hi : j+i ≤ n+k) :
    DesignationData univ j i w c β L D r S α := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have hjR : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hiR : (j:ℝ)+i ≤ n+k := by exact_mod_cast hi
  refine ⟨h₁,by omega,h₃,h₄,h₅,h₆,le_trans ?_ h₇,le_trans ?_ h₈⟩ <;> gcongr

/-- **Sums over a designated group.** -/
theorem group_moments (β C : ℝ) (hβ : 0 < β) (hC : 1 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Ω : Type*} [Fintype Ω] {m : ℕ} (p : Ω → ℝ) (_ : ∀ x, 0 ≤ p x)
      (_ : ∑ x, p x = 1) (E : Ω → Row m) (n k : ℕ) (w c : Fin m → ℝ) (r : ℕ) (S α : ℝ),
      1 ≤ r → 1 ≤ S → 0 ≤ α → (∀ x, (E x).card = n+k) →
      DesignationData univ n k w c β C 12 r S α → DesignationLaw univ p E univ n k w →
      (∑ x, p x*(∑ y ∈ E x, c y)^2) ≤ (R*(r*(1+α*S^2)))^2 ∧
      (∑ x, p x*(∑ y ∈ E x, c y^2)) ≤ R*(r*(1+α*S^2)) := by
  let A := (8*Real.exp (1*C)^2/β*(1+1)*1 + 2*1^2*Real.exp (1*C)^2)*12
  have hA : 0 ≤ A := by positivity
  refine ⟨C^2*(2*A+4)+12,by positivity,?_⟩
  intro Ω _ m p hp h₁ E n k w c r S α hr hS hα hE hd hlaw
  have hC₀ : 0 < C := by linarith
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
  set T := (r:ℝ)*(1+α*S^2)
  have hT : 1 ≤ T := by
    have : 0 ≤ α*S^2 := by positivity
    nlinarith
  have mom (z : Fin m → ℝ) (hz : DesignationData univ n k w z β C 12 r S α) :
      (∑ x, p x*(∑ y ∈ E x, z y)^2) ≤ ((2*A+4)*T)^2 := by
    have h (s : ℝ) (hs : |s| ≤ 1) := designation_score_mgf univ p E univ n k w z β C 12 r S α 1
      hβ hC₀.le (by norm_num) (by positivity) (by linarith) hα zero_le_one hz hlaw s hs
    have hu := h 1 (by norm_num)
    have hl := h (-1) (by norm_num)
    simp only [one_mul,neg_mul] at hu hl
    have e : (r:ℝ)*((8*Real.exp C^2/β*(1+1)*1 + 2*1^2*Real.exp C^2)*12*(1+α*S^2)) = A*T := by
      simp only [A,T,one_mul]; ring
    refine (second_moment_of_exp p _ hp h₁ (A*T) (hu.trans_eq (by rw [← e]))
      (hl.trans_eq (by rw [← e]))).trans ?_
    have h₂ : 0 ≤ A*T := by positivity
    nlinarith
  have h₀ := mom c hd
  have hbig : (2*A+4)*T ≤ (C^2*(2*A+4)+12)*T := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have : 1 ≤ C^2 := one_le_pow₀ hC
    nlinarith
  refine ⟨h₀.trans (pow_le_pow_left₀ (by positivity) hbig 2),?_⟩
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈⟩ := hd
  let av := labelAverage univ fun y => c y^2
  let z (x : Fin m) := (c x^2-av)/C^2
  obtain ⟨z₁,z₂,z₃⟩ := designation_centered_square univ c C hC₀.le d₅
  have hz : DesignationData univ n k w z β C 12 r S α := by
    refine ⟨d₁,d₂,d₃,?_,?_,?_,d₇,d₈⟩
    · simp only [z,← sum_div]; rw [z₁,zero_div]
    · intro x hx
      simp only [z]
      rw [abs_div,abs_of_pos (by positivity : 0 < C^2)]
      exact ((div_le_one (by positivity)).mpr (z₂ x hx)).trans hC
    · simp only [z,div_pow,← sum_div]
      rw [div_le_iff₀ (by positivity)]
      have h₂ : 1 ≤ C^2 := one_le_pow₀ hC
      have h₃ : 0 ≤ (r:ℝ)*S^2 := by positivity
      calc _ ≤ C^2*(r*S^2) := z₃.trans (mul_le_mul_of_nonneg_left d₆ (by positivity))
        _ ≤ C^2*(r*S^2)*C^2 := le_mul_of_one_le_right (by positivity) h₂
        _ = _ := by ring
  have hm := mom z hz
  have hcs : (∑ x, p x*(∑ y ∈ E x, z y)) ≤ (2*A+4)*T := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine le_trans ?_ hm
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (p x))
      (fun x => Real.sqrt (p x)*∑ y ∈ E x, z y)
    have e₁ : ∑ x, Real.sqrt (p x)*(Real.sqrt (p x)*∑ y ∈ E x, z y) = ∑ x, p x*∑ y ∈ E x, z y :=
      sum_congr rfl fun x _ => by rw [← mul_assoc,Real.mul_self_sqrt (hp x)]
    have e₂ : ∑ x, Real.sqrt (p x)^2 = 1 := by
      rw [← h₁]; exact sum_congr rfl fun x _ => Real.sq_sqrt (hp x)
    have e₃ : ∑ x, (Real.sqrt (p x)*∑ y ∈ E x, z y)^2 = ∑ x, p x*(∑ y ∈ E x, z y)^2 :=
      sum_congr rfl fun x _ => by rw [mul_pow,Real.sq_sqrt (hp x)]
    rwa [e₁,e₂,e₃,one_mul] at h₂
  have hav : ((n:ℝ)+k)*av ≤ 12*T := by
    have hm₀ : 0 < ((univ : Finset (Fin m)).card : ℝ) := by exact_mod_cast d₁
    have e : ((n:ℝ)+k)*av = ((n:ℝ)+k)/(univ : Finset (Fin m)).card*∑ y, c y^2 := by
      simp only [av,labelAverage]; ring
    rw [e]
    calc _ ≤ 12*α*(r*S^2) := mul_le_mul d₇ d₆ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 12*(r*(α*S^2)) := by ring
      _ ≤ _ := by simp only [T]; nlinarith
  have hsum (x) : ∑ y ∈ E x, c y^2 = C^2*(∑ y ∈ E x, z y)+((n:ℝ)+k)*av := by
    simp only [z,← sum_div,sum_sub_distrib,sum_const,hE x,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  calc _ = C^2*(∑ x, p x*(∑ y ∈ E x, z y))+((n:ℝ)+k)*av*∑ x, p x := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [hsum]; ring
    _ ≤ C^2*((2*A+4)*T)+12*T*1 := by
        rw [h₁]
        gcongr
    _ = _ := by ring

end WindowMean
