module

public import Joined.Tree.CurvaturePrivatePhaseMove
public import Joined.Tree.CurvatureRealPhase

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

private theorem curvature_complex_phase_from_components {Ω : Type*} (S : Finset Ω)
    (F : Ω → ℝ) (p q r : Ω → ℂ) (E : ℝ)
    (h₁ : |𝔼 x ∈ S, F x*((p x).re-(q x).re)*(r x).re| ≤ E)
    (h₂ : |𝔼 x ∈ S, F x*((p x).im-(q x).im)*(r x).im| ≤ E)
    (h₃ : |𝔼 x ∈ S, F x*((p x).re-(q x).re)*(r x).im| ≤ E)
    (h₄ : |𝔼 x ∈ S, F x*((p x).im-(q x).im)*(r x).re| ≤ E) :
    ‖𝔼 x ∈ S, (F x : ℂ)*(p x-q x)*r x‖ ≤ 4*E := by
  let Z := 𝔼 x ∈ S, (F x : ℂ)*(p x-q x)*r x
  have hR : Z.re = (𝔼 x ∈ S, F x*((p x).re-(q x).re)*(r x).re)-
      (𝔼 x ∈ S, F x*((p x).im-(q x).im)*(r x).im) := by
    unfold Z
    simp only [expect_eq_sum_div_card,div_eq_inv_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [Complex.re_sum,← mul_sub,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  have hI : Z.im = (𝔼 x ∈ S, F x*((p x).re-(q x).re)*(r x).im)+
      (𝔼 x ∈ S, F x*((p x).im-(q x).im)*(r x).re) := by
    unfold Z
    simp only [expect_eq_sum_div_card,div_eq_inv_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [Complex.im_sum,← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  refine (Complex.norm_le_abs_re_add_abs_im Z).trans ?_
  rw [hR,hI]
  have hR' := (abs_sub ..).trans (add_le_add h₁ h₂)
  have hI' := (abs_add_le ..).trans (add_le_add h₃ h₄)
  linarith only [hR',hI']

/-- The actual single-rank phase transport for a complex Fourier
mode, retaining the partner at the original central rank. -/
theorem curvature_complex_private_phase_move {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
    (P : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P)
    (F : Row a.n → ℝ) (hF : ∀ X, |F X| ≤ 1)
    (i : ℤ) (hi : |i| ≤ (M : ℤ)) (t : ℝ) :
    let K := ((min b.K b.g : ℕ) : ℝ)
    let H := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
    let C := 4*(16*(1+(2*Real.pi)^2)+2*H)
    let v (o : ChainOrders b) (j : ℤ) := score c ((chainOfOrders o).row j)/P
    ‖𝔼 o ∈ centralDisjointOrders b,
      (F ((chainOfOrders o.1).row i) : ℂ)*
        (phase t (v o.1 i)-phase t (v o.1 0))*phase t (v o.2 0)‖ ≤
        (C*i.natAbs/K)*(1+t^2) := by
  intro K H C v
  let B := 1+(2*Real.pi*t)^2
  obtain ⟨⟨p',hp,hp',hpt,hpl⟩,⟨q',hq,hq',hqt,hql⟩⟩ := curvature_real_phase_bounds t
  have hd (p p' q : ℝ → ℝ) := curvature_private_phase_move f hf hm hKM hgM hKi hgi m c hc P hP hMP
    p p' q B (by dsimp only [B]; positivity)
  have h := curvature_complex_phase_from_components (centralDisjointOrders b)
    (fun o => F ((chainOfOrders o.1).row i))
    (fun o => phase t (v o.1 i)) (fun o => phase t (v o.1 0)) (fun o => phase t (v o.2 0))
    ((i.natAbs : ℝ)*(16*B+2*H)/K)
    (hd _ p' _ hp hp hp' hpt hpl F hF i hi)
    (hd _ q' _ hq hq hq' hqt hql F hF i hi)
    (hd _ p' _ hp hq hp' hpt hpl F hF i hi)
    (hd _ q' _ hq hp hq' hqt hql F hF i hi)
  refine h.trans ?_
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  have h₁ : B ≤ (1+(2*Real.pi)^2)*(1+t^2) := by
    dsimp only [B]
    nlinarith only [sq_nonneg t,sq_nonneg (2*Real.pi)]
  have h₂ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1+t^2 from le_add_of_nonneg_right (sq_nonneg _)) (show 0 ≤ 2*H by positivity)
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 16)) h₂
  calc
    _ = (4*i.natAbs/K)*(16*B+2*H) := by ring
    _ ≤ (4*i.natAbs/K)*(16*((1+(2*Real.pi)^2)*(1+t^2))+(2*H)*(1+t^2)) :=
      mul_le_mul_of_nonneg_left (by simpa only [mul_one] using h₃) (by positivity)
    _ = _ := by dsimp only [C]; ring

end WindowTree
