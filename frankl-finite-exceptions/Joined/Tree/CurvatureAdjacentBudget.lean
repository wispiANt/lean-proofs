module

public import Joined.Tree.CurvatureAdjacentActual

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

private theorem curvature_sqrt_ratio_le {S K t : ℝ} (hS : 0 ≤ S) (hK : 0 < K)
    (hE : S ≤ 2/K) (ht : K/2 ≤ t) :
    Real.sqrt (S/t) ≤ 2/K := by
  have h : S/t ≤ (2/K)^2 := by
    calc
      _ ≤ S/(K/2) := div_le_div_of_nonneg_left hS (by positivity) ht
      _ ≤ (2/K)/(K/2) := div_le_div_of_nonneg_right hE (by positivity)
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

private theorem curvature_sqrt_ratio_split {S K t : ℝ} (hS : 0 ≤ S) (hK : 0 < K)
    (hE : S ≤ 2/K) (ht : K/2 ≤ t) :
    Real.sqrt S/Real.sqrt t ≤ 2/K := by
  rw [← Real.sqrt_div hS]
  exact curvature_sqrt_ratio_le hS hK hE ht

/-- Each actual adjacent rank pair costs one inverse part width.
The finite constant is expressed in the two Fourier norms and the
first two derivative bounds of the aggregate weight. -/
theorem curvature_actual_adjacent_budget {p : Parameters} {b : Split p} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ p.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (m : ℝ) (c : Fin p.n → ℝ) (hc : f.Projected m c)
    (P : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P)
    (i j : ℤ) (hi : |i| ≤ (M : ℤ)) (hj : |j| ≤ (M : ℤ))
    (h h' : ℝ → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLip : ∀ x, |h' x| ≤ B) (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ C*y^2)
    (hDiff : ContDiff ℝ 2 (fun x => (h x : ℂ))) (hSupport : HasCompactSupport (fun x => (h x : ℂ)))
    (hDiff' : ContDiff ℝ 2 (fun x => (h' x : ℂ))) (hSupport' : HasCompactSupport (fun x => (h' x : ℂ))) :
    let K := ((min b.K b.g : ℕ) : ℝ)
    let A := curvatureAmbientAggregate hm
    let F := curvatureAmbientFirst f hm
    let G := curvatureAmbientSecond f hm
    let E := 800*(∫ t, ‖𝓕 (fun x => (h x : ℂ)) t‖)+
      2*B+40*(∫ t, ‖𝓕 (fun x => (h' x : ℂ)) t‖)+4*C
    |(𝔼 o : ChainOrders b, F o i*G o i j*h (score c (A o (i+j))/P))-
      (𝔼 o : ChainOrders b, F o i*G o (i-1) j*h (score c (A o (i+j-1))/P))| ≤ E/K := by
  intro K A F G E
  let e (x : Fin p.n) := c x/P
  have hScore (X : Row p.n) : score e X = score c X/P := by
    simp only [score,e,div_eq_mul_inv,← sum_mul]
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.K : ℤ)+j).toNat
  let a := ((b.g : ℤ)-i).toNat
  let b' := ((b.g : ℤ)-j).toNat
  let S (U : Row b.m) (W : Row b.N) := score e (rankPairRow b hm (U,W))
  let L (U : Row b.m) (W : Row b.N) := curvatureTrialMeanProfile f i (rankPairRow b hm (U,W))
  let R (U : Row b.m) (W : Row b.N) := curvatureTrialMeanProfile f j (rankPairRow b hm (U,W))
  let cI (x : Fin b.m) := e (rankPairInside b hm x)
  let cO (x : Fin b.N) := e (rankPairOutside b hm x)
  let SI := (∑ x,(cI x)^2)/(b.m : ℝ)
  let SO := (∑ y,(cO y)^2)/(b.N : ℝ)
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  have hke : (k : ℤ) = (b.K : ℤ)+i := Int.toNat_of_nonneg (by omega)
  have hle : (l : ℤ) = (b.K : ℤ)+j := Int.toNat_of_nonneg (by omega)
  have hae : (a : ℤ) = (b.g : ℤ)-i := Int.toNat_of_nonneg (by omega)
  have hbe : (b' : ℤ) = (b.g : ℤ)-j := Int.toNat_of_nonneg (by omega)
  have hk : 0 < k := by omega
  have hl : 0 < l := by omega
  have hI : k+l ≤ b.m := by omega
  have hO : a+b' < b.N := by omega
  have hRoom : 2*l+(k-1) ≤ b.m := by omega
  have hHalf : 2*(k-1) ≤ b.m := by omega
  have hsize : (k : ℝ)+l ≤ (4/5 : ℝ)*b.m := by
    have h₀ : 5*(k+l) ≤ 4*b.m := by omega
    have h₁ : (5 : ℝ)*((k : ℝ)+l) ≤ 4*b.m := by exact_mod_cast h₀
    linarith
  have hcomp₁ : (k : ℝ) ≤ 6*l := by exact_mod_cast (show k ≤ 6*l by omega)
  have hcomp₂ : (l : ℝ) ≤ 6*k := by exact_mod_cast (show l ≤ 6*k by omega)
  obtain ⟨hcentI,hcentO,_,_,hRaw⟩ := curvature_actual_score_budget f hf hm
    (by omega) (by omega) (by omega) (by omega) m c hc
  have hCI : ∑ x,cI x = 0 := by simp only [cI,e,div_eq_mul_inv,← sum_mul,hcentI,zero_mul]
  have hCO : ∑ x,cO x = 0 := by simp only [cO,e,div_eq_mul_inv,← sum_mul,hcentO,zero_mul]
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < min b.K b.g by omega)
  have hSI : 0 ≤ SI := by dsimp only [SI]; positivity
  have hSO : 0 ≤ SO := by dsimp only [SO]; positivity
  have hp₂ : ((M : ℝ)/P)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hP).mpr hMP)
  have hNorm : SI+SO ≤ 2/K := by
    have h (n : ℕ) (d : Fin n → ℝ) :
        (∑ x,(d x/P)^2)/(n : ℝ) = ((∑ x,(d x)^2)/(n : ℝ))/P^2 := by
      simp only [div_pow]
      simp only [div_eq_mul_inv,← sum_mul]
      ring
    dsimp only [SI,SO,cI,cO,e]
    rw [h,h,← add_div]
    refine (div_le_div_of_nonneg_right hRaw (sq_nonneg _)).trans ?_
    rw [show 2*(M : ℝ)^2/K/P^2 = (2/K)*((M : ℝ)/P)^2 by ring]
    exact mul_le_of_le_one_right (by positivity) hp₂
  have hS : SI ≤ 2/K := (le_add_of_nonneg_right hSO).trans hNorm
  have hT : SO ≤ 2/K := (le_add_of_nonneg_left hSI).trans hNorm
  have hkm : K/2 ≤ k := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ k*2 by omega)
  have hlm : K/2 ≤ l := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ l*2 by omega)
  have hO' : K/2 ≤ (b.N-(a+b') : ℕ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ (b.N-(a+b'))*2 by omega)
  have hSum : K ≤ (k : ℝ)+l := by linarith only [hkm,hlm]
  let I₀ := ∫ t, ‖𝓕 (fun x => (h x : ℂ)) t‖
  let I₁ := ∫ t, ‖𝓕 (fun x => (h' x : ℂ)) t‖
  have h₀ : 0 ≤ I₀ := integral_nonneg fun _ => norm_nonneg _
  have h₁ : 0 ≤ I₁ := integral_nonneg fun _ => norm_nonneg _
  have hEval := curvature_actual_adjacent_evaluation f hm hKM hgM hKi hgi i j hi hj e h
  dsimp only at hEval
  simp only [← hScore]
  rw [hEval.1,hEval.2]
  have HH := curvature_adjacent_marked_estimate hk hl hI hO hsize hcomp₁ hcomp₂ hRoom hHalf
    cI cO hCI hCO L R S S (fun _ _ => curvature_trial_mean_profile_abs f hf _ _) (fun _ _ =>
      curvature_trial_mean_profile_abs f hf _ _) h h' B C hB hC hLip hTaylor hDiff hSupport hDiff' hSupport'
  refine HH.trans ?_
  have t₀ : B*Real.sqrt (SO/(b.N-(a+b') : ℕ)) ≤ B*(2/K) :=
    mul_le_mul_of_nonneg_left (curvature_sqrt_ratio_le hSO hK hT hO') hB
  have t₁ : 4*Real.sqrt SI/Real.sqrt l ≤ 4*(2/K) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (curvature_sqrt_ratio_split hSI hK hS hlm) (by norm_num)
  have t₂ := curvature_sqrt_ratio_le hSI hK hS hkm
  have t₃ := mul_le_mul_of_nonneg_left hNorm (by positivity : 0 ≤ 2*C)
  have t₄ : (800/((k : ℝ)+l))*I₀ ≤ (800/K)*I₀ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hK hSum) h₀
  calc
    _ ≤ (800/K)*I₀+(B*(2/K)+4*(4*(2/K)+2/K)*I₁+2*C*(2/K)) :=
      add_le_add t₄ (add_le_add (add_le_add t₀ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) (by norm_num)) h₁))
        (show 2*C*(SO+SI) ≤ _ from by rw [add_comm SO SI]; exact t₃))
    _ = _ := by dsimp only [E,I₀,I₁]; ring

end WindowTree
