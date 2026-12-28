module

public import Joined.Tree.CurvatureActualAggregateWeight
public import Joined.Tree.CurvatureActualResizeLaw
public import Joined.Tree.CurvaturePrivateSmoothMove
public import Joined.Tree.CurvatureRankFourier

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

private theorem curvature_actual_resize_mass {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    {k l k' l' : ℕ} (hk : k ≤ b.m) (hl : l ≤ b.N) (hk' : k' ≤ b.m) (hl' : l' ≤ b.N)
    (F : (Row b.m × Row b.N) → (Row b.m × Row b.N) → ℝ) :
    let Ω := Row b.m × Row b.N
    let w (pq : (Ω × Ω) × (Ω × Ω)) :=
      rankDisjointMass b.K b.g b.K b.g pq.1.1 pq.1.2 *
        rankResizeMass b.K b.g k l pq.1.1 pq.2.1 *
        rankResizeMass b.K b.g k' l' pq.1.2 pq.2.2
    (∑ pq : (Ω × Ω) × (Ω × Ω), w pq*F pq.2.1 pq.2.2) =
      𝔼 o ∈ centralDisjointOrders b, F (orderedPrefix o.1.1 k,orderedPrefix o.1.2 l)
        (orderedPrefix o.2.1 k',orderedPrefix o.2.2 l') := by
  intro Ω w
  rw [curvature_central_pair_actual_resize hm hI hO hk hl hk' hl' (fun A B X Y => F (A,B) (X,Y))]
  rw [← rank_disjoint_mass_sum b.K b.g b.K b.g (fun p q =>
      disjointPrefixResize b.K b.g k l (fun A B =>
        disjointPrefixResize b.K b.g k' l' (fun X Y => F (A,B) (X,Y)) q.1 q.2) p.1 p.2)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [← rank_resize_mass_sum b.K b.g k l p.1
    (fun q => disjointPrefixResize b.K b.g k' l' (fun X Y => F q (X,Y)) p.2.1 p.2.2),
    mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [← rank_resize_mass_sum b.K b.g k' l' p.2 (F q)]
  simp only [mul_sum]
  refine sum_congr rfl fun (t : Ω) _ => ?_
  dsimp only [w]
  ring

/-- The first single sum's rankwise replacement. First compare the
true disjoint rank law with the two private completions, then move
the first score back to its central row in that law. -/
theorem curvature_actual_single_trial_term :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
      (P : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P)
      (F : Row a.n → ℝ) (hF : ∀ X, |F X| ≤ 1)
      (i : ℤ) (hi : |i| ≤ (M : ℤ)) (h : ℝ → ℝ)
      (hd : ContDiff ℝ 4 (fun x => (h x : ℂ))) (hs : HasCompactSupport (fun x => (h x : ℂ))),
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let Z (U : Row b.m) (V : Row b.N) := score c (rankPairRow b hm (U,V))/P
    let v (o : ChainOrders b) (j : ℤ) := score c ((chainOfOrders o).row j)/P
    let hC : ℝ → ℂ := fun x => h x
    |(disjointRankMean k l b.K b.g (fun U V X Y => F (rankPairRow b hm (U,V))*h (Z U V+Z X Y)))-
      (𝔼 o ∈ centralDisjointOrders b, F ((chainOfOrders o.1).row i)*h (v o.1 0+v o.2 0))| ≤
        C*(M : ℝ)/(min b.K b.g : ℕ)*(∫ t, (1+t^2)*‖𝓕 hC t‖) := by
  obtain ⟨K₀,C,hC,H⟩ := curvature_private_rank_fourier
  let D := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
  let E := 4*(16*(1+(2*Real.pi)^2)+2*D)
  have hD : 0 ≤ D := tsum_nonneg fun _ => by positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨K₀,C+E,by positivity,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' m c hc P hP hMP F hF i hi h hd hs k l Z v hC'
  let K := ((min b.K b.g : ℕ) : ℝ)
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < min b.K b.g by omega)
  have hi' := abs_le.mp hi
  have hk : k ≤ b.m := by dsimp only [k]; omega
  have hl : l ≤ b.N := by dsimp only [l]; omega
  have hI : b.K+b.K ≤ b.m := by omega
  have hO : b.g+b.g ≤ b.N := by omega
  have hv (o : ChainOrders b) (j : ℤ) :
      v o j = Z (orderedPrefix o.1 ((b.K : ℤ)+j).toNat) (orderedPrefix o.2 ((b.g : ℤ)-j).toNat) := by
    simp only [v,Z,chain_row_as_rank_pair hm]
  let A := disjointRankMean k l b.K b.g (fun U V X Y => F (rankPairRow b hm (U,V))*h (Z U V+Z X Y))
  let B := 𝔼 o ∈ centralDisjointOrders b, F ((chainOfOrders o.1).row i)*h (v o.1 i+v o.2 0)
  let R := 𝔼 o ∈ centralDisjointOrders b, F ((chainOfOrders o.1).row i)*h (v o.1 0+v o.2 0)
  have h₁ := H hKM hgM hKi hgi hK₀' i 0 hi (by simp) (fun p => F (rankPairRow b hm p)) (fun _ => 1)
    (fun p => Z p.1 p.2) (fun p => Z p.1 p.2) (fun p => hF _) (fun _ => by norm_num)
    hC' (hd.of_le (by norm_num)) hs
  have hBridge : |B-A| ≤ C*(M : ℝ)/K*(∫ t, ‖𝓕 hC' t‖) := by
    have h₁' := h₁
    dsimp only [hC'] at h₁'
    simp only [mul_one,Int.add_zero,Int.sub_zero,Int.toNat_natCast,← Complex.ofReal_mul,
      ← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₁'
    have H₁ := curvature_actual_resize_mass hm hI hO hk hl (by omega : b.K ≤ b.m) (by omega : b.g ≤ b.N)
      (fun p q => F (rankPairRow b hm p)*h (Z p.1 p.2+Z q.1 q.2))
    have H₂ := rank_disjoint_mass_sum k l b.K b.g
      (fun p q => F (rankPairRow b hm p)*h (Z p.1 p.2+Z q.1 q.2))
    dsimp only at H₁
    simp only [mul_assoc,k,l] at h₁' H₁ H₂
    rw [H₁,H₂] at h₁'
    simpa only [A,B,hv,Int.add_zero,Int.sub_zero,Int.toNat_natCast,chain_row_as_rank_pair hm] using h₁'
  let W := ∫ t, (1+t^2)*‖𝓕 hC' t‖
  have hW : 0 ≤ W := integral_nonneg fun _ => by positivity
  have hW' : (∫ t, ‖𝓕 hC' t‖) ≤ W := by
    unfold W
    rw [(curvature_quadratic_fourier hC' hd hs).2]
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (4*Real.pi^2)⁻¹*(∫ t, ‖𝓕 (iteratedDeriv 2 hC') t‖))
  have h₂ := curvature_private_smooth_move f hf hm hKM hgM hKi hgi m c hc P hP hMP F hF i hi hC' hd hs
  dsimp only at h₂
  have h₂' : |B-R| ≤ (E*i.natAbs/K)*W := by
    have hEq : (𝔼 o ∈ centralDisjointOrders b, (F ((chainOfOrders o.1).row i) : ℂ)*
        (hC' (v o.1 i+v o.2 0)-hC' (v o.1 0+v o.2 0))) = ((B-R : ℝ) : ℂ) := by
      simp only [B,R,hC',expect_eq_sum_div_card,← Complex.ofReal_sub,← Complex.ofReal_mul,
        ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,mul_sub,sum_sub_distrib,sub_div]
    rw [hEq,Complex.norm_real,Real.norm_eq_abs] at h₂
    exact h₂
  have hiM : (i.natAbs : ℝ) ≤ M := by exact_mod_cast (show i.natAbs ≤ M by omega)
  change |A-R| ≤ (C+E)*(M : ℝ)/K*W
  have h₁'' : |A-B| ≤ C*(M : ℝ)/K*W := by
    rw [abs_sub_comm]
    exact hBridge.trans (mul_le_mul_of_nonneg_left hW' (by positivity))
  refine (abs_sub_le A B R).trans ((add_le_add h₁'' h₂').trans ?_)
  calc
    _ ≤ (C*(M : ℝ)/K)*W+(E*(M : ℝ)/K)*W :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hiM hE) hK.le) hW)
    _ = _ := by ring

end WindowTree
