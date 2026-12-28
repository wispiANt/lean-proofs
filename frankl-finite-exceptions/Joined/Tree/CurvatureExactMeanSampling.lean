module

public import Joined.Tree.CurvatureConditionalSampling
public import Joined.Tree.CurvatureExactMeanRaw

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 800000 in
theorem curvature_disjoint_partner_gaussian_shifted_exact
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, 2*k i ≤ n i) → ∀ (c : (i : Fin q) → Fin (n i) → ℝ) (U : (i : Fin q) → Row (n i)),
      (∀ i, Centered (c i)) → (∀ i, U i ∈ slice (n i) (k i)) → ∀ δ τ : ℝ, 0 ≤ τ →
      let H (i : Fin q) := (univ : Row (n i)) \ U i
      let m i := n i-k i
      let μ i := -(score (c i) (U i))/(m i : ℝ)
      let V i := ((k i : ℝ)*((m i : ℝ)-k i)/((m i : ℝ)*((m i : ℝ)-1))) *
        ((∑ j ∈ H i, (c i j)^2)-(m i : ℝ)*(μ i)^2)
      let S := Fintype.piFinset (fun i => (H i).powersetCard (k i))
      |expectation S (fun X => f (δ+∑ i, score (c i) (X i))) - gaussianMean τ (fun z => f ((δ+∑ i, (k i : ℝ)*μ i)+z))| ≤
        C*(∑ i, (8*(((min (k i) (m i-k i) : ℕ) : ℝ)/m i)*(∑ j ∈ H i, |c i j|^3)+V i/m i))+
          A*(|(∑ i, V i)-τ^2|/2) := by
  obtain ⟨C,hC,h⟩ := curvature_conditional_raw_parts_shifted_exact A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hk c U hc hU δ τ hτ H m μ V S
  have hcard (i : Fin q) : (H i).card = m i := by
    simp only [H,m,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp (hU i)).2]
  let e (i : Fin q) := ((H i).orderEmbOfFin (hcard i)).toEmbedding
  have he (i : Fin q) : univ.map (e i) = H i := map_orderEmbOfFin_univ ..
  let b (i : Fin q) (x : Fin (m i)) := c i (e i x)
  have hsum (i : Fin q) (g : Fin (n i) → ℝ) :
      (∑ x : Fin (m i), g (e i x)) = ∑ x ∈ H i, g x := by
    rw [← sum_map,he]
  have hμ (i : Fin q) : (∑ x, b i x)/(m i : ℝ) = μ i := by
    change (∑ x, c i (e i x))/(m i : ℝ) = -(score (c i) (U i))/(m i : ℝ)
    rw [hsum]
    have hcenter := sum_sdiff (subset_univ (U i)) (f := c i)
    have hn : (∑ x ∈ H i, c i x) = -score (c i) (U i) := by
      have ht : (∑ x ∈ H i, c i x)+score (c i) (U i) = 0 := hcenter.trans (hc i)
      linarith only [ht]
    rw [hn]
  have h2 (i : Fin q) : (∑ j, (b i j)^2) = ∑ j ∈ H i, (c i j)^2 :=
    hsum i (fun x => (c i x)^2)
  have h3 (i : Fin q) : (∑ j, |b i j|^3) = ∑ j ∈ H i, |c i j|^3 := hsum i (fun x => |c i x|^3)
  have hk' (i : Fin q) : k i ≤ m i := by have := hk i; dsimp only [m]; omega
  have hh := h f f₁ f₂ f₃ hderiv hbounds hgrowth q m k hk' b δ τ hτ
  dsimp only at hh
  simp only [hμ,h2,h3] at hh
  have hscore : (fun X : (i : Fin q) → Row (m i) => f (δ+∑ i, score (b i) (X i))) =
      fun X => f (δ+∑ i, score (c i) ((X i).map (e i))) := by
    funext X
    apply congrArg (fun u => f (δ+u))
    exact sum_congr rfl fun i _ => by simp only [score,sum_map,b]
  have hrelabel := conditional_product_relabel m k (fun i => Fin (n i)) e
    (fun X => f (δ+∑ i, score (c i) (X i)))
  rw [hscore,hrelabel] at hh
  simp only [he] at hh
  simpa only [V,S] using hh


set_option maxHeartbeats 700000 in
theorem curvature_half_union_gaussian_exact (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (k : Fin q → ℕ)
      (c : (i : Fin q) → Fin (2*k i) → ℝ) (τ : ℝ), 0 ≤ τ →
      let μ i := (∑ j, c i j)/(2*k i : ℕ)
      let V i := ((k i : ℝ)*(((2*k i : ℕ) : ℝ)-k i)/
        (((2*k i : ℕ) : ℝ)*(((2*k i : ℕ) : ℝ)-1))) *
          ((∑ j, (c i j)^2)-((2*k i : ℕ) : ℝ)*(μ i)^2)
      let ν := (∑ i, ∑ j, c i j)/2
      let P := Fintype.piFinset (fun i => slice (2*k i) (k i))
      |expectation P (fun X => f (∑ i, score (c i) (X i)) + f (∑ i, score (c i) (X i)ᶜ)) -
        2*gaussianMean τ (fun z => f (ν+z))| ≤
        C*(∑ i, (8*(((min (k i) (2*k i-k i) : ℕ) : ℝ)/(2*k i : ℕ))*(∑ j, |c i j|^3)+
          V i/(2*k i : ℕ))) + A*|(∑ i, V i)-τ^2| := by
  obtain ⟨C,hC,h⟩ := curvature_conditional_raw_parts_shifted_exact A hA
  refine ⟨2*C,by positivity,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q k c τ hτ μ V ν P
  have hsize (i : Fin q) : k i ≤ 2*k i := by omega
  have hμ (i : Fin q) : (k i : ℝ)*μ i = (∑ j, c i j)/2 := by
    dsimp only [μ]
    by_cases hk : k i = 0
    · have hz : (∑ j, c i j) = 0 := sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim
      simp only [hz,hk,Nat.cast_zero,zero_mul,zero_div]
    · rw [Nat.cast_mul,Nat.cast_ofNat]
      field_simp [show (k i : ℝ) ≠ 0 by exact_mod_cast hk]
  have hν : (∑ i, (k i : ℝ)*μ i) = ν := by
    simp only [ν,hμ,sum_div]
  have hGaussian := h f f₁ f₂ f₃ hderiv hbounds hgrowth q (fun i => 2*k i) k hsize c 0 τ hτ
  dsimp only at hGaussian
  simp only [zero_add] at hGaussian
  change |expectation P (fun X => f (∑ i, score (c i) (X i))) -
      gaussianMean τ (fun z => f ((∑ i, (k i : ℝ)*μ i)+z))| ≤
      C*(∑ i, (8*(((min (k i) (2*k i-k i) : ℕ) : ℝ)/(2*k i : ℕ))*(∑ j, |c i j|^3)+
        V i/(2*k i : ℕ))) + A*(|(∑ i, V i)-τ^2|/2) at hGaussian
  rw [hν] at hGaussian
  let F (X : (i : Fin q) → Row (2*k i)) := f (∑ i, score (c i) (X i))
  let comp (X : (i : Fin q) → Row (2*k i)) (i : Fin q) := (X i)ᶜ
  have hcomp (X : (i : Fin q) → Row (2*k i)) (hX : X ∈ P) : comp X ∈ P := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hX i)).2
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    simp only [comp,card_compl,Fintype.card_fin,hi]
    omega
  have hF : (𝔼 X ∈ P, F (comp X)) = 𝔼 X ∈ P, F X := by
    refine expect_nbij comp hcomp (fun _ _ => rfl) ?_ ?_
    · intro X _ Y _ he
      funext i
      have hi := congrFun he i
      exact compl_injective hi
    · intro X hX
      exact ⟨comp X,hcomp X hX,by funext i; exact compl_compl (X i)⟩
  have hsum :
      expectation P (fun X => F X+F (comp X)) = 2*expectation P F := by
    simp only [expectation,← expect_eq_sum_div_card,expect_add_distrib,hF,two_mul]
  change |expectation P (fun X => F X+F (comp X)) - 2*gaussianMean τ (fun z => f (ν+z))| ≤ _
  rw [hsum,← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left hGaussian (by norm_num)).trans_eq (by ring)


set_option maxHeartbeats 850000 in
theorem curvature_half_union_product_point_exact
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (n k : Fin q → ℕ)
      (c : (i : Fin q) → Fin (n i) → ℝ) (U : (i : Fin q) → Row (n i)),
      (∀ i, (U i).card = 2*k i) → ∀ τ : ℝ, 0 ≤ τ →
      let H := Fintype.piFinset (fun i => (U i).powersetCard (k i))
      let v (i : Fin q) := smean (U i) (k i)
        (fun X => (score (c i) X-score (c i) (U i)/2)^2)
      |expectation H (fun X => f (∑ i, score (c i) (X i)) + f (∑ i, score (c i) (U i \ X i))) -
        2*gaussianMean τ (fun z => f ((∑ i, score (c i) (U i))/2+z))| ≤
      C*(∑ i, (4*(∑ x ∈ U i, |c i x|^3)+v i/(2*k i : ℕ))) + A*|(∑ i, v i)-τ^2| := by
  obtain ⟨C,hC,h⟩ := curvature_half_union_gaussian_exact A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q n k c U hU τ hτ H v
  let e (i : Fin q) := ((U i).orderEmbOfFin (hU i)).toEmbedding
  have he (i : Fin q) : univ.map (e i) = U i := map_orderEmbOfFin_univ ..
  let b (i : Fin q) (x : Fin (2*k i)) := c i (e i x)
  have hsum (i : Fin q) (g : Fin (n i) → ℝ) : (∑ x, g (e i x)) = ∑ x ∈ U i, g x := by
    rw [← sum_map,he]
  have hmean (i : Fin q) : (k i : ℝ)*((∑ j ∈ U i, c i j)/(U i).card) = score (c i) (U i)/2 := by
    rw [hU i]
    by_cases hki : k i = 0
    · have hUi : U i = ∅ := card_eq_zero.mp (by simp [hU,hki])
      simp [hUi,hki,score]
    · unfold score
      push_cast
      field_simp [show (k i : ℝ) ≠ 0 by exact_mod_cast hki]
  have hv (i : Fin q) : ((k i : ℝ)*(((2*k i : ℕ) : ℝ)-k i)/
        (((2*k i : ℕ) : ℝ)*(((2*k i : ℕ) : ℝ)-1))) *
          ((∑ x, (b i x)^2)-((2*k i : ℕ) : ℝ)*((∑ x, b i x)/(2*k i : ℕ))^2) = v i := by
    have hki : k i ≤ (U i).card := by rw [hU]; omega
    have ht := (conditional_slice_score_moments (U i) (k i) hki (c i)).2
    rw [hmean i,hU i] at ht
    rw [show (∑ x, (b i x)^2) = ∑ x ∈ U i, (c i x)^2 from hsum i (fun x => (c i x)^2),
      show (∑ x, b i x) = ∑ x ∈ U i, c i x from hsum i (c i)]
    exact ht.symm
  have hscore (i : Fin q) (X : Row (2*k i)) : score (b i) X = score (c i) (X.map (e i)) := by
    simp only [score,sum_map,b]
  have hcomp (i : Fin q) (X : Row (2*k i)) : Xᶜ.map (e i) = U i \ X.map (e i) := by
    rw [← he i,← Finset.map_sdiff]
    rfl
  have hh := h f f₁ f₂ f₃ hderiv hbounds hgrowth q k b τ hτ
  dsimp only at hh
  have hs (i : Fin q) : (∑ j, b i j) = score (c i) (U i) := hsum i (c i)
  have hv' (i : Fin q) : ((k i : ℝ)*(((2*k i : ℕ) : ℝ)-k i)/
        (((2*k i : ℕ) : ℝ)*(((2*k i : ℕ) : ℝ)-1))) *
          ((∑ x, (b i x)^2)-((2*k i : ℕ) : ℝ)*(score (c i) (U i)/(2*k i : ℕ))^2) = v i := by
    rw [← hs]; exact hv i
  simp only [hs,hv',
    show ∀ i, (∑ j, |b i j|^3) = ∑ j ∈ U i, |c i j|^3 from fun i => hsum i (fun x => |c i x|^3)] at hh
  simp_rw [hscore,hcomp] at hh
  have hr := conditional_product_relabel (fun i => 2*k i) k (fun i => Fin (n i)) e
    (fun X => f (∑ i, score (c i) (X i)) + f (∑ i, score (c i) (U i \ X i)))
  simp only [he] at hr
  rw [hr] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hC.le) le_rfl)
  have hfrac : 8*(((min (k i) (2*k i-k i) : ℕ) : ℝ)/(2*k i : ℕ)) ≤ 4 := by
    rw [show 2*k i-k i = k i by omega,min_self]
    by_cases hki : k i = 0
    · norm_num [hki]
    · push_cast
      exact le_of_eq (by field_simp [show (k i : ℝ) ≠ 0 by exact_mod_cast hki] <;> norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_right hfrac (sum_nonneg fun _ _ => by positivity)) le_rfl

end WindowTree
