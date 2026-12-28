module

public import Joined.Tree.CurvatureActualProductData
public import Joined.Tree.CurvatureInverseWeights
public import Joined.Tree.CurvatureProductGaussianCoordinates
public import Joined.Tree.CurvatureUnionJensen

@[expose] public section

open Finset Window WindowRanks MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace WindowTree

/-- The three Gaussian comparisons on the private central rows and
their actual disjoint union. -/
theorem curvature_actual_gaussian_tests (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {p : Parameters} {b : Split p} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ p.n)
      (hK : 2 ≤ b.K) (hG : 2 ≤ b.g) (hI : 2*b.K+1 ≤ b.m) (hO : 2*b.g+1 ≤ b.N)
      (m : ℝ) (c : Fin p.n → ℝ) (hc : f.Projected m c)
      (P κ ρ a : ℝ), 0 < P → M ≤ P → 1 ≤ κ → κ ≤ b.K → κ ≤ b.g → 0 ≤ ρ → a ∈ Set.Icc 0 1 →
      0 < (p.r : ℝ) → b.a ≤ 2/p.r → b.e ≤ 2/p.r →
      |(b.K : ℝ)/((b.m : ℝ)-b.K)-a| ≤ ρ → |(b.g : ℝ)/((b.N : ℝ)-b.g)-a| ≤ ρ →
    let cI (x : Fin b.m) := c (rankPairInside b hm x)/P
    let cO (x : Fin b.N) := c (rankPairOutside b hm x)/P
    let z (X : Row b.m) (Y : Row b.N) := score cI X+score cO Y
    let v₀ := (𝔼 X ∈ slice b.m b.K, (score cI X)^2)+(𝔼 Y ∈ slice b.N b.g, (score cO Y)^2)
    let v := v₀.toNNReal
    let u := ((1+a)/2).toNNReal*v
    let e := curvatureNormalError κ (M/P) ((∑ j, |c j|^3)/((p.r : ℝ)*P^3)) ρ
    ∀ (g g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ) (D : ℝ), 0 ≤ D →
    let h := curvatureAggregateWeight u g
    (∀ x, HasDerivAt g (g₁ x) x ∧ HasDerivAt g₁ (g₂ x) x ∧ HasDerivAt g₂ (g₃ x) x) →
    (∀ x, HasDerivAt h (h₁ x) x ∧ HasDerivAt h₁ (h₂ x) x ∧ HasDerivAt h₂ (h₃ x) x) →
    (∀ x, |g₁ x| ≤ A*(1+|x|) ∧ |g₂ x| ≤ A ∧ |g₃ x| ≤ A) →
    (∀ x, |h₁ x| ≤ A*(1+|x|) ∧ |h₂ x| ≤ A ∧ |h₃ x| ≤ A) →
    (∀ x, ‖g x‖ ≤ D*(1+x^2)) → (∀ x, |h x| ≤ D*(1+|x|)^2) →
    let U (o : ChainOrders b) := orderedPrefix o.1 b.K
    let V (o : ChainOrders b) := orderedPrefix o.2 b.g
    let J := curvatureActualHalfUnion (K := b.K) (g := b.g) (fun X Y => g (z X Y))
    let F (X : Row b.m) (Y : Row b.N) :=
      Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => g (z X' Y')))
    let G (X : Row b.m) (Y : Row b.N) :=
      Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => J (X∪X') (Y∪Y')))
    (f.average (fun o _ => (F (U o) (V o)-gaussianCurvatureAverage v (-a) g (z (U o) (V o)))^2) ≤ C*e) ∧
    (centralPairMean f (fun o _ _ => (J (U o.1∪U o.2) (V o.1∪V o.2)-h (z (U o.1) (V o.1)+z (U o.2) (V o.2)))^2)
      ≤ C*e) ∧
    (f.average (fun o _ => (G (U o) (V o)-2*gaussianCurvatureAverage v ((1-a)/2) g (z (U o) (V o)))^2) ≤ C*e) := by
  obtain ⟨C,hC,H⟩ := curvature_disjoint_coord_comparison A hA
  obtain ⟨B,hB,JH⟩ := curvature_half_coord_comparison A hA
  refine ⟨2*(C+B+1),by positivity,?_⟩
  intro p b M L f hf hm hK hG hI hO m c hc P κ ρ a hP hMP hκ hκK hκG hρ ha hr hal hel hO₁ hO₂
    cI cO z v₀ v u e g g₁ g₂ g₃ h₁ h₂ h₃ D hD h hg hh hGb hHb hGrow hHg U V J F G
  let n : Fin 2 → ℕ := Fin.cons b.m (fun _ => b.N)
  let k : Fin 2 → ℕ := Fin.cons b.K (fun _ => b.g)
  let w : (i : Fin 2) → Fin (n i) → ℝ := Fin.cons cI (fun _ => cO)
  let τ := (∑ j, |c j|^3)/((p.r : ℝ)*P^3)
  let η := (M : ℝ)/P
  have hη : η ∈ Set.Icc 0 1 := ⟨by dsimp [η]; positivity,(div_le_one hP).mpr hMP⟩
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hE : 0 ≤ e := by
    have η₀ := hη.1
    change 0 ≤ curvatureNormalError κ η τ ρ
    unfold curvatureNormalError
    positivity
  have hk (i : Fin 2) : 0 < k i := by
    fin_cases i
    · exact (by omega : 0 < b.K)
    · exact (by omega : 0 < b.g)
  have hn (i : Fin 2) : 2*k i+1 ≤ n i := by fin_cases i; exact hI; exact hO
  have hκk (i : Fin 2) : κ ≤ k i := by fin_cases i; exact hκK; exact hκG
  have hOdds (i : Fin 2) : |(k i : ℝ)/((n i : ℝ)-k i)-a| ≤ ρ := by fin_cases i; exact hO₁; exact hO₂
  obtain ⟨hc',hCoef,hCub,hVar,_,_⟩ := curvature_actual_product_data f hf hm hK hG hI hO m c hc P hP hr hal hel
  have hv₀ : 0 ≤ v₀ := add_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  have hv : (v : ℝ) = v₀ := Real.coe_toNNReal _ hv₀
  have hsum : (∑ i, (𝔼 X ∈ slice (n i) (k i), (score (w i) X)^2)) = v₀ := Fin.sum_univ_two _
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).1.continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun y => (hh y).1.continuousAt
  have hGrow' (x : ℝ) : |g x| ≤ D*(1+|x|)^2 := by
    rw [← Real.norm_eq_abs]
    exact (hGrow x).trans (mul_le_mul_of_nonneg_left (by rw [add_sq,sq_abs]; nlinarith only [abs_nonneg x]) hD)
  have hD₁ := H g g₁ g₂ g₃ D hD hg hGb hGrow' n k hk hn w hc' κ η τ ρ a 0 hκ hκk hη hτ hρ ha
    (by constructor <;> norm_num) hCoef hCub hVar hOdds
  dsimp only at hD₁
  simp only [hsum,zero_mul,zero_add,zero_sub] at hD₁
  have hAvg (y : ℝ) : gaussianMean (Real.sqrt ((1-a^2)*v₀)) (fun t => g (-a*y+t)) =
      gaussianCurvatureAverage v (-a) g y := by
    unfold gaussianCurvatureAverage
    have hgY : Continuous (fun t : ℝ => g (-a*y+t)) := hgc.comp (by fun_prop)
    rw [WindowCompare.gaussian_integral_scaled _ hgY]
    have hq : 0 ≤ 1-a^2 := sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2)
    simp only [gaussianMean,neg_sq,NNReal.coe_mul,Real.coe_toNNReal _ hq,hv]
  simp only [hAvg] at hD₁
  have hF : f.average (fun o _ => (F (U o) (V o)-gaussianCurvatureAverage v (-a) g (z (U o) (V o)))^2) ≤ C*e := by
    rw [curvature_private_central_coordinates f hf hm (by omega) (by omega)
      (fun X Y => (F X Y-gaussianCurvatureAverage v (-a) g (z X Y))^2)]
    exact hD₁
  have hHU := JH g g₁ g₂ g₃ D hD hg hGb hGrow' n k hk hn w hc' κ η τ ρ a hκ hκk hη hτ hρ ha
    hCoef hCub hVar hOdds
  dsimp only at hHU
  simp only [hsum] at hHU
  have hAgg (y : ℝ) :
      2*gaussianMean (Real.sqrt (((1+a)/2)*v₀)) (fun t => g (y/2+t)) = h y := by
    have hu : (u : ℝ) = ((1+a)/2)*v₀ := by
      simp only [u,NNReal.coe_mul,Real.coe_toNNReal _ (by linarith only [ha.1] : 0 ≤ (1+a)/2),hv]
    dsimp only [h,curvatureAggregateWeight,Nat.cast_ofNat]
    have hgY : Continuous (fun t : ℝ => g (y/2+t)) := hgc.comp (by fun_prop)
    rw [WindowCompare.gaussian_integral_scaled u hgY,hu]
    rfl
  simp only [hAgg,two_mul] at hHU
  have hHalf : (𝔼 X ∈ slice b.m (b.K+b.K), 𝔼 Y ∈ slice b.N (b.g+b.g),
      (J X Y-h (z X Y))^2) ≤ B*e := by
    change (𝔼 X ∈ slice (n 0) (k 0+k 0), 𝔼 Y ∈ slice (n 1) (k 1+k 1), _) ≤ _
    exact hHU
  have huLaw : centralPairMean f (fun o _ _ =>
      (J (U o.1∪U o.2) (V o.1∪V o.2)-h (z (U o.1) (V o.1)+z (U o.2) (V o.2)))^2) ≤ B*e := by
    have he (o : ChainOrders b × ChainOrders b) (ho : o ∈ centralDisjointOrders b) :
        z (U o.1∪U o.2) (V o.1∪V o.2) = z (U o.1) (V o.1)+z (U o.2) (V o.2) := by
      have he (q : ChainOrders b) : (chainOfOrders q).row 0 = rankPairRow b hm (U q,V q) := by
        simpa [U,V] using chain_row_as_rank_pair hm q 0
      have hd := (mem_filter.mp ho).2
      rw [he o.1,he o.2,rankPairRow_disjoint_iff b hm] at hd
      dsimp only [z,score]
      rw [sum_union hd.1,sum_union hd.2]
      ring
    have hEq : centralPairMean f (fun o _ _ =>
        (J (U o.1∪U o.2) (V o.1∪V o.2)-h (z (U o.1) (V o.1)+z (U o.2) (V o.2)))^2) =
        centralPairMean f (fun o _ _ =>
          (J (U o.1∪U o.2) (V o.1∪V o.2)-h (z (U o.1∪U o.2) (V o.1∪V o.2)))^2) := by
      unfold centralPairMean Last.Lev.realExpect
      exact expect_congr rfl fun o ho => by dsimp only; rw [he o ho]
    rw [hEq,curvature_pair_union_coordinates f hf hm (by omega) (by omega) (fun X Y => (J X Y-h (z X Y))^2)]
    exact hHalf
  let H' (X : Row b.m) (Y : Row b.N) :=
    Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
      Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => h (z (X∪X') (Y∪Y'))))
  let H₀ (X : Row b.m) (Y : Row b.N) :=
    Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
      Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => h (z X Y+z X' Y')))
  have hH₀ (o : ChainOrders b) : H' (U o) (V o) = H₀ (U o) (V o) := by
    unfold H' H₀ Last.Lev.realExpect
    refine expect_congr rfl fun X hX => expect_congr rfl fun Y hY => ?_
    have hX' : Disjoint (U o) X := disjoint_compl_right.mono_right (mem_powersetCard.mp hX).1
    have hY' : Disjoint (V o) Y := disjoint_compl_right.mono_right (mem_powersetCard.mp hY).1
    dsimp only [z,score]
    rw [sum_union hX',sum_union hY']
    congr 1
    ring
  have hJens := (curvature_union_jensen f hf hm (by omega) (by omega) J (fun X Y => h (z X Y))).trans hHalf
  change f.average (fun o _ => (G (U o) (V o)-H' (U o) (V o))^2) ≤ B*e at hJens
  simp only [hH₀] at hJens
  have hD₂ := H h h₁ h₂ h₃ D hD hh hHb hHg n k hk hn w hc' κ η τ ρ a 1 hκ hκk hη hτ hρ ha
    (by constructor <;> norm_num) hCoef hCub hVar hOdds
  dsimp only at hD₂
  simp only [hsum,one_mul] at hD₂
  have hTarget (y : ℝ) : gaussianMean (Real.sqrt ((1-a^2)*v₀)) (fun t => h ((1-a)*y+t)) =
      2*gaussianCurvatureAverage v ((1-a)/2) g y := by
    have hq : 0 ≤ 1-a^2 := sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2)
    have he : (((1-a^2).toNNReal*v : ℝ≥0) : ℝ) = (1-a^2)*v₀ := by
      simp only [NNReal.coe_mul,Real.coe_toNNReal _ hq,hv]
    rw [← he]
    exact curvature_gaussian_aggregate_uncut_reference v a y ha.1 ha.2 g hgc D hGrow hhc
  simp only [hTarget] at hD₂
  let E (X : Row b.m) (Y : Row b.N) := 2*gaussianCurvatureAverage v ((1-a)/2) g (z X Y)
  have hH : f.average (fun o _ => (H₀ (U o) (V o)-E (U o) (V o))^2) ≤ C*e := by
    rw [curvature_private_central_coordinates f hf hm (by omega) (by omega) (fun X Y => (H₀ X Y-E X Y)^2)]
    exact hD₂
  have hG' : f.average (fun o _ => (G (U o) (V o)-E (U o) (V o))^2) ≤ 2*(B*e)+2*(C*e) := by
    have hPt (o : ChainOrders b) :
        (G (U o) (V o)-E (U o) (V o))^2 ≤
          2*(G (U o) (V o)-H₀ (U o) (V o))^2+2*(H₀ (U o) (V o)-E (U o) (V o))^2 := by
      nlinarith only [sq_nonneg (G (U o) (V o)-H₀ (U o) (V o)-(H₀ (U o) (V o)-E (U o) (V o)))]
    have hle (A B : ChainOrders b → Fin f.count → ℝ) (he : ∀ o t, A o t ≤ B o t) : f.average A ≤ f.average B := by
      unfold PrivateRankTests.average Window.expectation
      exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (he o t) (hf.1 t)) (by positivity)
    have hadd (A B : ChainOrders b → Fin f.count → ℝ) :
        f.average (fun o t => A o t+B o t) = f.average A+f.average B := by
      unfold PrivateRankTests.average Window.expectation
      simp only [mul_add,sum_add_distrib,add_div]
    have hmul (s : ℝ) (A : ChainOrders b → Fin f.count → ℝ) :
        f.average (fun o t => s*A o t) = s*f.average A := by
      unfold PrivateRankTests.average Window.expectation
      simp only [mul_left_comm (f.weight _) s,← mul_sum,mul_div_assoc]
    refine (hle _ _ (fun o _ => hPt o)).trans ?_
    rw [hadd,hmul,hmul]
    exact add_le_add (mul_le_mul_of_nonneg_left hJens (by norm_num)) (mul_le_mul_of_nonneg_left hH (by norm_num))
  have hC' : C ≤ 2*(C+B+1) := by linarith only [hC,hB]
  have hB' : B ≤ 2*(C+B+1) := by linarith only [hC,hB]
  refine ⟨hF.trans (mul_le_mul_of_nonneg_right hC' hE),huLaw.trans (mul_le_mul_of_nonneg_right hB' hE),?_⟩
  exact hG'.trans (by nlinarith only [hE])

end WindowTree
