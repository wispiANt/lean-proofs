module

public import Joined.Tree.CurvatureActualBracket
public import Joined.Tree.CurvatureActualGaussianTests
public import Joined.Tree.CurvatureUncutWeights

@[expose] public section

open Finset Window WindowRanks MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal BoundedContinuousFunction

namespace WindowTree

set_option maxHeartbeats 1500000 in
/-- Pair the actual cutoff residual with the Gaussian curvature test
using the finite weighted errors and the exact conditional laws. -/
theorem curvature_actual_projected (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {p : Parameters} {b : Split p} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ p.n)
      (hM : 0 < M) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (hSize : b.K+b.g = p.d) (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (m : ℝ) (c : Fin p.n → ℝ) (hc : f.Projected m c) (P D ρ a γ : ℝ),
      0 < P → 320*M ≤ P → 0 ≤ D → 0 ≤ ρ → a ∈ Set.Icc 0 (1/2) →
      0 < γ → γ ≤ C₀ → 0 < (p.r : ℝ) → b.a ≤ 2/p.r → b.e ≤ 2/p.r →
      |(b.K : ℝ)/((b.m : ℝ)-b.K)-a| ≤ ρ → |(b.g : ℝ)/((b.N : ℝ)-b.g)-a| ≤ ρ →
      pairAggregateError f ≤ M*D →
      f.average (fun o t => ((f.cutoff o t : ℝ)-m-score c ((chainOfOrders o).row 0))^2) ≤ M*D →
      let κ := ((min b.K b.g : ℕ) : ℝ)
      let E := curvatureNormalError κ (M/P) ((∑ j, |c j|^3)/((p.r : ℝ)*P^3)) ρ
      |f.average (fun o t =>
        ((f.cutoff o t : ℝ)-m-score c ((chainOfOrders o).row 0))*
          curvaturePhi γ (score c ((chainOfOrders o).row 0)/P))| ≤
        C*((M : ℝ)^2/κ+M/P*(mergerGain f+D)+(M : ℝ)^2*D/P^2+Real.sqrt (M*D)*Real.sqrt E) := by
  obtain ⟨B,hB,HB⟩ := gaussian_curvature_uniform_smooth_inverse C₀ hC₀
  let A₀ := 6*C₀
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  let A := 2*A₀+2*(B 2+B 3)+1
  have hA : 0 < A := by dsimp only [A]; linarith only [hA₀,hB 2,hB 3]
  let B' (j : ℕ) := 24*A₀+2*B j+1
  have hB' (j : ℕ) : 0 ≤ B' j := by dsimp only [B']; linarith only [hA₀,hB j]
  obtain ⟨C,hC,H⟩ := curvature_actual_gaussian_tests A hA
  obtain ⟨K₀,W,hW,HW⟩ := curvature_uncut_weights B' hB' (8*A₀+1) (by positivity)
  let C' := (3+2*A₀)*W+3*Real.sqrt C+1
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨K₀,C',hC',?_⟩
  intro p b M L f hf hm hM hKM hgM hKi hgi hK₀ hSize hLo hHi m c hc P D ρ a γ hP hMP hD hρ ha hγ hγC
    hr hal hel hO₁ hO₂ hR hS κ E
  let cI (x : Fin b.m) := c (rankPairInside b hm x)/P
  let cO (x : Fin b.N) := c (rankPairOutside b hm x)/P
  let z (X : Row b.m) (Y : Row b.N) := score cI X+score cO Y
  let v₀ := (𝔼 X ∈ slice b.m b.K, (score cI X)^2)+(𝔼 Y ∈ slice b.N b.g, (score cO Y)^2)
  let v := v₀.toNNReal
  let u := ((1+a)/2).toNNReal*v
  let U (o : ChainOrders b) := orderedPrefix o.1 b.K
  let V (o : ChainOrders b) := orderedPrefix o.2 b.g
  let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
  let R (o : ChainOrders b × ChainOrders b) (s t : Fin f.count) :=
    (f.cutoff o.1 s : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o
  have hRoomI : 2*b.K ≤ b.m := by omega
  have hRoomO : 2*b.g ≤ b.N := by omega
  have hMP' : (M : ℝ) ≤ P := by linarith only [hMP,Nat.cast_nonneg (α := ℝ) M]
  have hη : 0 ≤ (M : ℝ)/P := by positivity
  have hη' : (M : ℝ)/P ≤ 1 := (div_le_one hP).mpr hMP'
  obtain ⟨_,_,_,_,_,hv₁,hz⟩ := curvature_actual_normal_data f hf hm (by omega) (by omega) hRoomI hRoomO m c hc P hP
  have hv₀ : 0 ≤ v₀ := add_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  have hv : (v : ℝ) = v₀ := Real.coe_toNNReal _ hv₀
  have hv' : (v : ℝ) ≤ 1 := hv.trans_le (hv₁.trans (pow_le_one₀ hη hη'))
  have hZ (o : ChainOrders b) : z (U o) (V o) = Z o/P := hz o
  have hZraw (o : ChainOrders b) : score cI (orderedPrefix o.1 b.K)+score cO (orderedPrefix o.2 b.g) = Z o/P := hZ o
  have hu : (u : ℝ) ≤ 1 := by
    simp only [u,NNReal.coe_mul,Real.coe_toNNReal _ (by linarith only [ha.1] : 0 ≤ (1+a)/2)]
    exact (mul_le_of_le_one_left v.coe_nonneg (by linarith only [ha.2])).trans hv'
  obtain ⟨g,g₁,gD,hg,hg₁,hgD,hEven,hMean,hgGrow,hgGrow₁,hgB,hInv⟩ := HB γ hγ hγC v a ha.1 ha.2
  have hAγ : 6*γ ≤ A₀ := by dsimp [A₀]; linarith only [hγC]
  have hG (x : ℝ) : ‖g x‖ ≤ A₀*(x^2+v) :=
    (hgGrow x).trans (mul_le_mul_of_nonneg_right hAγ (by positivity))
  have hG₁ (x : ℝ) : ‖g₁ x‖ ≤ A₀*‖x‖ :=
    (hgGrow₁ x).trans (mul_le_mul_of_nonneg_right hAγ (norm_nonneg _))
  obtain ⟨F,Hs,hF,hH,hdF,hdH,hIF,hIH,hCF,hCH,hG_H,hG₁',hB₂⟩ :=
    curvature_inverse_weights g g₁ gD v u hu hv' A₀ hA₀.le B hB hg hg₁ hgD hG hG₁ hgB
  let h := curvatureAggregateWeight u g
  change Hs 0 = h at hH
  have hGg (x : ℝ) : ‖g x‖ ≤ (8*A₀+1)*(1+x^2) := calc
    _ ≤ A₀*(1+x^2) := (hG x).trans (mul_le_mul_of_nonneg_left (by linarith only [hv']) hA₀.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hA₀]) (by positivity)
  have hGh (x : ℝ) : ‖h x‖ ≤ (8*A₀+1)*(x^2+1) := by
    rw [← hH]
    refine (hG_H x).trans ?_
    have h' := mul_le_mul_of_nonneg_left (show x^2+(u : ℝ)+v ≤ 2*(x^2+1) by
      nlinarith only [hu,hv',sq_nonneg x]) (show 0 ≤ 4*A₀ by positivity)
    exact h'.trans (by nlinarith only [sq_nonneg x])
  have hA₁ : 2*A₀ ≤ A := by dsimp only [A]; linarith only [hB 2,hB 3]
  have hA₂ : 2*B 2 ≤ A := by dsimp only [A]; linarith only [hA₀,hB 3]
  have hA₃ : 2*B 3 ≤ A := by dsimp only [A]; linarith only [hA₀,hB 2]
  have hBd (x : ℝ) :
      (|F 1 x| ≤ A*(1+|x|) ∧ |F 2 x| ≤ A ∧ |F 3 x| ≤ A) ∧
      (|Hs 1 x| ≤ A*(1+|x|) ∧ |Hs 2 x| ≤ A ∧ |Hs 3 x| ≤ A) := by
    simp only [← Real.norm_eq_abs]
    exact ⟨⟨(hG₁' x).1.trans (mul_le_mul_of_nonneg_right hA₁ (by positivity)),
      ((hB₂ 2 (by decide) x).1.trans (by linarith only [hB 2] : B 2 ≤ 2*B 2)).trans hA₂,
      ((hB₂ 3 (by decide) x).1.trans (by linarith only [hB 3] : B 3 ≤ 2*B 3)).trans hA₃⟩,
      ⟨(hG₁' x).2.trans (mul_le_mul_of_nonneg_right hA₁ (by positivity)),
      (hB₂ 2 (by decide) x).2.trans hA₂,(hB₂ 3 (by decide) x).2.trans hA₃⟩⟩
  have hK' : (1 : ℝ) ≤ κ := by dsimp [κ]; exact_mod_cast (show 1 ≤ min b.K b.g by omega)
  have hHd (x : ℝ) : HasDerivAt h (Hs 1 x) x := by rw [← hH]; exact hdH 0 x
  have hGau := H f hf hm (by omega) (by omega) (by omega) (by omega) m c hc P κ ρ a
    hP hMP' hK' (by dsimp [κ]; exact_mod_cast min_le_left b.K b.g)
    (by dsimp [κ]; exact_mod_cast min_le_right b.K b.g) hρ ⟨ha.1,by linarith only [ha.2]⟩ hr hal hel hO₁ hO₂
    g (F 1) (F 2) (F 3) (Hs 1) (Hs 2) (Hs 3) (8*A₀+1) (by positivity)
    (fun x => ⟨hF ▸ hdF 0 x,hdF 1 x,hdF 2 x⟩)
    (fun x => ⟨hHd x,hdH 1 x,hdH 2 x⟩)
    (fun x => (hBd x).1) (fun x => (hBd x).2) hGg
    (fun x => by rw [← Real.norm_eq_abs]; exact (hGh x).trans (mul_le_mul_of_nonneg_left
      (by rw [add_sq,sq_abs]; nlinarith only [abs_nonneg x]) (by positivity)))
  dsimp only at hGau
  let J := curvatureActualHalfUnion (K := b.K) (g := b.g) (fun X Y => g (z X Y))
  let G₁ (X : Row b.m) (Y : Row b.N) :=
    Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
      Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => g (z X' Y')))
  let G₂ (X : Row b.m) (Y : Row b.N) :=
    Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
      Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => J (X∪X') (Y∪Y')))
  have hGH : centralPairMean f (fun o _ _ =>
      (h (Z o.1/P+Z o.2/P)-J (U o.1∪U o.2) (V o.1∪V o.2))^2) ≤ C*E := by
    simp only [← hZ]
    have he (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
    simp only [he (h _)]
    exact hGau.2.1
  have hDerLocal (j : ℕ) (hj : j ≤ 6) (x : ℝ) (hx : x ∈ Set.Icc (-2) 2) :
      ‖iteratedDeriv j g x‖ ≤ B' j ∧ ‖iteratedDeriv j h x‖ ≤ B' j := by
    have hx' : |x| ≤ 2 := abs_le.mpr hx
    have hx₂ : x^2 ≤ 4 := by simpa only [sq_abs,show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rcases j with _ | (_ | j)
    · simp only [iteratedDeriv_zero]
      dsimp only [B']
      exact ⟨(hG x).trans ((mul_le_mul_of_nonneg_left
          (show x^2+(v : ℝ) ≤ 5 by linarith only [hx₂,hv']) hA₀.le).trans
          (by nlinarith only [hA₀,hB 0])),
        (show ‖h x‖ ≤ 4*A₀*(x^2+(u : ℝ)+v) from hH ▸ hG_H x).trans
          ((mul_le_mul_of_nonneg_left (show x^2+(u : ℝ)+v ≤ 6 by linarith only [hx₂,hu,hv'])
            (by positivity : 0 ≤ 4*A₀)).trans (by nlinarith only [hB 0]))⟩
    · rw [← hF,← hH,hIF,hIH]
      have hx₀ : ‖x‖ ≤ 2 := by simpa only [Real.norm_eq_abs] using hx'
      have hh := mul_le_mul_of_nonneg_left (show 1+‖x‖ ≤ 3 by linarith only [hx₀]) (show 0 ≤ 2*A₀ by positivity)
      exact ⟨(hG₁' x).1.trans (hh.trans (by dsimp [B']; nlinarith only [hA₀,hB 1])),
        (hG₁' x).2.trans (hh.trans (by dsimp [B']; nlinarith only [hA₀,hB 1]))⟩
    · rw [← hF,← hH,hIF,hIH]
      have hb := hB (j+2)
      exact ⟨(hB₂ _ (by omega) x).1.trans (by dsimp [B']; linarith only [hA₀,hb]),
        (hB₂ _ (by omega) x).2.trans (by dsimp [B']; linarith only [hA₀,hb])⟩
  let W₁ := W*((M : ℝ)^2/κ+M/P*(mergerGain f+D)+(M : ℝ)^2*D/P^2)
  let W₂ := W*((M : ℝ)^2/κ+(M : ℝ)^2*D/P^2)
  have hBase := HW f hf hm hM hKM hgM hKi hgi hK₀ hSize hLo hHi m c hc P D hP hMP hD hS hR
  have hWeight₁ := (hBase g (hF ▸ hCF 6) (fun x => by rw [← Real.norm_eq_abs,add_comm (x^2) 1]; exact hGg x)
    (fun j hj x hx => (hDerLocal j hj x hx).1)).1
  have hWeight₂ := (hBase h (hH ▸ hCH 6) (fun x => by rw [← Real.norm_eq_abs]; exact hGh x)
    (fun j hj x hx => (hDerLocal j hj x hx).2)).2
  have hUn : |centralPairMean f R| ≤ W₂ := by
    have h := (hBase (fun _ => 1) contDiff_const
      (fun x => by rw [abs_one]; nlinarith only [hA₀,sq_nonneg x,mul_nonneg hA₀.le (sq_nonneg x)])
      (fun j hj x hx => by
        cases j with
        | zero =>
          rw [iteratedDeriv_zero,norm_one]
          dsimp only [B']; linarith only [hA₀,hB 0]
        | succ j =>
          rw [iteratedDeriv_const,if_neg (Nat.succ_ne_zero _),norm_zero]
          exact hB' _)).2
    simpa only [mul_one] using h
  have hgZero : |g 0| ≤ A₀ := by
    rw [← Real.norm_eq_abs]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,mul_one] using
      (hG 0).trans (mul_le_mul_of_nonneg_left (show (0 : ℝ)^2+(v : ℝ) ≤ 1 from by simpa using hv') hA₀.le)
  have hWeight₂' : |centralPairMean f (fun o s t => R o s t*(h (Z o.1/P+Z o.2/P)-2*g 0))| ≤ (1+2*A₀)*W₂ := by
    let F' (o : ChainOrders b × ChainOrders b) (s t : Fin f.count) := R o s t*h (Z o.1/P+Z o.2/P)
    let d := 2*g 0
    have he : centralPairMean f (fun o s t => R o s t*(h (Z o.1/P+Z o.2/P)-d)) =
        centralPairMean f F'-d*centralPairMean f R := by
      have hs : centralPairMean f (fun o s t => F' o s t-d*R o s t) =
          centralPairMean f F'-d*centralPairMean f R := by
        unfold centralPairMean Last.Lev.realExpect
        simp only [mul_sub,sum_sub_distrib,expect_sub_distrib,mul_left_comm _ d,← mul_sum,← mul_expect]
      refine Eq.trans (congrArg (centralPairMean f) ?_) hs
      funext o s t
      dsimp only [F']
      ring
    change |centralPairMean f (fun o s t => R o s t*(h (Z o.1/P+Z o.2/P)-d))| ≤ _
    rw [he]
    have hQ : |d*centralPairMean f R| ≤ (2*A₀)*W₂ := by
      rw [abs_mul,show |d| = 2* |g 0| by dsimp only [d]; rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgZero (by norm_num)) hUn (abs_nonneg _) (by positivity)
    exact (abs_sub ..).trans ((add_le_add (show |centralPairMean f F'| ≤ W₂ from hWeight₂) hQ).trans_eq (by ring))
  let JF (X : Row b.m) (Y : Row b.N) := g (z X Y)+G₁ X Y
  let bI (x : Fin b.m) := c (rankPairInside b hm x)
  let bO (x : Fin b.N) := c (rankPairOutside b hm x)
  have hNormalized (X : Row b.m) (Y : Row b.N) :
      (score bI X+score bO Y)/P = z X Y := by
    simp [bI,bO,cI,cO,z,score,← sum_div,add_div]
  have hOriginal (o : ChainOrders b) :
      score bI (orderedPrefix o.1 b.K)+score bO (orderedPrefix o.2 b.g) = Z o := by
    have h := (hNormalized (U o) (V o)).trans (hZ o)
    exact (div_left_inj' hP.ne').mp h
  have hPair := curvature_actual_bracket f hf hm (by omega) (by omega) m (g 0) P bI bO g h W₁
    ((1+2*A₀)*W₂) (M*D) (C*E)
  dsimp only at hPair
  simp only [hOriginal,hNormalized,hZ] at hPair
  have hPair' := hPair hWeight₁ hWeight₂' hR hGH
  let Ω := ChainOrders b × Fin f.count
  let μ := curvatureCutoffMass f
  let T (x : Ω) := (f.cutoff x.1 x.2 : ℝ)-m-Z x.1
  have hProj := curvature_projected_approximation (univ : Finset Ω) μ T
    (fun x => JF (U x.1) (V x.1))
    (fun x => g (Z x.1/P)+gaussianCurvatureAverage v (-a) g (Z x.1/P))
    (fun x => G₂ (U x.1) (V x.1))
    (fun x => 2*gaussianCurvatureAverage v ((1-a)/2) g (Z x.1/P))
    (M*D) (C*E) (C*E) ((2*W₁+(1+2*A₀)*W₂+Real.sqrt (M*D)*Real.sqrt (C*E))/2)
    (fun x _ => (curvature_cutoff_mass_normalized f hf).1 x)
  have hhR := (curvature_cutoff_mass_law f (fun o t => (T (o,t))^2)).trans_le hS
  have hProjF : (∑ x : Ω, μ x*(JF (U x.1) (V x.1)-
      (g (Z x.1/P)+gaussianCurvatureAverage v (-a) g (Z x.1/P)))^2) ≤ C*E := by
    rw [curvature_cutoff_mass_law f (fun o _ => (JF (U o) (V o)-
      (g (Z o/P)+gaussianCurvatureAverage v (-a) g (Z o/P)))^2)]
    simp only [JF,← hZ,add_sub_add_left_eq_sub]
    exact hGau.1
  have hProjG : (∑ x : Ω, μ x*(G₂ (U x.1) (V x.1)-
      2*gaussianCurvatureAverage v ((1-a)/2) g (Z x.1/P))^2) ≤ C*E := by
    rw [curvature_cutoff_mass_law f (fun o _ => (G₂ (U o) (V o)-
      2*gaussianCurvatureAverage v ((1-a)/2) g (Z o/P))^2)]
    simp only [← hZ]
    exact hGau.2.2
  have hProjE : |∑ x : Ω, μ x*T x*(JF (U x.1) (V x.1)-G₂ (U x.1) (V x.1))| ≤
      (2*W₁+(1+2*A₀)*W₂+Real.sqrt (M*D)*Real.sqrt (C*E))/2 := by
    simp only [mul_assoc]
    rw [curvature_cutoff_mass_law f (fun o t => T (o,t)*(JF (U o) (V o)-G₂ (U o) (V o)))]
    simp only [JF,hZ]
    exact hPair'
  have hp' := hProj hhR hProjF hProjG hProjE
  have hcenter : ∑ x : Ω, μ x*T x = 0 :=
    (curvature_cutoff_mass_law f (fun o t => T (o,t))).trans hc.2.1
  have he :
      (∑ x : Ω, μ x*T x*(g (Z x.1/P)+gaussianCurvatureAverage v (-a) g (Z x.1/P)-
        2*gaussianCurvatureAverage v ((1-a)/2) g (Z x.1/P))) =
      ∑ x : Ω, μ x*(T x*curvaturePhi γ (Z x.1/P)) := by
    simp only [hInv,mul_sub,sum_sub_distrib,mul_assoc]
    have hh : (∑ x : Ω, μ x*(T x*∫ y, curvaturePhi γ y ∂gaussianReal 0 v)) = 0 := by
      simp only [← mul_assoc,← sum_mul,hcenter,zero_mul]
    rw [hh,sub_zero]
  rw [he,curvature_cutoff_mass_law f (fun o t => T (o,t)*curvaturePhi γ (Z o/P))] at hp'
  have hEc : 0 ≤ E := by
    have ht : 0 ≤ (∑ j, |c j|^3)/((p.r : ℝ)*P^3) := by positivity
    unfold E curvatureNormalError
    positivity
  rw [Real.sqrt_mul hC.le] at hp'
  have hRate₀ : 0 ≤ mergerGain f := private_merger_gain_nonneg f hf
  have hk₀ : 0 ≤ κ := (zero_le_one : (0 : ℝ) ≤ 1).trans hK'
  have hRate₁ : 0 ≤ (M : ℝ)^2/κ+M/P*(mergerGain f+D)+(M : ℝ)^2*D/P^2 := by positivity
  have hRate₂ : 0 ≤ Real.sqrt ((M : ℝ)*D)*Real.sqrt E := by positivity
  let S := (M : ℝ)^2/κ+M/P*(mergerGain f+D)+(M : ℝ)^2*D/P^2
  let N := Real.sqrt ((M : ℝ)*D)*Real.sqrt E
  have hS₀ : 0 ≤ S := hRate₁
  have hN₀ : 0 ≤ N := hRate₂
  have hW₁ : W₁ = W*S := rfl
  have hW₂ : W₂ ≤ W₁ := by
    apply mul_le_mul_of_nonneg_left _ hW.le
    linarith only [mul_nonneg hη (add_nonneg hRate₀ hD)]
  have hW' := mul_le_mul_of_nonneg_left hW₂ (by positivity : 0 ≤ 1+2*A₀)
  have hCD : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  refine hp'.trans ?_
  change (2*W₁+(1+2*A₀)*W₂+Real.sqrt (M*D)*(Real.sqrt C*Real.sqrt E))/2+
      Real.sqrt (M*D)*(Real.sqrt C*Real.sqrt E+Real.sqrt C*Real.sqrt E) ≤ C'*(S+N)
  have hEq : Real.sqrt (M*D)*(Real.sqrt C*Real.sqrt E) = Real.sqrt C*N := by dsimp only [N]; ring
  rw [hEq,show Real.sqrt (M*D)*(Real.sqrt C*Real.sqrt E+Real.sqrt C*Real.sqrt E) = 2*Real.sqrt C*N by
      rw [mul_add,hEq]; ring]
  calc
    _ ≤ ((3+2*A₀)*W)*S+3*Real.sqrt C*N := by
      rw [hW₁] at hW' ⊢
      nlinarith only [hW',mul_nonneg hW.le hS₀,mul_nonneg hA₀.le (mul_nonneg hW.le hS₀),mul_nonneg hCD hN₀]
    _ ≤ _ := by
      dsimp only [C']
      nlinarith only [hS₀,hN₀,mul_nonneg hCD hS₀,
        mul_nonneg (mul_nonneg (by positivity : 0 ≤ 3+2*A₀) hW.le) hN₀]

end WindowTree
