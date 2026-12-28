module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Joined.WindowMerge.PoolLinearMoment
public import Joined.WindowMerge.PoolLinearOrientation

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- The even orientation average has a quadratic exponential budget for every
integer moment, uniformly over admissible normalized score gaps. -/
theorem orientation_integer_power_exp (q : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    ((1+x)^q+(1-x)^q)/2 ≤ Real.exp ((2^q-1)*x^2) := by
  let F (n : ℕ) : ℝ := ((1+x)^n+(1-x)^n)/2
  let G (n : ℕ) : ℝ := ((1+x)^n-(1-x)^n)/2
  have hf (n : ℕ) : F n ≤ 2^n := by
    have h₁ : (1+x)^n ≤ (2:ℝ)^n :=
      pow_le_pow_left₀ (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2]) _
    have h₂ : (1-x)^n ≤ (2:ℝ)^n :=
      pow_le_pow_left₀ (by linarith [(abs_le.mp hx).2]) (by linarith [(abs_le.mp hx).1]) _
    dsimp [F]
    linarith
  have hf₀ (n : ℕ) : 0 ≤ F n := by
    have hx' := abs_le.mp hx
    exact div_nonneg
      (add_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (by norm_num)
  have hre (n : ℕ) : F (n+1) = F n+x*G n ∧ G (n+1) = G n+x*F n := by
    unfold F G
    simp only [pow_succ]
    constructor <;> ring
  have hg (n : ℕ) : |G n| ≤ (2^n-1)*|x| := by
    induction n with
    | zero => simp [G]
    | succ n ih =>
      rw [(hre n).2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hf₀ n)]
      calc
        _ ≤ (2^n-1)*|x|+|x| *2^n := add_le_add ih (mul_le_mul_of_nonneg_left (hf n) (abs_nonneg _))
        _ = (2^(n+1)-1)*|x| := by rw [pow_succ]; ring
  have hq (n : ℕ) : F n ≤ 1+(2^n-1)*x^2 := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      have hb : x*G n ≤ (2^n-1)*x^2 := by
        calc
          _ ≤ |x*G n| := le_abs_self _
          _ = |x| *|G n| := abs_mul _ _
          _ ≤ |x| *((2^n-1)*|x|) := mul_le_mul_of_nonneg_left (hg n) (abs_nonneg _)
          _ = (2^n-1)*x^2 := by rw [← sq_abs x]; ring
      rw [(hre n).1]
      refine (add_le_add ih hb).trans ?_
      rw [pow_succ (2:ℝ) n]
      nlinarith only [sq_nonneg x]
  exact (hq q).trans (by linarith [Real.add_one_le_exp ((2^q-1)*x^2)])

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

/-- Positive integer moments of the fixed-count density on ordered pools.
The exact averaging over the marked orientations precedes sampling the
marked labels without replacement. -/
theorem ordered_pool_density_integer_power {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (c : ℝ) (q : ℕ) (S : Finset (Fin K))
    (hclip : ∀ i j, |c*(v i-v j)| ≤ 1)
    (hv : ∀ i, 2*(2^q-1)*c^2*(v i)^2 ≤ 1) :
    referenceMean (fun p : PoolPositions K I O ≃ Fin M =>
      (∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j)))))^q) ≤
      Real.exp (8*(2^q-1)*S.card*c^2*((∑ i, (v i)^2)/M)) := by
  classical
  let P := PoolPositions K I O ≃ Fin M
  let C : ℝ := 2^q-1
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  let left : Fin K ↪ PoolPositions K I O := leftPosition
  let right : Fin K ↪ PoolPositions K I O := rightPosition
  have hdis : Disjoint (S.map left) (S.map right) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp hw
    exact Sum.inr_ne_inl he
  let T := S.map left ∪ S.map right
  have hT : T.card = 2*S.card := by
    simp [T, Finset.card_union_of_disjoint hdis, two_mul]
  let F (U : Finset (Fin M)) := Real.exp (∑ i ∈ U, 2*C*c^2*(v i)^2)
  let g (_ : Fin K) (i j : Fin M) := (1+c*(v i-v j))^q
  have hs := pool_order_product_symmetrize S (fun _ : P => (1 : ℝ)) g (fun _ _ _ => rfl)
  simp only [one_mul, g] at hs
  simp_rw [← Finset.prod_pow]
  rw [hs]
  have hb (p : P) :
      (∏ j ∈ S, ((1+c*(v (p (leftPosition j))-v (p (rightPosition j))))^q+
        (1+c*(v (p (rightPosition j))-v (p (leftPosition j))))^q)/2) ≤ F (T.image p) := by
    unfold F T
    rw [Finset.sum_image (fun _ _ _ _ he => p.injective he), Finset.sum_union hdis,
      Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · have hx := abs_le.mp (hclip (p (leftPosition j)) (p (rightPosition j)))
      have hy := abs_le.mp (hclip (p (rightPosition j)) (p (leftPosition j)))
      exact div_nonneg (add_nonneg (pow_nonneg (by linarith [hx.1]) _) (pow_nonneg (by linarith [hy.1]) _)) (by norm_num)
    · let x := v (p (leftPosition j))
      let y := v (p (rightPosition j))
      change ((1+c*(x-y))^q+(1+c*(y-x))^q)/2 ≤
        Real.exp (2*C*c^2*x^2+2*C*c^2*y^2)
      rw [show 1+c*(y-x) = 1-c*(x-y) by ring]
      refine (orientation_integer_power_exp q (c*(x-y)) (hclip _ _)).trans (Real.exp_le_exp.mpr ?_)
      have hgap : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
      calc
        C*(c*(x-y))^2 = C*c^2*(x-y)^2 := by ring
        _ ≤ C*c^2*(2*(x^2+y^2)) := mul_le_mul_of_nonneg_left hgap (mul_nonneg hC (sq_nonneg _))
        _ = _ := by ring
  refine (ref_exponential_mono _ _ hb).trans ?_
  let e : PoolPositions K I O ≃ Fin M := Classical.choice inferInstance
  have hTM : 2*S.card ≤ M := by
    rw [← hT, ← Fintype.card_fin M, ← Fintype.card_congr e]
    exact Finset.card_le_univ T
  have h := ordered_image_uniform T F
  rw [hT] at h
  change (∑ p : P, F (T.image p)) / (Fintype.card P : ℝ) =
    Window.expectation (Window.slice M (2*S.card)) F at h
  change (∑ p : P, (1 : ℝ) * F (T.image p)) / (Fintype.card P : ℝ) ≤ _
  simp only [one_mul]
  rw [h]
  refine (pool_sample_exp_bound M (2*S.card) hM hTM (fun i => 2*C*c^2*(v i)^2)
    (fun i => ⟨by positivity, hv i⟩)).trans_eq ?_
  congr 1
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  ring


private theorem conditional_density_integer_power {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
    (obs : Ω → B) (w f : Ω → ℝ) (q : ℕ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    let mass (b : B) := ∑ i, if obs i = b then w i else 0
    let num (b : B) := ∑ i, if obs i = b then w i*f i else 0
    (∑ b, mass b*(num b/mass b)^q) ≤ ∑ i, w i*(f i)^q := by
  classical
  intro mass num
  have hterm (b : B) : mass b*(num b/mass b)^q ≤
      ∑ i, if obs i = b then w i*(f i)^q else 0 := by
    let u (i : Ω) := if obs i = b then w i else 0
    have hu (i : Ω) : 0 ≤ u i := by dsimp [u]; split <;> simp [hw]
    have hn : num b = ∑ i, u i*f i := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all [u]
    have hsum : (∑ i, u i) = mass b := rfl
    have hR : (∑ i, if obs i = b then w i*(f i)^q else 0) = ∑ i, u i*(f i)^q := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all [u]
    rw [hR, hn]
    rcases (show 0 ≤ mass b by rw [← hsum]; exact Finset.sum_nonneg fun i _ => hu i).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (pow_nonneg (hf i) _)
    · have hj := (convexOn_pow q).map_sum_le (t := Finset.univ)
        (w := fun i => u i/mass b) (p := f)
        (fun i _ => div_nonneg (hu i) h.le)
        (by rw [← Finset.sum_div, hsum, div_self h.ne'])
        (fun i _ => show f i ∈ Set.Ici (0:ℝ) from hf i)
      simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hj
      have he (g : Ω → ℝ) : (∑ i, u i/mass b*g i) = (∑ i, u i*g i)/mass b := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      simpa only [mul_comm (mass b)] using (le_div_iff₀ h).mp hj
  refine (Finset.sum_le_sum (fun b _ => hterm b)).trans_eq ?_
  rw [Finset.sum_comm]
  simp

/-- Every positive integer moment of the fixed-count density on the observed
slice has the same upper bound as the density on the ordered pool. -/
theorem fixed_pool_density_integer_power {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (c : ℝ) (q : ℕ) (S : Finset (Fin K))
    (hclip : ∀ i j, |c*(v i-v j)| ≤ 1)
    (hv : ∀ i, 2*(2^q-1)*c^2*(v i)^2 ≤ 1) :
    let P := PoolPositions K I O ≃ Fin M
    let w : ℝ := 1/Fintype.card P
    let f (p : P) := ∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j))))
    let mass (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w else 0
    let num (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w*f p else 0
    (∑ U, mass U*(num U/mass U)^q) ≤ Real.exp (8*(2^q-1)*S.card*c^2*((∑ i, (v i)^2)/M)) := by
  intro P w f mass num
  have hf (p : P) : 0 ≤ f p := by
    apply Finset.prod_nonneg
    intro j _
    have h := (abs_le.mp (hclip (p (leftPosition j)) (p (rightPosition j)))).1
    linarith
  refine (conditional_density_integer_power referencePool (fun _ : P => w) f q
    (fun _ => by positivity) hf).trans ?_
  convert ordered_pool_density_integer_power (K := K) (I := I) (O := O)
    hM v c q S hclip hv using 1
  change (∑ p : P, w*(f p)^q) = (∑ p : P, 1*(f p)^q)/(Fintype.card P : ℝ)
  simp only [one_mul, ← Finset.mul_sum]
  dsimp [w]
  ring


set_option maxHeartbeats 500000 in
/-- The ratio with the manuscript's Gaussian tilt has bounded moments at
every retained count. This supplies the integrated bound for rare counts. -/
theorem fixed_pool_density_gaussian_ratio_power {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (c s a d σ : ℝ) (q : ℕ) (S : Finset (Fin K))
    (hd : 0 < d) (hk : K+Fintype.card I ≤ M)
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hcenter : ∑ i, v i = 0) (hnorm : d*(∑ i, (v i)^2) = (M:ℝ)-1)
    (hclip : ∀ i j, |c*(v i-v j)| ≤ 1)
    (hv : ∀ i, 2*(2^(2*q)-1)*c^2*(v i)^2 ≤ 1)
    (hθ : ∀ i, |(2*(q:ℝ)*s/σ)*v i| ≤ 1) :
    let P := PoolPositions K I O ≃ Fin M
    let w : ℝ := 1/Fintype.card P
    let f (p : P) := ∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j))))
    let mass (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w else 0
    let num (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w*f p else 0
    let B (U : Finset (Fin M)) := Real.exp (-(s*(∑ i ∈ U, v i)+s^2/2)/σ)
    (∑ U, mass U*(num U/mass U/B U)^q) ≤
      (Real.exp (8*(2^(2*q)-1)*S.card*c^2*((∑ i, (v i)^2)/M))+
        Real.exp ((q:ℝ)*s^2/σ+a*(2*(q:ℝ)*s/σ)^2))/2 := by
  classical
  intro P w f mass num B
  let θ : ℝ := 2*(q:ℝ)*s/σ
  let b : ℝ := (q:ℝ)*s^2/σ
  let F (U : Finset (Fin M)) := Real.exp (θ * ∑ i ∈ U, v i)
  have hmass (U : Finset (Fin M)) : 0 ≤ mass U := by
    apply Finset.sum_nonneg
    intro p _
    split <;> positivity
  have hB (U : Finset (Fin M)) :
      ((B U)⁻¹ ^ q)^2 = Real.exp b * F U := by
    dsimp [B,F,θ,b]
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    congr 1
    ring
  have heF : (∑ U, mass U*F U) ≤ Real.exp (a*θ^2) := by
    have he : (∑ U, mass U*F U) = poolExpect (K := K) (I := I) (O := O) F 1 := by
      simp only [mass, Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change (∑ p : P, w*F (referencePool p)) =
        (∑ p : P, F (referencePool p)*(1:ℝ))/(Fintype.card P:ℝ)
      simp only [← Finset.mul_sum, mul_one]
      dsimp [w]
      ring
    rw [he, reference_pool_uniform]
    exact uniform_linear_score_exp M (K+Fintype.card I) hM hk v a d θ hd ha hcenter hnorm hθ
  have hA : (∑ U, mass U*(num U/mass U)^(2*q)) ≤
      Real.exp (8*(2^(2*q)-1)*S.card*c^2*((∑ i, (v i)^2)/M)) :=
    fixed_pool_density_integer_power (K := K) (I := I) (O := O) hM v c (2*q) S hclip hv
  have hu (U : Finset (Fin M)) :
      (num U/mass U/B U)^q ≤ ((num U/mass U)^(2*q)+Real.exp b*F U)/2 := by
    rw [div_eq_mul_inv (num U/mass U), mul_pow, ← hB, mul_comm 2 q, pow_mul]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2 (by
      nlinarith only [sq_nonneg ((num U/mass U)^q-(B U)⁻¹ ^ q)])
  have hs : (∑ U, mass U*(Real.exp b * F U)) ≤ Real.exp (b+a*θ^2) := by
    simp_rw [mul_left_comm (mass _)]
    rw [← Finset.mul_sum, Real.exp_add]
    exact mul_le_mul_of_nonneg_left heF (Real.exp_nonneg _)
  calc
    _ ≤ ∑ U, mass U*(((num U/mass U)^(2*q)+Real.exp b*F U)/2) :=
      Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hu U) (hmass U)
    _ = ((∑ U, mass U*(num U/mass U)^(2*q))+(∑ U, mass U*(Real.exp b*F U)))/2 := by
      rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro U _
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hA hs) (by norm_num)

end WindowMerge
