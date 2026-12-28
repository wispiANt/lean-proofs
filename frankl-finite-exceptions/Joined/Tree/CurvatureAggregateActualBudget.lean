module

public import Joined.FrozenCutoffRestriction
public import Joined.Tree.CurvatureActualCellBudgets
public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureAggregateSumMove

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- Moving the test from the original aggregate to its tested rank
costs a normalized drift per rank. Both population means are
controlled by their own selected or unselected cells. -/
theorem curvature_actual_aggregate_budget {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g) (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (hSize : b.K+b.g = a.d) (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
    (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c)
    (P B : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P) (hB : 0 ≤ B)
    (h h' : ℝ → ℝ) (hLip : ∀ x, |h' x| ≤ B)
    (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ B*y^2) :
    let J := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
    let K := ((min b.K b.g : ℕ) : ℝ)
    let v (X : Row a.n) := score c X/P
    let R (o : ChainOrders b × ChainOrders b) := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
    |(𝔼 o ∈ centralDisjointOrders b, h (v (R o))*centralAggregateMean f o)-
      ∑ z ∈ J, 𝔼 X ∈ aggregateRank b z, aggregateTerm f z X*h (v X)| ≤ 112*B*(M : ℝ)^2/K := by
  intro J K v R
  let c₀ (x : Fin a.n) := c x/P
  have hv (X : Row a.n) : v X = score c₀ X := by
    simp only [v,c₀,score,div_eq_mul_inv,← sum_mul]
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < min b.K b.g by omega)
  let EI (x : Fin b.m) := c₀ (rankPairInside b hm x)
  let EO (x : Fin b.N) := c₀ (rankPairOutside b hm x)
  let S := (∑ x,(EI x)^2)/(b.m : ℝ)
  let T := (∑ x,(EO x)^2)/(b.N : ℝ)
  obtain ⟨hcI,hcO,_,_,hRaw⟩ := curvature_actual_score_budget f hf hm
    (by omega) (by omega) (by omega) (by omega) m c hp
  have hEI : ∑ x,EI x = 0 := by simp only [EI,c₀,div_eq_mul_inv,← sum_mul,hcI,zero_mul]
  have hEO : ∑ x,EO x = 0 := by simp only [EO,c₀,div_eq_mul_inv,← sum_mul,hcO,zero_mul]
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hmP : (M : ℝ)/P ≤ 1 := (div_le_one hP).mpr hMP
  have hr (n : ℕ) (e : Fin n → ℝ) :
      (∑ x,(e x/P)^2)/(n : ℝ) = ((∑ x,(e x)^2)/(n : ℝ))/P^2 := by
    simp only [div_pow]
    simp only [div_eq_mul_inv]
    rw [← sum_mul]
    ring
  have hST : S+T ≤ 2*(M : ℝ)^2/(K*P^2) := by
    dsimp only [S,T,EI,EO,c₀]
    rw [hr,hr,← add_div]
    exact (div_le_div_of_nonneg_right hRaw (sq_nonneg P)).trans_eq (by ring)
  have hRoom (z : ℤ) (hz : |z| ≤ 2*M) :
      0 ≤ 2*(b.K : ℤ)+z ∧ 2*(b.K : ℤ)+z ≤ b.m ∧
      0 ≤ 2*(b.g : ℤ)-z ∧ 2*(b.g : ℤ)-z ≤ b.N := by
    have := abs_le.mp hz
    omega
  let W := 28*B*(M : ℝ)/K
  simp only [hv]
  refine (curvature_actual_aggregate_sum_move f hf hm (by omega) (by omega) hSize hLo hHi
    c₀ h W (by dsimp only [W]; positivity) hRoom ?_).trans_eq (by dsimp only [W]; ring)
  intro z hz
  have hzR := mem_Ioc.mp hz
  have hz' : |z| ≤ 2*(M : ℤ) := abs_le.mpr ⟨hzR.1.le,hzR.2⟩
  obtain ⟨hi₀,hi,ho₀,ho⟩ := hRoom z hz'
  let k := (2*(b.K : ℤ)+z).toNat
  let l := (2*(b.g : ℤ)-z).toNat
  have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg hi₀
  have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg ho₀
  have hKm : min b.K b.g ≤ k := by omega
  have hLm : min b.K b.g ≤ l := by omega
  have hKc : min b.K b.g ≤ b.m-k := by omega
  have hLc : min b.K b.g ≤ b.N-l := by omega
  have hu : k < b.m := by omega
  have hx : l < b.N := by omega
  have hiN : (slice b.m k).Nonempty := powersetCard_nonempty.mpr (by simpa using hu.le)
  have hoN : (slice b.N l).Nonempty := powersetCard_nonempty.mpr (by simpa using hx.le)
  let A := slice b.m k ×ˢ slice b.N l
  let I (U : Row b.m) := if z ≤ 0 then Uᶜ else U
  let O (V : Row b.N) := if z ≤ 0 then V else Vᶜ
  let U := 2*(M : ℝ)^2/(K*P^2)
  let V := U/K
  have hBud {n q : ℕ} (d : Fin n → ℝ) (hc : ∑ x,d x = 0) (h : q < n)
      (h₁ : K ≤ q) (h₂ : K ≤ (n-q : ℕ)) (j : Bool) :
      let F (X : Row n) := if j then Xᶜ else X
      let Z := (∑ x,(d x)^2)/(n : ℝ)
      (𝔼 X ∈ slice n q, 𝔼 x ∈ F X,(d x)^2) = Z ∧
        (𝔼 X ∈ slice n q, (𝔼 x ∈ F X,d x)^2) ≤ Z/K := by
    intro F Z
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNorm (v : ℝ) (hv : K ≤ v) :
        (∑ x,(d x)^2)/(v*(n : ℝ)) ≤ Z/K := by
      rw [show (∑ x,(d x)^2)/(v*(n : ℝ)) = Z/v by dsimp only [Z]; ring]
      exact div_le_div_of_nonneg_left (by dsimp only [Z]; positivity) hK hv
    cases j
    · have hq' : 0 < q := by exact_mod_cast hK.trans_le h₁
      obtain ⟨he,hs⟩ := curvature_cell_mean_budget hq' h.le d hc
      exact ⟨he,hs.trans (hNorm _ h₁)⟩
    · obtain ⟨he,hs⟩ := curvature_complement_cell_budget h d hc
      exact ⟨he,hs.trans (hNorm _ h₂)⟩
  obtain ⟨hI₂,hI₁⟩ := hBud EI hEI hu (by dsimp only [K]; exact_mod_cast hKm) (by dsimp only [K]; exact_mod_cast hKc) (decide (z ≤ 0))
  obtain ⟨hO₂,hO₁⟩ := hBud EO hEO hx (by dsimp only [K]; exact_mod_cast hLm) (by dsimp only [K]; exact_mod_cast hLc) (decide (¬ z ≤ 0))
  simp only [Bool.decide_iff] at hI₂ hI₁
  have hOcc (X : Row b.N) : (if decide (¬z ≤ 0) then Xᶜ else X) = O X := by
    by_cases hz : z ≤ 0 <;> simp [O,hz]
  simp only [hOcc] at hO₂ hO₁
  have hF₁ : (𝔼 p ∈ A, ((𝔼 x ∈ I p.1,(EI x)^2)+(𝔼 y ∈ O p.2,(EO y)^2))) ≤ U := by
    dsimp only [A]
    rw [expect_product' _ _ (fun X Y => (𝔼 x ∈ I X,(EI x)^2)+(𝔼 y ∈ O Y,(EO y)^2))]
    simp only [expect_add_distrib,expect_const hiN,expect_const hoN]
    change (𝔼 X ∈ slice b.m k, 𝔼 x ∈ I X,(EI x)^2)+(𝔼 Y ∈ slice b.N l, 𝔼 y ∈ O Y,(EO y)^2) ≤ _
    change (𝔼 X ∈ slice b.m k, 𝔼 x ∈ I X,(EI x)^2) = S at hI₂
    rw [hI₂,hO₂]
    exact hST
  have hF₂ : (𝔼 p ∈ A, ((𝔼 x ∈ I p.1,EI x)^2+(𝔼 y ∈ O p.2,EO y)^2)) ≤ V := by
    dsimp only [A]
    rw [expect_product' _ _ (fun X Y => (𝔼 x ∈ I X,EI x)^2+(𝔼 y ∈ O Y,EO y)^2)]
    simp only [expect_add_distrib,expect_const hiN,expect_const hoN]
    change (𝔼 X ∈ slice b.m k, (𝔼 x ∈ I X,EI x)^2)+(𝔼 Y ∈ slice b.N l, (𝔼 y ∈ O Y,EO y)^2) ≤ _
    change (𝔼 X ∈ slice b.m k, (𝔼 x ∈ I X,EI x)^2) ≤ S/K at hI₁
    refine (add_le_add hI₁ hO₁).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right hST hK.le
  have hQ (X : Row a.n) : |aggregateTerm f z X| ≤ 1 := by
    have hh := frozen_aggregate_trial_probability f hf z X
    unfold aggregateTerm
    split_ifs <;> exact abs_le.mpr (by constructor <;> linarith only [hh.1,hh.2])
  have hh := curvature_actual_aggregate_weight_move hm (by omega) (by omega) hSize z hi₀ hi ho₀ ho
    c₀ (aggregateTerm f z) h h' B B U V hB hB hQ hLip hTaylor hF₁ hF₂
  refine hh.trans ?_
  have hzM : (z.natAbs : ℝ) ≤ 2*M := by exact_mod_cast (show z.natAbs ≤ 2*M by omega)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hMK : (M : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast (show M ≤ min b.K b.g by omega)
  have he : Real.sqrt (2*V) = 2*M/(K*P) := by
    rw [show 2*V = (2*(M : ℝ)/(K*P))^2 by dsimp only [V,U]; ring,Real.sqrt_sq (by positivity)]
  rw [he]
  have h₁ : B*z.natAbs*(2*M/(K*P)) ≤ 4*B*M/K := by
    calc
      _ ≤ B*(2*M)*(2*M/(K*P)) := by gcongr
      _ = (4*B*M/K)*((M : ℝ)/P) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hmP
  have h₂ : (z.natAbs : ℝ)*U ≤ 4*M/K := by
    calc
      _ ≤ (2*M)*U := mul_le_mul_of_nonneg_right hzM (by dsimp only [U]; positivity)
      _ = (4*M/K)*((M : ℝ)/P)^2 := by dsimp only [U]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hmP)
  have h₃ : (z.natAbs : ℝ)^2*V ≤ 8*M/K := by
    calc
      _ ≤ (2*M)^2*V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hzM 2)
        (by dsimp only [V,U]; positivity)
      _ = (8*M/K)*(((M : ℝ)/P)^2*((M : ℝ)/K)) := by dsimp only [V,U]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (mul_le_one₀ (pow_le_one₀ (by positivity) hmP) (by positivity) ((div_le_one hK).mpr hMK))
  dsimp only [W]
  calc
    _ ≤ 4*B*(M : ℝ)/K+2*B*(4*M/K+8*M/K) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by positivity))
    _ = _ := by ring

end WindowTree
