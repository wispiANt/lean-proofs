module

public import Joined.FreeDesignatedCappedRank
public import Joined.FreeDesignatedRankMarginal
public import Joined.WideMergerEnergy

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise
namespace WindowTree
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
open WindowRanks


attribute [local instance] Classical.propDecidable

variable {m N n : ℕ}

private theorem designated_product_indicator_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ x : Ω×Ω, if P x.1 ∧ Q x.2 then w x.1*w x.2 else 0) =
      (∑ x, if P x then w x else 0)*(∑ x, if Q x then w x else 0) := by
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by by_cases hx : P x <;> by_cases hy : Q y <;> simp [hx,hy]

set_option maxHeartbeats 900000 in
/-- The shared-order law and its independent reference have the correct
rankwise differences at every rank, including the two clip bottoms. -/
theorem artificial_capped_reference {r a b : ℕ} (A : ArtificialOrder m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : A.Valid) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (R S : Row n) (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (hrg : 8 ≤ r*A.g) (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) :
    let Ω := GreedyOrderPair m N
    let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    let W' (x : Ω×Ω) := W x.1*W x.2
    let X (x : Ω) := artificialCappedBlock A R a cap₁ x.1.1 x.2 0 0
    let Y (t : ℤ) (x : Ω) := artificialCappedBlock A S b cap₂ x.1.2 x.2
      (((a*A.K : ℕ) : ℤ)+t).toNat (((a*A.g-R.card : ℕ) : ℤ)-t).toNat
    let X' (x : Ω×Ω) := X x.1
    let Z (x : Ω×Ω) := artificialCappedBlock A S b cap₂ x.2.1.2 x.2.2 0 0
    let F := cutoffSurvivalVariance W X
    let G := cutoffSurvivalVariance W' Z
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let D (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y i x then W x else 0
    let H (i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y (max (A.lo a) (i-1)) x then W x else 0
    let Q (i j : ℤ) := ∑ x, if i ≤ X' x ∧ j ≤ Z x then W' x else 0
    (∀ j ∈ Icc (A.lo b) (A.hi b), (∑ x, if j ≤ Y (A.lo a) x then W x else 0) =
      ∑ x, if j ≤ Z x then W' x else 0) ∧
    ∀ i ∈ Icc (A.lo a) (A.hi a), ∀ j ∈ Icc (A.lo b) (A.hi b),
      D i j ≤ Q i j ∧
      |D i j-H i j| ≤ C*Real.sqrt (F i)*Real.sqrt (G j) ∧
      |D i j-H i j| ≤ C*(F i)^(129/256 : ℝ)*(G j)^(127/256 : ℝ) ∧
      |D i j-H i j| ≤ C*(G j)^(129/256 : ℝ)*(F i)^(127/256 : ℝ) := by
  intro Ω W W' X Y X' Z F G C D H Q
  let J (t i j : ℤ) := ∑ x, if i ≤ X x ∧ j ≤ Y t x then W x else 0
  let T (x : Ω) := artificialCappedBlock A S b cap₂ x.1.2 x.2 0 0
  let p (i : ℤ) := ∑ x, if i ≤ X x then W x else 0
  let q (j : ℤ) := ∑ x, if j ≤ T x then W x else 0
  have h1 : ∑ x, W x = 1 := by
    simpa only [W,pairedCapWeight,univ_product_univ,card_univ] using
      (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).2
  have hZ (j : ℤ) : (∑ x, if j ≤ Z x then W' x else 0) = q j := by
    have h := designated_product_indicator_sum W (fun _ => True) (fun x => j ≤ T x)
    simpa only [true_and,ite_true,h1,one_mul] using h
  have hq (i j : ℤ) : Q i j = p i*q j :=
    designated_product_indicator_sum W (fun x => i ≤ X x) (fun x => j ≤ T x)
  have hGm (j : ℤ) : G j = q j*(1-q j) :=
    congrArg (fun p : ℝ => p*(1-p)) (hZ j)
  have hFm (i : ℤ) : F i = p i*(1-p i) := rfl
  obtain ⟨fit₁,fit₀,fit₂⟩ := artificial_capped_block_room A R S hrows hLM hMK hMg hI hO hrg hR hS
  let s (z : ℤ) := (((a*A.K : ℕ) : ℤ)+z).toNat
  let u (z : ℤ) := (((a*A.g-R.card : ℕ) : ℤ)-z).toNat
  have hW₁ (g : Bool → OrderPair m N → ℝ) :
      (∑ x : Ω, W x*g x.1.1 x.2) = ∑ c, capCoinWeight cap₁.weight c*(𝔼 π : OrderPair m N, g c π) := by
    rw [pairedCapWeight_expect]
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    ring
  have hW₂ (g : Bool → OrderPair m N → ℝ) :
      (∑ x : Ω, W x*g x.1.2 x.2) = ∑ c, capCoinWeight cap₂.weight c*(𝔼 π : OrderPair m N, g c π) := by
    rw [pairedCapWeight_expect]
    simp only [Fintype.sum_bool,capCoinWeight,Bool.false_eq_true,ite_false,ite_true]
    ring
  have hp' (i : ℤ) (hi : i ∈ Ioc (A.lo a) (A.hi a)) :
      p i = ∑ c : Bool, capCoinWeight cap₁.weight c *
        (𝔼 X ∈ slice m (s i), 𝔼 Y ∈ slice N (u i), if artificialCappedTest A R a cap₁ c i X Y then (1 : ℝ) else 0) := by
    have hp : p i = ∑ x : Ω, W x*(if i ≤ X x then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    rw [hp,hW₁ (fun c π => if i ≤ artificialCappedBlock A R a cap₁ c π 0 0 then (1 : ℝ) else 0)]
    exact artificial_rank_marginal A R a cap₁ i hi hd hsep (hfree.mono_right subset_union_left) hD 0 0
      (fun z hz => fit₁ z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩))
  let qRank (j : ℤ) := ∑ c : Bool, capCoinWeight cap₂.weight c *
    (𝔼 X ∈ slice m (((b*A.K : ℕ) : ℤ)+j).toNat,
     𝔼 Y ∈ slice N (((b*A.g-S.card : ℕ) : ℤ)-j).toNat,
      if artificialCappedTest A S b cap₂ c j X Y then (1 : ℝ) else 0)
  have hq' (j : ℤ) (hj : j ∈ Ioc (A.lo b) (A.hi b)) : q j = qRank j := by
    have he : q j = ∑ x : Ω, W x*(if j ≤ T x then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    rw [he,hW₂ (fun c π => if j ≤ artificialCappedBlock A S b cap₂ c π 0 0 then (1 : ℝ) else 0)]
    exact artificial_rank_marginal A S b cap₂ j hj hd hsep (hfree.mono_right subset_union_right) hD 0 0
      (fun z hz => fit₀ z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩))
  have hbottom (j : ℤ) (hj : j ∈ Icc (A.lo b) (A.hi b)) :
      (∑ x, if j ≤ Y (A.lo a) x then W x else 0) = q j := by
    by_cases hj₀ : j = A.lo b
    · subst j
      simp only [Y,q,T,(artificial_capped_block_bounds A S b cap₂ _ _ _ _).1,ite_true]
    have hj' := mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hj).1 (Ne.symm hj₀),(mem_Icc.mp hj).2⟩
    have he : (∑ x, if j ≤ Y (A.lo a) x then W x else 0) = ∑ x : Ω, W x*(if j ≤ Y (A.lo a) x then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    rw [he,hq' j hj',hW₂ (fun c π => if j ≤ artificialCappedBlock A S b cap₂ c π (s (A.lo a)) (u (A.lo a)) then (1 : ℝ) else 0)]
    exact artificial_rank_marginal A S b cap₂ j hj' hd hsep (hfree.mono_right subset_union_right) hD
      (s (A.lo a)) (u (A.lo a))
      (fun z hz => fit₂ _ (mem_Icc.mpr ⟨le_rfl,artificial_clip_ordered A a⟩) z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩))
  constructor
  · intro j hj
    exact (hbottom j hj).trans (hZ j).symm
  intro i hi j hj
  change J i i j ≤ Q i j ∧
    |J i i j-J (max (A.lo a) (i-1)) i j| ≤ C*Real.sqrt (F i)*Real.sqrt (G j) ∧
    |J i i j-J (max (A.lo a) (i-1)) i j| ≤ C*(F i)^(129/256 : ℝ)*(G j)^(127/256 : ℝ) ∧
    |J i i j-J (max (A.lo a) (i-1)) i j| ≤ C*(G j)^(129/256 : ℝ)*(F i)^(127/256 : ℝ)
  rw [hq,hFm,hGm]
  by_cases hi₀ : i = A.lo a
  · subst i
    have he : J (A.lo a) (A.lo a) j = q j := by
      simpa only [J,X,(artificial_capped_block_bounds A R a cap₁ _ _ 0 0).1,true_and] using hbottom j hj
    have hp : p (A.lo a) = 1 := by
      simpa only [p,X,(artificial_capped_block_bounds A R a cap₁ _ _ 0 0).1,ite_true] using h1
    rw [max_eq_left (by omega : A.lo a-1 ≤ A.lo a),he,hp]
    simp [Real.zero_rpow]
  by_cases hj₀ : j = A.lo b
  · subst j
    have he (t : ℤ) : J t i (A.lo b) = p i := by
      simp only [J,p,Y,(artificial_capped_block_bounds A S b cap₂ _ _ _ _).1,and_true]
    have hq : q (A.lo b) = 1 := by
      simpa only [q,T,(artificial_capped_block_bounds A S b cap₂ _ _ 0 0).1,ite_true] using h1
    rw [he,he,hq]
    simp [Real.zero_rpow]
  have hi' := mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hi).1 (Ne.symm hi₀),(mem_Icc.mp hi).2⟩
  have hj' := mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hj).1 (Ne.symm hj₀),(mem_Icc.mp hj).2⟩
  rw [max_eq_right (by have := (mem_Ioc.mp hi').1; omega : A.lo a ≤ i-1)]
  have hb₀ := artificial_rank_joint_law A hd hsep hD R S hfree hrows hLM hMK hMg hI hO hrg hR hS cap₁ cap₂ i j hi' hj' 0 (by decide)
  have hb₁ := artificial_rank_joint_law A hd hsep hD R S hfree hrows hLM hMK hMg hI hO hrg hR hS cap₁ cap₂ i j hi' hj' 1 (by decide)
  dsimp only at hb₀ hb₁
  simp only [Int.natCast_zero,sub_zero,Int.natCast_one] at hb₀ hb₁
  change J i i j = _ at hb₀
  change J (i-1) i j = _ at hb₁
  rw [hb₀,hb₁,hp' i hi',hq' j hj']
  have h := artificial_capped_rank_bounds A hD hd hσ hτ R S hfree
    ha hb hK hab hba hrows hLM hMK hMg hI hO hrg hR hS hlarge cap₁ cap₂ i j hi hj
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
    exact h.2.1
  · rw [mul_right_comm]
    exact h.2.2.2



end WindowTree
