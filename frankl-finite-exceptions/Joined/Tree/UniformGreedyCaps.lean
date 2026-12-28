module

public import Joined.Tree.CapCoins
public import Joined.Tree.ShiftedGreedy
public import Joined.Tree.UniformCompletedMerge

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A permutation of order positions does not change its set of labels. -/
theorem permuted_order_labels {m n : ℕ} (σ : Fin m ↪ Fin n) (π : Equiv.Perm (Fin m)) :
    univ.map (π.toEmbedding.trans σ) = univ.map σ := by
  rw [← map_map]
  congr 1
  ext x
  constructor
  · intro; exact mem_univ _
  · intro
    exact mem_map.mpr ⟨π.symm x,mem_univ _,π.apply_symm_apply x⟩

/-- Private adjacent-cap coins and the two uniform orders form a
normalized finite experiment. -/
theorem greedy_cap_experiment_weights (m N : ℕ) (θ η : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    let P := (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
    let S := (univ : Finset (Bool × Bool)) ×ˢ P
    let w (x : (Bool × Bool) × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) :=
      (capCoinWeight θ x.1.1*capCoinWeight η x.1.2)/(P.card : ℝ)
    (∀ x ∈ S, 0 ≤ w x) ∧ (∑ x ∈ S, w x) = 1 := by
  intro P S w
  have hP : P.Nonempty := ⟨(1,1),mem_univ _⟩
  refine ⟨fun x _ => div_nonneg (mul_nonneg ((cap_coin_normalized θ hθ).1 _)
    ((cap_coin_normalized η hη).1 _)) (by positivity),?_⟩
  · dsimp only [S]
    rw [sum_product]
    have h (b : Bool × Bool) :
        (∑ π ∈ P, w (b,π)) = capCoinWeight θ b.1*capCoinWeight η b.2 := by
      simp only [w,sum_const,nsmul_eq_mul]
      field_simp [show (P.card : ℝ) ≠ 0 from (Nat.cast_pos.mpr hP.card_pos).ne']
    rw [sum_congr rfl (fun b _ => h b), Fintype.sum_prod_type]
    simp only [← mul_sum, (cap_coin_normalized η hη).2, mul_one, (cap_coin_normalized θ hθ).2]

attribute [local instance] Classical.propDecidable

/-- The exact local law for a capped completed merge. The random
outcomes consist of the two uniform orders and the two independent
child cap coins. A single parent cap works for every moment. -/
theorem uniform_greedy_completed_cap {m N n r a b d K g L M J q : ℕ}
    {D : Family n} (hD : Shifted D) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hc : 20*L ≤ M)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*M ≤ K) (hMg : 8*M ≤ g) (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (cap₁ cap₂ : ℕ) (θ η : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    let P := (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
    let S := (univ : Finset (Bool × Bool)) ×ˢ P
    let w (x : (Bool × Bool) × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) :=
      (capCoinWeight θ x.1.1*capCoinWeight η x.1.2)/(P.card : ℝ)
    let lo₁ := -(a : ℤ)*M
    let hi₁ := (a : ℤ)*L
    let lo₂ := -(b : ℤ)*M
    let hi₂ := (b : ℤ)*L
    let lo := -((a+b : ℕ) : ℤ)*M
    let hi := ((a+b : ℕ) : ℤ)*L
    let mid := -((a+b : ℕ) : ℤ)*L
    let test := upperRankRepair D (univ.map σ) (a+b) d (K+L) (J*(a+b)/q)
    let bare := fun (x : (Bool × Bool) × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) z =>
      chainPool (x.2.1.toEmbedding.trans σ) (x.2.2.toEmbedding.trans τ) ((a+b)*K) ((a+b)*g) z
    let greedy := fun (x : (Bool × Bool) × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) =>
      let c := greedyRankCutoffs (x.2.1.toEmbedding.trans σ) (x.2.2.toEmbedding.trans τ)
        (a*K) (a*g) (b*K) (b*g)
        lo₁ hi₁ (lo₁+cap₁+(if x.1.1 then 1 else 0))
        lo₂ hi₂ (lo₂+cap₂+(if x.1.2 then 1 else 0))
        (upperRankRepair D (univ.map σ) a d (K+L) (J*a/q))
        (upperRankRepair D (univ.map σ) b d (K+L) (J*b/q))
      c.1+c.2
    let X := fun x => encodeCutoff lo (lastPassing lo hi (fun z => test (bare x z)))
    let G := fun x => encodeCutoff lo (greedy x)
    let Y : _ → ℕ := fun x => if ¬test (bare x (greedy x)) ∧ ¬test (bare x mid) then 1 else G x
    let fail := ∑ x ∈ S.filter (fun x => ¬test (bare x mid)), w x
    let B := ((encodeCutoff lo hi-1 : ℕ) : ℝ)
    ∃ cap : ℕ, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      let m' := (1-γ)*(∑ x ∈ S, w x*(min (X x) (cap+1) : ℕ)) +
        γ*(∑ x ∈ S, w x*(min (X x) (cap+2) : ℕ))
      m' = (∑ x ∈ S, w x*Y x) ∧
      (∑ x ∈ S, w x*G x) ≤ m'+B*fail ∧
      ∀ p : ℝ, 1 ≤ p →
        (cappedCenteredPower S w X cap γ p m')^(1/p) ≤
          centeredPowerNorm S w p (fun x => (G x : ℝ)) + 2*B*fail^(1/p) := by
  classical
  intro P S w lo₁ hi₁ lo₂ hi₂ lo hi mid test bare greedy X G Y fail B
  obtain ⟨hw,hn⟩ := greedy_cap_experiment_weights m N θ η hθ hη
  have hM : (L : ℤ) < M := by omega
  have hab' : (0 : ℤ) < (a : ℤ)+b := by exact_mod_cast (Nat.add_pos_left ha b)
  have hmid : lo < mid := by
    dsimp [lo,mid]
    nlinarith only [mul_pos hab' (sub_pos.mpr hM)]
  have hhi : mid ≤ hi := by
    dsimp [mid,hi]
    have h := mul_nonneg hab'.le (Nat.cast_nonneg L)
    nlinarith only [h]
  have hc' (x : (Bool × Bool) × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) :
      greedy x ∈ Icc lo hi ∧ (test (bare x (greedy x)) ∨ greedy x ≤ mid) := by
    let σ' := x.2.1.toEmbedding.trans σ
    let τ' := x.2.2.toEmbedding.trans τ
    have hσ' : univ.map σ' = univ.map σ := permuted_order_labels σ x.2.1
    have hτ' : univ.map τ' = univ.map τ := permuted_order_labels τ x.2.2
    have hd' : Disjoint (univ.map σ') (univ.map τ') := by rwa [hσ',hτ']
    have hsep' : ∀ x ∈ univ.map σ', ∀ y ∈ univ.map τ', x < y := by rwa [hσ',hτ']
    have hc₁ : lo₁ ≤ lo₁+(cap₁ : ℤ)+(if x.1.1 then 1 else 0) := by split <;> omega
    have hc₂ : lo₂ ≤ lo₂+(cap₂ : ℤ)+(if x.1.2 then 1 else 0) := by split <;> omega
    have h := shifted_completed_greedy hD σ' τ' hd' hsep' ha hb hc hab hba
      hrows hMK hMg hI hO _ _ hc₁ hc₂ (d := d) (J := J) (q := q)
    dsimp only at h
    rw [hσ'] at h
    exact h
  exact completed_chain_moment_cap S w lo mid hi hmid hhi bare test greedy hw hn
    (fun x _ => mem_Icc.mp (hc' x).1) (fun x _ => (hc' x).2)

/-- Statistics of the parent read depend only on its actual orders.
Integrating out the randomized caps at its children leaves the
ordinary uniform-order law. -/
theorem greedy_cap_order_marginal (m N : ℕ) (θ η : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (F : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ) :
    let P := (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))
    let S := (univ : Finset (Bool × Bool)) ×ˢ P
    let w (x : (Bool × Bool) × (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) :=
      (capCoinWeight θ x.1.1*capCoinWeight η x.1.2)/(P.card : ℝ)
    (∑ x ∈ S, w x * F x.2) = 𝔼 π, F π := by
  intro P S w
  have hf (b : Bool × Bool) :
      (∑ π ∈ P, w (b,π)*F π) =
        (capCoinWeight θ b.1*capCoinWeight η b.2)*(𝔼 π ∈ P, F π) := by
    simp only [w,expect_eq_sum_div_card,div_mul_eq_mul_div,← mul_div_assoc]
    rw [← sum_div,← mul_sum]
  dsimp only [S]
  rw [sum_product,sum_congr rfl (fun b _ => hf b),← sum_mul,Fintype.sum_prod_type]
  simp only [← mul_sum,(cap_coin_normalized η hη).2,mul_one,(cap_coin_normalized θ hθ).2,one_mul]
  rfl

end WindowTree
