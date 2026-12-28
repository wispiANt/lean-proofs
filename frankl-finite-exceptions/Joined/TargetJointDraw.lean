module

public import Joined.EntropySampling
public import Joined.PoolTensor

@[expose] public section

open Finset Window

namespace WindowRanks

noncomputable def targetExperimentWeight {A Q Ω Ι : Type*} [Fintype Ι]
    (U : Finset A) (pool : Ι → A → Q) (K : Q → Ω → ℝ) (z : A × (Ι → Ω)) : ℝ :=
  (U.card : ℝ)⁻¹ * ∏ j, K (pool j z.1) (z.2 j)

/-- Draw independently from the conditional kernels given the arrangement.
The joint weights normalize exactly on the finite arrangement and draws. -/
theorem target_experiment_is_law {A Q Ω Ι : Type*} [Fintype Ι] [DecidableEq Ι]
    (U : Finset A) (S : Finset Ω) (hU : U.Nonempty) (pool : Ι → A → Q)
    (K : Q → Ω → ℝ) (hK : ∀ a ∈ U, ∀ j, IsFiniteLaw S (K (pool j a))) :
    IsFiniteLaw (U ×ˢ Fintype.piFinset (fun _ : Ι => S)) (targetExperimentWeight U pool K) := by
  have hU' : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨ha,hz⟩ := mem_product.mp hz
    exact mul_nonneg (inv_nonneg.mpr hU'.le) (prod_nonneg fun i _ =>
      (hK z.1 ha i).1 _ (Fintype.mem_piFinset.mp hz i))
  · rw [sum_product]
    have hsum (a : A) (ha : a ∈ U) :
        (∑ z ∈ Fintype.piFinset (fun _ : Ι => S), targetExperimentWeight U pool K (a,z)) =
          (U.card : ℝ)⁻¹ := by
      unfold targetExperimentWeight
      dsimp only
      rw [← mul_sum, sum_prod_piFinset, prod_eq_one (fun j _ => (hK a ha j).2), mul_one]
    rw [sum_congr rfl hsum, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hU'.ne']

/-- The total losses are additive over conditionally independent draws;
after integrating over the pools, only their one-pool marginals enter. -/
theorem target_experiment_total_loss {A Q Ω : Type*} [DecidableEq Q]
    (U : Finset A) (V : Finset Q) (S : Finset Ω) (h : ℕ)
    (pool : Fin h → A → Q) (K : Q → Ω → ℝ) (loss : Ω → ℝ)
    (hmap : ∀ i a, a ∈ U → pool i a ∈ V)
    (hK : ∀ q ∈ V, IsFiniteLaw S (K q))
    (hpool : ∀ i q, q ∈ V → ∑ a ∈ U.filter (fun a => pool i a = q), (U.card : ℝ)⁻¹ =
      (V.card : ℝ)⁻¹) :
    (∑ z ∈ U ×ˢ Fintype.piFinset (fun _ : Fin h => S),
      targetExperimentWeight U pool K z * (∑ i, loss (z.2 i))) =
      (h : ℝ) * ((∑ q ∈ V, ∑ x ∈ S, K q x * loss x) / V.card) := by
  classical
  let E (q : Q) := ∑ x ∈ S, K q x * loss x
  rw [sum_product]
  have he (a : A) (ha : a ∈ U) :
      (∑ z ∈ Fintype.piFinset (fun _ : Fin h => S),
        targetExperimentWeight U pool K (a,z) * ∑ i, loss (z i)) =
        (U.card : ℝ)⁻¹ * ∑ i, E (pool i a) := by
    simp only [targetExperimentWeight, mul_assoc, ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => finite_product_coordinate S (fun j => K (pool j a))
      (fun j => (hK _ (hmap j a ha)).2) i loss
  rw [sum_congr rfl he, sum_pool_cost_of_marginals U V h pool (fun _ => (U.card : ℝ)⁻¹)
    (fun _ => (V.card : ℝ)⁻¹) E hmap hpool, ← mul_sum, inv_mul_eq_div]

/-- The product of conditional target marginals is exactly the
law obtained by dropping the source row from every draw. -/
theorem target_experiment_forget_sources {Ι Ω : Type*} [Fintype Ι] [DecidableEq Ι] [DecidableEq Ω]
    (S : Finset Ω) (K : Ι → Ω × Ω → ℝ) (Y : Ι → Ω)
    (hY : ∀ i, Y i ∈ S) :
    (∑ Z ∈ (Fintype.piFinset (fun _ : Ι => S ×ˢ S)).filter (fun Z => ∀ i, (Z i).2 = Y i),
      ∏ i, K i (Z i)) = ∏ i, ∑ X ∈ S, K i (X,Y i) := by
  classical
  have he : (Fintype.piFinset (fun _ : Ι => S ×ˢ S)).filter (fun Z => ∀ i, (Z i).2 = Y i) =
      Fintype.piFinset (fun i => (S ×ˢ S).filter (fun z => z.2 = Y i)) := by
    ext Z
    simp only [mem_filter, Fintype.mem_piFinset, ← forall_and]
  rw [he, ← prod_univ_sum]
  apply prod_congr rfl
  intro i _
  rw [sum_filter, sum_product]
  exact sum_congr rfl fun X _ => by simp [hY i]

end WindowRanks
