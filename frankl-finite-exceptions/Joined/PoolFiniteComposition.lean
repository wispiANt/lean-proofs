module

public import Joined.EntropyProducts
public import Joined.PoolIndependent

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

structure FinitePoolLaw {A B Q : Type*} [DecidableEq Q]
    (S : Finset A) (T : Finset B) (U : Finset Q) (observe : B → Q)
    (loss : A → B → ℝ) (p : A → ℝ) (R C : ℝ) where
  joint : A × B → ℝ
  law : IsFiniteLaw (S ×ˢ T) joint
  input : ∀ a ∈ S, (∑ b ∈ T, joint (a,b)) = p a
  pool : ∀ q ∈ U, (∑ a ∈ S, ∑ b ∈ T.filter (fun b => observe b = q), joint (a,b)) = (U.card : ℝ)⁻¹
  misses : (∑ ab ∈ S ×ˢ T, joint ab * loss ab.1 ab.2) ≤ C * (1 + cost S p / Real.log R)
  output : cost T (fun b => ∑ a ∈ S, joint (a,b)) ≤ 5 * cost S p

theorem cost_mixture {A B : Type*} (S : Finset A) (T : Finset B)
    (w : A → ℝ) (hw : IsFiniteLaw S w) (p : A → B → ℝ)
    (hp : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ p a b) :
    cost T (fun b => ∑ a ∈ S, w a * p a b) ≤ ∑ a ∈ S, w a * cost T (p a) := by
  unfold cost
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  have hT : (T.card : ℝ) ≠ 0 := by exact_mod_cast (show T.Nonempty from ⟨b,hb⟩).card_ne_zero
  have h := entropy_log_sum S (fun a => w a * p a b) (fun a => w a * (T.card : ℝ)⁻¹)
    (fun a ha => mul_nonneg (hw.1 a ha) (hp a ha b hb))
    (fun a ha => mul_nonneg (hw.1 a ha) (by positivity))
    (fun a ha h => mul_pos ((mul_pos_iff.mp h).resolve_right
      (fun hc => (not_lt_of_ge (hw.1 a ha)) hc.1)).1 (by positivity))
  dsimp only at h
  rw [← sum_mul, hw.2, one_mul, div_inv_eq_mul, relativeEntropy] at h
  refine h.trans_eq (sum_congr rfl fun a ha => ?_)
  by_cases hwa : w a = 0
  · simp [hwa]
  · rw [mul_div_mul_left _ _ hwa, div_inv_eq_mul, mul_assoc]

/-- Chain the two costs by retaining the first input while conditioning
the second output. This applies even when some first-input atoms have zero mass. -/
theorem cost_hierarchical {A B D : Type*} (S : Finset A) (T : Finset B) (U : Finset D)
    (hT : T.Nonempty) (hU : U.Nonempty) (w : A → B → ℝ)
    (hw : IsFiniteLaw (S ×ˢ T) (fun ab => w ab.1 ab.2)) (p : A → D → ℝ)
    (hp : ∀ a ∈ S, IsFiniteLaw U (p a)) :
    cost (T ×ˢ U) (fun bd => ∑ a ∈ S, w a bd.1 * p a bd.2) ≤
      cost T (fun b => ∑ a ∈ S, w a b) + ∑ a ∈ S, (∑ b ∈ T, w a b) * cost U (p a) := by
  classical
  let W (bd : B × D) := ∑ a ∈ S, w a bd.1 * p a bd.2
  let μ (b : B) := ∑ a ∈ S, w a b
  have hw₀ (a : A) (ha : a ∈ S) (b : B) (hb : b ∈ T) : 0 ≤ w a b :=
    hw.1 (a,b) (mem_product.mpr ⟨ha,hb⟩)
  have hμ (b : B) (hb : b ∈ T) : 0 ≤ μ b := sum_nonneg fun a ha => hw₀ a ha b hb
  have hM (b : B) : lawMarginal U W b = μ b := by
    unfold lawMarginal W μ
    rw [sum_comm]
    exact sum_congr rfl fun a ha => by
      change (∑ d ∈ U, w a b * p a d) = _
      rw [← mul_sum, (hp a ha).2, mul_one]
  have hW : IsFiniteLaw (T ×ˢ U) W := by
    refine ⟨fun z hz => sum_nonneg (fun a ha => mul_nonneg (hw₀ a ha _ (mem_product.mp hz).1)
      ((hp a ha).1 _ (mem_product.mp hz).2)), ?_⟩
    rw [sum_product]
    change (∑ b ∈ T, lawMarginal U W b) = 1
    simp_rw [hM, μ]
    rw [sum_comm, ← sum_product S T (fun ab => w ab.1 ab.2)]
    exact hw.2
  change cost (T ×ˢ U) W ≤ _
  rw [cost_prod_chain hT hU W hW, show lawMarginal U W = μ from funext hM]
  refine add_le_add le_rfl ?_
  unfold conditionalCost
  simp only [hM]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun b hb => ?_
  rcases (hμ b hb).eq_or_lt with he | hpos
  · rw [← he, zero_mul]
    exact sum_nonneg fun a ha => by
      have h0 : w a b = 0 :=
        le_antisymm ((single_le_sum (fun x hx => hw₀ x hx b hb) ha).trans_eq he.symm) (hw₀ a ha b hb)
      simp [h0]
  · let v a := w a b / μ b
    have hv : IsFiniteLaw S v := by
      refine ⟨fun a ha => div_nonneg (hw₀ a ha b hb) hpos.le, ?_⟩
      unfold v
      rw [← sum_div]
      exact div_self hpos.ne'
    have hc := cost_mixture S U v hv p (fun a ha d hd => (hp a ha).1 d hd)
    have hf : (fun d => W (b,d) / μ b) = fun d => ∑ a ∈ S, v a * p a d := by
      funext d
      change (∑ a ∈ S, w a b * p a d) / μ b = _
      rw [sum_div]
      exact sum_congr rfl fun a _ => by unfold v; ring
    rw [hf]
    refine (mul_le_mul_of_nonneg_left hc hpos.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [← mul_assoc, mul_div_left_comm, div_self hpos.ne', mul_one]

end WindowCompare
