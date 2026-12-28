module

public import Joined.PoolFiniteComposition

@[expose] public section

open Finset
open scoped BigOperators

set_option maxHeartbeats 750000

namespace WindowCompare

open Window

theorem pool_product_law {A B D E Q P : Type*} [DecidableEq Q] [DecidableEq P]
    {S : Finset A} {T : Finset B} {U : Finset Q} {S' : Finset D} {T' : Finset E} {U' : Finset P}
    {obs : B → Q} {obs' : E → P} {loss : A → B → ℝ} {loss' : D → E → ℝ}
    {p : A × D → ℝ} {R C : ℝ} (hR : 1 < R) (hC : 0 ≤ C)
    (hs : S.Nonempty) (hs' : S'.Nonempty) (ht : T.Nonempty) (ht' : T'.Nonempty)
    (hp : IsFiniteLaw (S ×ˢ S') p)
    (one : ∀ q, IsFiniteLaw S q → Nonempty (FinitePoolLaw S T U obs loss q R C))
    (two : ∀ q, IsFiniteLaw S' q → Nonempty (FinitePoolLaw S' T' U' obs' loss' q R C)) :
    Nonempty (FinitePoolLaw (S ×ˢ S') (T ×ˢ T') (U ×ˢ U')
      (fun b => (obs b.1, obs' b.2)) (fun a b => loss a.1 b.1 + loss' a.2 b.2) p R (2*C)) := by
  classical
  let m := lawMarginal S' p
  have hm : IsFiniteLaw S m := by
    refine ⟨fun a ha => sum_nonneg (fun d hd => hp.1 _ (mem_product.mpr ⟨ha,hd⟩)), ?_⟩
    exact (sum_product S S' p).symm.trans hp.2
  let q (a : A) (d : D) := if a ∈ S ∧ 0 < m a then p (a,d) / m a else (S'.card : ℝ)⁻¹
  have hq (a : A) : IsFiniteLaw S' (q a) := by
    by_cases h : a ∈ S ∧ 0 < m a
    · refine ⟨fun d hd => ?_, ?_⟩
      · exact (show q a d = _ from ite_eq_left h).symm ▸
          div_nonneg (hp.1 _ (mem_product.mpr ⟨h.1,hd⟩)) h.2.le
      · simp only [q, ite_eq_left h, ← sum_div, ← show m a = ∑ d ∈ S', p (a,d) from rfl, div_self h.2.ne']
    · simp only [q, ite_eq_right h]
      exact ⟨fun _ _ => by positivity, by
        simp [sum_const, nsmul_eq_mul, show (S'.card : ℝ) ≠ 0 by exact_mod_cast hs'.card_ne_zero]⟩
  obtain ⟨w₁⟩ := one m hm
  let w₂ (a : A) : FinitePoolLaw S' T' U' obs' loss' (q a) R C :=
    Classical.choice (two (q a) (hq a))
  let L₁ := ∑ z ∈ S ×ˢ T, w₁.joint z * loss z.1 z.2
  let L₂ a := ∑ z ∈ S' ×ˢ T', (w₂ a).joint z * loss' z.1 z.2
  let P₂ (a : A) (e : E) := ∑ d ∈ S', (w₂ a).joint (d,e)
  let D₂ := ∑ a ∈ S, m a * cost S' (q a)
  have hD₂ : D₂ = conditionalCost S S' p := by
    apply sum_congr rfl
    intro a ha
    by_cases h : 0 < m a
    · simp [q, ha, h, m]
    · have hz : m a = 0 := le_antisymm (le_of_not_gt h) (hm.1 _ ha)
      change m a * _ = m a * _
      rw [hz, zero_mul, zero_mul]
  have hD : cost (S ×ˢ S') p = cost S m + D₂ := by
    rw [hD₂, cost_prod_chain hs hs' p hp]
  have hm₂ (a : A) : IsFiniteLaw T' (P₂ a) := by
    refine ⟨fun e he => sum_nonneg (fun d hd => (w₂ a).law.1 _ (mem_product.mpr ⟨hd,he⟩)), ?_⟩
    change (∑ e ∈ T', ∑ d ∈ S', (w₂ a).joint (d,e)) = 1
    rw [sum_comm, ← sum_product S' T' (w₂ a).joint]
    exact (w₂ a).law.2
  have hL₂ : (∑ a ∈ S, m a * L₂ a) ≤ C * (1 + D₂ / Real.log R) := by
    calc
      _ ≤ ∑ a ∈ S, m a * (C * (1 + cost S' (q a) / Real.log R)) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (w₂ a).misses (hm.1 a ha)
      _ = _ := by
        have he (a : A) : m a * (C * (1 + cost S' (q a) / Real.log R)) =
            C * m a + C * (m a * cost S' (q a)) / Real.log R := by ring
        simp_rw [he, sum_add_distrib, ← mul_sum, ← sum_div, hm.2, mul_one, D₂]
        rw [← mul_sum]
        ring
  let w (z : (A × D) × (B × E)) := w₁.joint (z.1.1,z.2.1) * (w₂ z.1.1).joint (z.1.2,z.2.2)
  exact ⟨{
    joint := w
    law := by
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨⟨ha,hd⟩,⟨hb,he⟩⟩ := (mem_product.mp hz).imp mem_product.mp mem_product.mp
        exact mul_nonneg (w₁.law.1 _ (mem_product.mpr ⟨ha,hb⟩))
          ((w₂ _).law.1 _ (mem_product.mpr ⟨hd,he⟩))
      · rw [sum_product, sum_product]
        simp only [w]
        have hterm (a : A) :
            (∑ d ∈ S', ∑ b ∈ T, ∑ e ∈ T', w₁.joint (a,b) * (w₂ a).joint (d,e)) =
              ∑ b ∈ T, w₁.joint (a,b) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro b _
          simp only [← mul_sum]
          rw [← sum_product S' T' (w₂ a).joint, (w₂ a).law.2, mul_one]
        simp_rw [sum_product T T']
        simp_rw [hterm]
        exact (sum_product S T w₁.joint).symm.trans w₁.law.2
    input := by
      intro ad had
      obtain ⟨ha,hd⟩ := mem_product.mp had
      rw [sum_product]
      simp only [w, ← mul_sum, (w₂ ad.1).input ad.2 hd, ← sum_mul, w₁.input ad.1 ha]
      by_cases h : 0 < m ad.1
      · simp [q, ha, h, mul_div_cancel₀ _ h.ne']
      · have hz : m ad.1 = 0 := le_antisymm (le_of_not_gt h) (hm.1 _ ha)
        have hp₀ : p ad = 0 := by
          have hh := single_le_sum (f := fun d => p (ad.1,d))
            (fun d hd => hp.1 (ad.1,d) (mem_product.mpr ⟨ha,hd⟩)) hd
          exact le_antisymm (hh.trans_eq hz) (hp.1 ad had)
        simp [hz,hp₀]
    pool := by
      intro qq hqq
      obtain ⟨hq₁,hq₂⟩ := mem_product.mp hqq
      have hfilter : ((T ×ˢ T').filter (fun be => (obs be.1, obs' be.2) = qq)) =
          T.filter (fun b => obs b = qq.1) ×ˢ T'.filter (fun e => obs' e = qq.2) := by
        obtain ⟨q,r⟩ := qq
        ext be
        simp only [mem_filter, mem_product, Prod.mk.injEq]
        tauto
      rw [hfilter, card_product, Nat.cast_mul, mul_inv_rev, sum_product]
      simp only [sum_product, w]
      have hterm (a : A) :
          (∑ d ∈ S', ∑ b ∈ T.filter (fun b => obs b = qq.1),
            ∑ e ∈ T'.filter (fun e => obs' e = qq.2), w₁.joint (a,b) * (w₂ a).joint (d,e)) =
            ∑ b ∈ T.filter (fun b => obs b = qq.1), w₁.joint (a,b) * (U'.card : ℝ)⁻¹ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        simp only [← mul_sum]
        rw [(w₂ a).pool _ hq₂]
      simp_rw [hterm, ← sum_mul, w₁.pool _ hq₁, mul_comm]
    misses := by
      have hw : (∑ z ∈ (S ×ˢ S') ×ˢ (T ×ˢ T'), w z *
          (loss z.1.1 z.2.1 + loss' z.1.2 z.2.2)) = L₁ + ∑ a ∈ S, m a * L₂ a := by
        rw [sum_product, sum_product]
        simp only [w]
        have hterm (a : A) :
            (∑ d ∈ S', ∑ b ∈ T, ∑ e ∈ T', w₁.joint (a,b) * (w₂ a).joint (d,e) *
              (loss a b + loss' d e)) =
              (∑ b ∈ T, w₁.joint (a,b) * loss a b) + (∑ b ∈ T, w₁.joint (a,b)) * L₂ a := by
          rw [sum_comm]
          have he (b : B) :
              (∑ d ∈ S', ∑ e ∈ T', w₁.joint (a,b) * (w₂ a).joint (d,e) * (loss a b + loss' d e)) =
                w₁.joint (a,b) * loss a b + w₁.joint (a,b) * L₂ a := by
            rw [← sum_product S' T' (fun de => w₁.joint (a,b) * (w₂ a).joint de *
              (loss a b + loss' de.1 de.2))]
            have hsplit (de : D × E) : w₁.joint (a,b) * (w₂ a).joint de * (loss a b + loss' de.1 de.2) =
                (w₁.joint (a,b) * loss a b) * (w₂ a).joint de +
                  w₁.joint (a,b) * ((w₂ a).joint de * loss' de.1 de.2) := by ring
            simp only [hsplit, sum_add_distrib, ← mul_sum, (w₂ a).law.2, mul_one, L₂]
          simp only [he, sum_add_distrib, ← sum_mul]
        simp_rw [sum_product T T']
        simp_rw [hterm, sum_add_distrib]
        rw [← sum_product S T (fun z => w₁.joint z * loss z.1 z.2)]
        congr 1
        exact sum_congr rfl fun a ha => by rw [w₁.input a ha]
      rw [hw,hD]
      refine (add_le_add w₁.misses hL₂).trans ?_
      have hcost : 0 ≤ (cost S m + D₂) / Real.log R := by
        rw [← hD]
        exact div_nonneg (cost_nonnegative (hs.product hs') hp) (Real.log_pos hR).le
      calc
        _ = 2*C + C*((cost S m + D₂)/Real.log R) := by rw [add_div]; ring
        _ ≤ _ := by nlinarith [mul_nonneg hC hcost]
    output := by
      have hW (b : B × E) : (∑ a ∈ S ×ˢ S', w (a,b)) =
          ∑ a ∈ S, w₁.joint (a,b.1) * P₂ a b.2 := by
        simp only [sum_product, w, ← mul_sum, P₂]
      simp only [hW]
      have hw₁ : IsFiniteLaw (S ×ˢ T) (fun ab => w₁.joint (ab.1,ab.2)) := w₁.law
      have he := cost_hierarchical S T T' ht ht' (fun a b => w₁.joint (a,b)) hw₁ P₂ (fun a _ => hm₂ a)
      refine he.trans ?_
      rw [hD, mul_add]
      apply add_le_add w₁.output
      change _ ≤ 5 * ∑ a ∈ S, m a * cost S' (q a)
      rw [Finset.mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [w₁.input a ha]
      convert mul_le_mul_of_nonneg_left (w₂ a).output (hm.1 a ha) using 1
      ring
  }⟩

end WindowCompare
