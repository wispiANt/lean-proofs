module

public import Joined.WindowMerge.ChronologicalPositionDensity
public import Joined.WindowMerge.RescalePool
public import Joined.WindowMerge.SharedPoolCovariance

@[expose] public section

open MeasureTheory
open scoped BigOperators

set_option synthInstance.maxSize 256

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

def sharedTripleSlots
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (N : ℕ) (ha : Set.InjOn a (Finset.range N : Set ℕ))
    (hb : Set.InjOn b (Finset.range N : Set ℕ)) (ho : Set.InjOn o (Finset.range N : Set ℕ)) :
    (Fin N × Fin 3) ↪ ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z where
  toFun q := if q.2 = tripleFirst then .inl (a q.1.val)
    else if q.2 = tripleSecond then .inr (.inl (b q.1.val)) else .inr (.inr (o q.1.val))
  inj' := by
    rintro ⟨i,u⟩ ⟨j,w⟩ h
    have hi : i.val ∈ Finset.range N := Finset.mem_range.mpr i.isLt
    have hj : j.val ∈ Finset.range N := Finset.mem_range.mpr j.isLt
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl <;>
      simp [show tripleFirst = (0:Fin 3) from rfl, show tripleSecond = (1:Fin 3) from rfl,
        show (1:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide,
        show (2:Fin 3) ≠ 1 by decide] at h ⊢
    · exact Fin.ext (ha hi hj h)
    · exact Fin.ext (hb hi hj h)
    · exact Fin.ext (ho hi hj h)

/-- Actual test expectation of the signed chronological merge at a fixed
split, including the random reset count and the uniform reference order. -/
def chronologicalSharedPoolTest (v : Λ → ℝ) (κ L R s t l : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ)) : ℝ :=
  ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ n.isLt)
    let slot := sharedTripleSlots a b o n.val (ha.mono sub) (hb.mono sub) (ho.mono sub)
    𝔼 e : ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ,
      ∫ x, reservoirMergeTest F G
        ((permuteMarkedPositions slot (fun i => strictReadOrientation s t (x i))).trans e)
        ∂Measure.pi (fun i => startOneTripleMeasure (fun j => v (e (slot (i,j)))) κ L R)

def mergeRefSlots (l : ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (n : Fin (⌊l+l⌋₊+1)) :=
  let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ n.isLt)
  sharedTripleSlots a b o n.val (ha.mono sub) (hb.mono sub) (ho.mono sub)

/-- The chronological experiment has exactly the signed shared-count
pool polynomial, before the approximation by two separate reset counts. -/
theorem chronological_shared_pool_polynomial (v : Λ → ℝ) (κ L R s t l : ℝ)
    (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hl : 0 < l) (hκ : 0 ≤ κ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    chronologicalSharedPoolTest v κ L R s t l F G a b o ha hb ho =
      sharedReservoirPoolTest v l (-l*κ*s) (-l*κ*t) F G a b o := by
  unfold chronologicalSharedPoolTest sharedReservoirPoolTest
  refine Finset.sum_congr rfl fun n _ => ?_
  let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ n.isLt)
  let slot := sharedTripleSlots a b o n.val (ha.mono sub) (hb.mono sub) (ho.mono sub)
  rw [strict_chronological_position_density slot v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ
    (reservoirMergeTest F G) (fun e i σ => hu (e (slot (i,σ 0))) (e (slot (i,σ 1))) (e (slot (i,σ 2))))]
  congr 1
  rw [Fintype.expect_eq_sum_div_card]
  unfold jointOrderedAverage
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  simp only [Finset.prod_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  have h0 : slot (j, 0) = .inl (a j.val) := rfl
  have h1 : slot (j, 1) = .inr (.inl (b j.val)) := rfl
  have h2 : slot (j, 2) = .inr (.inr (o j.val)) := rfl
  rw [h0, h1, h2]
  field_simp [hl.ne']
  ring

/-- The covariance of passing the two child tests at a fixed split of the
actual chronological reset-Poisson experiment. -/
theorem chronological_shared_pool_covariance
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (σ : ℝ) (hσ : 0 < σ) (v : Λ → ℝ) (κ L R s t l l₁ l₂ : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hclip : |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l/18)
    (hclip₁ : |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l₁/18)
    (hclip₂ : |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l₂/18)
    (hK₁ : ⌊l₁+l₁⌋₊ ≤ K₁) (hK₂ : ⌊l₂+l₂⌋₊ ≤ K₂)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hA : Fintype.card (PoolPositions K₁ I₁ O₁) < Fintype.card Λ)
    (hB : Fintype.card (PoolPositions K₂ I₂ O₂) < Fintype.card Λ)
    (hF : ∀ T, F T ∈ Set.Icc (0:ℝ) 1) (hG : ∀ T, G T ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i j, |v i-v j| ≤ σ)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let M (F G : Finset Λ → ℝ) := chronologicalSharedPoolTest v κ L R s t l F G a b o ha hb ho
    let p := M F (fun _ => 1)
    let q := M (fun _ => 1) G
    let A := Fintype.card (PoolPositions K₁ I₁ O₁)
    let B := Fintype.card (PoolPositions K₂ I₂ O₂)
    let N := Fintype.card Λ
    let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
    let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
    |M F G-p*q| ≤ ρ*Real.sqrt ((p*(1-p))*(q*(1-q)))+3*ε+2*ρ*Real.sqrt ε := by
  intro M p q A B N ρ ε
  have h (F G) := chronological_shared_pool_polynomial v κ L R s t l F G a b o ha hb ho
    hl hκ hs₁ hs₂ hz₁ hz₂ hu
  dsimp only [M, p, q]
  simp_rw [h]
  have hcov := shared_reservoir_pool_covariance (fun i => v i/σ) l l₁ l₂ (σ*(-l*κ*s))
    (σ*(-l*κ*t)) F G a b o hl hl₁ hl₂ hclip hclip₁ hclip₂ hK₁ hK₂ ha hb ho hA hB hF hG
    (rescaled_score_range v σ hσ hv)
  dsimp only at hcov
  simp only [shared_pool_rescale v σ hσ] at hcov
  exact hcov

end
end WindowMerge
