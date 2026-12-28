module

public import Joined.WindowMerge.MergeRef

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

theorem padded_unmarked {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (e : P ≃ Λ) (v : Λ → ℝ) (κ L R : ℝ)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0))
    (i : Fin (n+1)) (σ : StartLetters) :
    0 ≤ startUnmarkedMass (paddedScores slot e v i) κ L R (σ 0) (σ 1) (σ 2) := by
  cases i using Fin.cases with
  | zero => simp [paddedScores,startUnmarkedMass]
  | succ i =>
    simp only [paddedScores,Fin.cons_succ]
    exact hu (e (slot (i,σ 0))) (e (slot (i,σ 1))) (e (slot (i,σ 2)))

theorem shifted_survival_ae {n : ℕ} (v : Fin n → Fin 3 → ℝ) (A : (Fin n → Fin 3) → Prop)
    (κ L R a b s : ℝ) (hs : s ∈ Set.Ioc a b) (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hA : ∀ x y : Fin n → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → A x → A y) :
    ∀ᵐ x ∂Measure.pi (fun i => startOneTripleMeasure (v i) κ L R),
      s ≤ actualStartCutoff A x a b ↔ A (fun i => startOneTripleAStrict (x i) s) := by
  let μ (i) := startOneTripleMeasure (v i) κ L R
  haveI (i : Fin n) : IsProbabilityMeasure (μ i) := start_one_triple_probability _ κ L R hLR hκ (hu i)
  have hg : ∀ᵐ x ∂Measure.pi μ, ∀ i : Fin n,
      ((x i).2.1 = tripleSecond → v i ((x i).1 1) < v i ((x i).1 0)) := by
    rw [Filter.eventually_all]
    exact fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      ((start_strict_gap_ae (v i) κ L R).mono fun _ h => h.1)
  filter_upwards [hg] with y hy
  exact strict_read_cutoff_iff (fun i => (y i).2.2)
    (fun u => A (fun j => startOneTripleAStrict (y j) u)) a b s hs
    (fun _ _ h => hA _ _ (fun i => strict_A_antitone _ _ (hy i) h))
    (fun _ hh => by simp only [startOneTripleAStrict,hh])

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem shared_cutoff_covariance
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (σ : ℝ) (hσ : 0 < σ) (v : Λ → ℝ) (κ L R s t l l₁ l₂ : ℝ) (F G : Finset Λ → Prop) (lo hi : ℝ)
    (hlo : L ≤ lo) (hs : s ∈ Set.Ioc lo hi) (hloz : L ≤ lo+t)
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
    (hF : ∀ S x y, x ∈ S → y ∉ S → v x < v y → F S → F (insert y (S.erase x)))
    (hv : ∀ i j, |v i-v j| ≤ σ)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let I := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let slot := mergeRefSlots l a b o ha hb ho
    let V (r : I) := paddedScores (slot r.1) r.2 v
    let f (r : I) := F ∘ paddedRow (slot r.1) r.2 Sum.inl 0
    let g (r : I) := G ∘ paddedRow (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (V r i) κ L R)
    let X (r : I) (x : Fin (r.1.val+1) → StartOneTriple) := actualStartCutoff (f r) x lo hi
    let P (r : I) (x : Fin (r.1.val+1) → StartOneTriple) (u : ℝ) :=
      g r (fun i => startOneTripleBStrict u (x i) t)
    let p := ∑ r : I, mergeRefWeight l r * (∫ x, if s ≤ X r x then (1:ℝ) else 0 ∂ν r)
    let q := ∑ r : I, mergeRefWeight l r * (∫ x, if P r x lo then (1:ℝ) else 0 ∂ν r)
    let Q := ∑ r : I, mergeRefWeight l r * (∫ x, if s ≤ X r x ∧ P r x s then (1:ℝ) else 0 ∂ν r)
    let A := Fintype.card (PoolPositions K₁ I₁ O₁)
    let B := Fintype.card (PoolPositions K₂ I₂ O₂)
    let N := Fintype.card Λ
    let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
    let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
    |Q-p*q| ≤ ρ*Real.sqrt ((p*(1-p))*(q*(1-q)))+3*ε+2*ρ*Real.sqrt ε := by
  intro I slot V f g ν X P p q Q A B N ρ ε
  let F₀ (S) := if F S then (1:ℝ) else 0
  let G₀ (S) := if G S then (1:ℝ) else 0
  let M (D E : Finset Λ → ℝ) := chronologicalSharedPoolTest v κ L R s t l D E a b o ha hb ho
  have hLR := hs₁.trans hs₂
  have hU (r : I) := padded_unmarked (slot r.1) r.2 v κ L R hu
  have hsurv (r : I) : ∀ᵐ x ∂ν r, s ≤ X r x ↔
      f r (fun i => startOneTripleAStrict (x i) s) := by
    apply shifted_survival_ae (V r) (f r) κ L R lo hi s hs hLR hκ (hU r)
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.isLt)
    exact padded_row_shift (slot r.1) r.2 Sum.inl 0 Sum.inl_injective
      (shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v F hF
  have hp : p = M F₀ (fun _ => 1) := by
    unfold M
    rw [chronological_as_mixture v κ L R s t l _ _ a b o ha hb ho hLR hκ]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    apply integral_congr_ae
    filter_upwards [hsurv r] with x hx
    simp only [hx,mul_one]
    rfl
  have hq : q = M (fun _ => 1) G₀ := by
    unfold M
    rw [chronological_as_mixture v κ L R s t l _ _ a b o ha hb ho hLR hκ]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    simp only [one_mul]
    exact strict_B_relative_mean_eq _ (V r) (fun y => if g r y then (1:ℝ) else 0)
      κ L R lo s t hκ (hU r) hlo hs.1.le hs₂ (by linarith) (by linarith)
  have hQ : Q = M F₀ G₀ := by
    unfold M
    rw [chronological_as_mixture v κ L R s t l _ _ a b o ha hb ho hLR hκ]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    apply integral_congr_ae
    filter_upwards [hsurv r] with x hx
    simp only [hx]
    change _ = (if f r (fun i => startOneTripleAStrict (x i) s) then (1:ℝ) else 0) *
      (if P r x s then (1:ℝ) else 0)
    by_cases h : f r (fun i => startOneTripleAStrict (x i) s) <;> simp [h]
  rw [hp,hq,hQ]
  exact chronological_shared_pool_covariance σ hσ v κ L R s t l l₁ l₂ F₀ G₀ a b o hl hl₁ hl₂ hκ
    hs₁ hs₂ hz₁ hz₂ hclip hclip₁ hclip₂ hK₁ hK₂ ha hb ho hA hB
    (fun S => by unfold F₀; split <;> simp) (fun S => by unfold G₀; split <;> simp) hv hu

end
end WindowMerge
