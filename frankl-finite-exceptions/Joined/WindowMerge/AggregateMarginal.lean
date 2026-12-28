module

public import Joined.WindowMerge.ChildMarginals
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

theorem chronological_read_union {n : ℕ} {P J K : Type*} [Fintype J] [Fintype K]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (x : Fin (n+1) → StartOneTriple) (s z : ℝ)
    (h₁ : ∀ j i u, row₁ j = slot (i,u) → u = 0)
    (h₂ : ∀ j i u, row₂ j = slot (i,u) → u = 1)
    (h₃ : ∀ i, ∃ j, row₁ j = slot (i,0))
    (h₄ : ∀ i, ∃ j, row₂ j = slot (i,1)) :
    (paddedRow slot e row₁ 0 (fun i => startOneTripleAStrict (x i) s) ∪
      paddedRow slot e row₂ 1 (fun i => startOneTripleBStrict s (x i) (z-s))) =
      (paddedRow slot e row₁ 0 (fun i => startOneTripleAStrict (x i) 0) ∪
      paddedRow slot e row₂ 1 (fun i => startOneTripleBStrict 0 (x i) z)) := by
  let σ (a b : ℝ) (i : Fin n) := strictReadOrientation a b (x i.succ)
  have hA (a b) := padded_row_read slot e row₁ 0 h₁ (σ a b)
    (fun i => startOneTripleAStrict (x i) a) (fun _ => strict_read_orientation_left a b _)
  have hB (a b) := padded_row_read slot e row₂ 1 h₂ (σ a b)
    (fun i => startOneTripleBStrict a (x i) b) (fun _ => strict_read_orientation_right a b _)
  rw [hA s (z-s),hB s (z-s),hA 0 z,hB 0 z]
  have hh (a b c d : ℝ) (hab : a+b = c+d) (i : Fin n) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
      σ a b i j = σ c d i 0 ∨ σ a b i j = σ c d i 1 := by
    have hn : tripleSecond ≠ tripleThird := by decide
    rcases hj with rfl | rfl <;>
      simp only [σ,strictReadOrientation,hab] <;>
      split_ifs <;> simp_all [show tripleFirst = (0:Fin 3) from rfl,
        show tripleSecond = (1:Fin 3) from rfl,show tripleThird = (2:Fin 3) from rfl,
        Equiv.swap_apply_def]
  let f (a b) := (permuteMarkedPositions slot (σ a b)).trans e
  have cover (a b c d : ℝ) (hab : a+b = c+d) (p : P)
      (hp : (∃ j, row₁ j = p) ∨ ∃ j, row₂ j = p) :
      (∃ j, f c d (row₁ j) = f a b p) ∨ ∃ j, f c d (row₂ j) = f a b p := by
    by_cases hm : p ∈ Set.range slot
    · obtain ⟨⟨i,u⟩,rfl⟩ := hm
      have hu : u = 0 ∨ u = 1 := hp.imp (fun ⟨j,h⟩ => h₁ j i u h) (fun ⟨j,h⟩ => h₂ j i u h)
      rcases hh a b c d hab i u hu with he|he
      · obtain ⟨j,hj⟩ := h₃ i
        left
        exact ⟨j,by simp only [f,Equiv.trans_apply,hj,marked_apply,he]⟩
      obtain ⟨j,hj⟩ := h₄ i
      right
      exact ⟨j,by simp only [f,Equiv.trans_apply,hj,marked_apply,he]⟩
    have he : f c d p = f a b p := by simp only [f,Equiv.trans_apply,unmarked_apply _ _ _ hm]
    exact hp.imp (fun ⟨j,h⟩ => ⟨j,by rw [h,he]⟩) (fun ⟨j,h⟩ => ⟨j,by rw [h,he]⟩)
  ext y
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact cover s (z-s) 0 z (by ring) _ (Or.inl ⟨j,rfl⟩)
    exact cover s (z-s) 0 z (by ring) _ (Or.inr ⟨j,rfl⟩)
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact cover 0 z s (z-s) (by ring) _ (Or.inl ⟨j,rfl⟩)
  exact cover 0 z s (z-s) (by ring) _ (Or.inr ⟨j,rfl⟩)

private theorem union_rows {U V W : Type*} [Fintype U] [Fintype V]
    (e : U ⊕ (V ⊕ W) ≃ Λ) :
    (Finset.univ.image (e ∘ Sum.inl) ∪ Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl)) =
      Finset.univ.image (e ∘ Equiv.sumAssoc U V W ∘ Sum.inl) := by
  ext y
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr i,rfl⟩
  rintro ⟨i|i,rfl⟩
  · exact Or.inl ⟨i,rfl⟩
  exact Or.inr ⟨i,rfl⟩

set_option maxHeartbeats 1800000 in
theorem chronological_aggregate_marginal {K : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (v : Λ → ℝ) (κ L R z l : ℝ)
    (F : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hl : 0 < l) (hκ : 0 ≤ κ)
    (hL : L ≤ 0) (hR : 0 ≤ R) (hz₁ : L ≤ z) (hz₂ : z ≤ R)
    (hK : ⌊l+l⌋₊ ≤ K)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let U := Fin K₁ ⊕ I₁
    let V := Fin K₂ ⊕ I₂
    let W := ReservoirOutside K₁ K₂ O₁ O₂ Z
    let m := tiltedPoolExpect (K := K) (I := I) (O := O) v l (-l*κ*z) F
    Fintype.card (Fin K ⊕ I) = Fintype.card (U ⊕ V) →
    Fintype.card (Fin K ⊕ O) = Fintype.card W →
    let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let slot := mergeRefSlots l a b o ha hb ho
    let v₀ (r : D) := paddedScores (slot r.1) r.2 v
    let A (r : D) := paddedRow (slot r.1) r.2 Sum.inl 0
    let B (r : D) := paddedRow (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
    let ν (r : D) := Measure.pi (fun i => startOneTripleMeasure (v₀ r i) κ L R)
    ∀ s : ℝ, (∑ r : D, mergeRefWeight l r *
      (∫ x, F (A r (fun i => startOneTripleAStrict (x i) s) ∪
        B r (fun i => startOneTripleBStrict s (x i) (z-s))) ∂ν r)) = m := by
  intro U V W m hUV hW D slot v₀ A B ν s
  let j := Equiv.sumAssoc U V W
  have hB' : Set.InjOn (fun i => (Sum.inr (b i) : U ⊕ V)) (Finset.range ⌊l+l⌋₊ : Set ℕ) :=
    fun _ hi _ hj he => hb hi hj (Sum.inr.inj he)
  refine Eq.trans ?_ (reordered_pool_expectation j v F _ o l (-l*κ*z) hB' ho hUV hW hK)
  let G (e : U ⊕ (V ⊕ W) ≃ Λ) := F (Finset.univ.image (e ∘ j ∘ Sum.inl))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  let H (e : U ⊕ (V ⊕ W) ≃ Λ) (x : Fin n.val → StartOneTriple) :=
    G ((permuteMarkedPositions (slot n) (fun i => strictReadOrientation 0 z (x i))).trans e)
  let v' (e : U ⊕ (V ⊕ W) ≃ Λ) (i : Fin n.val) (u : Fin 3) := v (e (slot n (i,u)))
  trans resetCountMass l n * (𝔼 e : U ⊕ (V ⊕ W) ≃ Λ,
    ∫ x, H e x ∂Measure.pi (fun i => startOneTripleMeasure (v' e i) κ L R))
  · rw [Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change mergeRefWeight l (n,e) * _ = resetCountMass l n *
      ((∫ x, H e x ∂Measure.pi (fun i => startOneTripleMeasure (v' e i) κ L R)) / _)
    unfold v'
    rw [← padded_integral (slot n) e v κ L R (hL.trans hR) hκ (H e),← mul_div_assoc,
      mul_comm (resetCountMass l n),mul_div_assoc,mul_comm]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ n.isLt)
    have h₁ := shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)
    have h₂ := shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)
    apply congrArg F
    refine (chronological_read_union (slot n) e Sum.inl (Sum.inr ∘ Sum.inl) x s z h₁ h₂
      (fun i => ⟨a i.val,rfl⟩) (fun i => ⟨b i.val,rfl⟩)).trans ?_
    let σ := fun i : Fin n.val => strictReadOrientation 0 z (x i.succ)
    rw [padded_row_read (slot n) e Sum.inl 0 h₁ σ _ (fun i => strict_read_orientation_left 0 z _),
      padded_row_read (slot n) e (Sum.inr ∘ Sum.inl) 1 h₂ σ _
        (fun i => strict_read_orientation_right 0 z _)]
    exact union_rows _
  · unfold H v'
    rw [strict_chronological_position_density (slot n) v κ L R 0 z hL hR
      (by simpa using hz₁) (by simpa using hz₂) hκ G (fun e i σ =>
        hu (e (slot n (i,σ 0))) (e (slot n (i,σ 1))) (e (slot n (i,σ 2))))]
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    congr 2
    apply Finset.sum_congr rfl
    intro e _
    apply congrArg (G e * ·)
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    have h₁ : slot n (i,1) = .inr (.inl (b i.val)) := rfl
    have h₂ : slot n (i,2) = .inr (.inr (o i.val)) := rfl
    dsimp only
    rw [h₁,h₂]
    simp only [j,Equiv.sumAssoc_apply_inl_inr,Equiv.sumAssoc_apply_inr]
    field_simp [hl.ne']
    ring
end
end WindowMerge
