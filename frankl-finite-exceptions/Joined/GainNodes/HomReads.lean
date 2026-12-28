module

public import Joined.GainNodes.PairSide
public import Joined.GainNodes.TripleLaw
public import Joined.WindowHomogeneous.FixedSpace

@[expose] public section

/-! The rows of the merge experiment as functions of the letters, for the positions of the pair. -/

open MeasureTheory Finset WindowMerge WindowPair WindowHomogeneous
open scoped BigOperators ENNReal

namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem edgeMark_moved {u a t : ℝ} (ht : |t| ≤ u) :
    Moved (edgeMark u a) t ↔ (if a < 0 then ¬(a < t) else a < t) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have h₀ : ¬Moved (GainNodes.noMark u) t := not_moved_noMark ht
  unfold edgeMark
  by_cases k₁ : a < -u
  · rw [ite_eq_left k₁,ite_eq_left (show a < 0 by linarith)]
    exact iff_of_false h₀ (not_not.mpr (by linarith))
  rw [ite_eq_right k₁]
  by_cases k₂ : a < 0
  · rw [ite_eq_left k₂,ite_eq_left k₂]
    unfold Moved
    split_ifs with k <;> dsimp only
    · exact iff_of_false (by linarith) (not_not.mpr (by linarith))
    · rw [neg_le_neg_iff,not_lt]
  rw [ite_eq_right k₂,ite_eq_right k₂]
  push Not at k₂
  by_cases k₃ : a ≤ u
  · rw [ite_eq_left k₃]
    unfold Moved
    split_ifs with k <;> dsimp only
    · exact Iff.rfl
    · exact iff_of_false (by linarith) (by linarith)
  · rw [ite_eq_right k₃]
    push Not at k₃
    exact iff_of_false h₀ (by linarith)

theorem toEdges_A {u t : ℝ} (ht : |t| ≤ u) (x : StartOneTriple) :
    letterA (toEdges u x).1 (toEdges u x).2 t = startOneTripleAStrict x t := by
  obtain ⟨e,i,a⟩ := x
  have h₀ : ¬Moved (GainNodes.noMark u) t := not_moved_noMark ht
  have h₁ := edgeMark_moved (a := a) ht
  obtain ⟨p₀,p₁,p₂⟩ := swAB_apply
  obtain ⟨q₀,q₁,q₂⟩ := swBO_apply
  rw [strictA_eq]
  unfold letterA toEdges
  fin_cases i
  · simp [h₀]
  · by_cases ha : a < 0 <;> by_cases hb : a < t <;>
      simp [ha,hb,h₁,Equiv.trans_apply,p₀,p₁]
  · by_cases ha : a < 0 <;> simp [ha,h₀,Equiv.trans_apply,q₀]

theorem toEdges_B {u s z : ℝ} (hs : |s| ≤ u) (hz : |z| ≤ u) (x : StartOneTriple) :
    letterB (toEdges u x).1 (toEdges u x).2 s z = startOneTripleBStrict s x (z-s) := by
  obtain ⟨e,i,a⟩ := x
  have h₀ : ¬Moved (GainNodes.noMark u) s := not_moved_noMark hs
  have h₀' : ¬Moved (GainNodes.noMark u) z := not_moved_noMark hz
  have h₁ := edgeMark_moved (a := a) hs
  have h₂ := edgeMark_moved (a := a) hz
  obtain ⟨p₀,p₁,p₂⟩ := swAB_apply
  obtain ⟨q₀,q₁,q₂⟩ := swBO_apply
  rw [strictB_eq,show s+(z-s) = z by ring]
  unfold letterB toEdges
  fin_cases i
  · simp [h₀,h₀']
  · by_cases ha : a < 0 <;> by_cases hb : a < s <;>
      simp [ha,hb,h₁,h₀',Equiv.trans_apply,p₀,p₁]
  · by_cases ha : a < 0 <;> by_cases hb : a < z <;>
      simp [ha,hb,h₀,h₂,Equiv.trans_apply,q₁,q₂]

theorem toEdges_excl {u s z : ℝ} (hs : |s| ≤ u) (hz : |z| ≤ u) (x : StartOneTriple) :
    ¬(Moved (toEdges u x).2.1 s ∧ Moved (toEdges u x).2.2 z) := by
  have h₁ : ¬Moved (GainNodes.noMark u) s := not_moved_noMark hs
  have h₂ : ¬Moved (GainNodes.noMark u) z := not_moved_noMark hz
  unfold toEdges
  split_ifs <;> simp [h₁,h₂]

/-- A bijection with given values. -/
theorem exists_equiv {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {f : ι → α} {g : ι → β}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Fintype.card α = Fintype.card β) : ∃ π : α ≃ β, ∀ i, π (f i) = g i := by
  classical
  let e₀ := Fintype.equivOfCardEq h
  let a : ι ≃ {b // ∃ i, e₀ (f i) = b} := Equiv.ofBijective (fun i => ⟨e₀ (f i),i,rfl⟩)
    ⟨fun i j hij => hf (e₀.injective (congrArg Subtype.val hij)),fun ⟨b,i,hi⟩ => ⟨i,Subtype.ext hi⟩⟩
  let c : ι ≃ {b // ∃ i, g i = b} := Equiv.ofBijective (fun i => ⟨g i,i,rfl⟩)
    ⟨fun i j hij => hg (congrArg Subtype.val hij),fun ⟨b,i,hi⟩ => ⟨i,Subtype.ext hi⟩⟩
  refine ⟨e₀.trans (a.symm.trans c).extendSubtype,fun i => ?_⟩
  rw [Equiv.trans_apply,Equiv.extendSubtype_apply_of_mem _ _ ⟨i,rfl⟩]
  have : a.symm ⟨e₀ (f i),i,rfl⟩ = i := a.symm_apply_eq.mpr rfl
  simp only [Equiv.trans_apply,this]
  rfl

variable {d k N : ℕ}

/-- The slot of the merge experiment for a slot of the pair. -/
def slotIx (n : ℕ) (i : ↥(slotSet d (range n))) : Fin n :=
  ⟨i.1.val,by have := i.2; simpa [slotSet] using this⟩

theorem slotIx_inj (n : ℕ) : Function.Injective (slotIx (d := d) n) := fun i j h =>
  Subtype.ext (Fin.ext (by simpa [slotIx] using h))

theorem slotIx_surj {n : ℕ} (hn : n ≤ d) (i : Fin n) : ∃ j : ↥(slotSet d (range n)),
    slotIx n j = i := ⟨⟨⟨i.val,by omega⟩,by simp [slotSet]⟩,rfl⟩

section
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W]

/-- The positions of the pair and those of the merge correspond, with the slots. -/
theorem pos_equiv {n : ℕ} (slot : (Fin n × Fin 3) ↪ U ⊕ (V ⊕ W))
    (h₁ : ∀ i j, (∃ x, slot (i,j) = .inl x) ↔ j = 0)
    (h₂ : ∀ i j, (∃ x, slot (i,j) = .inr (.inl x)) ↔ j = 1)
    (hU : Fintype.card U = d) (hV : Fintype.card V = d) (hW : Fintype.card W = d+k) :
    ∃ π : PPos d k ≃ U ⊕ (V ⊕ W), (∀ (i : ↥(slotSet d (range n))) j,
        π (slotPos (i,j)) = slot (slotIx n i,j)) ∧ (∀ p, p ∈ rowA d k ↔ ∃ x, π p = .inl x) ∧
          ∀ p, p ∈ rowB d k ↔ ∃ x, π p = .inr (.inl x) := by
  have h₃ (i : Fin n) : ∃ x, slot (i,2) = .inr (.inr x) := by
    rcases hs : slot (i,2) with x | x | x
    · exact absurd ((h₁ i 2).mp ⟨x,hs⟩) (by decide)
    · exact absurd ((h₂ i 2).mp ⟨x,hs⟩) (by decide)
    · exact ⟨x,rfl⟩
  choose a ha using fun i => (h₁ i 0).mpr rfl
  choose b hb using fun i => (h₂ i 1).mpr rfl
  choose o ho using h₃
  have ia : Function.Injective a := fun i j h => by
    have := slot.injective ((ha i).trans ((congrArg _ h).trans (ha j).symm)); simpa using this
  have ib : Function.Injective b := fun i j h => by
    have := slot.injective ((hb i).trans ((congrArg (fun x => Sum.inr (Sum.inl x)) h).trans
      (hb j).symm)); simpa using this
  have io : Function.Injective o := fun i j h => by
    have := slot.injective ((ho i).trans ((congrArg (fun x => Sum.inr (Sum.inr x)) h).trans
      (ho j).symm)); simpa using this
  have hv : Function.Injective fun i : ↥(slotSet d (range n)) => i.1 := Subtype.val_injective
  obtain ⟨πA,hA⟩ := exists_equiv (f := fun i : ↥(slotSet d (range n)) => (.inl i.1 : Fin d ⊕ Fin 0))
    (Sum.inl_injective.comp hv) (ia.comp (slotIx_inj n)) (by simp [hU])
  obtain ⟨πB,hB⟩ := exists_equiv (f := fun i : ↥(slotSet d (range n)) => (.inl i.1 : Fin d ⊕ Fin 0))
    (Sum.inl_injective.comp hv) (ib.comp (slotIx_inj n)) (by simp [hV])
  obtain ⟨πO,hO⟩ := exists_equiv (f := fun i : ↥(slotSet d (range n)) => (.inl i.1 : Fin d ⊕ Fin k))
    (Sum.inl_injective.comp hv) (io.comp (slotIx_inj n)) (by simp [hW])
  refine ⟨Equiv.sumCongr πA (Equiv.sumCongr πB πO),fun i j => ?_,fun p => ?_,fun p => ?_⟩
  · fin_cases j
    · exact (congrArg Sum.inl (hA i)).trans (ha _).symm
    · exact (congrArg (fun x => Sum.inr (Sum.inl x)) (hB i)).trans (hb _).symm
    · exact (congrArg (fun x => Sum.inr (Sum.inr x)) (hO i)).trans (ho _).symm
  · rcases p with p | p | p <;> simp [rowA]
  · rcases p with p | p | p <;> simp [rowB]

/-- A padded row in the positions of the pair. -/
theorem padded_letters {n : ℕ} (hn : n ≤ d) (slot : (Fin n × Fin 3) ↪ U ⊕ (V ⊕ W))
    (π : PPos d k ≃ U ⊕ (V ⊕ W))
    (hπ : ∀ (i : ↥(slotSet d (range n))) j, π (slotPos (i,j)) = slot (slotIx n i,j))
    (e : PPos d k ≃ Fin N) {J : Type} [Fintype J] (row : J → U ⊕ (V ⊕ W)) (S : Finset (PPos d k))
    (hS : ∀ p, p ∈ S ↔ ∃ j, row j = π p) (c : Fin 3)
    (hc : ∀ (i : ↥(slotSet d (range n))) j, slotPos (i,j) ∈ S ↔ j = c) (x : Fin (n+1) → Fin 3) :
    paddedRow slot (π.symm.trans e) row c x =
      letterRow S (fun i : ↥(slotSet d (range n)) => slotPos (i,c)) e
        fun i => x (slotIx n i).succ := by
  ext y
  unfold paddedRow letterRow slotRead
  simp only [mem_image,mem_univ,true_and,Function.comp_apply,Equiv.trans_apply,mem_union,mem_map_equiv,
    mem_sdiff,not_exists]
  constructor
  · rintro ⟨j,rfl⟩
    by_cases hj : row j ∈ Set.range slot
    · obtain ⟨⟨i,t⟩,hi⟩ := hj
      obtain ⟨i',rfl⟩ := slotIx_surj hn i
      have ht : t = c := (hc i' t).mp ((hS _).mpr ⟨j,by rw [hπ,hi]⟩)
      subst ht
      right
      refine ⟨i',?_⟩
      rw [← hi,marked_apply,Equiv.swap_apply_left,← hπ,Equiv.symm_apply_apply]
    · left
      rw [unmarked_apply _ _ _ hj]
      refine ⟨(hS _).mpr ⟨j,by simp⟩,fun i hi => hj ⟨(slotIx n i,c),?_⟩⟩
      rw [← hπ,hi]; simp
  · rintro (⟨h₁,h₂⟩|⟨i,rfl⟩)
    · obtain ⟨j,hj⟩ := (hS _).mp h₁
      refine ⟨j,?_⟩
      have : row j ∉ Set.range slot := by
        rintro ⟨⟨i,t⟩,hi⟩
        obtain ⟨i',rfl⟩ := slotIx_surj hn i
        have hp : slotPos (i',t) = e.symm y := π.injective (by rw [hπ,hi,hj])
        have ht : t = c := (hc i' t).mp (hp ▸ h₁)
        subst ht
        exact h₂ i' hp
      rw [unmarked_apply _ _ _ this,hj]; simp
    · obtain ⟨j,hj⟩ := (hS _).mp ((hc i c).mpr rfl)
      refine ⟨j,?_⟩
      rw [hj,hπ,marked_apply,Equiv.swap_apply_left,← hπ,Equiv.symm_apply_apply]
end

end
end GainNodes
