module

public import BryantHorsley.Main
public import SarvateZhang.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open BryantHorsley
open scoped Classical

/-- Singleton groups on the left and one hole on the right. -/
def IsSingletonHoleGDD {t w : ℕ} (B : Blocks (Fin t ⊕ Fin w)) : Prop :=
  IsTripleSystem B ∧ ∀ x y, x ≠ y →
    pairMultiplicity B x y = match x, y with
      | .inr _, .inr _ => 0
      | _, _ => 1

private theorem psts_filter_pairs {V : Type*} [DecidableEq V] (P : PSTS V)
    (S : Finset (Finset V)) (hS : S ⊆ P.blocks) {x y : V} (hxy : x ≠ y) :
    pairMultiplicity S.val x y = if PSTS.coveredBy S x y then 1 else 0 := by
  classical
  change (S.filter fun b => x ∈ b ∧ y ∈ b).card = _
  by_cases h : PSTS.coveredBy S x y
  · rw [if_pos h, Finset.card_eq_one]
    obtain ⟨b, hb, hx, hy⟩ := h
    refine ⟨b, Finset.ext fun c => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hcx, hcy⟩
      exact P.pair_unique (hS hc) (hS hb) hxy hcx hcy hx hy
    · rintro rfl
      exact ⟨hb, hx, hy⟩
  · rw [if_neg h, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb, hx, hy⟩ := Finset.mem_filter.mp hb
    exact h ⟨b, hb, hx, hy⟩

/-- Delete a complete subsystem, and label its complement by singleton groups. -/
theorem singletonHoleGDD_exists {t w : ℕ} (hw : w % 6 = 1 ∨ w % 6 = 3)
    (hv : (t + w) % 6 = 1 ∨ (t + w) % 6 = 3) (hsize : w + 1 ≤ t) :
    ∃ B, IsSingletonHoleGDD (t := t) (w := w) B := by
  classical
  let E : PSTS (Fin 1) := ⟨∅, by simp, by simp⟩
  have hsmall : ∃ A : PSTS (Fin w), A.Complete := by
    by_cases h : w = 1
    · subst w
      exact ⟨E, by intro x y hxy; exact (hxy (Subsingleton.elim x y)).elim⟩
    · obtain ⟨A, hA, _⟩ := lemma7_5 1 w hw (by omega) E
      exact ⟨A, hA⟩
  obtain ⟨A, hA⟩ := hsmall
  obtain ⟨P, hP, ⟨f⟩⟩ := lemma7_5 w (t+w) hv (by omega) A
  let R := Set.range f.points
  let S := P.blocks.filter fun b => ¬ ∀ z ∈ b, z ∈ R
  have hS : S ⊆ P.blocks := fun _ hb => (Finset.mem_filter.mp hb).1
  have hmiss {x y : Fin (t+w)} (hxy : x ≠ y) (hx : x ∈ R) (hy : y ∈ R) :
      ¬ PSTS.coveredBy S x y := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨c, hc, ha, hb⟩ := hA (fun h => hxy (congrArg f.points h))
    rintro ⟨d, hd, hx, hy⟩
    have he := P.pair_unique (hS hd) (f.block_mem hc) hxy hx hy
      (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
    exact (Finset.mem_filter.mp hd).2 (fun z hz => by
      rw [he] at hz
      obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hz
      exact ⟨q, hq⟩)
  have hhit {x y : Fin (t+w)} (hxy : x ≠ y) (h : ¬ (x ∈ R ∧ y ∈ R)) :
      PSTS.coveredBy S x y := by
    obtain ⟨b, hb, hx, hy⟩ := hP hxy
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, fun hf => h ⟨hf x hx, hf y hy⟩⟩, hx, hy⟩
  let r : Fin w ≃ R := Equiv.ofInjective f.points f.points.injective
  let C : Set (Fin (t+w)) := Rᶜ
  have hr : Fintype.card R = w := by simpa using (Fintype.card_congr r).symm
  have hc : Fintype.card C = t := by
    change Fintype.card {x // x ∉ R} = t
    rw [Fintype.card_subtype_compl (· ∈ R), Fintype.card_fin, hr]
    omega
  let c : Fin t ≃ C := Fintype.equivOfCardEq (by simpa using hc.symm)
  let e : (Fin t ⊕ Fin w) ≃ Fin (t+w) :=
    ((Equiv.sumComm (Fin t) (Fin w)).trans (Equiv.sumCongr r c)).trans (Equiv.Set.sumCompl R)
  have hl (i : Fin t) : e (.inl i) ∉ R := (c i).property
  have hh (i : Fin w) : e (.inr i) ∈ R := (r i).property
  refine ⟨S.val.map (Finset.map e.symm.toEmbedding), ⟨?_, ?_⟩⟩
  · apply (isTripleSystem_map _ _).2
    exact isTripleSystem_iff_mem.mpr fun b hb => P.triple (hS (show b ∈ S from hb))
  · intro x y hxy
    have hne : e x ≠ e y := fun h => hxy (e.injective h)
    -- Transport the count back to the completed system's labels.
    have hp := pairMultiplicity_map e.symm.toEmbedding S.val (e x) (e y)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hp
    rw [hp, psts_filter_pairs P S hS hne]
    cases x with
    | inl i => cases y <;> exact if_pos (hhit hne fun h => hl i h.1)
    | inr i =>
      cases y with
      | inl j => exact if_pos (hhit hne fun h => hl j h.2)
      | inr j => exact if_neg (hmiss hne (hh i) (hh j))

#print axioms singletonHoleGDD_exists

/-- Groups of size two on the left, and a group of size four on the right. -/
def IsTwoFourGDD {t : ℕ} (B : Blocks ((Fin t × Fin 2) ⊕ Fin 4)) : Prop :=
  IsTripleSystem B ∧ ∀ x y, x ≠ y →
    pairMultiplicity B x y = match x, y with
      | .inl a, .inl b => if a.1 = b.1 then 0 else 1
      | .inr _, .inr _ => 0
      | _, _ => 1

private def threeBlocks : Blocks ((Fin 3 × Fin 2) ⊕ Fin 4) :=
  let p (i : Fin 6) : (Fin 3 × Fin 2) ⊕ Fin 4 :=
    .inl (⟨i.val % 3, by omega⟩, ⟨i.val / 3, by omega⟩)
  let lift (j : Fin 4) (edges : List (Fin 6 × Fin 6)) :
      List (Finset ((Fin 3 × Fin 2) ⊕ Fin 4)) :=
    edges.map fun (a,b) => {p a, p b, Sum.inr j}
  let blocks : List (Finset ((Fin 3 × Fin 2) ⊕ Fin 4)) :=
    lift 0 [(0,1),(2,4),(3,5)] ++ lift 1 [(0,2),(1,3),(4,5)] ++
    lift 2 [(0,4),(1,5),(2,3)] ++ lift 3 [(0,5),(1,2),(3,4)]
  blocks

private def sixBlocks : Blocks ((Fin 6 × Fin 2) ⊕ Fin 4) :=
  let p (i : Fin 12) : (Fin 6 × Fin 2) ⊕ Fin 4 :=
    .inl (⟨i.val % 6, by omega⟩, ⟨i.val / 6, by omega⟩)
  let lift (j : Fin 4) (edges : List (Fin 12 × Fin 12)) :=
    edges.map fun (a,b) => ({p a, p b, Sum.inr j} : Finset _)
  let blocks : List (Finset ((Fin 6 × Fin 2) ⊕ Fin 4)) :=
    (List.finRange 12).map (fun i => {p i, p (i+1), p (i+3)}) ++
    lift 0 [(0,4),(1,5),(2,9),(3,8),(6,10),(7,11)] ++
    lift 1 [(0,5),(1,8),(2,7),(3,10),(4,9),(6,11)] ++
    lift 2 [(0,7),(1,6),(2,10),(3,11),(4,8),(5,9)] ++
    lift 3 [(0,8),(1,9),(2,6),(3,7),(4,11),(5,10)]
  blocks

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem twoFourGDD_three : IsTwoFourGDD threeBlocks := by
  unfold IsTwoFourGDD IsTripleSystem pairMultiplicity
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem twoFourGDD_six : IsTwoFourGDD sixBlocks := by
  unfold IsTwoFourGDD IsTripleSystem pairMultiplicity
  decide +kernel

#print axioms twoFourGDD_three
#print axioms twoFourGDD_six

end SarvateZhang
