module

public import SarvateZhang.ConsLocal
public import SarvateZhang.G6

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open BryantHorsley
open scoped Classical

/-- A multiset prefill with unit pair capacities is a partial Steiner triple system. -/
private theorem asPSTS {s : ℕ} {D : Blocks (Fin s)} (hD : IsTripleSystem D)
    (hcap : ∀ x y, x ≠ y → pairMultiplicity D x y ≤ 1) :
    ∃ P : PSTS (Fin s), P.blocks.val = D := by
  classical
  have hcard (b : Finset (Fin s)) (hb : b ∈ D) : b.card = 3 :=
    isTripleSystem_iff_mem.mp hD b hb
  have hnodup : D.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro b
    by_cases hb : b ∈ D
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < b.card by rw [hcard b hb]; decide)
      have hf : x ∈ b ∧ y ∈ b := ⟨hx, hy⟩
      have hle := Multiset.count_le_card b (D.filter fun b => x ∈ b ∧ y ∈ b)
      rw [Multiset.count_filter_of_pos (p := fun c => x ∈ c ∧ y ∈ c) hf] at hle
      exact hle.trans (hcap x y hxy)
    · simp [Multiset.count_eq_zero.mpr hb]
  have hval : D.toFinset.val = D := Multiset.toFinset_val D |>.trans (Multiset.dedup_eq_self.mpr hnodup)
  refine ⟨⟨D.toFinset, fun {_} hb => hcard _ (Multiset.mem_toFinset.mp hb), ?_⟩, hval⟩
  intro b c x y hb hc hxy hbx hby hcx hcy
  have hf : (D.toFinset.filter fun b => x ∈ b ∧ y ∈ b).card ≤ 1 := by
    change (D.toFinset.val.filter fun b => x ∈ b ∧ y ∈ b).card ≤ 1
    rw [hval]
    exact hcap x y hxy
  exact Finset.card_le_one_iff.mp hf (Finset.mem_filter.mpr ⟨hb, hbx, hby⟩)
    (Finset.mem_filter.mpr ⟨hc, hcx, hcy⟩)

/-- Embed a prefill on the new points and remove exactly its blocks. -/
private theorem fillFromPrefill {n s : ℕ} (hv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3)
    (hsize : 2*s+1 ≤ n+s) (F : Fin s → Fin s → Prop) {D : Blocks (Fin s)}
    (hD : IsTripleSystem D)
    (hcount : ∀ x y, x ≠ y → pairMultiplicity D x y = if F x y then 0 else 1) :
    ∃ A, IsLocalFill (n := n) 1 (fun x y => if F x y then 1 else 0) A := by
  classical
  obtain ⟨P, hP⟩ := asPSTS hD (fun x y hxy => by rw [hcount x y hxy]; split <;> omega)
  obtain ⟨B, hB, ⟨f⟩⟩ := lemma7_5 s (n+s) hv hsize P
  let M := D.map (Finset.map f.points)
  have hM : M ≤ B.blocks.val := by
    change D.map (Finset.map f.points) ≤ B.blocks.val
    rw [← hP]
    let g : Finset (Fin s) ↪ Finset (Fin (n+s)) := ⟨_, Finset.map_injective f.points⟩
    change (P.blocks.map g).val ≤ B.blocks.val
    exact Finset.val_le_iff.mpr (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      exact f.block_mem ha)
  let R := Set.range f.points
  let r : Fin s ≃ R := Equiv.ofInjective f.points f.points.injective
  let C : Set (Fin (n+s)) := Rᶜ
  have hr : Fintype.card R = s := by simpa using (Fintype.card_congr r).symm
  have hc : Fintype.card C = n := by
    change Fintype.card {x // x ∉ R} = n
    rw [Fintype.card_subtype_compl (· ∈ R), Fintype.card_fin, hr]
    omega
  let c : Fin n ≃ C := Fintype.equivOfCardEq (by simpa using hc.symm)
  let e : Fin n ⊕ Fin s ≃ Fin (n+s) :=
    ((Equiv.sumComm (Fin n) (Fin s)).trans (Equiv.sumCongr r c)).trans (Equiv.Set.sumCompl R)
  have hout (i : Fin n) : e (.inl i) ∉ Set.range f.points := (c i).property
  have hin (i : Fin s) : e (.inr i) = f.points i := rfl
  have hone (x y : Fin (n+s)) (hxy : x ≠ y) : pairMultiplicity B.blocks.val x y = 1 := by
    obtain ⟨b, hb, hx, hy⟩ := hB hxy
    change (B.blocks.filter fun b => x ∈ b ∧ y ∈ b).card = 1
    rw [Finset.card_eq_one]
    refine ⟨b, Finset.ext fun a => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hax, hay⟩
      exact B.pair_unique ha hb hxy hax hay hx hy
    · rintro rfl
      exact ⟨hb, hx, hy⟩
  refine ⟨(B.blocks.val - M).map (Finset.map e.symm.toEmbedding), ⟨?_, ?_⟩⟩
  · apply (isTripleSystem_map _ _).2
    exact (isTripleSystem_iff_mem.mpr fun b hb => B.triple hb).of_le (Multiset.sub_le_self _ _)
  · intro x y hxy
    have hne := fun h => hxy (e.injective h)
    have hp := pairMultiplicity_map e.symm.toEmbedding (B.blocks.val - M) (e x) (e y)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hp
    rw [hp, pairMultiplicity_sub hM, hone _ _ hne]
    cases x with
    | inl i => cases y <;> rw [pairMultiplicity_map_of_not_mem_range _ _ (hout i)] <;> rfl
    | inr i =>
      cases y with
      | inl j =>
        rw [pairMultiplicity_comm M, pairMultiplicity_map_of_not_mem_range _ _ (hout j)]
        rfl
      | inr j =>
        rw [hin, hin, pairMultiplicity_map, hcount i j (fun h => hxy (congrArg Sum.inr h))]
        change 1 - (if F i j then 0 else 1) = (if F i j then 1 else 0)
        split <;> rfl

/-- Fill a local star-and-matching factor on any labeling of the new points. -/
theorem fillLocalFactor {n t s : ℕ} (ht : 6 ≤ t) (hd : 3 ∣ t)
    (hv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3) (hsize : 2*s+1 ≤ n+s)
    (e : ((Fin t × Fin 2) ⊕ Fin 4) ≃ Fin s) :
    ∃ A, IsLocalFill (n := n) 1 (fun x y => if LocalFactorEdge (e.symm x) (e.symm y) then 1 else 0) A := by
  obtain ⟨D, hD, hp⟩ := prefillLocalFactor ht hd e
  exact fillFromPrefill hv hsize _ hD hp

#print axioms fillLocalFactor

end SarvateZhang
