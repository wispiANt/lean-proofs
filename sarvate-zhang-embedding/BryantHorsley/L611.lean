module

public import BryantHorsley.L67
public import BryantHorsley.L68
public import BryantHorsley.L610

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset BryantHorsley.Graph SG

universe u

variable {V X : Type u} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- In a `U`-good embedding, balance the new-side degrees and apply Lemma 6.10. -/
private theorem complete_of_full {A : PSTS V} {e : V ↪ X} {U : Finset X} {B : PSTS X}
    (h : SGood A e U B U) : A.EmbedsCompletelyAt (Fintype.card V + 1) := by
  classical
  obtain ⟨C, hr, hbal⟩ := PSTS.exists_balanced_repacking U B
  have hC := h.repack hr
  have hcard : U.card = Fintype.card V := by rw [hC.hU, card_map, card_univ]
  have hw := hC.c3.2
  have hinside : ∀ x ∈ U, ∀ y ∈ U, ¬ C.leave.Adj x y := by
    intro x hx y hy
    rw [hC.hU] at hx hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    exact fun hab => ((hC.c5 a b).mp hab).2 ⟨hC.mem_U a, hC.mem_U b⟩
  have hbip (x y : X) (hxy : C.leave.Adj x y) :
      (x ∈ U ∧ y ∈ Uᶜ) ∨ (x ∈ Uᶜ ∧ y ∈ U) := by
    simp only [mem_compl]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · exact False.elim (hinside x hx y hy hxy)
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact False.elim (hC.c7 x hx y hy hxy)
  have hcross : cross C.leave U = C.leave := by
    ext x y
    change (C.leave.Adj x y ∧ (x ∈ U ↔ y ∉ U)) ↔ C.leave.Adj x y
    refine ⟨And.left, fun hxy => ⟨hxy, ?_⟩⟩
    have hb := hbip x y hxy
    simp only [mem_compl] at hb
    tauto
  let t := U.card + 1 - Uᶜ.card
  have hsum : ∑ y ∈ Uᶜ, degree C.leave y = ∑ _y ∈ Uᶜ, t := by
    rw [← hcross, ← cross_compl C.leave U, ← cross_count, cross_compl]
    have he := hC.c9
    rw [induced_zero_iff.mpr hinside] at he
    simpa [t, hcard, Nat.mul_comm] using he
  have horder : Fintype.card X = U.card + Uᶜ.card := (card_add_card_compl U).symm
  have hpar (y : X) : degree C.leave y % 2 = t % 2 := by
    have hlo := hC.c3.1
    rw [C.leave_degree_parity, horder]
    dsimp [t]
    omega
  have hW (y : X) (hy : y ∈ Uᶜ) : degree C.leave y = t := by
    rcases lt_trichotomy (degree C.leave y) t with hlt | heq | hgt
    · have hle (z : X) (hz : z ∈ Uᶜ) : degree C.leave z ≤ t := by
        have hb := hbal (mem_compl.mp hz) (mem_compl.mp hy)
        have hp := hpar y
        omega
      exact False.elim (ne_of_lt (sum_lt_sum hle ⟨y, hy, hlt⟩) hsum)
    · exact heq
    · have hle (z : X) (hz : z ∈ Uᶜ) : t ≤ degree C.leave z := by
        have hb := hbal (mem_compl.mp hy) (mem_compl.mp hz)
        have hp := hpar y
        omega
      exact False.elim (ne_of_lt (sum_lt_sum hle ⟨y, hy, hgt⟩) hsum.symm)
  have hU (x : X) (hx : x ∈ U) : degree C.leave x ≤ t := by
    have hn : neighborsWithin C.leave U x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hinside x hx y (mem_neighborsWithin.mp hy).1 (mem_neighborsWithin.mp hy).2
    have hint : dU C.leave U x = 0 := by simp [dU, hn]
    have hd := dU_add_dX C.leave U x
    have hf := hC.c10 x hx
    rw [fv, hint] at hf
    dsimp [t]
    omega
  have hsize : 2 * U.card + 1 = Fintype.card V + (Fintype.card V + 1) := by omega
  obtain ⟨D, hD, ⟨f⟩⟩ := L610.lemma_6_10 C U Uᶜ disjoint_compl_right
    (fun x => by simpa only [mem_compl] using em (x ∈ U)) (by omega) hbip hW hU
  unfold PSTS.EmbedsCompletelyAt
  rw [← hsize]
  refine ⟨D, hD, ⟨⟨e.trans f.points, ?_⟩⟩⟩
  intro s hs
  simpa only [map_map] using f.block_mem (hC.emb s hs)

/-- Until `S = U`, either the new side grows or `S` grows, within the bounds of Definition 6.4. -/
private theorem complete_of_good {A : PSTS V} (hu : 9 ≤ Fintype.card V) (n : ℕ) :
    ∀ {X : Type u} [Fintype X] [DecidableEq X] {e : V ↪ X} {U S : Finset X} {B : PSTS X},
      SGood A e U B S → (Fintype.card V - 2 - Uᶜ.card) + (Fintype.card V - S.card) = n →
      A.EmbedsCompletelyAt (Fintype.card V + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ e U S B h hn
    classical
    by_cases hSU : S = U
    · subst S
      exact complete_of_full h
    have hcard : U.card = Fintype.card V := by rw [h.hU, card_map, card_univ]
    have hScard := card_le_card h.hS
    by_cases hall : ∀ x ∈ U, x ∉ S → Uᶜ.card ≤ dU B.leave U x
    · obtain ⟨D, hD, hw⟩ := lemma_6_7 hu h hSU hall
      let i : X ↪ Option X := ⟨some, Option.some_injective _⟩
      change (U.map i)ᶜ.card = Uᶜ.card + 1 at hw
      have hbound := hD.c3.2
      change (U.map i)ᶜ.card ≤ Fintype.card V - 2 at hbound
      apply ih _ ?_ hD rfl
      simp only [card_map]
      change (Fintype.card V - 2 - (U.map i)ᶜ.card) + (Fintype.card V - S.card) < n
      rw [hw] at hbound ⊢
      omega
    · push Not at hall
      obtain ⟨a, haU, haS, ha⟩ := hall
      have hd : dU B.leave U a = Uᶜ.card - 1 := by
        have := h.c13 a haU haS
        omega
      obtain ⟨D, hD⟩ := lemma_6_8 hu h (mem_sdiff.mpr ⟨haU, haS⟩) hd
      have hbound := card_le_card hD.hS
      apply ih _ ?_ hD rfl
      rw [card_insert_of_notMem haS] at hbound ⊢
      omega

/-- Lemma 6.11: a maximal partial Steiner triple system of order `u ≥ 9` with
`u ≡ 0, 1 (mod 3)`, maximum leave degree at most `u−3`, and at most `3u−21` leave edges
embeds in a Steiner triple system of order `2u+1`. -/
theorem lemma_6_11 (A : PSTS V) (hA : A.Maximal) (hu : 9 ≤ Fintype.card V)
    (hmod : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1)
    (hd : maxDegree A.leave ≤ Fintype.card V - 3)
    (he : edgeCount A.leave ≤ 3 * Fintype.card V - 21) :
    ∃ D : PSTS (Fin (2 * Fintype.card V + 1)), D.Complete ∧ Nonempty (A.Embedding D) := by
  rw [two_mul, Nat.add_assoc]
  change A.EmbedsCompletelyAt (Fintype.card V + 1)
  by_cases hlo : maxDegree A.leave < (Fintype.card V + 2) / 2
  · apply theorem_6_9 A hmod hlo
    exact capacity (by omega) (by omega)
  · obtain ⟨B, hB⟩ := lemma_6_5 A hA hu hmod (by omega) hd he
    exact complete_of_good hu _ hB rfl

#print axioms BryantHorsley.lemma_6_11

end BryantHorsley
