module

public import InducedPlanar.Inside

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829
namespace PlanarTuran

variable {W U : Type*} {F : SimpleGraph W} {H : SimpleGraph U}

def K5minus : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b : Fin 5 => s(a,b) ≠ s(0,1))

private theorem iso_of_same_order [Finite W] [Finite U] (e : F ⊴ H)
    (hc : Nat.card W = Nat.card U) : Nonempty (F ≃g H) := by
  cases nonempty_fintype W
  cases nonempty_fintype U
  obtain ⟨p⟩ := e
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  exact ⟨⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨p.injective,hc⟩),p.map_rel_iff⟩⟩

theorem all_orders_proof [Finite W] (F : SimpleGraph W) :
    (∀ n ≥ 3, inducedPlanarExtremalNumber n F = 3*n-6) ↔
    ¬ InClass F ∧ IsEmpty (F ≃g (⊤ : SimpleGraph (Fin 4))) ∧ IsEmpty (F ≃g K5minus) := by
  constructor
  · intro h
    refine ⟨(classification_proof F).2.2.mpr (fun n hn => h n (by omega)),⟨fun e => ?_⟩,⟨fun e => ?_⟩⟩
    · have he := inducedPlanarExtremalNumber_mono (n := 4) e.toEmbedding.isIndContained
      rw [h 4 (by decide),not_suffconditions_four_complete_four.1] at he
      omega
    have he := inducedPlanarExtremalNumber_mono (n := 5) e.toEmbedding.isIndContained
    have ht : inducedPlanarExtremalNumber 5 K5minus ≤ 8 :=
      not_suffconditions_five_complete_five_sub_edge.2.1
    rw [h 5 (by decide)] at he
    omega
  rintro ⟨h,no4,no5⟩ n hn
  by_cases h6 : 6 ≤ n
  · exact outside h n h6
  by_cases hc : (⊤ : SimpleGraph (Fin 4)) ⊑ F
  case neg => exact outside_no_four h hc n hn
  obtain ⟨c⟩ := hc
  refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn _) ?_
  refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n-2))
    (by simp; omega) (isTopologicallyPlanar_joinK2Path (n-2)) ?_ ?_
  · rintro ⟨p⟩
    have h1 := Nat.card_le_card_of_injective _ c.injective
    have h2 := Nat.card_le_card_of_injective _ p.injective
    simp only [Nat.card_fin,Nat.card_sum] at h1 h2
    by_cases hw : Nat.card W = 4
    · have emb : (⊤ : SimpleGraph (Fin 4)) ⊴ F := by
        refine ⟨⟨⟨c.toHom,c.injective⟩,?_⟩⟩
        intro i j
        exact ⟨fun e => (top_adj i j).mpr fun he => e.ne (congrArg c.toHom he),
          fun e => c.toHom.map_adj e⟩
      obtain ⟨e⟩ := iso_of_same_order emb (by simp [hw])
      exact no4.false e.symm
    have eq : n = 5 := by omega
    subst n
    obtain ⟨e⟩ := iso_of_same_order (show F ⊴ joinK2Path (5-2) from ⟨p⟩)
      (by rw [Nat.card_sum,Nat.card_fin,Nat.card_fin]; omega)
    have has : K5minus ⊴ joinK2Path (5-2) := by
      by_contra none
      have le := ncard_edgeSet_le_inducedPlanarExtremalNumber
        (isTopologicallyPlanar_joinK2Path (5-2)) (H := K5minus) none
      rw [joinK2Path_ncard_edgeSet (by decide),Nat.card_sum,Nat.card_fin,Nat.card_fin] at le
      have ht : inducedPlanarExtremalNumber 5 K5minus ≤ 8 :=
        not_suffconditions_five_complete_five_sub_edge.2.1
      exact absurd (le.trans ht) (by decide)
    obtain ⟨f⟩ := iso_of_same_order has (by simp)
    exact no5.false (e.trans f.symm)
  rw [joinK2Path_ncard_edgeSet (by omega)]
  omega

theorem eventually_iff_proof [Finite W] (F : SimpleGraph W) :
    (∃ N, ∀ n ≥ N, inducedPlanarExtremalNumber n F = 3*n-6) ↔ ¬ InClass F := by
  refine ⟨?_,fun h => ⟨6,outside h⟩⟩
  rintro ⟨N,h⟩
  exact (classification_proof F).2.1.mpr fun M => ⟨max N M,le_max_right _ _,h _ (le_max_left _ _)⟩


private theorem denominator {C e n : ℕ} (hc : 0 < C) :
    (e : ℚ) ≤ (3 - 1/(C : ℚ))*n ↔ C*e+n ≤ C*(3*n) := by
  have pos : (0 : ℚ) < C := by exact_mod_cast hc
  rw [sub_mul,div_mul_eq_mul_div,one_mul,le_sub_comm,div_le_iff₀ pos,
    sub_mul,le_sub_iff_add_le',mul_comm (e : ℚ),mul_comm (3*(n : ℚ))]
  exact_mod_cast Iff.rfl

/-- Universal form of the linear gap, with a positive rational constant. -/
theorem rational_gap_iff_proof [Finite W] (F : SimpleGraph W) :
    InClass F ↔ ∃ c : ℚ, 0 < c ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.IsTopologicallyPlanar → G.IsInducedSubgraphFree F →
      (G.edgeSet.ncard : ℚ) ≤ (3-c)*Nat.card V := by
  constructor
  · intro h
    obtain ⟨C,hc,he⟩ := inside h
    refine ⟨1/(C : ℚ),by positivity,?_⟩
    intro V _ G hp hf
    rw [denominator hc]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left C
      (ncard_edgeSet_le_inducedPlanarExtremalNumber hp hf)) _).trans (he _)
  rintro ⟨c,hc,h⟩
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hc
  let C := m+1
  have pos : 0 < C := Nat.succ_pos _
  have lt : 1/(C : ℚ) < c := by simpa [C] using hm
  apply Gap.inClass
  refine ⟨C,pos,fun n => ?_⟩
  have le : inducedPlanarExtremalNumber n F ≤ (C*(3*n)-n)/C := by
    apply inducedPlanarExtremalNumber_le_iff.mpr
    intro G hp hf
    have he := (h G hp hf).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left lt.le 3) (Nat.cast_nonneg _))
    rw [Nat.card_fin,denominator pos] at he
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    omega
  rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm _ C] at le
  have := Nat.le_mul_of_pos_left (3*n) pos
  omega

end PlanarTuran
