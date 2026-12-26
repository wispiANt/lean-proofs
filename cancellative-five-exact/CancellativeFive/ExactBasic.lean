module

public import CancellativeFive.ExactStatement

@[expose] public section

namespace CancellativeFive

open Finset

variable {n : ℕ} {H : Finset (Finset (Fin n))}

theorem partsEquiv (n : ℕ) : Nonempty ((Σ i : Fin 5, Parts n i) ≃ Fin n) := by
  apply Fintype.card_eq.mp
  simp [Parts, Fintype.card_sigma, Fin.sum_univ_succ]
  omega

/-- Both admissibility and cardinality, with no lower bound on n. -/
theorem BalancedFamily.spec (h : BalancedFamily H) : Valid H ∧ H.card = P n := by
  classical
  obtain ⟨g,rfl⟩ := h
  let edge := fun f : (i : Fin 5) → Parts n i => Finset.univ.image fun i => g ⟨i,f i⟩
  have mem (f : (i : Fin 5) → Parts n i) (i : Fin 5) (v : Parts n i) :
      g ⟨i,v⟩ ∈ edge f ↔ f i = v := by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,he⟩ := Sigma.mk.inj (g.injective hj)
      exact eq_of_heq he
    · rintro rfl
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have inj : Function.Injective edge := by
    intro f h he
    funext i
    apply (mem f i (h i)).mp
    rw [he,mem]
  have good : Valid (Finset.univ.image edge) := by
    constructor
    · intro E h
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
      unfold edge
      rw [Finset.card_image_of_injective]
      · simp
      · exact fun _ _ h => (Sigma.mk.inj (g.injective h)).1
    · intro A ha B hb C hc e
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hc
      apply congrArg edge
      funext i
      have step (w : Parts n i) := Finset.ext_iff.mp e (g ⟨i,w⟩)
      simp only [Finset.mem_union,mem] at step
      rcases (step (u i)).mp (.inr rfl) with h|h
      · rcases (step (v i)).mpr (.inr rfl) with k|k
        · exact h.symm.trans k
        · exact k
      · exact h.symm
  refine ⟨good, ?_⟩
  change (univ.image edge).card = P n
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_pi]
  simp [Parts, P, ← Fin.prod_univ_eq_prod_range (fun i => (n+i)/5) 5]

theorem balanced_exists (n : ℕ) : ∃ H : Finset (Finset (Fin n)), BalancedFamily H := by
  obtain ⟨g⟩ := partsEquiv n
  exact ⟨_, g, rfl⟩

theorem exact_le_five (hn : n ≤ 5) :
    ex₅ n = P n ∧ ∀ H : Finset (Finset (Fin n)), Valid H →
      H.card ≤ P n ∧ (H.card = P n ↔ BalancedFamily H) := by
  have he : ex₅ n = P n := by
    rcases hn.eq_or_lt with rfl | h
    · exact five
    · exact (belowFive h).1.trans (belowFive h).2.symm
  refine ⟨he, fun H hv => ⟨(upper hv).trans_eq he, ?_, fun h => h.spec.2⟩⟩
  intro hh
  obtain ⟨B,hB⟩ := balanced_exists n
  suffices H = B by rwa [this]
  have full (E : Finset (Fin n)) (h : E.card = 5) : E = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simpa [h])
  apply eq_of_subset_of_card_le _ (by rw [hh, hB.spec.2])
  intro E hE
  have hp : 0 < B.card := by rw [hB.spec.2, ← hh]; exact card_pos.mpr ⟨E,hE⟩
  obtain ⟨F,hF⟩ := card_pos.mp hp
  rwa [full E (hv.1 _ hE), ← full F (hB.spec.1.1 _ hF)]

end CancellativeFive
