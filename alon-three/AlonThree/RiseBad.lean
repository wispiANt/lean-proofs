module

public import AlonThree.RiseCount

@[expose] public section

/-! # Faults and extra deletions in a rise

A unit is faulty if any block in that unit sees a bad erasure.
Omitting a whole unit per extra deletion preserves the entire allowance
of the surviving blocks for interference from the senders.
-/

namespace AlonThree.Rise

variable {C V : Type} [DecidableEq C] [DecidableEq V] [Fintype V] [Fintype C]
    {D s L loss : ℕ} {G : SimpleGraph V} (B : Block V G s L loss)

noncomputable def faults (E : Finset (C × Fin D × V)) : Finset C := by
  classical
  exact Finset.univ.filter fun c => ∃ d, B.bad (part E c d)

@[simp] theorem mem_faults {E : Finset (C × Fin D × V)} {c : C} :
    c ∈ faults B E ↔ ∃ d, B.bad (part E c d) := by
  classical
  simp [faults]

theorem faults_mono {E F : Finset (C × Fin D × V)} (h : E ⊆ F) :
    faults B E ⊆ faults B F := by
  intro c hc
  obtain ⟨d, hd⟩ := (mem_faults B).mp hc
  exact (mem_faults B).mpr ⟨d, B.increasing
    (fun _ hv => mem_part.mpr (h (mem_part.mp hv))) hd⟩

@[simp] theorem faults_empty : faults (C := C) (D := D) B ∅ = ∅ := by
  ext c
  simp [part, B.good_empty]

theorem pad_faults (E extra : Finset (C × Fin D × V)) {M H : ℕ}
    (hf : (faults B E).card ≤ M) (he : extra.card ≤ 2 * M)
    (hm : 3 * M ≤ H) (hh : H ≤ Fintype.card C) :
    ∃ X : Finset C, X.card = H ∧ (∀ c ∉ X, ∀ d, ¬B.bad (part E c d)) ∧
      ∀ u ∈ extra, u.1 ∈ X := by
  have size : (faults B E ∪ extra.image Prod.fst).card ≤ H := by
    apply (Finset.card_union_le _ _).trans
    have h' : (extra.image Prod.fst).card ≤ extra.card := Finset.card_image_le
    omega
  obtain ⟨X, sub, _, card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) size (by simpa using hh)
  refine ⟨X, card, ?_, ?_⟩
  · intro c hc d hd
    exact hc (sub (Finset.mem_union_left _ ((mem_faults B).mpr ⟨d, hd⟩)))
  · exact fun u hu => sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))

end AlonThree.Rise
