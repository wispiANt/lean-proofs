module
public import KSDouble
@[expose] public section

/-! Concrete witnesses and order independence for the packing statement. -/
namespace KSDouble
open Finset KS
noncomputable section
variable {V : Type} [Fintype V] {E H J : V → V → Prop} {k m : ℕ}

theorem packing_max (E : V → V → Prop) :
    ∃ S, Packing E S ∧ S.card = packingNumber E := by
  classical
  let C := (univ : Finset (Finset V)).filter (Packing E)
  have empty : Packing E ∅ := ⟨Equiv.refl _,fun x => False.elim (notMem_empty _ x.property)⟩
  obtain ⟨S,hs,eq⟩ := exists_mem_eq_sup C ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩ Finset.card
  exact ⟨S,(mem_filter.mp hs).2,eq.symm⟩

omit [Fintype V] in
theorem confluence (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    (p : Peels E H k) (h : Terminal H) (q : Peels E J m) (j : Terminal J) :
    H = J ∧ k = m := by
  obtain ⟨eq,t⟩ := KS.confluence (peels_double sym irr p) ((terminal_iff (peels_sym sym p)).mp h)
    (peels_double sym irr q) ((terminal_iff (peels_sym sym q)).mp j)
  exact ⟨eq,by omega⟩

theorem packing_bound (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    (p : Peels E H k) {S : Finset V} (w : Packing E S) :
    S.card + isolates H (2*k) ≤ Fintype.card V := by
  classical
  have b := peeling_bound (peels_double sym irr p) rfl
  have l := w.le_nu
  omega

/-- One fixed permutation packs the predicted number of vertices for
every completed peeling order. Its orbits have no fixed points. -/
theorem attains_witness {n : ℕ} {E : Fin n → Fin n → Prop}
    (irr : ∀ i, ¬ E i i) (att : Attains E) :
    ∃ (S : Finset (Fin n)) (σ : Equiv.Perm ↥S), (∀ x : ↥S, E x (σ x)) ∧ (∀ x, σ x ≠ x) ∧
      ∀ H k, Peels E H k → Terminal H → S.card + isolates H (2*k) = n := by
  obtain ⟨S,⟨σ,hσ⟩,hs⟩ := packing_max E
  exact ⟨S,σ,hσ,fun x eq => irr x (by simpa [eq] using hσ x),
    fun H k p h => by rw [hs]; exact att H k p h⟩

end
end KSDouble
