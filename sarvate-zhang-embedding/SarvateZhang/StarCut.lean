module

public import SarvateZhang.MatchingLayers
public import SarvateZhang.Graph

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- A cut of a perfect matching removes the edge at a and joins both
of its endpoints to c. This adds two leaves to the matching edge at c. -/
theorem exists_starCut {s : ℕ} (hs : s % 2 = 0) (hsize : 4 ≤ s)
    (p : Fin s → Fin s) (hp : Function.Involutive p) (hfix : ∀ x, p x ≠ x)
    (c a : Fin s) (hca : c ≠ a) (hcap : c ≠ p a) :
    ∃ A : Alloc s, A.Valid ∧ A.shape = .star ∧
      ∀ x y, A.mult x y + MG.edge a (p a) x y =
        (if p x = y then 1 else 0) + MG.edge c a x y + MG.edge c (p a) x y := by
  let f : Fin 4 → Fin s := ![c, p c, a, p a]
  have hpc_a : p c ≠ a := fun h => hcap ((hp c).symm.trans (congrArg p h))
  have hpc_pa : p c ≠ p a := fun h => hca (hp.injective h)
  have hfi : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
    all_goals exact (by tauto : False).elim
  let H : Fin 4 ↪ Fin s := ⟨f, hfi⟩
  have hr (x : Fin s) : x ∈ Set.range H ↔ x = c ∨ x = p c ∨ x = a ∨ x = p a := by
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [H, f]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hout (x : Fin s) (hx : x ∉ Set.range H) : p x ∉ Set.range H := by
    intro h
    apply hx
    rw [hr] at h ⊢
    rcases h with h | h | h | h
    all_goals have he := congrArg p h
    all_goals rw [hp x] at he
    · exact Or.inr (Or.inl he)
    · exact Or.inl (he.trans (hp c))
    · exact Or.inr (Or.inr (Or.inr he))
    · exact Or.inr (Or.inr (Or.inl (he.trans (hp a))))
  obtain ⟨A, hshape, hA, hhead, htail⟩ := Alloc.exists_of_partner .star ⟨hs, hsize⟩ H p
    (fun x hx => ⟨hout x hx, hfix x, hp x⟩)
  refine ⟨A, hA, hshape, ?_⟩
  have hmiss (x y : Fin s) (hx : x ∉ Set.range H) :
      A.mult x y + MG.edge a (p a) x y =
        (if p x = y then 1 else 0) + MG.edge c a x y + MG.edge c (p a) x y := by
    rw [htail x hx]
    rw [hr] at hx
    push Not at hx
    simp [MG.edge, MG.arc, hx]
  intro x y
  by_cases hx : x ∈ Set.range H
  · by_cases hy : y ∈ Set.range H
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have hh : A.mult (H i) (H j) = Shape.star.mult i.val j.val := hhead i j
      rw [hh]
      have hne (z : Fin s) : z ≠ p z := (hfix z).symm
      fin_cases i <;> fin_cases j <;>
        simp [H, f, MG.edge, MG.arc, hp c, hp a, hfix, hne, hca, hcap, hpc_a, hpc_pa,
          hca.symm, hcap.symm, hpc_a.symm, hpc_pa.symm, Shape.mult, Shape.head,
          Shape.start]
    · rw [Alloc.mult_comm, MG.edge_swap, MG.edge_swap, MG.edge_swap, hmiss _ _ hy]
      have hmatch : p x = y ↔ p y = x :=
        ⟨fun h => h ▸ hp x, fun h => h ▸ hp y⟩
      rw [MG.edge_swap c a y x, MG.edge_swap c (p a) y x]
      simp only [hmatch]
  · exact hmiss _ _ hx

#print axioms exists_starCut

end SarvateZhang
