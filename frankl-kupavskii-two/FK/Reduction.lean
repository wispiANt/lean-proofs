module

public import FK.Propagation

@[expose] public section

open Finset UniformEMC
namespace FK

variable {n k : ℕ}

/-- It suffices to bound the shifted families and the families just before a
shift creates a two-point cover. Maximizing first rules out a drop in matching
number in any shift that still has covering number greater than two. -/
theorem reduce_shift (hk : 2 ≤ k) (hn : 3*k ≤ n) {b : ℕ}
    (base : ∀ F : Finset (Finset (Fin n)), Admissible k F → Shifted F → F.card ≤ b)
    (stop : ∀ F : Finset (Finset (Fin n)), Admissible k F →
      ∀ i j : Fin n, i < j → ∀ a c : Fin n, a ≠ c →
      (∀ X ∈ shift i j F, a ∈ X ∨ c ∈ X) → F.card ≤ b)
    (F : Finset (Finset (Fin n))) (h : Admissible k F) : F.card ≤ b := by
  classical
  let S := (univ : Finset (Finset (Finset (Fin n)))).filter (Admissible k)
  have mem (G) : G ∈ S ↔ Admissible k G := by simp [S]
  obtain ⟨G,hg,hmax⟩ := exists_max_image S card ⟨F,(mem F).mpr h⟩
  refine (hmax _ ((mem F).mpr h)).trans ?_
  suffices ∀ A : Finset (Finset (Fin n)), Admissible k A → A.card = G.card → A.card ≤ b from
    this G ((mem G).mp hg) rfl
  intro A
  refine shift_induction (P := fun B => Admissible k B → B.card = G.card → B.card ≤ b)
    (fun B hs hb _ => base B hb hs) ?_ A
  intro B i j hij ih hb he
  have hu := sized_shift (i := i) (j := j) hb.uniform
  have ht := EMC.noThree_of_uniform (by omega) hu ((EMC.noThreeDistinct hb.noThree).shift i j)
  rcases extend_or_cover (by omega) (by omega) hu ht with ⟨C,hc,ac⟩|⟨a,c,hac,cov⟩
  · have eq : shift i j B = C := eq_of_subset_of_card_le hc (by
      rw [card_shift,he]
      exact hmax _ ((mem C).mpr ac))
    rw [← eq] at ac
    simpa only [card_shift] using ih ac (by rw [card_shift,he])
  · exact stop B hb i j hij a c hac cov

/-- An obstruction to shifting is a three-point cover in the original family. -/
theorem cover_before_shift {F : Finset (Finset (Fin n))} {i j a c : Fin n}
    (cov : ∀ X ∈ shift i j F, a ∈ X ∨ c ∈ X) :
    ∀ X ∈ F, a ∈ X ∨ c ∈ X ∨ j ∈ X := by
  intro X hx
  by_cases hj : j ∈ X
  · exact Or.inr (Or.inr hj)
  have hfix : shiftSet i j X = X := by simp [shiftSet,hj]
  exact (cov X (mem_shift.mpr (Or.inl ⟨hx,hfix.symm ▸ hx⟩))).imp_right Or.inl

theorem hm_step (hk : 3 ≤ k) (hm : 3*k ≤ n)
    (del : HMUpper n k) (link : HMUpper n (k-1))
    (stop : ∀ F : Finset (Finset (Fin (n+1))), Admissible k F →
      ∀ i j : Fin (n+1), i < j → ∀ a c : Fin (n+1), a ≠ c →
      (∀ X ∈ shift i j F, a ∈ X ∨ c ∈ X) → F.card ≤ hmSize (n+1) k) :
    HMUpper (n+1) k :=
  reduce_shift (by omega) (by omega) (fun _ h hs => shifted_step hk hm del link h hs) stop

end FK
