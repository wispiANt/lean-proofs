module

public import PendantWheel.Projection

@[expose] public section

noncomputable section
open Function Finset Classical
namespace PendantWheel
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def hubs (G : SimpleGraph V) := univ.filter (Universal G)

@[simp] theorem mem_hubs {a : V} : a ∈ hubs G ↔ Universal G a := by simp [hubs]

private def idx (i : I) : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

/-- Use one universal vertex as hub and the other four as internal path vertices. -/
theorem five (size : 8 ≤ Fintype.card V) (many : 5 ≤ (hubs G).card) :
    step F G = ⊤ := by
  let emb := (Fin.castLEEmb (show 5 ≤ Fintype.card (hubs G) by rw [Fintype.card_coe]; exact many)).trans
    (Fintype.equivFin (hubs G)).symm.toEmbedding
  let e : Fin 5 → V := fun i => (emb i).val
  have inj : Injective e := fun _ _ h => emb.injective (Subtype.ext h)
  have u (i) : Universal G (e i) := mem_hubs.mp (emb i).property
  apply top_unique
  intro x y ne
  change x ≠ y at ne
  by_cases old : G.Adj x y
  · exact .inl old
  have ex (i) : e i ≠ x := fun h => old ((show Universal G x by rw [← h]; exact u i) y ne)
  have ey (i) : e i ≠ y := fun h => old ((show Universal G y by rw [← h]; exact u i) x ne.symm).symm
  let r (i : I) := if i = 0 then x else if i = 5 then y else e (idx i)
  have ri : Injective r := by
    intro i j h
    have key : ∀ i j : I, i ≠ 0 → i ≠ 5 → j ≠ 0 → j ≠ 5 → idx i = idx j → i = j := by unfold idx; decide
    unfold r at h
    split_ifs at h <;> first
      | exact False.elim (ne h)
      | exact False.elim (ne h.symm)
      | exact False.elim (ex _ h)
      | exact False.elim (ex _ h.symm)
      | exact False.elim (ey _ h)
      | exact False.elim (ey _ h.symm)
      | (apply key _ _ _ _ _ _ (inj h) <;> assumption)
      | exact Eq.trans (by assumption) (Eq.symm (by assumption))
  have mid (i : I) (h : i ≠ 0) (k : i ≠ 5) : Universal G (r i) := by
    simp only [r,ite_eq_right h,ite_eq_right k]; exact u _
  refine liftRim size (u 0) (r := r) ⟨ri,rfl,rfl,?_⟩ ?_
  · intro i j ij
    have bounds : ∀ i j : I, i.val + 1 = j.val → i ≠ j ∧ i ≠ 5 ∧ j ≠ 0 ∧ (i = 0 → j ≠ 5) := by decide
    obtain ⟨hne,hi,hj,hk⟩ := bounds i j ij
    have nij := ri.ne hne
    by_cases h : i = 0
    ·
      exact (mid j hj (hk h) _ nij.symm).symm
    · exact mid i h hi _ nij
  · intro i
    unfold r
    split_ifs
    · exact ex _
    · exact ey _
    · intro eq
      have aux : ∀ i : I, i ≠ 0 → i ≠ 5 → (0 : Fin 5) ≠ idx i := by unfold idx; decide
      exact aux i (by assumption) (by assumption) (inj eq)

/-- Each exceptional block consumes one unit of the remaining budget k.
A quiet block already contains a fixed point of the projected dynamics. -/
theorem upperAux {n : ℕ} (size : 7 ≤ n) (K : SimpleGraph (Fin (n+1)))
    (k t : ℕ) (budget : 5 ≤ (hubs (run F K t)).card + k) :
    Fixed F K (t + k * (M C n + 2) + 1) := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at *
    have eq : run F K (t+1) = ⊤ := five (by simp; omega) budget
    apply le_antisymm _ (grows _ _)
    rw [eq]; exact le_top
  | succ k ih =>
    rw [Nat.succ_mul]
    by_cases q : ∀ i ≤ M C n, Quiet (run F K (t+i))
    · exact later F K (quietBlock size t q) (by omega)
    unfold Quiet at q
    push Not at q
    obtain ⟨i,hi,x,y,f,w,_,bad⟩ := q
    have strict : hubs (run F K t) ⊂ hubs (run F K (t+i+2)) := by
      constructor
      · intro a ha
        exact mem_hubs.mpr ((mem_hubs.mp ha).mono (increasing F K (by omega)))
      · intro sub
        have new : Universal (run F K (t+i+2)) (f hub) := twoRounds w
        exact bad ((mem_hubs.mp (sub (mem_hubs.mpr new))).mono (increasing F K (by omega)))
    have := card_lt_card strict
    exact later F K (ih (t+i+2) (by omega)) (by omega)

theorem upper {n : ℕ} (size : 7 ≤ n) : M F (n+1) ≤ 5 * (M C n + 2) + 1 := by
  apply M_le
  intro K
  simpa using upperAux size K 5 0 (by omega)

end PendantWheel
