module

public import Brualdi.Switch

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- The corresponding rows and the corresponding columns have equal sums. -/
def SameMargins (A B : Board r c) : Prop :=
  (∀ i, (∑ x, (A i x).toNat) = ∑ x, (B i x).toNat) ∧
  (∀ x, (∑ i, (A i x).toNat) = ∑ i, (B i x).toNat)

/-- Incoming rows of a column in the signed difference. -/
def plus (A B : Board r c) (x : Fin c) : Finset (Fin r) :=
  Finset.univ.filter fun i => A i x = true ∧ B i x = false

private theorem sum_swap {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → Bool) (x y : α) (hx : g x = f y) (hy : g y = f x)
    (h : ∀ z, z ≠ x → z ≠ y → g z = f z) :
    (∑ z, (f z).toNat) = ∑ z, (g z).toNat := by
  rw [← Equiv.sum_comp (Equiv.swap x y) (fun z => (f z).toNat)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzx : z = x
  · simp [hzx, hx]
  by_cases hzy : z = y
  · simp [hzy, hy]
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, h z hzx hzy]

theorem SwitchPath.margins {A B : Board r c} {n : ℕ} (h : SwitchPath A B n) :
    SameMargins A B := by
  induction h with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @cons A B n i j x y hij hxy hix hjx hjy hiy _ ih =>
    constructor
    · intro l
      refine Eq.trans ?_ (ih.1 l)
      by_cases hli : l = i
      · subst l
        apply sum_swap _ _ x y
        · simp [flipCells, rectCells, hix, hiy]
        · simp [flipCells, rectCells, hix, hiy]
        · intro z hzx hzy
          simp [flipCells, rectCells, hzx, hzy]
      by_cases hlj : l = j
      · subst l
        apply sum_swap _ _ x y
        · simp [flipCells, rectCells, hjx, hjy]
        · simp [flipCells, rectCells, hjx, hjy]
        · intro z hzx hzy
          simp [flipCells, rectCells, hzx, hzy]
      simp [flipCells, rectCells, hli, hlj]
    · intro z
      refine Eq.trans ?_ (ih.2 z)
      by_cases hzx : z = x
      · subst z
        apply sum_swap _ _ i j
        · simp [flipCells, rectCells, hix, hjx]
        · simp [flipCells, rectCells, hix, hjx]
        · intro l hli hlj
          simp [flipCells, rectCells, hli, hlj]
      by_cases hzy : z = y
      · subst z
        apply sum_swap _ _ i j
        · simp [flipCells, rectCells, hiy, hjy]
        · simp [flipCells, rectCells, hiy, hjy]
        · intro l hli hlj
          simp [flipCells, rectCells, hli, hlj]
      simp [flipCells, rectCells, hzx, hzy]

private theorem signed_balance {α : Type*} [Fintype α] (f g : α → Bool)
    (h : (∑ a, (f a).toNat) = ∑ a, (g a).toNat) :
    (Finset.univ.filter fun a => f a = true ∧ g a = false).card =
      (Finset.univ.filter fun a => g a = true ∧ f a = false).card := by
  have aux (a : α) :
      (f a).toNat + (if g a = true ∧ f a = false then 1 else 0) =
      (g a).toNat + (if f a = true ∧ g a = false then 1 else 0) := by
    cases f a <;> cases g a <;> decide
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) (fun a _ => aux a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole, h] at hs
  simpa using (Nat.add_left_cancel hs).symm

theorem SameMargins.balance {A B : Board r c} (h : SameMargins A B) :
    (∀ i, rowCount (plus A B) i = rowCount (plus B A) i) ∧
    (∀ x, (plus A B x).card = (plus B A x).card) := by
  constructor
  · intro i
    simp only [rowCount, plus, Finset.mem_filter, Finset.mem_univ, true_and]
    exact_mod_cast signed_balance (A i) (B i) (h.1 i)
  · intro x
    exact signed_balance (fun i => A i x) (fun i => B i x) (h.2 x)

end BipartiteFeedback
