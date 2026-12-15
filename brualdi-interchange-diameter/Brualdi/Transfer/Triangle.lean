module

public import Brualdi.Margins

@[expose] public section

namespace BipartiteFeedback

/-- The number of ones strictly below the main diagonal. -/
def below {n : ℕ} (A : Board n n) : ℕ :=
  ∑ i : Fin n, ∑ x : Fin n, if x.val < i.val then (A i x).toNat else 0

/-- If both new ones are below the diagonal, so was at least one old one. -/
private theorem below_step {n : ℕ} (A : Board n n) (i j x y : Fin n)
    (hij : i ≠ j) (hxy : x ≠ y) (hix : A i x = true) (hjx : A j x = false)
    (hjy : A j y = true) (hiy : A i y = false) :
    below (flipCells A (rectCells i j x y)) ≤ below A + 1 := by
  let S := rectCells i j x y
  let weight (M : Board n n) (p : Fin n × Fin n) :=
    if p.2.val < p.1.val then (M p.1 p.2).toNat else 0
  have decomp (M : Board n n) :
      below M = (∑ p ∈ S, weight M p) + ∑ p ∈ Sᶜ, weight M p := by
    rw [Finset.sum_add_sum_compl, Fintype.sum_prod_type]
    rfl
  have outside : (∑ p ∈ Sᶜ, weight (flipCells A S) p) = ∑ p ∈ Sᶜ, weight A p := by
    apply Finset.sum_congr rfl
    rintro ⟨l, z⟩ hp
    simp [weight, flipCells, Finset.mem_compl.mp hp]
  have inside : (∑ p ∈ S, weight (flipCells A S) p) ≤ (∑ p ∈ S, weight A p) + 1 := by
    simp [S, rectCells, weight, flipCells, hij, hij.symm, hxy, hix, hjx, hjy, hiy]
    split_ifs <;> omega
  change below (flipCells A S) ≤ below A + 1
  rw [decomp, decomp A, outside]
  omega

/-- Any legal switch path can increase the count below the diagonal by at
most its length. -/
theorem below_path {n k : ℕ} {A B : Board n n} (h : SwitchPath A B k) :
    below B ≤ below A + k := by
  induction h with
  | refl => exact le_rfl
  | @cons A B m i j x y hij hxy hix hjx hjy hiy _ ih =>
    have hs := below_step A i j x y hij hxy hix hjx hjy hiy
    omega

end BipartiteFeedback
