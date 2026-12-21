module

public import TreeSwitchZero.SquareFree
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section


/-! Wu and Yang, proof of Theorem 1.2 from Theorem 2.4, specialized to
unit capacities. It suffices to extract a squarefree coefficient of P H,
without expanding H or identifying a particular minor. -/
namespace TreeSwitchZero
open MvPolynomial Finset

/-- The paired column version of the coefficient identity in §2.
Each row has two distinct assigned nonzero columns, exhausting all columns. -/
def PairedCoefficient : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I (I × Bool) ℝ),
    (∀ i b, A i (i,b) ≠ 0) →
    ∃ H : MvPolynomial (I × Bool) ℝ,
      (H * ∏ i, form A (fun j => (X j : MvPolynomial (I × Bool) ℝ)) i).coeff
        (Finsupp.indicator univ (fun _ _ => 1)) = 1

variable {I V : Type} [Fintype I] [Fintype V]

theorem paired_columns (A : Matrix I V ℝ)
    (h : ∀ s : Finset I, 2 * s.card ≤ (cols A s).card) :
    ∃ e : (I × Bool) ↪ V, ∀ i b, A i (e (i,b)) ≠ 0 := by
  classical
  let t := fun p : I × Bool => univ.filter fun j => A p.1 j ≠ 0
  have hall (s : Finset (I × Bool)) : s.card ≤ (s.biUnion t).card := by
    have sub : s ⊆ (s.image Prod.fst) ×ˢ (univ : Finset Bool) :=
      fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
    have eq : cols A (s.image Prod.fst) = s.biUnion t := by
      ext j
      simp [mem_cols, t]
    rw [← eq]
    refine le_trans ?_ (h _)
    have le := card_le_card sub
    rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm] at le
    exact le
  obtain ⟨e, inj, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨⟨e, inj⟩, fun i b => (mem_filter.mp (he (i,b))).2⟩

theorem minor_of_coefficient [DecidableEq I] (A : Matrix I V ℝ)
    (m : V →₀ ℕ) (H : MvPolynomial V ℝ) (hm : ∀ j, m j ≤ 1)
    (htop : (H * ∏ i, form A (fun j => (X j : MvPolynomial V ℝ)) i).coeff m = 1) :
    ∃ e : I ↪ V, (A.submatrix id e).permanent ≠ 0 := by
  classical
  let J := Ideal.span (Set.range fun i : V => (X i : MvPolynomial V ℝ)^2)
  let f := Ideal.Quotient.mkₐ ℝ J
  refine minor_of_product A (fun i => f (X i)) ?_ ?_
  · intro i
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  · intro hz
    have bad : f (∏ i, form A (fun j => (X j : MvPolynomial V ℝ)) i) = 0 := by
      simp only [form, map_prod, map_sum, map_mul, AlgHom.commutes]
      exact hz
    have hh := square_zero_coeff hm (Ideal.Quotient.eq_zero_iff_mem.mp bad) H
    exact one_ne_zero (htop.symm.trans hh)

theorem strong_of_coefficient (h : PairedCoefficient) : StrongMinor := by
  intro I V _ _ _ A ha
  obtain ⟨e, he⟩ := paired_columns A ha
  obtain ⟨H, htop⟩ := h (A.submatrix id e) he
  obtain ⟨g, hg⟩ := minor_of_coefficient (A.submatrix id e) _ H
    (fun j => by simp) htop
  exact ⟨g.trans e, hg⟩

end TreeSwitchZero
