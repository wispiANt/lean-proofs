module

public import ShanLinear.Count
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ShanLinear
open Finset

variable {P I : Type} [DecidableEq P] [DecidableEq I] [Fintype I]

/-- Host points forced by an assignment of every uncovered point. -/
def forced (U : Finset P) (f : U → I) (i : I) : Finset P :=
  (univ.filter fun x : U => f x = i).map (Function.Embedding.subtype _)

omit [DecidableEq P] in
theorem forced_total (U : Finset P) (f : U → I) :
    ∑ i, (forced U f i).card = U.card := by
  simp only [forced, card_map]
  rw [← card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _), card_univ, Fintype.card_coe]

private theorem choice_bound (n k : ℕ) : n.choose k ≤ n^k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)) h

/-- Remove the points forced by one assignment. The residual sets determine
the entire outcome and have a fixed total size. -/
theorem completions (H R : I → Finset P) (E : Finset (I → Finset P))
    {d K : ℕ} (hk : ∀ i, (H i).card = K)
    (good : ∀ g ∈ E, ∀ i, R i ⊆ g i ∧ g i ⊆ H i ∧ (g i).card = d) :
    E.card ≤ K ^ (Fintype.card I * d - ∑ i, (R i).card) := by
  by_cases ne : E.Nonempty
  · obtain ⟨g₀, hg₀⟩ := ne
    have le (i : I) : (R i).card ≤ d :=
      (card_le_card (good g₀ hg₀ i).1).trans_eq (good g₀ hg₀ i).2.2
    let D := fun i => d - (R i).card
    let L := fun i => powersetCard (D i) (H i)
    have hinj : E.card ≤ (Fintype.piFinset L).card := by
      apply card_le_card_of_injOn (fun g i => g i \ R i)
      · intro g hg
        apply Fintype.mem_piFinset.mpr
        intro i
        obtain ⟨sub, inside, sz⟩ := good g hg i
        exact mem_powersetCard.mpr ⟨(sdiff_subset).trans inside,
          by rw [card_sdiff_of_subset sub, sz]⟩
      · intro g hg h hh eq
        funext i
        have e : g i \ R i = h i \ R i := congrFun eq i
        exact (sdiff_union_of_subset (good g hg i).1).symm.trans
          ((congrArg (· ∪ R i) e).trans (sdiff_union_of_subset (good h hh i).1))
    have total : (∑ i, D i) + (∑ i, (R i).card) = Fintype.card I * d := by
      rw [← sum_add_distrib]
      simp only [D, Nat.sub_add_cancel (le _), sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    apply hinj.trans
    rw [Fintype.card_piFinset, ← total, Nat.add_sub_cancel, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro i _
    unfold L
    rw [card_powersetCard, hk]
    exact choice_bound _ _
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    exact Nat.zero_le _

/-- Count all tuples of d-subsets covering U. Multiple assignments of the
same point to different possible hosts can only increase the upper bound. -/
theorem assignment_count (H : I → Finset P) (U : Finset P)
    (E : Finset (I → Finset P)) {d K : ℕ} (hk : ∀ i, (H i).card = K)
    (valid : ∀ g ∈ E, ∀ i, g i ⊆ H i ∧ (g i).card = d)
    (covers : ∀ g ∈ E, ∀ x ∈ U, ∃ i, x ∈ g i) :
    E.card ≤ (∏ x : U, (univ.filter fun i => x.val ∈ H i).card) *
      K^(Fintype.card I * d - U.card) := by
  classical
  let A := Fintype.piFinset fun x : U => univ.filter fun i => x.val ∈ H i
  let G := fun f : U → I => E.filter fun g => ∀ i, forced U f i ⊆ g i
  have sub : E ⊆ A.biUnion G := by
    intro g hg
    choose f hf using fun x : U => covers g hg x x.property
    refine mem_biUnion.mpr ⟨f, Fintype.mem_piFinset.mpr (fun x =>
      mem_filter.mpr ⟨mem_univ _, (valid g hg (f x)).1 (hf x)⟩), mem_filter.mpr ⟨hg, ?_⟩⟩
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    rw [← (mem_filter.mp hx).2]
    exact hf x
  have bound (f : U → I) (_ : f ∈ A) :
      (G f).card ≤ K^(Fintype.card I * d - U.card) := by
    have h := completions H (forced U f) (G f) (d := d) hk
      (fun g hg i => ⟨(mem_filter.mp hg).2 i, valid g (mem_filter.mp hg).1 i⟩)
    rwa [forced_total] at h
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have h := sum_le_card_nsmul A (fun f => (G f).card) _ bound
  simpa only [A, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_id] using h

end ShanLinear
