module

public import Joined.MergerPoolSampling
public import Joined.Tree.RepartitionBinarySchedule

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Each pair is represented by the address with a zero at the
chosen coordinate. -/
def repartitionPairAddress {d : ℕ} (j : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  if x j then repartitionPartner j x else x

theorem repartition_pair_address_spec {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    repartitionPairAddress j x j = false ∧
      repartitionPairAddress j (repartitionPartner j x) = repartitionPairAddress j x := by
  cases h : x j <;> simp [repartitionPairAddress,repartitionPartner,h,
    (repartition_partner_involution j).1 x]

theorem repartition_pair_address_fiber {d : ℕ} (j : Fin d) (x y : Fin d → Bool) :
    repartitionPairAddress j x = repartitionPairAddress j y ↔
      x = y ∨ x = repartitionPartner j y := by
  constructor
  · intro h
    cases hx : x j <;> cases hy : y j <;> simp only [repartitionPairAddress,hx,hy,Bool.false_eq_true,ite_true,ite_false] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [← h,(repartition_partner_involution j).1])
    · exact Or.inl ((repartition_partner_involution j).1.injective h)
  · rintro (rfl | rfl)
    · rfl
    · exact (repartition_pair_address_spec j y).2

/-- A complete stage disjointly replaces the two rows of every pair
by a chosen half and its complement. -/
def repartitionStageRows {m d : ℕ} (j : Fin d) (A : (Fin d → Bool) → Row m)
    (B : (Fin d → Bool) → Row m) (x : Fin d → Bool) : Row m :=
  let y := repartitionPairAddress j x
  if x j then (A y ∪ A (repartitionPartner j y)) \ B y else B y

theorem repartition_stage_rows_union {m d : ℕ} (j : Fin d) (A B : (Fin d → Bool) → Row m)
    (hB : ∀ y, y j = false → B y ⊆ A y ∪ A (repartitionPartner j y))
    (x : Fin d → Bool) :
    repartitionStageRows j A B x ∪ repartitionStageRows j A B (repartitionPartner j x) =
      A x ∪ A (repartitionPartner j x) := by
  have h (y : Fin d → Bool) (hy : y j = false) :
      B y ∪ ((A y ∪ A (repartitionPartner j y)) \ B y) = A y ∪ A (repartitionPartner j y) :=
    union_sdiff_of_subset (hB y hy)
  have haddr := (repartition_pair_address_spec j x).2
  cases hx : x j
  · have hx' : repartitionPartner j x j = true := by simp [repartitionPartner,hx]
    have he : repartitionPairAddress j x = x := by simp [repartitionPairAddress,hx]
    simp only [repartitionStageRows,hx,hx',Bool.false_eq_true,ite_true,ite_false,haddr,he]
    exact h x hx
  · have hx' : repartitionPartner j x j = false := by simp [repartitionPartner,hx]
    have he : repartitionPairAddress j x = repartitionPartner j x := by simp [repartitionPairAddress,hx]
    simp only [repartitionStageRows,hx,hx',Bool.false_eq_true,ite_true,ite_false,haddr,he,
      (repartition_partner_involution j).1 x]
    have he' := h (repartitionPartner j x) hx'
    rw [(repartition_partner_involution j).1 x] at he'
    calc
      _ = B (repartitionPartner j x) ∪ ((A (repartitionPartner j x) ∪ A x) \ B (repartitionPartner j x)) :=
        union_comm ..
      _ = A (repartitionPartner j x) ∪ A x := he'
      _ = _ := union_comm ..

set_option maxHeartbeats 490000 in
/-- A stage preserves disjointness and sizes for all addressed rows.
This condition is pathwise, so arbitrary dependencies among choices
of the halves preserve the uniform order marginal after relabeling. -/
theorem repartition_stage_rows_disjoint {m d k : ℕ} (j : Fin d) (A B : (Fin d → Bool) → Row m)
    (hA : ∀ x, (A x).card = k) (hd : Pairwise (fun x y => Disjoint (A x) (A y)))
    (hB : ∀ y, y j = false → B y ∈ (A y ∪ A (repartitionPartner j y)).powersetCard k) :
    (∀ x, (repartitionStageRows j A B x).card = k) ∧
      Pairwise (fun x y => Disjoint (repartitionStageRows j A B x) (repartitionStageRows j A B y)) := by
  have hi := (repartition_partner_involution j).1
  have hne := (repartition_partner_involution j).2.1
  have hsub (x : Fin d → Bool) : repartitionStageRows j A B x ⊆
      A (repartitionPairAddress j x) ∪ A (repartitionPartner j (repartitionPairAddress j x)) := by
    unfold repartitionStageRows
    split
    · exact sdiff_subset
    · exact (mem_powersetCard.mp (hB _ (repartition_pair_address_spec j x).1)).1
  refine ⟨?_,?_⟩
  · intro x
    let y := repartitionPairAddress j x
    obtain ⟨hy,hyc⟩ := mem_powersetCard.mp (hB y (repartition_pair_address_spec j x).1)
    have hU : (A y ∪ A (repartitionPartner j y)).card = 2*k := by
      rw [card_union_of_disjoint (hd (Ne.symm (hne y))),hA,hA,two_mul]
    change (if x j then (A y ∪ A (repartitionPartner j y)) \ B y else B y).card = k
    split
    · rw [card_sdiff_of_subset hy,hU,hyc]; omega
    · exact hyc
  · intro x y hxy
    let u := repartitionPairAddress j x
    let v := repartitionPairAddress j y
    have hu : u j = false := (repartition_pair_address_spec j x).1
    have hv : v j = false := (repartition_pair_address_spec j y).1
    by_cases h : u = v
    · have he : x = repartitionPartner j y := ((repartition_pair_address_fiber j x y).mp h).resolve_left hxy
      have hb : (repartitionPartner j y) j = !(y j) := by simp [repartitionPartner]
      change Disjoint (if x j then (A u ∪ A (repartitionPartner j u)) \ B u else B u)
        (if y j then (A v ∪ A (repartitionPartner j v)) \ B v else B v)
      cases hy : y j <;> simp only [he,hb,hy,h,Bool.not_true,Bool.not_false,ite_true,ite_false]
      · exact disjoint_sdiff.symm
      · exact disjoint_sdiff
    have h₁ : u ≠ repartitionPartner j v := by
      intro he
      have ht := congrFun he j
      simp [hu,hv,repartitionPartner] at ht
    have h₂ : repartitionPartner j u ≠ v := by
      intro he
      have ht := congrFun he j
      simp [hu,hv,repartitionPartner] at ht
    have h₃ : repartitionPartner j u ≠ repartitionPartner j v := fun he => h (hi.injective he)
    refine Disjoint.mono (hsub x) (hsub y) ?_
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd h,hd h₁⟩,
      disjoint_union_right.mpr ⟨hd h₂,hd h₃⟩⟩

end WindowTree
