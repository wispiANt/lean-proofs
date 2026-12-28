module

public import Joined.Tree.RepartitionAncestorSeeds

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- The addressed descendant follows the original row on all
unprocessed coordinates and the final row on processed ones. -/
def repartitionPathAddress {d : ℕ} (t : ℕ) (original final : Fin d → Bool) : Fin d → Bool :=
  fun j => if j.val < t then final j else original j

theorem repartition_path_address_first {d : ℕ} (original final : Fin d → Bool) :
    repartitionPathAddress 0 original final = original := by
  funext j
  simp [repartitionPathAddress]

theorem repartition_path_address_last {d : ℕ} (original final : Fin d → Bool) :
    repartitionPathAddress d original final = final := by
  funext j
  simp [repartitionPathAddress,j.isLt]

theorem repartition_path_address_step {d : ℕ} (j : Fin d) (original final : Fin d → Bool) :
    let x := repartitionPathAddress j.val original final
    let y := repartitionPathAddress (j.val+1) original final
    y = x ∨ y = repartitionPartner j x := by
  intro x y
  by_cases h : original j = final j
  · left
    funext i
    by_cases hi : i.val = j.val
    · have he : i = j := Fin.ext hi
      subst i
      simp [x,y,repartitionPathAddress,h]
    · have he : i.val < j.val+1 ↔ i.val < j.val := by omega
      simp [x,y,repartitionPathAddress,he]
  · right
    funext i
    by_cases hi : i = j
    · subst i
      cases h₁ : original j <;> cases h₂ : final j <;>
        simp_all [x,y,repartitionPathAddress,repartitionPartner]
    · have hv : i.val ≠ j.val := fun he => hi (Fin.ext he)
      have he : i.val < j.val+1 ↔ i.val < j.val := by omega
      simp [x,y,repartitionPathAddress,repartitionPartner,he,hi]

/-- The fresh ancestor subcube for stage j differs at coordinate j
from the entire used subcube, and shares the original coordinates
after j. -/
theorem repartition_path_fresh_class {d : ℕ} (j : Fin d) (original final w : Fin d → Bool) :
    repartitionAncestorAt j.val (repartitionPartner j (repartitionPathAddress j.val original final)) w ↔
      w j = !(original j) ∧ ∀ i, j.val < i.val → w i = original i := by
  constructor
  · intro h
    refine ⟨?_,fun i hi => ?_⟩
    · simpa [repartitionAncestorAt,repartitionPartner,repartitionPathAddress] using (h j le_rfl).symm
    · have hne : i ≠ j := by intro h; subst i; omega
      simpa [repartitionPartner,repartitionPathAddress,hne,not_lt.mpr hi.le] using (h i hi.le).symm
  · rintro ⟨hj,hrest⟩ i hi
    by_cases he : i = j
    · subst i
      simp [repartitionPartner,repartitionPathAddress,hj]
    · have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
      have hlt : j.val < i.val := by omega
      simp [repartitionPartner,repartitionPathAddress,he,not_lt.mpr hi,hrest i hlt]

/-- Distinct fresh subcubes on a descendant path are disjoint. This
is the geometric independence needed to condition on their seeds. -/
theorem repartition_path_distinct_fresh_classes {d : ℕ} (j k : Fin d) (hjk : j.val < k.val)
    (original final w : Fin d → Bool) :
    ¬(repartitionAncestorAt j.val (repartitionPartner j (repartitionPathAddress j.val original final)) w ∧
      repartitionAncestorAt k.val (repartitionPartner k (repartitionPathAddress k.val original final)) w) := by
  rw [repartition_path_fresh_class,repartition_path_fresh_class]
  rintro ⟨⟨_,ha⟩,⟨hb,_⟩⟩
  have hc := (ha k hjk).symm.trans hb
  cases h : original k <;> simp only [h,Bool.not_false,Bool.not_true] at hc <;> contradiction

/-- The pair shuffle used to advance the focal path is outside
every future fresh ancestor subcube. -/
theorem repartition_path_old_pair_not_fresh {d : ℕ} (j k : Fin d) (hjk : j.val < k.val)
    (original final : Fin d → Bool) :
    ¬repartitionAncestorAt k.val (repartitionPartner k (repartitionPathAddress k.val original final))
      (repartitionPairAddress j (repartitionPathAddress j.val original final)) := by
  rw [repartition_path_fresh_class]
  intro h
  have h₁ : k ≠ j := by intro he; subst k; omega
  have h₂ : repartitionPairAddress j (repartitionPathAddress j.val original final) k = original k := by
    unfold repartitionPairAddress
    split <;> simp [repartitionPathAddress,repartitionPartner,h₁,not_lt.mpr hjk.le]
  rw [h₂] at h
  have hc := h.1
  cases h' : original k <;> simp only [h',Bool.not_false,Bool.not_true] at hc <;> contradiction

end WindowTree
