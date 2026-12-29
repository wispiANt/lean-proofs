module

public import Myers.BoundarySets

@[expose] public section

/-! Combining the two initial segments with the middle inequality. -/
namespace Myers.Three
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n))

theorem middle_pairs (Y : Finset (Fin n)) :
    ∑ v ∈ Y, ∑ u ∈ Y with Blue π u v, deg (Blue π) univ u * deg (fl (Blue π)) univ v
      ≤ tot (Blue π) 3 univ := by
  rw [← tot_split (Blue π) 2 1]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ Y))
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul,ch]
  simp only [ch_one]
  exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ _)))

theorem acyclic_blue : Acyclic (Blue π) := by
  intro W hw
  exact ⟨W.min' hw,W.min'_mem hw,fun x hx h => (W.min'_le x hx).not_gt h.1⟩

theorem acyclic_reverse : Acyclic (fl (Blue π)) := by
  intro W hw
  exact ⟨W.max' hw,W.max'_mem hw,fun x hx h => (W.le_max' x hx).not_gt h.1⟩

theorem boundary (hn : 37 ≤ n) (hf : First π)
    (middle : ∀ (Y : Finset (Fin n)) (x y : Fin n → ℕ),
      #Y * (n/3).choose 3 ≤ (∑ v ∈ Y, ((n/3-x v).choose 3 + (n/3-y v).choose 3)) +
        (∑ v ∈ Y, ∑ u ∈ Y with Blue π u v, x u * y v) +
        3*(n/3+1).choose 4 + #(free (Blue π) 4 Y)) :
    min #{v : Fin n | deg (Blue π) univ v = 0}
        #{v : Fin n | deg (fl (Blue π)) univ v = 0} ≤ n/3-3 := by
  change min #(minima (Blue π)) #(minima (fl (Blue π))) ≤ _
  by_contra! hb
  have h1 := extreme _ (acyclic_blue π) (n/3) (by omega)
  have h2 := extreme _ (acyclic_reverse π) (n/3) (by omega)
  simp only [core_reverse (Blue π), free_reverse (Blue π)] at h2
  have h3 := middle (coreSet (Blue π)) (deg (Blue π) univ) (deg (fl (Blue π)) univ)
  rw [sum_add_distrib] at h3
  have h4 := middle_pairs π (coreSet (Blue π))
  have h5 := overcount π hf (by omega) (minima (Blue π)) (minima (fl (Blue π))) (coreSet (Blue π))
  have hs : #(minima (Blue π)) + #(minima (fl (Blue π))) + #(coreSet (Blue π)) =
      n + #(minima (Blue π) ∩ minima (fl (Blue π))) := by
    rw [← card_union_add_card_inter]
    have := card_add_card_compl (minima (Blue π) ∪ minima (fl (Blue π)))
    rw [Fintype.card_fin] at this
    unfold coreSet
    omega
  have he := congrArg (fun z => z * (n/3).choose 3) hs
  simp only [add_mul] at he
  have contact := F_contact 3 n (by decide)
  have bad := hf.1
  rw [← mono_eq π 3 (by decide),mono] at bad
  norm_num at contact
  omega

end Myers.Three
