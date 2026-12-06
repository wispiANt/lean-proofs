module

public import Tuza32.FiniteCases

@[expose] public section

open Finset
open scoped Classical

namespace Tuza32.Finite

noncomputable section
variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- Vertices with the mean score at odd order. -/
def regular (adj : Fin n → Fin n → Prop) (q : ℕ) : Finset (Fin n) :=
  univ.filter fun v => outdeg adj v = q

theorem odd_score (hT : IsTournament adj) {q : ℕ} (hn : n = 2*q+1) :
    tMin n + ((n : ℚ) - (regular adj q).card) / 2 ≤ ttCount adj := by
  have hq : (n : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hn
  have hm : scoreMean n = q := by unfold scoreMean; linarith
  have ho : Odd n := ⟨q, hn⟩
  have hb : tMin n = (n : ℚ) * scoreMean n * (scoreMean n - 1) / 2 := by
    rw [tMin_odd ho, scoreMean]; ring
  have hi (v : Fin n) (hv : v ∈ (regular adj q)ᶜ) :
      (1 : ℚ) ≤ ((outdeg adj v : ℚ) - scoreMean n)^2 := by
    have hv' : outdeg adj v ≠ q := by simpa [regular] using hv
    rw [hm]
    rcases lt_or_gt_of_ne hv' with hh | hh
    · have e : (outdeg adj v : ℚ) + 1 ≤ q := by exact_mod_cast (show outdeg adj v + 1 ≤ q by omega)
      have hh' : (1 : ℚ)^2 ≤ (-((outdeg adj v : ℚ) - q))^2 := sq_le_sq' (by linarith) (by linarith)
      simpa only [neg_sq, one_pow] using hh'
    · have e : (q : ℚ) + 1 ≤ outdeg adj v := by exact_mod_cast (show q + 1 ≤ outdeg adj v by omega)
      have hh' : (1 : ℚ)^2 ≤ ((outdeg adj v : ℚ) - q)^2 := sq_le_sq' (by linarith) (by linarith)
      simpa using hh'
  have hs := sum_le_sum (s := (regular adj q)ᶜ) hi
  rw [sum_const, nsmul_eq_mul, mul_one] at hs
  have ht := sum_le_sum_of_subset_of_nonneg (subset_univ ((regular adj q)ᶜ))
    (f := fun v => ((outdeg adj v : ℚ) - scoreMean n)^2) fun v _ _ => sq_nonneg _
  have hc : (((regular adj q)ᶜ).card : ℚ) = (n : ℚ) - (regular adj q).card := by
    have e : ((regular adj q)ᶜ).card + (regular adj q).card = n := by simp
    exact eq_sub_of_add_eq (by exact_mod_cast e)
  rw [ttCount_score hT, hb]
  linarith

/-- Uniform relabeling of a five-point block and pairwise edge-disjoint
triangle blocks on the remaining pairs. The proof only needs packing, not coverage. -/
theorem five_block_bound (hT : IsTournament adj) (K : Finset (Fin n)) (hK : K.card = 5)
    (bs : List (Block n)) (he : edgeCheck bs = true)
    (hcards : bs.all (fun t => decide ((verts t).card = 3 ∧ (verts t ∩ K).card ≤ 1)) = true) :
    ∃ P, IsPacking adj P ∧ 2 + (bs.length : ℚ) * ttCount adj / n.choose 3 ≤ (P.card : ℚ) := by
  let B : Option (Fin bs.length) → Finset (Fin n)
    | none => K
    | some i => verts (bs.get i)
  let Tri : Finset (Option (Fin bs.length)) := univ.erase none
  have hcard (i : Fin bs.length) := of_decide_eq_true (List.all_eq_true.mp hcards (bs.get i) (List.get_mem _ _))
  have hpair := List.pairwise_map.mp (edgeCheck_sound he)
  have hB (i j : Option (Fin bs.length)) (hij : i ≠ j) : (B i ∩ B j).card ≤ 1 := by
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some j => simpa [B, inter_comm K] using (hcard j).2
    | some i =>
      cases j with
      | none => exact (hcard i).2
      | some j =>
        have hn : i ≠ j := fun h => hij (congrArg some h)
        rcases lt_or_gt_of_ne hn with h | h
        · exact hpair.rel_get_of_lt h
        · rw [inter_comm]; exact hpair.rel_get_of_lt h
  have hTri (i : Option (Fin bs.length)) (hi : i ∈ Tri) : (B i).card = 3 := by
    cases i with
    | none => simp [Tri] at hi
    | some i => exact (hcard i).1
  have hcomp : Triᶜ = {none} := by
    ext i
    simp [Tri]
  have hpack (i : Option (Fin bs.length)) (hi : i ∉ Tri) : NuLB (B i).card 2 := by
    cases i with
    | none => simpa [B, hK] using nuLB_five
    | some i => simp [Tri] at hi
  obtain ⟨_, P, hp, _, h⟩ := theoremA hT B hB Tri hTri (fun _ => 2) hpack
  have hc : Tri.card = bs.length := by simp [Tri]
  refine ⟨P, hp, ?_⟩
  have h' := Int.ceil_le.1 h
  simpa [hcomp, hc] using h'

end
end Tuza32.Finite
