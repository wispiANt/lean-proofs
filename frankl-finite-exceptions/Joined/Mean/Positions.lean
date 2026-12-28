module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Tactic
public import Joined.TrialUniformOrder
public import Joined.UniformPrefix
public import Joined.Window.Basic

@[expose] public section

/-! Fixed nested position sets are the initial segments of one enumeration. -/

open Finset Window WindowRanks
open scoped Pointwise

namespace WindowMean

theorem orderedPrefix_smul {n : ℕ} (e : Equiv.Perm (Fin n)) (k : ℕ) :
    orderedPrefix e k = e • initialSegment n k := by
  ext x
  rw [mem_smul_finset]
  simp only [orderedPrefix,initialSegment,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h => ⟨e.symm x,h,e.apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change (e.symm (e y)).val < k
    rwa [e.symm_apply_apply]

/-- A permutation which enumerates a chain of sets of sizes `lo, …, hi`. -/
theorem nested_positions {n : ℕ} (S : ℕ → Row n) (lo hi : ℕ) (h : lo ≤ hi)
    (hcard : ∀ j ∈ Icc lo hi, (S j).card = j)
    (hmono : ∀ j ∈ Ico lo hi, S j ⊆ S (j+1)) :
    ∃ κ : Equiv.Perm (Fin n), ∀ j ∈ Icc lo hi, κ • initialSegment n j = S j := by
  induction hi, h using Nat.le_induction with
  | base =>
    have hl := hcard lo (by simp)
    have hn : lo ≤ n := by rw [← hl]; simpa using card_le_univ (S lo)
    have hc : (initialSegment n lo).card = lo := by
      simpa [initialSegment] using card_initialSegment hn
    obtain ⟨κ,hκ⟩ := Window.Pairs.exists_block_permutation (initialSegment n lo) (S lo)
      (hc.trans hl.symm)
    refine ⟨κ,fun j hj => ?_⟩
    have : j = lo := by simpa using hj
    subst this
    rw [← hκ]
    ext x
    simp only [mem_map,mem_smul_finset,Equiv.coe_toEmbedding]
    rfl
  | succ hi h ih =>
    obtain ⟨κ,hκ⟩ := ih (fun j hj => hcard j (Icc_subset_Icc_right (Nat.le_succ _) hj))
      (fun j hj => hmono j (Ico_subset_Ico_right (Nat.le_succ _) hj))
    have hS := hcard (hi+1) (by simp; omega)
    have hS' := hcard hi (by simp; omega)
    have hsub := hmono hi (by simp; omega)
    have hn : hi+1 ≤ n := by rw [← hS]; simpa using card_le_univ (S (hi+1))
    let p : Fin n := ⟨hi,hn⟩
    obtain ⟨x,hx⟩ : ∃ x, S (hi+1) \ S hi = {x} := card_eq_one.mp (by
      rw [card_sdiff_of_subset hsub]; omega)
    have hxS : x ∈ S (hi+1) ∧ x ∉ S hi := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have hp : κ p ∉ S hi := by
      rw [← hκ hi (by simp; omega)]
      intro hh
      obtain ⟨y,hy,he⟩ := mem_smul_finset.mp hh
      have := κ.injective he
      subst this
      exact absurd (mem_filter.mp hy).2 (lt_irrefl _)
    have hchain : ∀ d, lo + d ≤ hi → S (lo+d) ⊆ S hi := by
      intro d hd
      obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hd
      clear hd
      have : ∀ e, lo + d + e ≤ hi → S (lo+d) ⊆ S (lo+d+e) := by
        intro e
        induction e with
        | zero => exact fun _ => Subset.rfl
        | succ e ih' => exact fun h' => (ih' (by omega)).trans (hmono _ (by simp; omega))
      rw [he]; exact this e (by omega)
    refine ⟨Equiv.swap (κ p) x * κ,fun j hj => ?_⟩
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    rw [mul_smul]
    have hfix : ∀ Y : Row n, κ p ∉ Y → x ∉ Y → Equiv.swap (κ p) x • Y = Y := by
      intro Y h₁ h₂
      ext y
      rw [mem_smul_finset]
      constructor
      · rintro ⟨z,hz,rfl⟩
        change Equiv.swap (κ p) x z ∈ Y
        rwa [Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (by rw [← h]; exact hz))
          (fun h => h₂ (by rw [← h]; exact hz))]
      · intro hy
        exact ⟨y,hy,Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (by rw [← h]; exact hy))
          (fun h => h₂ (by rw [← h]; exact hy))⟩
    rcases Nat.lt_or_ge j (hi+1) with hlt | hge
    · have hjS : S j ⊆ S hi := by
        have := hchain (j-lo) (by omega)
        rwa [Nat.add_sub_cancel' hj₁] at this
      rw [hκ j (mem_Icc.mpr ⟨hj₁,by omega⟩)]
      exact hfix _ (fun h => hp (hjS h)) (fun h => hxS.2 (hjS h))
    · have hj' : j = hi+1 := le_antisymm hj₂ hge
      subst hj'
      have hseg : initialSegment n (hi+1) = insert p (initialSegment n hi) := by
        ext y
        simp only [initialSegment,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,p]
        omega
      rw [hseg,smul_finset_insert,hκ hi (by simp; omega),smul_finset_insert,hfix _ hp hxS.2]
      change insert (Equiv.swap (κ p) x (κ p)) (S hi) = _
      rw [Equiv.swap_apply_left,insert_eq,← hx,sdiff_union_of_subset hsub]

end WindowMean
