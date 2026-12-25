module

public import Shen.Long.Reserves.Groups
import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]

theorem regular (d : ℕ) (he : Fintype.card L = Fintype.card R)
    (M : L → R → ℕ) (hl : ∀ i, ∑ j, M i j = d) (hr : ∀ j, ∑ i, M i j = d) :
    ∃ F : Fin d → (L ≃ R), ∀ i j, ∑ t, (if F t i = j then 1 else 0) = M i j := by
  classical
  induction d generalizing M with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    simp only [Fintype.sum_empty]
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (hl i).le) |>.symm
  | succ d ih =>
    let N (i) := univ.filter fun j => 0 < M i j
    have hall (s : Finset L) : s.card ≤ (s.biUnion N).card := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      calc
        _ = ∑ i ∈ s, ∑ j, M i j := by simp [hl]
        _ = ∑ i ∈ s, ∑ j ∈ s.biUnion N, M i j := by
          refine sum_congr rfl fun i hi => (sum_subset (subset_univ _) ?_).symm
          intro j _ hj
          by_contra hn
          exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩⟩)
        _ ≤ ∑ j ∈ s.biUnion N, ∑ i, M i j := by
          rw [sum_comm]
          exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
        _ = _ := by simp [hr]
    obtain ⟨f,hf,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩)
    let D (i : L) (j : R) := if e i = j then 1 else 0
    let T i j := M i j - D i j
    have hD (i j) : D i j + T i j = M i j := by
      apply Nat.add_sub_of_le
      unfold D
      split
      · subst j; exact (mem_filter.mp (hN i)).2
      · omega
    have ht (i) : ∑ j, T i j = d := by
      have h := hl i
      simp_rw [← hD, sum_add_distrib] at h
      have hone : ∑ j, D i j = 1 := by simp [D]
      omega
    have ht' (j) : ∑ i, T i j = d := by
      have h := hr j
      simp_rw [← hD, sum_add_distrib] at h
      have hone : ∑ i, D i j = 1 := by simp [D, ← Equiv.eq_symm_apply]
      omega
    obtain ⟨F,hF⟩ := ih T ht ht'
    refine ⟨Fin.cons e F, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hF]
    exact hD i j

theorem complements (f : L → ℕ) (hf : ∀ i, f i ≤ 1) :
    ∑ i, (1 - f i) = Fintype.card L - ∑ i, f i := by
  have h : ∑ i, (1 - f i + f i) = Fintype.card L := by
    simp [Nat.sub_add_cancel (hf _)]
  rw [sum_add_distrib] at h
  omega

variable [DecidableEq L]

theorem derange (h : Fintype.card L ≠ 1) : ∃ e : Equiv.Perm L, ∀ i, e i ≠ i := by
  by_cases hz : Fintype.card L = 0
  · exact ⟨Equiv.refl _,fun i => (Fintype.card_pos_iff.mpr ⟨i⟩).ne' hz |>.elim⟩
  let M (i j : L) : ℕ := 1 - (if i = j then 1 else 0)
  have hl (i) : ∑ j, M i j = Fintype.card L - 1 := by
    unfold M
    rw [complements _ (by intro j; split <;> omega)]
    simp
  have hr (j) : ∑ i, M i j = Fintype.card L - 1 := by
    unfold M
    rw [complements _ (by intro i; split <;> omega)]
    simp
  obtain ⟨F,hF⟩ := regular _ rfl M hl hr
  let t : Fin (Fintype.card L - 1) := ⟨0,by omega⟩
  refine ⟨F t, fun i he => ?_⟩
  have hh := single_le_sum (f := fun u => if F u i = i then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ t)
  rw [hF] at hh
  simp [M,he] at hh

theorem switch (a b : L) (hab : a ≠ b) (h : Fintype.card L ≠ 3) :
    ∃ e : Equiv.Perm L, e a = b ∧ e b = a ∧ ∀ i, e i ≠ i := by
  let S := ((univ : Finset L).erase a).erase b
  have hs : Fintype.card S ≠ 1 := by
    rw [Fintype.card_coe]
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨f,hf⟩ := derange hs
  let g := f.extendDomain (Equiv.refl S)
  have ga : g a = a := Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [S])
  have gb : g b = b := Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [S])
  refine ⟨(Equiv.swap a b).trans g, by simp [gb], by simp [ga], fun i => ?_⟩
  by_cases ha : i = a
  · subst i; simpa [gb] using hab.symm
  by_cases hb : i = b
  · subst i; simpa [ga] using hab
  let z : S := ⟨i, by simp [S,ha,hb]⟩
  have gz : g i = (f z).val := f.extendDomain_apply_image (Equiv.refl S) z
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ha hb,gz]
  exact fun he => hf z (Subtype.ext he)

end BrualdiShen.Long.Reserves
