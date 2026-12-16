module

public import EK.LocalSpecCore

@[expose] public section


open Finset EMC EMC.Spec
noncomputable section
namespace EK.Trans
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

def edge (i j : α) (v : Finset α → ℝ) (B : Finset α) :=
  if j ∈ B ∧ i ∉ B then (v (insert i (B.erase j)) - v B)^2 else 0

def energy (k : ℕ) (i : α) (v : Finset α → ℝ) :=
  ∑ j, avg (layer k univ) (edge i j v)

omit [Fintype α] in
lemma erase_avg (hk : 0 < k) (B : Finset α) (h : B.card = k) (f : Finset α → ℝ) :
    (k:ℝ) * avg (layer (k-1) B) f = ∑ j ∈ B, f (B.erase j) := by
  have e : layer (k-1) B = B.image (fun j => B.erase j) := by
    ext A
    rw [layer, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨s,c⟩
      obtain ⟨j,hj,e⟩ := exists_eq_insert_iff.mpr ⟨s, by omega⟩
      exact ⟨j, e ▸ mem_insert_self _ _, by rw [← e,erase_insert hj]⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨erase_subset _ _, by rw [card_erase_of_mem hj,h]⟩
  have inj : Set.InjOn (fun j => B.erase j) ↑B := by
    intro i hi j hj eq
    by_contra n
    have h' : i ∈ B.erase j := mem_erase.mpr ⟨n, hi⟩
    change B.erase i = B.erase j at eq
    rw [← eq] at h'
    exact notMem_erase _ _ h'
  rw [e, avg, card_image_of_injOn inj, h, sum_image inj, mul_div_cancel₀ _ (by positivity)]

lemma split_avg (hk : 0 < k) (hn : Fintype.card α = 3*k+1)
    (i : α) (f : Finset α → ℝ) :
    avg (layer k univ) f =
      ((k:ℝ)/(3*k+1)) * avg (layer (k-1) (univ.erase i)) (fun A => f (insert i A)) +
      (1 - (k:ℝ)/(3*k+1)) * avg (layer k (univ.erase i)) f := by
  have h := avg_insert (univ.erase i) i (notMem_erase _ _) k hk f
  rw [insert_erase (mem_univ _), card_erase_of_mem (mem_univ _), card_univ, hn,
    Nat.add_sub_cancel] at h
  push_cast at h
  exact h

lemma energy_eq (hk : 0 < k) (hn : Fintype.card α = 3*k+1) (i : α)
    (v : Finset α → ℝ) :
    energy k i v = (1 - (k:ℝ)/(3*k+1)) * k *
      avg (layer k (univ.erase i)) (fun B =>
        avg (layer (k-1) B) (fun A => (v (insert i A) - v B)^2)) := by
  have e : energy k i v = avg (layer k univ) (fun B => ∑ j, edge i j v B) := by
    unfold energy avg
    rw [← sum_div, sum_comm]
  rw [e, split_avg hk hn i]
  have z : avg (layer (k-1) (univ.erase i)) (fun A => ∑ j, edge i j v (insert i A)) = 0 := by
    simp [avg, edge]
  rw [z, mul_zero, zero_add, mul_assoc, ← avg_mul_left _ (k:ℝ)]
  congr 1
  apply avg_congr
  intro B hb
  obtain ⟨s,c⟩ := mem_powersetCard.mp hb
  have hi : i ∉ B := fun h => notMem_erase _ _ (s h)
  rw [erase_avg hk B c]
  simp only [edge, hi, not_false_eq_true, and_true, ← sum_filter]
  simp

lemma edge_avg (hk : 0 < k) (hl : k < Fintype.card α) (i j : α)
    (hij : i ≠ j) (v : Finset α → ℝ) :
    avg (layer k univ) (edge i j v) = kap (Fintype.card α) k *
      avg (layer (k-1) (univ \ {i,j})) (fun A => (v (insert i A) - v (insert j A))^2) := by
  have hn : (layer (k-1) (univ \ {i,j})).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair hij]; omega)
  have hp : (0:ℝ) < (layer (k-1) (univ \ {i,j})).card := by exact_mod_cast card_pos.mpr hn
  unfold avg edge
  rw [sum_one_mark hk (fun B => (v (insert i (B.erase j)) - v B)^2) hij.symm,
    pair_comm j i, ← one_mark_card_ratio hk hl hij, div_mul_div_comm]
  rw [mul_comm (G := ℝ) _ (∑ _ ∈ _, _), mul_div_mul_right _ _ hp.ne']
  congr 1
  apply sum_congr rfl
  intro A ha
  have hj : j ∉ A := fun h => (mem_sdiff.mp ((mem_powersetCard.mp ha).1 h)).2 (by simp)
  rw [erase_insert hj]

end EK.Trans
