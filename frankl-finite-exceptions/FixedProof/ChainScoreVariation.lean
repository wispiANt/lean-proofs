module

public import FixedProof.LayerScoreVariation

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- The positions exchanged between two ranks, on their original sides. -/
theorem chain_score_exchange_sets {n m d k k' : ℕ}
    (hm : m ≤ n) (kk : k ≤ k') (ki : k' ≤ m) (kd : k' ≤ d) (room : d - k ≤ n - m)
    (c : Fin n → ℝ) :
    ∃ A B : Finset (Fin n), A ⊆ inside n m ∧ B ⊆ (inside n m)ᶜ ∧
      A.card = k' - k ∧ B.card = k' - k ∧
      ∀ σ : Equiv.Perm (Fin n),
        lin c (chain m d σ k') - lin c (chain m d σ k) =
          lin c (σ • A) - lin c (σ • B) := by
  let A := start n m d k' \ start n m d k
  let B := start n m d k \ start n m d k'
  have pa : A = univ.filter (fun x : Fin n => k ≤ x.val ∧ x.val < k') := by
    ext x
    simp only [A, mem_sdiff, mem_start, mem_filter, mem_univ, true_and]
    omega
  have pb : B = univ.filter (fun x : Fin n => m + (d - k') ≤ x.val ∧ x.val < m + (d - k)) := by
    ext x
    simp only [B, mem_sdiff, mem_start, mem_filter, mem_univ, true_and]
    omega
  have subI : A ⊆ inside n m := by
    intro x hx
    rw [pa, mem_filter] at hx
    exact mem_inside.mpr (hx.2.2.trans_le ki)
  have subO : B ⊆ (inside n m)ᶜ := by
    intro x hx
    rw [pb, mem_filter] at hx
    exact mem_compl.mpr fun hi => by have := mem_inside.mp hi; omega
  have ca : A.card = k' - k := by rw [pa, card_seg' (by omega)]
  have cb : B.card = k' - k := by rw [pb, card_seg' (by omega)]; omega
  have diff (σ : Equiv.Perm (Fin n)) :
      lin c (chain m d σ k') - lin c (chain m d σ k) =
        lin c (σ • A) - lin c (σ • B) := by
    simp only [chain_eq, lin_smul, A, B]
    have hi := sum_inter_add_sum_sdiff (start n m d k') (start n m d k) (fun x => c (σ x))
    have ho := sum_inter_add_sum_sdiff (start n m d k) (start n m d k') (fun x => c (σ x))
    rw [inter_comm (start n m d k)] at ho
    linarith only [hi, ho]
  exact ⟨A, B, subI, subO, ca, cb, diff⟩

set_option maxHeartbeats 800000 in
/-- The mean squared difference between two scores on the same uniform
chain is controlled by the number of exchanged positions. -/
theorem chain_score_second_moment {n m d k k' : ℕ}
    (hm : m ≤ n) (kk : k ≤ k') (ki : k' ≤ m) (kd : k' ≤ d) (room : d - k ≤ n - m)
    (mi : 1 < m) (mo : 1 < n - m) {c : Fin n → ℝ} (hcent : Centred m c) :
    avg n m (fun σ => (lin c (chain m d σ k') - lin c (chain m d σ k)) ^ 2) ≤
      ((k' - k : ℕ) : ℝ) / m * ∑ x ∈ inside n m, c x ^ 2 +
      ((k' - k : ℕ) : ℝ) / (n - m : ℕ) * ∑ x ∈ (inside n m)ᶜ, c x ^ 2 := by
  obtain ⟨A, B, subI, subO, ca, cb, diff⟩ := chain_score_exchange_sets hm kk ki kd room c
  have cardO : ((inside n m)ᶜ).card = n - m := by rw [card_compl, Fintype.card_fin, card_inside hm]
  have h := exchanged_score_second_moment subI subO (by rwa [card_inside hm]) (by rwa [cardO]) hcent
  rw [ca, cb, cardO, card_inside hm] at h
  exact (avg_congr fun σ _ => congrArg (fun y : ℝ => y ^ (2 : ℕ)) (diff σ)).le.trans h

end Last
