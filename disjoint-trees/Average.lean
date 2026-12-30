module
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

@[expose] public section
namespace Shore
open Finset
variable {Y : Type*} {K j : ℕ}

/-- If every K-subset has nonpositive total, so does the whole neighbourhood. -/
lemma average_subsets (s : Finset Y) (d : Y → ℚ) (hk : 0 < K) (hs : K ≤ s.card)
    (h : ∀ t ⊆ s, t.card = K → ∑ y ∈ t, d y ≤ 0) :
    ∑ y ∈ s, d y ≤ 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases hs.eq_or_lt with e|e
    · exact h s (Subset.rfl) e.symm
    have hn := card_pos.mp (hk.trans e)
    obtain ⟨y,hy,hm⟩ := s.exists_min_image d hn
    have he := card_erase_of_mem hy
    have hr := ih (s.erase y) (erase_ssubset hy) (by omega)
      (fun t ht => h t (ht.trans (erase_subset _ _)))
    have hd : d y ≤ 0 := by
      by_contra! hp
      have hpos := sum_pos (s := s.erase y) (f := d)
        (fun z hz => hp.trans_le (hm z (mem_of_mem_erase hz))) (card_pos.mp (by omega))
      exact hpos.not_ge hr
    rw [← sum_erase_add _ _ hy]
    exact add_nonpos hr hd

variable [DecidableEq Y]

/-- Count each missing set j times inside and K-j times outside.
The inequalities are cleared of the factors j and K-j. -/
lemma chosen_bound (s : Finset Y) (hs : s.card = K)
    (r q : Y → ℚ)
    (M : Finset (Finset Y)) (hm : ∀ I ∈ M, I ⊆ s ∧ I.card = j)
    (hr : ∀ y ∈ s, r y ≤ (↑j : ℚ) * ↑(M.filter fun I => y ∉ I).card)
    (hq : ∀ y ∈ s, (↑(K-j) : ℚ) * ↑(M.filter fun I => y ∈ I).card ≤ q y) :
    ∑ y ∈ s, (r y - q y) ≤ 0 := by
  have inside : ∑ y ∈ s, (↑(M.filter fun I => y ∈ I).card : ℚ) =
      M.card * (j : ℚ) := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    calc
      _ = ∑ _I ∈ M, (j : ℚ) := by
        refine sum_congr rfl fun I hI => ?_
        rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hm I hI).1, (hm I hI).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have outside : ∑ y ∈ s, (↑(M.filter fun I => y ∉ I).card : ℚ) =
      M.card * (↑(K-j) : ℚ) := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    calc
      _ = ∑ _I ∈ M, (↑(K-j) : ℚ) := by
        refine sum_congr rfl fun I hI => ?_
        rw [sum_boole, ← sdiff_eq_filter, card_sdiff_of_subset (hm I hI).1,hs,(hm I hI).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [sum_sub_distrib,sub_nonpos]
  refine (sum_le_sum hr).trans (le_trans ?_ (sum_le_sum hq))
  rw [← mul_sum, ← mul_sum, inside, outside]
  exact le_of_eq (by ac_rfl)

/-- Row-root averaging for fractions with denominators A (avoiding) and
B (containing). The balance identity is j A = (K-j) B. -/
theorem row_average (s : Finset Y) (hs : K ≤ s.card)
    (hj : 0 < j) (hjk : j < K) (A B : ℚ) (ha : 0 < A)
    (balance : j * A = ↑(K-j) * B) (r q : Y → ℚ)
    (bounds : ∀ t ⊆ s, t.card = K → ∃ M : Finset (Finset Y),
      (∀ I ∈ M, I ⊆ t ∧ I.card = j) ∧
      (∀ y ∈ t, A * r y ≤ ↑(M.filter fun I => y ∉ I).card) ∧
      (∀ y ∈ t, ↑(M.filter fun I => y ∈ I).card ≤ B * q y)) :
    ∑ y ∈ s, r y ≤ ∑ y ∈ s, q y := by
  have hp : 0 < (↑j : ℚ) * A := mul_pos (Nat.cast_pos.mpr hj) ha
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum,mul_sum,← sub_nonpos,← sum_sub_distrib]
  apply average_subsets _ _ (hj.trans hjk) hs
  intro t ht et
  obtain ⟨M,hm,hr,hq⟩ := bounds t ht et
  apply chosen_bound (j := j) t et _ _ M hm
  · intro y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr y hy) (Nat.cast_nonneg _)
  · intro y hy
    rw [balance,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq y hy) (Nat.cast_nonneg _)

end Shore
