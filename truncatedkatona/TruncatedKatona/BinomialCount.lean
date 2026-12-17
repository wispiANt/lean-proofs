module
public import TruncatedKatona.Basic
public import TruncatedKatona.Binomial
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Finset
namespace KatonaLower
variable {n : ℕ}

def full (C : Finset (Fin n)) (t : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun A => (C.card+t)/2 ≤ (A ∩ C).card

def window (C : Finset (Fin n)) (I J : Finset ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun A => (A ∩ C).card ∈ I ∧ (A ∩ Cᶜ).card ∈ J

private def ranks (C : Finset (Fin n)) (I : Finset ℕ) :=
  C.powerset.filter fun A => A.card ∈ I

private theorem ranks_mass (C : Finset (Fin n)) (I : Finset ℕ) :
    ((ranks C I).card : ℝ) / 2^C.card = ∑ i ∈ I, atom C.card i := by
  have e : ranks C I = I.biUnion (fun i => powersetCard i C) := by
    ext A
    simp [ranks, and_comm]
  have hd : (I : Set ℕ).PairwiseDisjoint (fun i => powersetCard i C) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro A hA hB
    exact hij ((mem_powersetCard.mp hA).2.symm.trans (mem_powersetCard.mp hB).2)
  rw [e, card_biUnion hd]
  simp only [card_powersetCard, Nat.cast_sum, atom, div_eq_mul_inv, sum_mul]

private theorem split (A C : Finset (Fin n)) :
    A ∩ C ∪ A ∩ Cᶜ = A := by
  ext x
  simp only [mem_union, mem_inter, mem_compl]
  tauto

theorem split_card (A C : Finset (Fin n)) :
    (A ∩ C).card + (A ∩ Cᶜ).card = A.card := by
  rw [← card_union_of_disjoint, split]
  exact disjoint_left.mpr fun _ ha hb => (mem_compl.mp (mem_inter.mp hb).2) (mem_inter.mp ha).2

private theorem join (A B C : Finset (Fin n)) (ha : A ⊆ C) (hb : B ⊆ Cᶜ) :
    (A ∪ B) ∩ C = A ∧ (A ∪ B) ∩ Cᶜ = B := by
  constructor <;> ext x <;> specialize ha (x := x) <;> specialize hb (x := x) <;>
    simp only [mem_union, mem_inter, mem_compl] at * <;> tauto

theorem window_mass (C : Finset (Fin n)) (I J : Finset ℕ) :
    ((window C I J).card : ℝ) / 2^n =
      (∑ i ∈ I, atom C.card i) * (∑ j ∈ J, atom (n-C.card) j) := by
  have e : (window C I J).card = ((ranks C I) ×ˢ (ranks Cᶜ J)).card := by
    refine card_bij' (fun A _ => (A ∩ C, A ∩ Cᶜ)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro A h
      simp only [window, mem_filter, mem_univ, true_and] at h
      simp [ranks, h.1, h.2]
    · rintro ⟨A,B⟩ h
      simp only [mem_product, ranks, mem_filter, mem_powerset] at h
      obtain ⟨h₁,h₂⟩ := join A B C h.1.1 h.2.1
      simp [window, h₁, h₂, h.1.2, h.2.2]
    · exact fun A _ => split A C
    · rintro ⟨A,B⟩ h
      simp only [mem_product, ranks, mem_filter, mem_powerset] at h
      exact Prod.ext (join A B C h.1.1 h.2.1).1 (join A B C h.1.1 h.2.1).2
  have hC : Cᶜ.card = n - C.card := by rw [card_compl, Fintype.card_fin]
  have hn : C.card + Cᶜ.card = n := by simp
  rw [e, card_product, ← ranks_mass, ← hC, ← ranks_mass, div_mul_div_comm, ← pow_add, hn, Nat.cast_mul]

private theorem total (C : Finset (Fin n)) :
    (∑ i ∈ range (C.card+1), atom C.card i) = 1 := by
  have e : ranks C (range (C.card+1)) = C.powerset := by
    apply filter_true_of_mem
    intro A h
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h)))
  rw [← ranks_mass, e, card_powerset]
  push_cast
  exact div_self (by positivity)

private def middle (C : Finset (Fin n)) (I : Finset ℕ) :=
  univ.filter fun A : Finset (Fin n) => (A ∩ C).card ∈ I

private theorem middle_mass (C : Finset (Fin n)) (I : Finset ℕ) :
    ((middle C I).card : ℝ) / 2^n = ∑ i ∈ I, atom C.card i := by
  have e : middle C I = window C I (range (Cᶜ.card+1)) := by
    ext A
    have h := Nat.lt_succ_of_le (card_le_card (inter_subset_right (s₁ := A) (s₂ := Cᶜ)))
    simp only [middle, window, mem_filter, mem_range, h, and_true]
  rw [e, window_mass, ← show Cᶜ.card = n-C.card by rw [card_compl, Fintype.card_fin], total, mul_one]

private theorem reflect (A C : Finset (Fin n)) :
    (A ∩ C).card + (Aᶜ ∩ C).card = C.card := by
  rw [inter_comm, inter_comm Aᶜ]
  exact split_card C A

private theorem partition_full (C : Finset (Fin n)) (t r : ℕ)
    (ht : 2 ≤ t) (hc : C.card = t+2*r) :
    2*(full C t).card + (middle C (Ioo r (r+t))).card = 2^n := by
  let p (A : Finset (Fin n)) := (C.card+t)/2 ≤ (A ∩ C).card
  let q (A : Finset (Fin n)) := (A ∩ C).card ≤ r
  let U := (univ : Finset (Finset (Fin n))).filter (fun A => ¬p A)
  have h₁ : (full C t).card + U.card = 2^n := by
    unfold full U p
    rw [card_filter_add_card_filter_not]
    simp
  have h₂ := card_filter_add_card_filter_not (s := U) q
  have lo : (U.filter q).card = (full C t).card := by
    refine card_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) ?_ ?_ (by simp) (by simp)
    · intro A h
      simp only [mem_filter, q] at h
      simp only [full, mem_filter, mem_univ, true_and]
      have := reflect A C
      omega
    · intro A h
      simp only [full, mem_filter] at h
      simp only [U, p, q, mem_filter, mem_univ, true_and]
      have := reflect A C
      omega
  have mid : U.filter (fun A => ¬q A) = middle C (Ioo r (r+t)) := by
    ext A
    simp only [U, middle, p, q, mem_filter, mem_univ, true_and, mem_Ioo]
    omega
  rw [lo, mid] at h₂
  omega

theorem full_gap (C D : Finset (Fin n)) (t : ℕ) (ht : 2 ≤ t)
    (hc : ∃ r, C.card = t + 2*r) (hd : ∃ r, D.card = t + 2*r) :
    (((full D t).card : ℝ) - (full C t).card) / 2^n ≤ ((t:ℝ)-1)/Real.sqrt C.card := by
  obtain ⟨r, hc⟩ := hc
  obtain ⟨s, hd⟩ := hd
  have h₁ := partition_full C t r ht hc
  have h₂ := partition_full D t s ht hd
  let I := Ioo r (r+t)
  have hm : 2*(full D t).card ≤ 2*(full C t).card + (middle C I).card := by
    unfold I
    omega
  have hmr : 2*((full D t).card : ℝ) ≤ 2*(full C t).card + (middle C I).card := by exact_mod_cast hm
  have hI : (I.card : ℝ) = (t : ℝ)-1 := by
    unfold I
    rw [Nat.card_Ioo, Nat.add_sub_cancel_left, Nat.cast_sub (by omega), Nat.cast_one]
  have hC : 0 < C.card := by omega
  have hsq : Real.sqrt 2 ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have sumle := sum_le_card_nsmul I (atom C.card) (2 / Real.sqrt C.card) (by
    intro i _
    refine (atom_upper C.card i hC).trans ?_
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right hsq (by positivity))
  rw [nsmul_eq_mul, hI, ← middle_mass] at sumle
  calc
    _ ≤ (((middle C I).card : ℝ) / 2) / 2^n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (((middle C I).card : ℝ) / 2^n) / 2 := div_right_comm _ _ _
    _ ≤ ((t:ℝ)-1) * (2 / Real.sqrt C.card) / 2 :=
      div_le_div_of_nonneg_right sumle (by norm_num)
    _ = _ := by ring

open TruncatedKatona

private theorem admissible_full (C : Finset (Fin n)) (t k : ℕ)
    (hc : ∃ r, C.card = t + 2*r) :
    Admissible t k ((full C t).filter fun A => A.card ≤ k) := by
  obtain ⟨r, hc⟩ := hc
  constructor
  · exact fun A h => (mem_filter.mp h).2
  intro A hA B hB
  simp only [full, mem_filter, mem_univ, true_and] at hA hB
  have hi : ((A ∩ C) ∩ (B ∩ C)).card ≤ (A ∩ B).card :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
  have hu : ((A ∩ C) ∪ (B ∩ C)).card ≤ C.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have he := card_inter_add_card_union (A ∩ C) (B ∩ C)
  omega

private theorem katona_tail (n t k : ℕ) (htn : t ≤ n)
    (hk : (coreSize n t + t)/2 ≤ k) :
    (katona n t k).card + (univ.filter fun A : Finset (Fin n) => k < A.card).card =
    (full (core n t) t).card := by
  have hd : (core n t).card = coreSize n t := by
    unfold core
    rw [Fin.card_filter_val_lt, min_eq_right (by unfold coreSize; omega)]
  have e : katona n t k = (full (core n t) t).filter fun A => A.card ≤ k := by
    ext A
    simp [katona, full, hd, and_comm]
  have hdc : (core n t)ᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin, hd]
    unfold coreSize
    omega
  have f : (univ.filter fun A : Finset (Fin n) => k < A.card) =
      (full (core n t) t).filter fun A => ¬A.card ≤ k := by
    ext A
    have h := split_card A (core n t)
    have h' : (A ∩ (core n t)ᶜ).card ≤ 1 :=
      (card_le_card inter_subset_right).trans hdc
    simp only [mem_filter, full, mem_univ, true_and, hd]
    omega
  rw [e, f, card_filter_add_card_filter_not]

theorem loss (C : Finset (Fin n)) (I J : Finset ℕ) (t k : ℕ)
    (ht : 2 ≤ t) (htn : t ≤ n) (hc : ∃ r, C.card = t + 2*r)
    (hk : (coreSize n t + t)/2 ≤ k)
    (hi : ∀ i ∈ I, i < (C.card + t)/2)
    (hij : ∀ i ∈ I, ∀ j ∈ J, k < i + j)
    (hs : ((t:ℝ)-1)/Real.sqrt C.card <
      (∑ i ∈ I, atom C.card i)*(∑ j ∈ J, atom (n-C.card) j)) : ¬ Wins n t k := by
  intro hw
  have hd : ∃ r, (core n t).card = t + 2*r := by
    unfold core
    rw [Fin.card_filter_val_lt, min_eq_right (by unfold coreSize; omega)]
    exact ⟨_, rfl⟩
  rw [← window_mass] at hs
  have he := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^n)).mp
    ((full_gap C (core n t) t ht hc hd).trans_lt hs)
  have hn : (full (core n t) t).card < (window C I J).card + (full C t).card := by
    exact_mod_cast (sub_lt_iff_lt_add.mp he)
  have hdis : Disjoint (window C I J) (full C t) := by
    apply disjoint_left.mpr
    intro A ha hb
    exact (hi _ (mem_filter.mp ha).2.1).not_ge (mem_filter.mp hb).2
  let F := (full C t).filter fun A => A.card ≤ k
  let U := univ.filter fun A : Finset (Fin n) => k < A.card
  have hsub : window C I J ∪ full C t ⊆ F ∪ U := by
    intro A ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨hi', hj'⟩ := (mem_filter.mp h).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
        simpa only [split_card] using hij _ hi' _ hj'⟩)
    · by_cases hA : A.card ≤ k
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hA⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hA⟩)
  rw [← card_union_of_disjoint hdis] at hn
  have ha : F.card ≤ (katona n t k).card := hw.2.2.2 _ (admissible_full C t k hc)
  have hb : (katona n t k).card + U.card = (full (core n t) t).card :=
    katona_tail n t k htn hk
  exact hn.not_ge ((card_le_card hsub).trans ((card_union_le F U).trans
    ((Nat.add_le_add_right ha _).trans_eq hb)))

end KatonaLower
