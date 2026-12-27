module

public import PachTardos.FaceMass

@[expose] public section

noncomputable section
namespace PT.Height
open Finset PT.Rank
variable {α : Type*} {I J : Finset α} {w : α → ℝ} {A : ℝ}
  {K k : ℤ} {f g : Face α} {p q : Finset α → ℝ}

def absent (w : α → ℝ) (I J : Finset α) (A : ℝ) (p : Finset α → ℝ) (d : Face α) :=
  ∑ Z ∈ J.powerset, p Z * (A*cutMass w I (d Z))

lemma cut_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hk : 0 ≤ k) : 0 < cutMass w I k := by
  unfold cutMass
  rw [show (k+1).toNat = k.toNat+1 by omega]
  exact prefix_pos hw _

lemma cut_nn (hw : ∀ i ∈ I, 1 ≤ w i) (k : ℤ) : 0 ≤ cutMass w I k := by
  by_cases h : 0 ≤ k
  · exact (cut_pos hw h).le
  · unfold cutMass
    rw [show (k+1).toNat = 0 by omega,F_zero]

lemma atom_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hk : 0 ≤ k) (hle : k ≤ I.card) :
    0 < atom w I k := by
  rw [atom,if_neg hk.not_gt]
  exact total_pos hw (by omega)

lemma block_pos (hp : ∀ Z ⊆ J, 0 < p Z) (hn : ∃ Z ⊆ J, flat f g k Z) :
    0 < block J p f g k := by
  obtain ⟨Z,hz,hf⟩ := hn
  exact sum_pos (fun _ h => hp _ (mem_powerset.mp (mem_filter.mp h).1))
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr hz,hf⟩⟩

lemma capture {d : Face α} {j : ℤ}
    (hw : ∀ i ∈ I, 1 ≤ w i) (ha : 0 < A) (hp : ∀ Z ⊆ J, 0 < p Z)
    (hflat : ∀ Z ⊆ J, flat f g k Z → d Z = j)
    (hn : ∃ Z ⊆ J, flat f g k Z)
    (hstrict : 0 < j ∨ ∃ Z ⊆ J, ¬flat f g k Z ∧ 0 ≤ d Z) :
    block J p f g k * (A*atom w I j) < absent w I J A p d := by
  unfold block absent
  rw [sum_filter,sum_mul]
  apply sum_lt_sum
  · intro Z hz
    have hs := mem_powerset.mp hz
    split
    · next h =>
      rw [hflat Z hs h,mass_step w I j]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (cut_nn hw _)) ha.le) (hp Z hs).le
    · rw [zero_mul]
      exact mul_nonneg (hp Z hs).le (mul_nonneg ha.le (cut_nn hw _))
  · rcases hstrict with hj | ⟨Z,hz,hf,hd⟩
    · obtain ⟨Z,hz,hf⟩ := hn
      refine ⟨Z,mem_powerset.mpr hz,?_⟩
      rw [if_pos hf,hflat Z hz hf,mass_step w I j]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        (lt_add_of_pos_left _ (cut_pos hw (by omega))) ha) (hp Z hz)
    · refine ⟨Z,mem_powerset.mpr hz,?_⟩
      rw [if_neg hf,zero_mul]
      exact mul_pos (hp Z hz) (mul_pos ha (cut_pos hw hd))

variable [DecidableEq α]

theorem interior (h : Good J K (I.card : ℤ) f g) (hs : Shift J f g)
    (ho : Maximal w I J A p q K I.card f g) (hk : K-I.card < k) (hl : k < I.card)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hp : ∀ Z ⊆ J, 0 < p Z) (hq : ∀ Z ⊆ J, 0 < q Z)
    (hn : ∃ Z ⊆ J, flat f g k Z) (hK : 0 ≤ K)
    (hx : 0 < massL w I J A p f g) (hy : 0 < massR w I J A q K f g) :
    0 ≤ k ∧ 0 ≤ K-k := by
  obtain ⟨h1,h2⟩ := changes h hs ho hk hl
  constructor
  · by_contra! he
    rw [show atom w I k = 0 by simp [atom,he],mul_zero,mul_zero,sub_zero] at h2
    exact (not_lt_of_ge h2) (mul_lt_mul_of_pos_left
      (lt_add_of_pos_right _ (mul_pos (block_pos hq hn)
        (atom_pos hw (by omega) (by omega)))) hx)
  · by_contra! he
    rw [show atom w I (K-k) = 0 by simp [atom,he],mul_zero,mul_zero,sub_zero] at h1
    exact (not_lt_of_ge h1) (mul_lt_mul_of_pos_right
      (lt_add_of_pos_right _ (mul_pos (block_pos hp hn)
        (atom_pos hw (by omega) (by omega)))) hy)
end PT.Height
