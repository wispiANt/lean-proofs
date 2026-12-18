module

public import TT.Chains

@[expose] public section

/-! Bound the two surviving rows by opposite cutoffs on the same random permutation. -/
namespace TT
open Finset Cells
noncomputable section
variable {n m : ℕ} {F G : Family n}
def PairBound (F G : Family n) := ∀ X ∈ F, ∀ Y ∈ G, (X ∪ Y).card ≤ n-3
def front (n j : ℕ) : PointSet n := univ.filter fun i => i.val < j
def back (n j : ℕ) : PointSet n := univ.filter fun i => n ≤ i.val+j
def cum (n r : ℕ) : ℝ := ∑ j ∈ range r, weightAt n j

theorem front_card {j : ℕ} (hj : j < n) : (front n j).card = j := by
  have h : front n j = Iio (⟨j,hj⟩ : Fin n) := by ext; simp [front,Fin.lt_def]
  rw [h,Fin.card_Iio]

theorem back_card {j : ℕ} (hj : j < n) : (back n j).card = j := by
  by_cases hz : j = 0
  · subst j
    have h : back n 0 = ∅ := by ext x; simp [back,x.isLt.not_ge]
    simp [h]
  have h : back n j = Ici (⟨n-j,by omega⟩ : Fin n) := by
    ext x; simp [back,Fin.le_def]
  rw [h,Fin.card_Ici]
  dsimp; omega

theorem opposite {i j : ℕ} (hi : i < n) (hj : j < n) :
    (front n i ∪ back n j).card = min n (i+j) := by
  rcases le_total n (i+j) with h|h
  · have e : front n i ∪ back n j = univ := by
      ext x; simp [front,back]; omega
    rw [e,card_univ,Fintype.card_fin,min_eq_left h]
  have hd : Disjoint (front n i) (back n j) := by
    rw [disjoint_left]
    intro x hx hy
    simp [front,back] at hx hy
    omega
  rw [card_union_of_disjoint hd,front_card hi,back_card hj,min_eq_right h]

theorem cutoff (C : ℕ → PointSet n) (σ : Perm n) (hF : ∅ ∈ F)
    (hc : C 0 = ∅) (hm : 0 < m) :
    ∃ i < m, (C i).map σ.toEmbedding ∈ F ∧ score F C σ m ≤ cum n (i+1) := by
  let S := (range m).filter fun j => (C j).map σ.toEmbedding ∈ F
  have hs : S.Nonempty := ⟨0,by simp [S,hc,hF,hm]⟩
  let i := S.max' hs
  obtain ⟨hi,h⟩ := mem_filter.mp (S.max'_mem hs)
  refine ⟨i,mem_range.mp hi,h,?_⟩
  unfold score seen
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_max' S j hj))
  intro j _ _
  exact mul_nonneg (Nat.cast_nonneg _) (wt_pos _ _).le

theorem pair_cutoff {L : ℝ} (hn : 3 ≤ n) (hm : m ≤ n) (h : PairBound F G)
    (hf : ∅ ∈ F) (hg : ∅ ∈ G) (hf' : ∀ X ∈ F, X.card < m)
    (hg' : ∀ X ∈ G, X.card < m)
    (bound : ∀ i < m, ∀ j < m, i+j ≤ n-3 → cum n (i+1)+cum n (j+1) ≤ L) :
    mass Q F + mass Q G ≤ L := by
  have hm' : 0 < m := by simpa using hf' _ hf
  have hσ (σ : Perm n) (_ : σ ∈ univ) :
      score F (front n) σ m + score G (back n) σ m ≤ L := by
    obtain ⟨i,hi,hx,hs⟩ := cutoff (front n) σ hf (by simp [front]) hm'
    obtain ⟨j,hj,hy,ht⟩ := cutoff (back n) σ hg (by
      ext x; simp [back,x.isLt.not_ge]) hm'
    have hu := h _ hx _ hy
    rw [← map_union,card_map,opposite (hi.trans_le hm) (hj.trans_le hm)] at hu
    exact (add_le_add hs ht).trans (bound i hi j hj (by omega))
  have ha := sum_le_sum hσ
  rw [sum_add_distrib,average F _ _ (fun _ hj => front_card (hj.trans_le hm)) hf',
    average G _ _ (fun _ hj => back_card (hj.trans_le hm)) hg',
    sum_const,card_univ,nsmul_eq_mul,← mul_add] at ha
  exact le_of_mul_le_mul_left ha (by positivity)
end
end TT
