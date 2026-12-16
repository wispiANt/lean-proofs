module

public import Bourin.Frames

@[expose] public section

noncomputable section
namespace Bourin
open Matrix Complex Finset
open scoped Matrix ComplexConjugate
variable {n : ℕ}
set_option maxHeartbeats 800000

lemma top (s : Fin n → ℝ) (k : ℕ) :
    ∃ I : Finset (Fin n), I.card ≤ k ∧ (I.card = k ∨ I = univ) ∧
      ∀ i ∈ I, ∀ j ∉ I, s j ≤ s i := by
  induction k with
  | zero => exact ⟨∅,by simp,Or.inl rfl,by simp⟩
  | succ k ih =>
    obtain ⟨I,h,c,p⟩ := ih
    by_cases e : I = univ
    · exact ⟨I,by omega,Or.inr e,p⟩
    obtain ⟨i,hi,m⟩ := exists_max_image (univ \ I) s
      (by simpa using (show (univ \ I).Nonempty from
        sdiff_nonempty.mpr (fun z => e (Subset.antisymm (subset_univ I) z))))
    have o := (mem_sdiff.mp hi).2
    refine ⟨insert i I,by rw [card_insert_of_notMem o]; omega,
      Or.inl (by rw [card_insert_of_notMem o,c.resolve_right e]),?_⟩
    intro l hl j hj
    have z : j ∉ I := fun a => hj (mem_insert_of_mem a)
    rcases mem_insert.mp hl with rfl|w
    · exact m j (mem_sdiff.mpr ⟨mem_univ _,z⟩)
    · exact p l w j z

lemma threshold (s : Fin n → ℝ) (nn : ∀ i, 0 ≤ s i) (k : ℕ) :
    ∃ I : Finset (Fin n), I.card ≤ k ∧ ∃ t : ℝ, 0 ≤ t ∧
      t*k + ∑ j, max (s j - t) 0 = ∑ j ∈ I, s j := by
  obtain ⟨I,h,c,p⟩ := top s k
  refine ⟨I,h,?_⟩
  by_cases e : I = univ
  · exact ⟨0,le_rfl,by simp [e, max_eq_left (nn _)]⟩
  obtain ⟨i,hi,m⟩ := exists_max_image (univ \ I) s
    (sdiff_nonempty.mpr (fun z => e (Subset.antisymm (subset_univ I) z)))
  refine ⟨s i,nn i,?_⟩
  rw [← c.resolve_right e,← sum_subset (subset_univ I) (f := fun j => max (s j-s i) 0)
    (fun j hj hj' => max_eq_right (sub_nonpos.mpr (m j (mem_sdiff.mpr ⟨hj,hj'⟩))))]
  rw [sum_congr rfl (g := fun j => s j-s i)
    (fun j hj => max_eq_left (sub_nonneg.mpr (p j hj i (mem_sdiff.mp hi).2))),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma Frame.mask {R : Mat n} (h : Frame R) (I : Finset (Fin n)) :
    let M := R * D (fun i => if i ∈ I then 1 else 0)
    Frame M ∧ total M ≤ (I.card : ℝ) := by
  constructor
  · intro A j
    rw [conjTranspose_mul,ds,Matrix.mul_assoc]
    apply le_trans _ (h A j)
    apply sum_le_sum
    intro i _
    by_cases e : i ∈ I
    · simp [e]
    · simpa [e] using normSq_nonneg ((Rᴴ*A) i j)
  · apply le_trans (b := ∑ j : Fin n, if j ∈ I then (1 : ℝ) else 0)
    · apply sum_le_sum
      intro j _
      by_cases e : j ∈ I
      · simpa [mass,e] using h.col j
      · simp [mass,e]
    · simp

lemma Expansion.upper {A U V : Mat n} {s} (h : Expansion A U V s)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ y ∈ scores k A, y ≤ t*k + ∑ j, max (s j - t) 0 := by
  rintro _ ⟨R,S,r,z,u,v,rfl⟩
  have l := split h R S t 1 1 ht one_pos (by norm_num)
  have m : (∑ j, max (s j-t) 0 * (1 * mass (Rᴴ*U) j + 1 * mass (Sᴴ*V) j)) ≤
      (∑ j, max (s j-t) 0) * 2 := by
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
    linarith [r U j,z V j,h.left.col j,h.right.col j]
  nlinarith

lemma test_le {R S : Mat n} {k : ℕ} (r : Frame R) (s : Frame S)
    (u : total R ≤ k) (v : total S ≤ k) (A : Mat n) : test R S A ≤ ky k A := by
  obtain ⟨_,_,_,h,_⟩ := paired A Aᴴ (by simp)
  exact le_csSup ⟨_,h.upper k 0 le_rfl⟩ ⟨R,S,r,s,u,v,rfl⟩

lemma singular_lower (A : Mat n) (k : ℕ) (I : Finset (Fin n)) (b : I.card ≤ k) :
    ∑ j ∈ I, singular A j ≤ ky k A := by
  obtain ⟨_,V,W,h,_,e⟩ := paired A Aᴴ (by simp)
  let M := D fun i => if i ∈ I then (1 : ℝ) else 0
  have u := h.left.mask I
  have v := h.right.mask I
  have l := test_le u.1 v.1 (u.2.trans (Nat.cast_le.mpr b)) (v.2.trans (Nat.cast_le.mpr b)) A
  change test (V*M) (W*M) A ≤ _ at l
  have f : (V*M)ᴴ*A*(W*M) = M * D (singular A) * M := by
    rw [← e]
    simp [M,Matrix.mul_assoc]
  unfold test at l
  rw [f] at l
  convert l using 1
  rw [← sum_filter_of_ne (s := univ) (p := fun j => j ∈ I)
    (f := fun j => ((M * D (singular A) * M) j j).re) (by
      intro j _ h
      by_contra a
      simp [M,a] at h)]
  simp only [filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl
  intro j hj
  simp [M,hj,D,diagonal_mul_diagonal]

theorem ky_formula (A : Mat n) (k : ℕ) :
    IsGreatest {y | ∃ I : Finset (Fin n), I.card ≤ k ∧ y = ∑ i ∈ I, singular A i} (ky k A) := by
  obtain ⟨_,_,_,h,_⟩ := paired A Aᴴ (by simp)
  obtain ⟨I,b,t,ht,z⟩ := threshold _ h.nn k
  constructor
  · refine ⟨I,b,le_antisymm ?_ (singular_lower A k I b)⟩
    rw [← z]
    exact csSup_le ⟨_,scores_zero A k⟩ (h.upper k t ht)
  · rintro _ ⟨J,hJ,rfl⟩
    exact singular_lower A k J hJ

theorem ky_trace (A : Mat n) : ky n A = ∑ i, singular A i := by
  obtain ⟨_,_,_,h,_⟩ := paired A Aᴴ (by simp)
  apply le_antisymm _ (singular_lower A n univ (by simp))
  simpa [max_eq_left (h.nn _)] using
    (show ky n A ≤ _ from csSup_le ⟨_,scores_zero A n⟩ (h.upper n 0 le_rfl))
