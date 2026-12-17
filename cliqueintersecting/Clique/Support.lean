module
public import Clique.Spectral
@[expose] public section
noncomputable section
open Finset
namespace Clique
variable {n N k t : ℕ}

lemma block_size (k : ℕ) (A : Finset (Fin n)) : (block k A).card = A.card.choose k := by
  rw [← card_powersetCard]
  refine card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro e he
    exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,e.property⟩
  · intro e he
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp he
    exact ⟨⟨e,hk⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

lemma overlap (ht : 0 < t) (hk : 0 < k) (A B : Edge n t) (hne : A ≠ B) :
    t.choose k + (t-1).choose (k-1) ≤ (blocks n k t A ∪ blocks n k t B).card := by
  have h : (A.val ∩ B.val).card < t := by
    by_contra! h
    have a : A.val ∩ B.val = A.val := eq_of_subset_of_card_le inter_subset_left (A.property.le.trans h)
    have b : A.val ∩ B.val = B.val := eq_of_subset_of_card_le inter_subset_right (B.property.le.trans h)
    exact hne (Subtype.ext (a.symm.trans b))
  have he : block k A.val ∩ block k B.val = block k (A.val ∩ B.val) := by
    ext; simp [block, subset_inter_iff]
  have hcard := card_union_add_card_inter (block k A.val) (block k B.val)
  rw [he,block_size,block_size,block_size,A.property,B.property] at hcard
  have hp := Nat.choose_succ_succ (t-1) (k-1)
  rw [show (t-1).succ = t by omega, show (k-1).succ = k by omega] at hp
  have := Nat.choose_le_choose k (show (A.val ∩ B.val).card ≤ t-1 by omega)
  unfold blocks
  omega

lemma missing_edge (hk : 2 ≤ k) (hkt : k ≤ t) (c : Fin n → Fin N)
    (A : Edge n t) (T : Graph N k) (ht : ¬ ∃ B, blocks N k t B ⊆ T) :
    ∃ d ∈ blocks n k t A, ∀ e ∈ T, d.val.image c ≠ e.val := by
  by_contra! h
  have hi : Set.InjOn c ↑A.val := by
    intro x hx y hy he
    have hsub : ({x,y} : Finset _) ⊆ A.val := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨D,hd,hs,hc⟩ := exists_subsuperset_card_eq hsub
      (by have := card_insert_le x {y}; simp at this; omega) (hkt.trans A.property.ge)
    obtain ⟨e,_,he'⟩ := h ⟨D,hc⟩ (mem_filter.mpr ⟨mem_univ _,hs⟩)
    have hinj : Set.InjOn c ↑D := card_image_iff.mp (by
      change D.image c = e.val at he'
      rw [he',e.property,hc])
    exact hinj (hd (by simp)) (hd (by simp)) he
  apply ht
  refine ⟨⟨A.val.image c,(card_image_of_injOn hi).trans A.property⟩,?_⟩
  intro e he
  obtain ⟨D,hs,hd⟩ := subset_image_iff.mp (show e.val ⊆ A.val.image c from (mem_filter.mp he).2)
  have hc : D.card = k := by
    have hinj : Set.InjOn c ↑D := hi.mono (fun _ hx => hs hx)
    rw [← card_image_of_injOn hinj,hd,e.property]
  obtain ⟨e',ht',he'⟩ := h ⟨D,hc⟩ (mem_filter.mpr ⟨mem_univ _,hs⟩)
  exact (show e' = e from Subtype.ext (he'.symm.trans hd)) ▸ ht'

lemma cancel_edge {E : Type} [DecidableEq E] [Fintype E] (U : Finset E)
    (d : E) (hd : d ∈ U) (g : Finset E → ℝ) (hg : ∀ S, g (insert d S) = g S) :
    walsh g U = 0 := by
  unfold walsh
  rw [← powerset_univ, ← insert_erase (mem_univ d), sum_powerset_insert (notMem_erase _ _),
    ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have hn : d ∉ S := fun hh => notMem_erase _ _ (mem_powerset.mp hS hh)
  rw [hg, chi_insert U S d hn, ite_eq_left hd]
  ring

lemma pull_vanish (hk : 2 ≤ k) (hkt : k ≤ t) (c : Fin n → Fin N)
    (A : Edge n t) (U : Graph n k) (hu : blocks n k t A ⊆ U)
    (T : Graph N k) (ht : ¬ ∃ B, blocks N k t B ⊆ T) :
    walsh (fun S => chi T (quotGraph c S)) U = 0 := by
  obtain ⟨d,hd,hmiss⟩ := missing_edge hk hkt c A T ht
  apply cancel_edge U d (hu hd)
  intro S
  have eq : T ∩ quotGraph c (insert d S) = T ∩ quotGraph c S := by
    ext e
    simp only [mem_inter,quotGraph,mem_filter,mem_univ,true_and,mem_insert]
    grind
  unfold chi
  rw [eq]

lemma inverseWalsh {E : Type} [DecidableEq E] [Fintype E] (f : Finset E → ℝ) (R : Finset E) :
    ∑ T, walsh f T * chi T R = f R * (2:ℝ)^Fintype.card E := by
  simp only [walsh,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, show ∀ S : Finset E, (∑ T, chi T S * chi T R) =
    if S = R then (2:ℝ)^Fintype.card E else 0 by
      intro S; simpa only [chi_comm S,chi_comm R] using deltaSum S R]
  simp [mul_ite]

lemma transfer_support (hk : 2 ≤ k) (hkt : k ≤ t) (c : Fin n → Fin N)
    (f : Graph N k → ℝ) (hw : ∀ T, (∃ B, blocks N k t B ⊆ T) → walsh f T = 0)
    (U : Graph n k) (hu : ∃ A, blocks n k t A ⊆ U) :
    walsh (fun S => f (quotGraph c S)) U = 0 := by
  obtain ⟨A,ha⟩ := hu
  apply mul_right_cancel₀ (show (2:ℝ)^Fintype.card (Edge N k) ≠ 0 by positivity)
  rw [zero_mul,walsh,sum_mul]
  simp_rw [mul_right_comm (f _) (chi U _), ← inverseWalsh, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun T _ => ?_
  rw [← mul_sum]
  by_cases h : ∃ B, blocks N k t B ⊆ T
  · rw [hw T h,zero_mul]
  · exact mul_eq_zero_of_right _ (pull_vanish hk hkt c A U ha T h)
end Clique
