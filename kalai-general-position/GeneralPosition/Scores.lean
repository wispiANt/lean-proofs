module

public import GeneralPosition.Orders
public import GeneralPosition.Circuit

@[expose] public section

open Finset Module
namespace Cascade
variable {α E : Type} [DecidableEq α] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] {v : α → E} {U A : Finset α}

omit [FiniteDimensional ℝ E] in
theorem UniformRow.constant (h : UniformRow v U) (ha : A ⊆ U)
    (hs : A.card = finrank ℝ E + 1) {w : α → ℝ}
    (hw : ∀ i ∈ A, 0 < w i) (he : ∑ i ∈ A, w i • v i = 0)
    {c : α → ℝ} (hc : ∑ i ∈ A, c i • v i = 0) {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    c x / w x = c y / w y := by
  by_cases hn : x = y
  · rw [hn]
  let a := fun i => c i - c y / w y * w i
  have h0 : a y = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hw y hy).ne').symm
  have hz : ∑ i ∈ A.erase y, a i • v i = 0 := by
    rw [sum_erase_eq_sub hy,h0,zero_smul,sub_zero]
    simp only [a,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hc,he,smul_zero,sub_zero]
  exact (div_eq_iff (hw x hx).ne').mpr (sub_eq_zero.mp (h.indep
    ((erase_subset _ _).trans ha) (by rw [card_erase_of_mem hy,hs];omega)
    hz x (mem_erase.mpr ⟨hn,hx⟩)))

omit [FiniteDimensional ℝ E] in
theorem UniformRow.distinct_scores (h : UniformRow v U) (ha : A ⊆ U)
    (hs : A.card = finrank ℝ E + 1) {w : α → ℝ}
    (hw : ∀ i ∈ A, 0 < w i) (he : ∑ i ∈ A, w i • v i = 0)
    {u : α} (hu : u ∈ U) (hn : u ∉ A) {c : α → ℝ}
    (hc : ∑ i ∈ A, c i • v i = v u) :
    Set.InjOn (fun x => c x / w x) ↑A := by
  intro x hx y hy heq
  by_contra hne
  let D := (A.erase x).erase y
  have hd : D ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hud : u ∉ D := fun h => hn (hd h)
  let a := fun i => c i - c y / w y * w i
  have hx0 : a x = 0 := sub_eq_zero.mpr ((div_eq_iff (hw x hx).ne').mp heq)
  have hy0 : a y = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hw y hy).ne').symm
  have hy' := mem_erase.mpr ⟨Ne.symm hne,show y ∈ A from hy⟩
  have hz : ∑ i ∈ D, a i • v i = v u := by
    unfold D
    rw [sum_erase_eq_sub hy',sum_erase_eq_sub (show x ∈ A from hx),hx0,hy0]
    simp only [a,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hc,he,smul_zero,zero_smul,sub_zero]
  let b := fun i => if i = u then (-1:ℝ) else a i
  have hsum : ∑ i ∈ insert u D, b i • v i = 0 := by
    rw [sum_insert hud,sum_congr (s₂ := D) (g := fun i => a i • v i) rfl
      (fun i hi => by simp [b,show i ≠ u by rintro rfl; contradiction]),hz]
    simp [b]
  have hh : (insert u D).card ≤ finrank ℝ E := by
    have := card_pos.mpr (show (A.erase x).Nonempty from ⟨_,hy'⟩)
    rw [card_erase_of_mem (show x ∈ A from hx)] at this
    rw [card_insert_of_notMem hud,show D.card = _ from card_erase_of_mem hy',
      card_erase_of_mem (show x ∈ A from hx)]
    omega
  have := h.indep (insert_subset hu (hd.trans ha)) hh hsum u (mem_insert_self ..)
  simp [b] at this

theorem UniformRow.substitutions (h : UniformRow v U) (ha : A ⊆ U)
    (hc : Circuit v A) {S T : Finset α} (hs : S ⊆ A) (hne : S.Nonempty)
    (ht : T ⊆ U \ A) (hn : S.card.choose 2 ≤ T.card) :
    ∃ (b : α) (y : α → α), b ∈ S ∧ Set.InjOn y ↑(S.erase b) ∧
      (∀ x ∈ S.erase b, y x ∈ T) ∧
      ∀ D ⊆ S.erase b, D.Nonempty → ¬ Circuit v ((A \ D) ∪ D.image y) := by
  classical
  obtain ⟨a,hsa⟩ := hne
  let _ : Nonempty α := ⟨a⟩
  choose c _ hrep using fun u => h.positive_span ha hc (v u)
  obtain ⟨hr,w,hw,he⟩ := hc
  let score := fun u x => c u x / w x
  have hi (u) (hu : u ∈ T) : Set.InjOn (score u) ↑S := by
    obtain ⟨hu,hout⟩ := mem_sdiff.mp (ht hu)
    exact (h.distinct_scores ha hr hw he hu hout (hrep u)).mono (coe_subset.mpr hs)
  obtain ⟨b,y,hb,hy,hyt,hbest⟩ := Orders.ordered_choice score S T hi ⟨a,hsa⟩ hn
  refine ⟨b,y,hb,hy,hyt,fun D hd hD hcir => ?_⟩
  obtain ⟨z,hz,hbetter⟩ := hbest D hd hD
  obtain ⟨_,r,hpos,hsum⟩ := hcir
  have hbA := hs hb
  have hzA := hs (mem_erase.mp (hd hz)).2
  have hbd : b ∉ D := fun h => notMem_erase _ _ (hd h)
  have hdis : Disjoint (A \ D) (D.image y) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (mem_sdiff.mp (ht (hyt x (hd hx)))).2 (mem_sdiff.mp hi).1
  rw [sum_union hdis,sum_image (hy.mono (coe_subset.mpr hd))] at hsum
  let d := fun i => (if i ∈ D then 0 else r i) + ∑ x ∈ D, r (y x) * c (y x) i
  have hd0 : ∑ i ∈ A, d i • v i = 0 := by
    simp only [d,add_smul,sum_add_distrib,sum_smul,mul_smul]
    rw [sum_comm (s := A) (t := D)]
    simp_rw [← smul_sum,hrep]
    have hrem : ∑ i ∈ A, (if i ∈ D then (0 : ℝ) else r i) • v i =
        ∑ i ∈ A \ D, r i • v i := by
      rw [show A \ D = A.filter (fun i => i ∉ D) by ext; simp,sum_filter]
      simp [ite_smul]
    rwa [hrem]
  have heq := h.constant ha hr hw he hd0 hzA hbA
  have hlt : ∑ x ∈ D, r (y x) * c (y x) z / w z <
      ∑ x ∈ D, r (y x) * c (y x) b / w b := by
    apply sum_lt_sum_of_nonempty hD
    intro x hx
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hbetter x hx)
      (hpos _ (mem_union_right _ (mem_image_of_mem y hx)))
  have hpb := div_pos (hpos b (mem_union_left _ (mem_sdiff.mpr ⟨hbA,hbd⟩))) (hw b hbA)
  simp only [d,hz,hbd,ite_true,ite_false,zero_add,add_div,Finset.sum_div] at heq
  linarith

end Cascade
