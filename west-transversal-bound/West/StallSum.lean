module
public import West.StallEdge
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Papers.arxiv_2606_16921.Stall
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] {H : Hypergraph V} {x : V} {G : SimpleGraph V}
  {f : Set V → ℝ} {F : Finset (Finset V)} {K : Finset V} {c d g : ℝ}

def shorts {W : Type*} [Finite W] (H : Hypergraph W) (f : Set W → ℝ) (x : W)
    (F : Finset (Finset W)) :=
  ∑ K ∈ small x F, ∑ v ∈ K, lowWeightAt H f v

lemma short_eq {W : Type*} [Finite W] (H : Hypergraph W) (f : Set W → ℝ) (v : W) :
    lowWeightAt H f v = ∑ e ∈ edgeFinset H, inc e v * f e := by
  classical
  simp [lowWeightAt_def, Finset.sum_filter, inc, ite_mul]

lemma shorts_le {W : Type*} [Finite W] {H : Hypergraph W} {f : Set W → ℝ}
    {x : W} (hm : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x) (F : Finset (Finset W)) :
    shorts H f x F ≤ (small x F).card * lowWeightAt H f x := by
  classical
  rw [shorts, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hK).2.1
  simpa using hm v

open Classical in
lemma counts {W : Type*} (x : W) (F : Finset (Finset W)) :
    F.card = (big F).card + (small x F).card + (if {x} ∈ F then 1 else 0) := by
  classical
  have h1 : F.filter (fun K ↦ K.card = 1 ∧ x ∈ K) = if {x} ∈ F then {{x}} else ∅ := by
    ext K
    simp only [Finset.mem_filter]
    split_ifs with h
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨_,hK,hx⟩
        exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
          (by simp [hK])).symm
      · rintro rfl
        simp [h]
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hk,hK,hx⟩
      exact h ((Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
        (by simp [hK])) ▸ hk)
  have h2 := Finset.card_filter_add_card_filter_not (fun K : Finset W ↦ K.card = 1) (s := F)
  have h3 := Finset.card_filter_add_card_filter_not (fun K : Finset W ↦ x ∈ K)
    (s := F.filter fun K ↦ K.card = 1)
  rw [Finset.filter_filter, Finset.filter_filter, h1] at h3
  unfold big small
  rw [← h2, ← h3]
  split_ifs <;> simp only [Finset.card_singleton,Finset.card_empty,ne_eq] <;> ac_rfl

open Classical in
lemma component {V : Type*} [Finite V] {H : Hypergraph V} {f : Set V → ℝ} {K : Finset V}
    (hs : IsSpanning H) (hf : IsExactFracEdgeCover H f)
    (hh : westIsHighComp H f K) (x : V) (g : ℝ) :
    4 - (if K.card ≠ 1 then (1 : ℝ) else 0) -
      g * (if K.card = 1 ∧ x ∉ K then ∑ v ∈ K, lowWeightAt H f v else 0) ≤
    ∑ e ∈ edgeFinset H, price x g e K * f e := by
  classical
  by_cases h : K.card = 1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h
    have hv := hf.2 v (hs ▸ Set.mem_univ v)
    rw [vertexCoverWeight_eq_sum_ite] at hv
    simp only [Finset.card_singleton,ne_eq,not_true_eq_false,↓reduceIte,
      sub_zero,true_and,Finset.sum_singleton,short_eq]
    rw [← mul_one (4 : ℝ), ← hv, ← Finset.sum_const_zero (s := edgeFinset H) (M := ℝ),
      ← Finset.sum_ite_irrel,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    simp only [price,Finset.card_singleton,↓reduceIte,Finset.coe_singleton,
      Set.inter_singleton_nonempty,inc,Finset.sum_const_zero]
    split_ifs <;> grind
  · unfold westIsHighComp at hh
    rw [penalty_trace_eq] at hh
    simp only [price,h,ne_eq,not_false_eq_true,false_and,↓reduceIte,mul_zero,sub_zero,
      mul_assoc,← Finset.mul_sum]
    linarith

lemma cut_mass (hs : IsSpanning H) (hf : IsExactFracEdgeCover H f) (G : SimpleGraph V) :
    ((cut G).card : ℝ) = ∑ e ∈ edgeFinset H, ((e ∩ (cut G : Set V)).ncard : ℝ) * f e := by
  classical
  calc
    _ = ∑ v ∈ cut G, vertexCoverWeight H f v := by
      rw [Finset.sum_congr rfl fun v _ ↦ hf.2 v (hs ▸ Set.mem_univ v)]
      simp
    _ = _ := by
      simp_rw [vertexCoverWeight_eq_sum_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have h : e ∩ (cut G : Set V) = ↑((cut G).filter fun v ↦ v ∈ e) := by
        ext
        simp only [Set.mem_inter_iff,Finset.mem_coe,Finset.mem_filter,and_comm]
      rw [h, Set.ncard_coe_finset, ← Finset.sum_filter]
      simp

lemma budget (P : Partial H x G) (hs : IsSpanning H) (hf : IsExactFracEdgeCover H f)
    (hp : penalty H f < 1) (hh : ∀ K ∈ Comps G, westIsHighComp H f K)
    (hF : F ⊆ Comps G) (R : Rates G x F c d g) :
    4 * (F.card : ℝ) - (big F).card - g * shorts H f x F <
      2 * ((cut G).card : ℝ) + 3*c - d * lowWeightAt H f x := by
  classical
  have h1 := Finset.sum_le_sum (s := F) (fun K hK ↦ component hs hf (hh K (hF hK)) x g)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    mul_comm,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,← Finset.sum_filter,Finset.sum_comm] at h1
  refine lt_of_le_of_lt h1 ?_
  refine lt_of_le_of_lt (b := 2 * ((cut G).card : ℝ) + 3*c*penalty H f -
    d * lowWeightAt H f x) ?_ ?_
  · rw [cut_mass hs hf,short_eq,penalty,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [← Finset.sum_mul,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,← sub_mul]
    exact mul_le_mul_of_nonneg_right (total_price P (mem_edgeFinset.mp he) hF R)
      (hf.1 e (mem_edgeFinset.mp he))
  · nlinarith [R.pos]

end
end Papers.arxiv_2606_16921.Stall
