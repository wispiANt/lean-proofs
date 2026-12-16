module

public import West.Expose
public import West.SyntheticConfig
public import West.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! # Remaining incidence budget after removing the two singletons and their neighbors -/
public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open Classical in
private lemma unit_loss {V : Type*} [Finite V] (e K : Set V) (hr : e.ncard ≤ 3) :
    3 / 2 * cost (e ∩ K).ncard ≤ 3 / 2 * cost e.ncard + ((e \ K).ncard : ℝ) := by
  have hn := Set.ncard_inter_add_ncard_sdiff_eq_ncard e K
  have hi : (e ∩ K).ncard ≤ 3 := by omega
  have hd : (e \ K).ncard ≤ 3 := by omega
  interval_cases e.ncard <;> interval_cases (e ∩ K).ncard <;>
    interval_cases (e \ K).ncard <;> first | omega | norm_num [cost]

variable {V : Type*} [Finite V] {H : Hypergraph V} {y z a b : V}

open Classical in
lemma remaining_charge (hr : HasMaxRankLe H 3) (R : Finset V)
    (hsep : ∀ v ∈ (shadowGraph H).gallaiEdmondsD R,
      ¬ (shadowGraph H).Adj v y ∧ ¬ (shadowGraph H).Adj v z)
    (hout : ∀ v, v ∉ R → v = y ∨ v = z ∨ v = a ∨ v = b)
    (hy : y ∉ R) (hz : z ∉ R) (e : Set V) (he : e ∈ E(H)) :
    let G := shadowGraph H
    let A := G.gallaiEdmondsA R
    let T := G.gallaiEdmondsComps R
    (∑ K ∈ T, 3 / 2 * cost (e ∩ (K : Set V)).ncard) ≤
      if y ∈ e ∨ z ∈ e then 0 else
        3 / 2 * cost e.ncard + ((A.filter (· ∈ e)).card : ℝ) +
          (if a ∈ e then 1 else 0) + (if b ∈ e then 1 else 0) := by
  classical
  intro G A T
  obtain ⟨hbasic, _, hdis, _⟩ := G.gallaiEdmondsComps_props R
  by_cases hex : ∃ K ∈ T, (e ∩ (K : Set V)).Nonempty
  · obtain ⟨K, hk, v, hv, hvK⟩ := hex
    have hvD := (hbasic K hk).2.1 hvK
    have hvR := (_root_.SimpleGraph.mem_gallaiEdmondsD.mp hvD).1
    have adj (w : V) (hw : w ∈ e) (hne : v ≠ w) : G.Adj v w :=
      (shadowGraph_adj_iff_exists_mem hr).mpr ⟨hne, e, he, hv, hw⟩
    have hno : ¬ (y ∈ e ∨ z ∈ e) := by
      rintro (h | h)
      · exact (hsep v hvD).1 (adj _ h (by rintro rfl; contradiction))
      · exact (hsep v hvD).2 (adj _ h (by rintro rfl; contradiction))
    have hA (w : V) (hw : w ∈ e) (hn : w ∉ K) (hwR : w ∈ R) : w ∈ A :=
      (gallaiEdmonds_adj_mem_comp_or_A hk hvK hwR
        (adj w hw (by rintro rfl; contradiction))).resolve_left hn
    rw [ite_eq_right hno, Finset.sum_eq_single_of_mem K hk]
    · let B := (A.filter (· ∈ e)) ∪ ({a,b} : Finset V).filter (· ∈ e)
      have hsub : e \ (K : Set V) ⊆ (B : Set V) := by
        rintro w ⟨hw, hn⟩
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA w hw hn hwR, hw⟩)
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hw⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hout w hwR with rfl | rfl | h
        · exact (hno (Or.inl hw)).elim
        · exact (hno (Or.inr hw)).elim
        · exact h
      have hbc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hbc
      have hb : (({a,b} : Finset V).filter (· ∈ e)).card ≤
          (if a ∈ e then 1 else 0) + (if b ∈ e then 1 else 0) := by
        rw [Finset.filter_insert, Finset.filter_singleton]
        split_ifs <;> simp; grind
      have hc := hbc.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hb _))
      have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast at hc'
      linarith [unit_loss e (K : Set V) (hr e he).2]
    · intro L hl hne
      have hem : e ∩ (L : Set V) = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨w, hw, hwL⟩
        have hwD := (hbasic L hl).2.1 hwL
        exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA R) hwD
          (hA w hw (Finset.disjoint_left.mp (hdis hl hk hne) hwL)
            (_root_.SimpleGraph.mem_gallaiEdmondsD.mp hwD).1)
      simp [hem, cost]
  · push Not at hex
    rw [Finset.sum_eq_zero (fun K hk ↦ by
      simp [hex K hk, cost])]
    have := cost_nonneg e.ncard
    split_ifs <;> positivity

omit [Finite V] in
open Classical in
private lemma removed_charge (c : SyntheticPreConfig H y z a b) (e : Set V) (he : e ∈ E(H))
    (w : ℝ) (hw : 0 ≤ w) (h : y ∈ e ∨ z ∈ e) :
    2 * (if e.ncard = 3 ∧ (y ∈ e ∨ z ∈ e) then w else 0) +
      (if e = {y,z} then w else 0) +
      (if e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ e ≠ {y,z} ∧ ¬ (a ∈ e ∨ b ∈ e) then w else 0) +
      2 * (if e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ (a ∈ e ∨ b ∈ e) then w else 0) +
      3 / 2 * (if e.ncard = 1 ∧ (y ∈ e ∨ z ∈ e) then w else 0) ≤
    3 / 2 * (cost e.ncard * w) + (if a ∈ e then w else 0) + (if b ∈ e then w else 0) := by
  by_cases hp : e = {y,z}
  · subst e
    simp [Set.ncard_pair c.yz, c.ya.symm, c.yb.symm, c.za.symm, c.zb.symm, cost]
    linarith
  by_cases ht : e.ncard = 3
  · have ha := c.triples e he ht h (show a ∈ ({a,b} : Set V) by simp)
    have hb := c.triples e he ht h (show b ∈ ({a,b} : Set V) by simp)
    norm_num [h, ht, hp, ha, hb, cost]
    linarith
  simp only [h, ht, hp, cost, and_true, true_and, ite_false]
  by_cases h2 : e.ncard = 2
  · have h1 : e.ncard ≠ 1 := by omega
    simp only [h2, true_and, ite_true]
    split_ifs <;> grind
  · simp only [h2, false_and, ite_false]
    split_ifs <;> linarith

open Classical in
theorem west_refined (hmin : IsMinimalWestCounterexample H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) (hp : penalty H f < 1)
    (c : SyntheticPreConfig H y z a b) (R : Finset V)
    (hd : (shadowGraph H).maxMatchedOn R + 1 = R.card)
    (hsep : ∀ v ∈ (shadowGraph H).gallaiEdmondsD R,
      ¬ (shadowGraph H).Adj v y ∧ ¬ (shadowGraph H).Adj v z)
    (hout : ∀ v, v ∉ R → v = y ∨ v = z ∨ v = a ∨ v = b)
    (hy : y ∉ R) (hz : z ∉ R)
    (hexp : ∀ K ∈ (shadowGraph H).gallaiEdmondsComps R, westIsHighComp H f K) :
    2 * synT H f y z + (if {y,z} ∈ H.edgeSet then f {y,z} else 0) +
      synJ H f y z a b + 2 * synF H f y z a b + 3 / 2 * synS H f y z < 2 := by
  classical
  let G := shadowGraph H
  let A := G.gallaiEdmondsA R
  let T := G.gallaiEdmondsComps R
  let L := 2 * synT H f y z + (if {y,z} ∈ H.edgeSet then f {y,z} else 0) +
      synJ H f y z a b + 2 * synF H f y z a b + 3 / 2 * synS H f y z
  have hge : A.card + 1 = T.card := by
    have h := (G.gallai_edmonds_structure R).2
    unfold A T
    change G.maxMatchedOn R + 1 = R.card at hd
    omega
  have hw (v : V) : vertexCoverWeight H f v = 1 := hf.2 v (hmin.1.1 ▸ Set.mem_univ v)
  have hsum : (A.card : ℝ) =
      ∑ e ∈ edgeFinset H, ((A.filter (· ∈ e)).card : ℝ) * f e := by
    calc
      _ = ∑ v ∈ A, vertexCoverWeight H f v := by simp [hw]
      _ = _ := by
        simp_rw [vertexCoverWeight_eq_sum_ite]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hleft : 3 / 2 * (T.card : ℝ) ≤
      ∑ e ∈ edgeFinset H, (∑ K ∈ T, 3 / 2 * cost (e ∩ (K : Set V)).ncard) * f e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, mul_comm]
    conv_lhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun K hk ↦ ?_
    have hh := hexp K hk
    rw [westIsHighComp, penalty_trace_eq] at hh
    simp_rw [mul_assoc, ← Finset.mul_sum]
    linarith
  have heq : (if {y,z} ∈ H.edgeSet then f {y,z} else 0) =
      ∑ e ∈ edgeFinset H, if e = {y,z} then f e else 0 := by
    simp [Finset.sum_ite_eq', mem_edgeFinset]
  have hb : 3 / 2 * (T.card : ℝ) + L ≤ 3 / 2 * penalty H f + (A.card : ℝ) +
      vertexCoverWeight H f a + vertexCoverWeight H f b := by
    refine (add_le_add_left hleft L).trans ?_
    unfold L synT synJ synF synS penalty
    rw [heq, hsum, vertexCoverWeight_eq_sum_ite, vertexCoverWeight_eq_sum_ite]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hm := mem_edgeFinset.mp he
    have h := remaining_charge hmin.1.2.2.1 R hsep hout hy hz e hm
    have hmul := mul_le_mul_of_nonneg_right h (hf.1 e hm)
    by_cases hh : y ∈ e ∨ z ∈ e
    · rw [ite_eq_left hh, zero_mul] at hmul
      have hcost := removed_charge c e hm (f e) (hf.1 e hm) hh
      have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (A.filter (· ∈ e)).card) (hf.1 e hm)
      linarith only [hmul, hcost, hn]
    · rw [ite_eq_right hh] at hmul
      have hn : e ≠ {y,z} := by rintro rfl; simp at hh
      simp only [hh, and_false, false_and, hn, ite_false, mul_zero, add_zero]
      simpa only [add_mul, ite_mul, zero_mul, one_mul, mul_assoc] using hmul
  rw [hw, hw, ← hge, Nat.cast_add, Nat.cast_one] at hb
  change L < 2
  linarith [Nat.cast_nonneg (α := ℝ) A.card]

end Papers.arxiv_2606_16921
