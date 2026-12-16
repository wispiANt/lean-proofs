module

public import West.SyntheticConfig
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! # Pair substitution at two vertices with common triple neighbors -/

@[expose] public section

namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

universe u
variable {V : Type u} {H : Hypergraph V} {y z a b : V}

namespace Synthetic

abbrev rest (y z : V) : Set V := ({y,z} : Set V)ᶜ

def Lifts (H : Hypergraph V) (y z a b : V) (s : Set (rest y z)) : Prop :=
  ∃ e ∈ H.edgeSet, ∀ x ∈ s, x.val ∈ e ∨ (x.val ∈ ({a,b} : Set V) ∧ (y ∈ e ∨ z ∈ e))

theorem lift [Finite V] (c : SyntheticConfig H y z a b)
    {K : Hypergraph (rest y z)} (hs : IsSpanning K) (hc : IsEdgeCovering K)
    (hl : ∀ s ∈ K.edgeSet, Lifts H y z a b s) :
    edgeCoverNum H ≤ edgeCoverNum K + 1 := by
  classical
  obtain ⟨C, hC, heq⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hc
  choose p hp hmem using fun s : ↥C => hl s.val (hC.1 s.property)
  let D := C.attach.image p
  have hd : (D : Set (Set V)) ⊆ H.edgeSet := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact hp s
  let U := ⋃₀ (D : Set (Set V))
  have covered (x : V) : x = y ∨ x = z ∨ x ∈ U ∨
      (x ∈ ({a,b} : Set V) ∧ (y ∈ U ∨ z ∈ U)) := by
    by_cases hy : x = y
    · exact .inl hy
    by_cases hz : x = z
    · exact .inr (.inl hz)
    let w : rest y z := ⟨x, by simp [rest, hy, hz]⟩
    obtain ⟨s, h, hs'⟩ := hC.2 (show w ∈ K.vertexSet by rw [show K.vertexSet = _ from hs]; trivial)
    let t : ↥C := ⟨s, h⟩
    have sub : p t ⊆ U := fun _ hw => ⟨p t, Finset.mem_image_of_mem p (Finset.mem_attach _ t), hw⟩
    exact .inr (.inr ((hmem t w hs').imp (fun h => sub h) (fun h => ⟨h.1, h.2.imp
      (fun h => sub h) (fun h => sub h)⟩)))
  have aux : ∃ e ∈ H.edgeSet, ∀ x, x ∈ U ∨ x ∈ e := by
    by_cases hy : y ∈ U
    · refine ⟨_, c.hz, fun x => ?_⟩
      specialize covered x
      simp only [Set.mem_insert_iff]
      grind
    by_cases hz : z ∈ U
    · refine ⟨_, c.hy, fun x => ?_⟩
      specialize covered x
      simp only [Set.mem_insert_iff]
      grind
    refine ⟨_, c.pair, fun x => ?_⟩
    specialize covered x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  obtain ⟨e, he, h⟩ := aux
  have hcov : IsEdgeCover H (↑(insert e D : Finset (Set V))) := by
    rw [Finset.coe_insert]
    refine ⟨Set.insert_subset he hd, fun x _ => ?_⟩
    rw [Set.sUnion_insert]
    exact (h x).symm
  calc
    _ ≤ (insert e D).card := edgeCoverNum_le_of_isEdgeCover hcov
    _ ≤ D.card + 1 := Finset.card_insert_le _ _
    _ ≤ C.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le _
    _ = _ := by rw [Finset.card_attach, heq]


/- The two images of a parent under half-weight substitution. -/
open Classical in
noncomputable def child (y z a b t : V) (e : Set V) : Set (rest y z) :=
  if e.ncard = 3 ∧ (y ∈ e ∨ z ∈ e) then ∅
  else if e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ e ≠ {y,z} ∧ ¬(a ∈ e ∨ b ∈ e) then
    Subtype.val ⁻¹' insert t e
  else Subtype.val ⁻¹' e

def extra (y z a b : V) : Set (rest y z) := Subtype.val ⁻¹' ({a,b} : Set V)

noncomputable def smaller (H : Hypergraph V) (y z a b : V) : Hypergraph (rest y z) where
  vertexSet := Set.univ
  edgeSet := {s | s = extra y z a b ∨
    ∃ e ∈ H.edgeSet, s = child y z a b a e ∨ s = child y z a b b e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

lemma lifts (c : SyntheticConfig H y z a b) :
    ∀ s ∈ (smaller H y z a b).edgeSet, Lifts H y z a b s := by
  classical
  rintro s (rfl | ⟨e, he, rfl | rfl⟩)
  · exact ⟨_, c.hy, fun x hx => Or.inl (Set.mem_insert_of_mem _ hx)⟩
  all_goals
    refine ⟨e, he, fun x hx => ?_⟩
    unfold child at hx
    split_ifs at hx <;> simp only [Set.mem_preimage, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.notMem_empty] at hx ⊢ <;> grind


variable [Finite V] {f : Set V → ℝ}

open Classical in
noncomputable def w (H : Hypergraph V) (f : Set V → ℝ) (y z a b t : V) (s : Set (rest y z)) :=
  ∑ e ∈ (edgeFinset H).filter (fun e => child y z a b t e = s), f e / 2

open Classical in
noncomputable def weight (H : Hypergraph V) (f : Set V → ℝ) (y z a b : V) (r : ℝ)
    (s : Set (rest y z)) :=
  w H f y z a b a s + w H f y z a b b s + if s = extra y z a b then r else 0

lemma weight_nonneg (hf : IsExactFracEdgeCover H f) {r : ℝ} (hr : 0 ≤ r)
    (s : Set (rest y z)) : 0 ≤ weight H f y z a b r s := by
  have hw (t : V) : 0 ≤ w H f y z a b t s :=
    Finset.sum_nonneg fun e he =>
      div_nonneg (hf.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)) (by norm_num)
  refine add_nonneg (add_nonneg (hw _) (hw _)) ?_
  split <;> first | exact hr | exact le_rfl

lemma integral (H : Hypergraph V) (f : Set V → ℝ) (y z a b : V) (r : ℝ)
    (p : Set (rest y z) → ℝ) :
    ∑ s ∈ edgeFinset (smaller H y z a b), p s * weight H f y z a b r s =
      (∑ e ∈ edgeFinset H, (p (child y z a b a e) * (f e / 2) +
        p (child y z a b b e) * (f e / 2))) + p (extra y z a b) * r := by
  classical
  let S := edgeFinset (smaller H y z a b)
  have hw (t : V) (ht : t = a ∨ t = b) :
      ∑ s ∈ S, p s * w H f y z a b t s =
      ∑ e ∈ edgeFinset H, p (child y z a b t e) * (f e / 2) := by
    have hm : (↑(edgeFinset H) : Set (Set V)).MapsTo (child y z a b t) S := by
      intro e he
      refine mem_edgeFinset.mpr (.inr ⟨e, mem_edgeFinset.mp he, ?_⟩)
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by
      rw [show child y z a b t e = s from (Finset.mem_filter.mp he).2]
  have hm : extra y z a b ∈ S := mem_edgeFinset.mpr (.inl rfl)
  simp only [weight, mul_add, Finset.sum_add_distrib]
  rw [hw a (.inl rfl), hw b (.inr rfl)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  rw [ite_eq_left hm]


omit [Finite V] in
lemma card_val (e : Set V) :
    ((Subtype.val : rest y z → V) ⁻¹' e).ncard = (e ∩ rest y z).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, Set.image_preimage_eq_inter_range,
    Subtype.range_val]

omit [Finite V] in
lemma card_extra (c : SyntheticConfig H y z a b) : (extra y z a b).ncard = 2 := by
  rw [extra, card_val, Set.inter_eq_self_of_subset_left, Set.ncard_pair c.ab]
  intro x hx
  rcases hx with rfl | hx
  · simp [rest, c.ya.symm, c.za.symm]
  · rw [Set.mem_singleton_iff] at hx; subst x; simp [rest, c.yb.symm, c.zb.symm]

open Classical in
lemma card_child (c : SyntheticConfig H y z a b) {e : Set V} (hr : e.ncard ≤ 3)
    {t : V} (ht : t = a ∨ t = b) :
    (child y z a b t e).ncard =
      if y ∈ e ∨ z ∈ e then
        if e.ncard = 2 ∧ e ≠ {y,z} then if a ∈ e ∨ b ∈ e then 1 else 2 else 0
      else e.ncard := by
  classical
  by_cases hit : y ∈ e ∨ z ∈ e
  · have hh : 0 < (e ∩ ({y,z} : Set V)).ncard := by
      apply (Set.ncard_pos (Set.toFinite _)).mpr
      rcases hit with h | h
      · exact ⟨y, h, by simp⟩
      · exact ⟨z, h, by simp⟩
    have hn := Set.ncard_inter_add_ncard_sdiff_eq_ncard e ({y,z} : Set V) (Set.toFinite e)
    change _ + (e ∩ rest y z).ncard = e.ncard at hn
    by_cases h3 : e.ncard = 3
    · simp [child, hit, h3]
    by_cases h2 : e.ncard = 2
    · by_cases he : e = {y,z}
      · subst e
        simp [child, rest, Set.ncard_pair c.yz]
      have hlt : (e ∩ ({y,z} : Set V)).ncard < 2 := by
        by_contra! h
        have heq : e ∩ ({y,z} : Set V) = {y,z} :=
          Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [Set.ncard_pair c.yz]; exact h)
        exact he ((Set.eq_of_subset_of_ncard_le Set.inter_subset_left
          (by rw [h2]; exact h) : e ∩ ({y,z} : Set V) = e).symm.trans heq)
      have h1 : (e ∩ rest y z).ncard = 1 := by omega
      by_cases ha : a ∈ e ∨ b ∈ e
      · simp [child, h2, hit, ha, he, card_val, h1]
      have ht' : t ∈ rest y z := by
        rcases ht with rfl | rfl <;> simp [rest, c.ya.symm, c.za.symm, c.yb.symm, c.zb.symm]
      have he' : t ∉ e := by grind
      have heq : insert t e ∩ rest y z = insert t (e ∩ rest y z) := by ext; grind
      have ht0 : t ∉ e ∩ rest y z := fun h => he' h.1
      simp [child, h2, hit, ha, he, card_val, heq, Set.ncard_insert_of_notMem ht0, h1]
    have h0 : (e ∩ rest y z).ncard = 0 := by omega
    simp [child, hit, h3, h2, card_val, h0]
  · have hsub : e ⊆ rest y z := by
      intro x hx
      simp only [rest, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      grind
    simp [child, hit, card_val, Set.inter_eq_self_of_subset_left hsub]


lemma rank (c : SyntheticConfig H y z a b) (hr : HasMaxRankLe H 3) :
    HasMaxRankLe (smaller H y z a b) 3 := by
  intro s hs
  refine ⟨Set.toFinite _, ?_⟩
  rcases hs with rfl | ⟨e, he, rfl | rfl⟩
  · rw [card_extra c]; decide
  · rw [card_child c (hr e he).2 (.inl rfl)]
    split_ifs <;> first | exact (hr e he).2 | decide
  · rw [card_child c (hr e he).2 (.inr rfl)]
    split_ifs <;> first | exact (hr e he).2 | decide

lemma charge (c : SyntheticConfig H y z a b) (hr : HasMaxRankLe H 3)
    (f : Set V → ℝ) (r : ℝ) :
    penalty (smaller H y z a b) (weight H f y z a b r) =
      penalty H f + 1/3 * synF H f y z a b - 2/3 * f {y,z} - synS H f y z + 2/3 * r := by
  classical
  have hw : f {y,z} = ∑ e ∈ edgeFinset H, if e = {y,z} then f e else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (mem_edgeFinset.mpr c.pair)]
  rw [penalty, integral H f y z a b r (fun s => cost s.ncard), card_extra c,
    show cost 2 = 2/3 by norm_num [cost], hw, penalty, synF, synS,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have h := (hr e (mem_edgeFinset.mp he)).2
  rw [card_child c h (.inl rfl), card_child c h (.inr rfl)]
  by_cases hpair : e = {y,z}
  · subst e
    norm_num [Set.ncard_pair c.yz, c.ya.symm, c.za.symm, c.yb.symm, c.zb.symm, cost]
  by_cases hit : y ∈ e ∨ z ∈ e
  · by_cases hin : a ∈ e ∨ b ∈ e <;> interval_cases e.ncard <;>
      norm_num [hit, hin, hpair, cost] <;> ring
  · simp [hit, hpair]
    ring


open Classical in
lemma incidence (c : SyntheticConfig H y z a b) (x : rest y z)
    (e : Set V) (he : e ∈ H.edgeSet) (r : ℝ) :
    (if x ∈ child y z a b a e then (1 : ℝ) else 0) * (r / 2) +
      (if x ∈ child y z a b b e then (1 : ℝ) else 0) * (r / 2) =
    (if x.val ∈ e then r else 0) -
      (if x ∈ extra y z a b then (1 : ℝ) else 0) *
      ((if e.ncard = 3 ∧ (y ∈ e ∨ z ∈ e) then r else 0) -
        (if e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ e ≠ {y,z} ∧ ¬(a ∈ e ∨ b ∈ e) then r else 0) / 2) := by
  classical
  have hne := c.ab
  by_cases h : e.ncard = 3 ∧ (y ∈ e ∨ z ∈ e)
  · have ha := c.triples e he h.1 h.2
    have heq : x.val ∈ e ↔ x ∈ extra y z a b := by
      refine ⟨fun hx => ?_, fun hx => ha hx⟩
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ e, u ∈ ({y,z} : Set V) := by
        rcases h.2 with hu | hu
        · exact ⟨y, hu, by simp⟩
        · exact ⟨z, hu, by simp⟩
      have hu0 : u ∉ ({a,b} : Set V) := by
        rcases Set.mem_insert_iff.mp hu' with h' | h'
        · simp [h', c.ya, c.yb]
        · simp [Set.mem_singleton_iff.mp h', c.za, c.zb]
      have hsub : insert u ({a,b} : Set V) = e :=
        Set.eq_of_subset_of_ncard_le (Set.insert_subset hu ha)
          (by rw [h.1, Set.ncard_insert_of_notMem hu0, Set.ncard_pair hne])
      rw [← hsub] at hx
      exact (Set.mem_insert_iff.mp hx).resolve_left (fun hh => x.property (hh.symm ▸ hu'))
    rw [heq]
    simp only [child, ite_eq_left h, Set.notMem_empty, ite_false]
    split_ifs <;> first | ring1 | grind
  by_cases hj : e.ncard = 2 ∧ (y ∈ e ∨ z ∈ e) ∧ e ≠ {y,z} ∧ ¬(a ∈ e ∨ b ∈ e)
  · simp only [child, ite_eq_right h, ite_eq_left hj, Set.mem_preimage,
      Set.mem_insert_iff, extra, Set.mem_singleton_iff]
    split_ifs <;> first | ring1 | grind
  simp only [child, ite_eq_right h, ite_eq_right hj, Set.mem_preimage]
  split_ifs <;> ring


lemma exact_weight (c : SyntheticConfig H y z a b) (hs : IsSpanning H)
    (hf : IsExactFracEdgeCover H f) {r : ℝ}
    (hr : 0 ≤ r) (heq : r = synT H f y z - synJ H f y z a b / 2) :
    IsExactFracEdgeCover (smaller H y z a b) (weight H f y z a b r) := by
  classical
  refine ⟨fun s _ => weight_nonneg hf hr s, fun x _ => ?_⟩
  let p := fun s : Set (rest y z) => if x ∈ s then (1 : ℝ) else 0
  have h := integral H f y z a b r p
  rw [← hf.2 x.val (by rw [show H.vertexSet = Set.univ from hs]; trivial),
    vertexCoverWeight_eq_sum_ite, vertexCoverWeight_eq_sum_ite]
  have hsum := Finset.sum_congr (s₁ := edgeFinset H) rfl fun e he =>
    incidence c x e (mem_edgeFinset.mp he) (f e)
  unfold p at h
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at h
  rw [heq, synT, synJ, div_eq_mul_inv] at h
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [heq, synT, synJ, div_eq_mul_inv]
  exact h.trans (sub_add_cancel _ _)

lemma covering {K : Hypergraph V} {g : Set V → ℝ} (hf : IsExactFracEdgeCover K g) :
    IsEdgeCovering K := by
  classical
  intro v hv
  by_contra! h
  have h' := hf.2 v hv
  rw [vertexCoverWeight_def, Finset.filter_eq_empty_iff.mpr
    (fun e he => h e (mem_edgeFinset.mp he)), Finset.sum_empty] at h'
  exact zero_ne_one h'

end Synthetic
open Synthetic
variable [Finite V] {f : Set V → ℝ}

/-- Deleting the two vertices and routing the weight of their external pairs
through the common pair preserves exactness and yields a smaller saving. -/
theorem synthetic_saving (hspan : IsSpanning H) (hf : IsExactFracEdgeCover H f)
    (hr : HasMaxRankLe H 3) (hp : penalty H f < 1) (ho : Odd (Nat.card V))
    (c : SyntheticConfig H y z a b)
    (hpos : 0 ≤ synT H f y z - synJ H f y z a b / 2)
    (hd : synT H f y z - synJ H f y z a b / 2 + synF H f y z a b / 2 -
      f {y,z} - 3 / 2 * synS H f y z ≤ 0)
    (ih : ∀ {W : Type u} [Finite W] (K : Hypergraph W),
      Nat.card W < Nat.card V → Odd (Nat.card W) → IsSpanning K → IsEdgeCovering K →
      HasMaxRankLe K 3 → (∃ g, IsExactFracEdgeCover K g ∧ penalty K g < 1) →
      edgeCoverNum K ≤ (Nat.card W - 1) / 2) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
  let K := smaller H y z a b
  let r := synT H f y z - synJ H f y z a b / 2
  have hcard : Nat.card (rest y z) + 2 = Nat.card V := by
    rw [Nat.card_coe_set_eq, rest, ← Set.ncard_pair c.yz, Set.ncard_compl_add_ncard]
  have hod : Odd (Nat.card (rest y z)) := by
    rw [← hcard, Nat.odd_add] at ho
    simpa using ho
  have hnew := exact_weight c hspan hf hpos rfl
  have hcov := covering hnew
  have hpen : penalty K (weight H f y z a b r) < 1 := by
    unfold K
    rw [charge c hr]
    unfold r
    linarith
  have hle := ih K (by omega) hod rfl hcov (rank c hr) ⟨_, hnew, hpen⟩
  have hl := lift c (K := K) rfl hcov (lifts c)
  obtain ⟨n, hn⟩ := hod
  omega

end Papers.arxiv_2606_16921
