module

public import West.PartialCover

/-! # The remaining graph after removing both singleton components and their neighbors -/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def mem_gallaiEdmondsA mem_gallaiEdmondsD
  matchedOn_le_maxMatchedOn)

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {G : SimpleGraph V}
  {y z a b : V}

theorem west_residual_card (hyz : y ≠ z) (hy : {y} ∈ G.gallaiEdmondsComps Finset.univ)
    (hz : {z} ∈ G.gallaiEdmondsComps Finset.univ)
    (hA : G.gallaiEdmondsA Finset.univ = {a, b}) (hab : a ≠ b) :
    (Finset.univ \ {y, z, a, b}).card + 4 = Nat.card V := by
  have hnot : ∀ x : V, {x} ∈ G.gallaiEdmondsComps Finset.univ → x ∉ ({a, b} : Finset V) := by
    intro x hx
    rw [← hA]
    exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
      (((G.gallaiEdmondsComps_props Finset.univ).1 _ hx).2.1 (Finset.mem_singleton_self _))
  have hc : ({y, z, a, b} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by
      exact fun h ↦ (Finset.mem_insert.mp h).elim hyz (hnot y hy)),
      Finset.card_insert_of_notMem (hnot z hz), Finset.card_pair hab]
  rw [← hc, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- Restricting a maximum matching loses at most two edges, since every removed edge
meets A. Parity then gives the deficiency of the full shadow on the remainder. -/
theorem west_residual (hG : G ≤ shadowGraph H) (hyz : y ≠ z)
    (hy : {y} ∈ G.gallaiEdmondsComps Finset.univ)
    (hz : {z} ∈ G.gallaiEdmondsComps Finset.univ)
    (hA : G.gallaiEdmondsA Finset.univ = {a, b}) (hab : a ≠ b)
    (hd : (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card) :
    let R := Finset.univ \ {y, z, a, b}
    (shadowGraph H).maxMatchedOn R + 1 = R.card := by
  classical
  let R := Finset.univ \ {y, z, a, b}
  let A := G.gallaiEdmondsA Finset.univ
  obtain ⟨hb, hclosed, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hneighbor : ∀ x : V, {x} ∈ G.gallaiEdmondsComps Finset.univ →
      ∀ u, G.Adj x u → u ∈ A := by
    intro x hx u hxu
    have hx' := Finset.mem_singleton_self x
    refine mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ _, ?_, x, (hb _ hx).2.1 hx', hxu⟩
    intro hu
    exact hxu.ne (Finset.mem_singleton.mp (hclosed _ hx x hx' u hu hxu)).symm
  have hstay : ∀ x u, G.Adj x u → x ∉ A → u ∉ A → x ∈ R := by
    intro x u hxu hx hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hu (hneighbor _ hy _ hxu)
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hu (hneighbor _ hz _ hxu)
    · exact hx (by simpa only [A, hA] using hh)
  obtain ⟨m, hm, hsize⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  let m' := fun x ↦ if x ∈ R ∧ ∃ u ∈ R, m x = some u then m x else none
  have hm' : (shadowGraph H).IsMatchOn R m' := by
    have heq : ∀ x u, m' x = some u ↔ x ∈ R ∧ u ∈ R ∧ m x = some u := by
      intro x u
      unfold m'
      split_ifs with hh
      · obtain ⟨hx, v, hv, hv'⟩ := hh
        simp [hx, hv']
        aesop
      · exact ⟨by simp, fun h ↦ (hh ⟨h.1, u, h.2⟩).elim⟩
    constructor
    · intro x u h
      obtain ⟨hx, hu, hxu⟩ := (heq x u).mp h
      exact ⟨hx, hu, hG (hm.1 x u hxu).2.2⟩
    · intro x u h
      obtain ⟨hx, hu, hxu⟩ := (heq x u).mp h
      exact (heq u x).mpr ⟨hu, hx, hm.2 x u hxu⟩
  let partner := fun x ↦ (m x).getD x
  have hle : matchedOn Finset.univ m ≤ matchedOn R m' + 4 := by
    let M := R.filter fun x ↦ (m' x).isSome
    have hsub : (Finset.univ.filter fun x ↦ (m x).isSome) ⊆ M ∪ A ∪ A.image partner := by
      intro x hx
      obtain ⟨u, hxu⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
      by_cases hxa : x ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxa)
      by_cases hua : u ∈ A
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨u, hua, by simp [partner, hm.2 x u hxu]⟩)
      have hadj := (hm.1 x u hxu).2.2
      have hxR := hstay x u hadj hxa hua
      have huR := hstay u x hadj.symm hua hxa
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxR, ?_⟩))
      simp [m', hxR, hxu, huR]
    have ha : A.card = 2 := by rw [show A = _ from hA, Finset.card_pair hab]
    have hi : (A.image partner).card ≤ A.card := Finset.card_image_le
    change _ ≤ M.card + 4
    rw [matchedOn_def]
    have := Finset.card_le_card hsub
    have := Finset.card_union_le M A
    have := Finset.card_union_le (M ∪ A) (A.image partner)
    omega
  have hs := (G.gallai_edmonds_structure Finset.univ).2
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hs
  have hc : R.card + 4 = Nat.card V := west_residual_card hyz hy hz hA hab
  have := matchedOn_le_maxMatchedOn hm'
  have := (shadowGraph H).maxMatchedOn_le_card R
  obtain ⟨i, hi⟩ := G.even_maxMatchedOn Finset.univ
  obtain ⟨j, hj⟩ := (shadowGraph H).even_maxMatchedOn R
  change (shadowGraph H).maxMatchedOn R + 1 = R.card
  omega

/-- A neighbor in the dispensable set would allow a matching on the rest, with the
second singleton covered by its triple. -/
theorem west_residual_sep (hG : G ≤ shadowGraph H) (hyz : y ≠ z)
    (hy : {y} ∈ G.gallaiEdmondsComps Finset.univ)
    (hz : {z} ∈ G.gallaiEdmondsComps Finset.univ)
    (hA : G.gallaiEdmondsA Finset.univ = {a, b}) (hab : a ≠ b)
    (hd : (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card)
    (hce : IsWestCounterexample H) (hey : {y, a, b} ∈ E(H)) (hez : {z, a, b} ∈ E(H)) :
    let R := Finset.univ \ {y, z, a, b}
    ∀ v ∈ (shadowGraph H).gallaiEdmondsD R,
      ¬ (shadowGraph H).Adj v y ∧ ¬ (shadowGraph H).Adj v z := by
  classical
  intro R v hv
  obtain ⟨hvR, m, hm, hs, hmv⟩ := mem_gallaiEdmondsD.mp hv
  have hres : (shadowGraph H).maxMatchedOn R + 1 = R.card :=
    west_residual hG hyz hy hz hA hab hd
  have hcard : R.card + 4 = Nat.card V := west_residual_card hyz hy hz hA hab
  have hm' : (shadowGraph H).IsMatchOn (R.erase v) m := by
    refine ⟨fun x u hxu ↦ ?_, hm.2⟩
    obtain ⟨hx, hu, ha⟩ := hm.1 x u hxu
    have hux := hm.2 x u hxu
    exact ⟨Finset.mem_erase.mpr ⟨by rintro rfl; simp [hmv] at hxu, hx⟩,
      Finset.mem_erase.mpr ⟨by rintro rfl; simp [hmv] at hux, hu⟩, ha⟩
  have hmc : matchedOn (R.erase v) m = (R.erase v).card := by
    have heq : (R.erase v).filter (fun x ↦ (m x).isSome) = R.filter (fun x ↦ (m x).isSome) := by
      ext x
      by_cases hx : x = v
      · simp [hx, hmv]
      · simp [hx]
    rw [matchedOn_def, heq, ← matchedOn_def, hs, Finset.card_erase_of_mem hvR]
    omega
  obtain ⟨C, hC, hc, hsize⟩ := west_full_cover (H := H) le_rfl hm' hmc
  have impossible : ∀ e ∈ E(H), ∀ d ∈ E(H), v ∈ e → y ∈ e ∪ d → z ∈ e ∪ d →
      a ∈ d → b ∈ d → False := by
    intro e he d hd' hve hyy hzz ha hb
    have hcov : IsEdgeCover H (↑(insert e (insert d C)) : Set (Set V)) := by
      refine ⟨?_, fun x _ ↦ ?_⟩
      · simp only [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨he, hd', hC⟩
      · simp only [Finset.coe_insert, Set.sUnion_insert, Set.mem_union]
        by_cases hx : x ∈ e ∪ d
        · exact hx.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
        refine Or.inr (Or.inr (hc (Finset.mem_erase.mpr ⟨?_, ?_⟩)))
        · rintro rfl
          exact hx (Or.inl hve)
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl)
          · exact hx hyy
          · exact hx hzz
          · exact hx (Or.inr ha)
          · exact hx (Or.inr hb)
    apply hce.2.2.2.2.2
    refine (edgeCoverNum_le_of_isEdgeCover hcov).trans ?_
    have := Finset.card_insert_le e (insert d C)
    have := Finset.card_insert_le d C
    rw [Finset.card_erase_of_mem hvR] at hsize
    omega
  constructor
  · intro h
    obtain ⟨_, e, he, _, hve, hye⟩ := shadowGraph_adj_iff.mp h
    exact impossible e he _ hez hve (Or.inl hye) (Or.inr (by simp)) (by simp) (by simp)
  · intro h
    obtain ⟨_, e, he, _, hve, hze⟩ := shadowGraph_adj_iff.mp h
    exact impossible e he _ hey hve (Or.inr (by simp)) (Or.inl hze) (by simp) (by simp)

end Papers.arxiv_2606_16921
