module

public import DegreeRatio.Defs

@[expose] public section

/-! Transport along equivalences, the maximum defining `M`, and layers of monotone predicates. -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset
namespace DegreeRatio
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

lemma le_maxDegree (F : Finset (Finset V)) (x : V) : degree F x ≤ maxDegree F :=
  Finset.le_sup (f := degree F) (mem_univ x)

lemma minDegree_le (F : Finset (Finset V)) (x : V) : minDegree F ≤ degree F x :=
  Nat.sInf_le ⟨x, rfl⟩

lemma exists_maxDegree [Nonempty V] (F : Finset (Finset V)) : ∃ x, degree F x = maxDegree F := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (degree F)
  exact ⟨x, hx.symm⟩

lemma exists_minDegree [Nonempty V] (F : Finset (Finset V)) : ∃ x, degree F x = minDegree F :=
  Nat.sInf_mem (Set.range_nonempty (degree F))

lemma Admissible.degree_pos {r : ℕ} {F : Finset (Finset V)} (hF : Admissible r F) (x : V) :
    0 < degree F x := by
  obtain ⟨A, hA, hx⟩ := hF.covers x
  exact card_pos.2 ⟨A, by simp [hA, hx]⟩

lemma Admissible.minDegree_pos [Nonempty V] {r : ℕ} {F : Finset (Finset V)}
    (hF : Admissible r F) : 0 < minDegree F := by
  obtain ⟨x, hx⟩ := exists_minDegree F
  exact hx ▸ hF.degree_pos x

/-- The image of a family under a bijection of ground sets. -/
def transport (e : V ≃ V') (F : Finset (Finset V)) : Finset (Finset V') :=
  F.map e.finsetCongr.toEmbedding

lemma mem_transport {e : V ≃ V'} {F : Finset (Finset V)} {S : Finset V'} :
    S ∈ transport e F ↔ S.map e.symm.toEmbedding ∈ F := by
  simp only [transport, mem_map_equiv]
  rfl

lemma degree_transport (e : V ≃ V') (F : Finset (Finset V)) (x : V) :
    degree (transport e F) (e x) = degree F x := by
  unfold degree transport
  rw [filter_map, card_map]
  congr 1
  ext S
  simp

lemma maxDegree_transport (e : V ≃ V') (F : Finset (Finset V)) :
    maxDegree (transport e F) = maxDegree F := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    rw [← e.apply_symm_apply x, degree_transport]
    exact le_maxDegree _ _
  · refine Finset.sup_le fun x _ => ?_
    rw [← degree_transport e]
    exact le_maxDegree _ _

lemma minDegree_transport (e : V ≃ V') (F : Finset (Finset V)) :
    minDegree (transport e F) = minDegree F := by
  unfold minDegree
  rw [← e.iInf_comp]
  simp [degree_transport]

lemma ratio_transport (e : V ≃ V') (F : Finset (Finset V)) :
    ratio (transport e F) = ratio F := by
  simp [ratio, maxDegree_transport, minDegree_transport]

lemma Admissible.transport {r : ℕ} {F : Finset (Finset V)} (hF : Admissible r F) (e : V ≃ V') :
    Admissible r (transport e F) where
  uniform A hA := by simpa using hF.uniform _ (mem_transport.1 hA)
  intersecting A hA B hB := by
    have := hF.intersecting _ (mem_transport.1 hA) _ (mem_transport.1 hB)
    rwa [← map_inter, map_nonempty] at this
  maximal G hG hGF := by
    obtain ⟨A, hA, h⟩ := hF.maximal (G.map e.symm.toEmbedding) (by simpa using hG)
      (fun h => hGF (mem_transport.2 h))
    refine ⟨A.map e.toEmbedding, mem_transport.2 (by simpa [map_map] using hA), ?_⟩
    rw [← map_eq_empty (f := e.symm.toEmbedding), map_inter]
    simpa [map_map] using h
  covers x := by
    obtain ⟨A, hA, h⟩ := hF.covers (e.symm x)
    refine ⟨A.map e.toEmbedding, mem_transport.2 (by simpa [map_map] using hA), ?_⟩
    simpa [mem_map_equiv] using h

lemma ratios_finite (n r : ℕ) : (ratios n r).Finite :=
  (Set.finite_range (fun F : Finset (Finset (Fin n)) => ratio F)).subset
    (by rintro _ ⟨F, -, rfl⟩; exact ⟨F, rfl⟩)

lemma ratio_mem {n r : ℕ} (hV : Fintype.card V = n) {F : Finset (Finset V)}
    (hF : Admissible r F) : ratio F ∈ ratios n r :=
  ⟨_, hF.transport (Fintype.equivFinOfCardEq hV), ratio_transport _ _⟩

lemma ratio_le_M {n r : ℕ} (hV : Fintype.card V = n) {F : Finset (Finset V)}
    (hF : Admissible r F) : ratio F ≤ M n r :=
  le_csSup (ratios_finite n r).bddAbove (ratio_mem hV hF)

lemma div_le_ratio {r : ℕ} {F : Finset (Finset V)} (hF : Admissible r F) (x y : V) :
    (degree F y : ℝ) / degree F x ≤ ratio F := by
  haveI : Nonempty V := ⟨x⟩
  have h1 : (degree F y : ℝ) ≤ maxDegree F := by exact_mod_cast le_maxDegree F y
  have h2 : (minDegree F : ℝ) ≤ degree F x := by exact_mod_cast minDegree_le F x
  have h3 : (0 : ℝ) < minDegree F := by exact_mod_cast hF.minDegree_pos
  unfold ratio
  gcongr

lemma div_le_M {n r : ℕ} (hV : Fintype.card V = n) {F : Finset (Finset V)}
    (hF : Admissible r F) (x y : V) : (degree F y : ℝ) / degree F x ≤ M n r :=
  (div_le_ratio hF x y).trans (ratio_le_M hV hF)

open Classical in
/-- All `r`-sets satisfying `P`. -/
noncomputable def layer (r : ℕ) (P : Finset V → Prop) : Finset (Finset V) :=
  univ.filter fun S => S.card = r ∧ P S

@[simp] lemma mem_layer {r : ℕ} {P : Finset V → Prop} {S : Finset V} :
    S ∈ layer r P ↔ S.card = r ∧ P S := by simp [layer]

/-- The criterion for a layer to be a maximal intersecting family of full support. -/
lemma layer_admissible {r : ℕ} {P : Finset V → Prop} (hn : 2 * r ≤ Fintype.card V)
    (mono : ∀ S T, S ⊆ T → P S → P T)
    (inter : ∀ S T, S.card = r → T.card = r → P S → P T → (S ∩ T).Nonempty)
    (max : ∀ S, S.card = r → ¬ P S → ∃ T, P T ∧ T.card ≤ r ∧ Disjoint T S)
    (cov : ∀ x, ∃ T, P T ∧ T.card ≤ r ∧ x ∈ T) : Admissible r (layer r P) where
  uniform A hA := (mem_layer.1 hA).1
  intersecting A hA B hB := by
    rw [mem_layer] at hA hB
    exact inter A B hA.1 hB.1 hA.2 hB.2
  maximal G hG hGF := by
    obtain ⟨T, hT, hTr, hd⟩ := max G hG (fun h => hGF (mem_layer.2 ⟨hG, h⟩))
    obtain ⟨A, hTA, hAG, hA⟩ := exists_subsuperset_card_eq (s := T) (t := Gᶜ) (n := r)
      (subset_compl_iff_disjoint_right.2 hd) hTr (by rw [card_compl]; omega)
    exact ⟨A, mem_layer.2 ⟨hA, mono _ _ hTA hT⟩,
      disjoint_iff_inter_eq_empty.1 (subset_compl_iff_disjoint_right.1 hAG)⟩
  covers x := by
    obtain ⟨T, hT, hTr, hx⟩ := cov x
    obtain ⟨A, hTA, hA⟩ := exists_superset_card_eq hTr (by omega : r ≤ Fintype.card V)
    exact ⟨A, mem_layer.2 ⟨hA, mono _ _ hTA hT⟩, hTA hx⟩

/-- Extensions of a set by one point. -/
lemma card_ext_one (B : Finset V) :
    (univ.filter fun S : Finset V => B ⊆ S ∧ S.card = B.card + 1).card
      = Fintype.card V - B.card := by
  rw [← card_compl]
  symm
  refine card_bij (fun x _ => insert x B) ?_ ?_ ?_
  · intro x hx
    simp [card_insert_of_notMem (mem_compl.1 hx)]
  · intro x hx y hy h
    have : x ∈ insert y B := h ▸ mem_insert_self x B
    rcases mem_insert.1 this with h | h
    · exact h
    · exact absurd h (mem_compl.1 hx)
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨x, hx⟩ : ∃ x, S \ B = {x} := by
      rw [← card_eq_one, card_sdiff_of_subset hS.1]; omega
    have hxS : x ∈ S \ B := hx ▸ mem_singleton_self x
    refine ⟨x, by simpa using (mem_sdiff.1 hxS).2, ?_⟩
    rw [insert_eq, ← hx, sdiff_union_of_subset hS.1]

/-- The layer of sets through a fixed point. -/
lemma star_admissible {r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card V) (v : V) :
    Admissible r (layer r fun S => v ∈ S) := by
  refine layer_admissible hn (fun S T h hS => h hS) (fun S T _ _ hS hT => ⟨v, by simp [hS, hT]⟩)
    (fun S _ hS => ⟨{v}, by simp, by simp; omega, by simpa using hS⟩)
    (fun x => ⟨{v, x}, by simp, (card_insert_le _ _).trans (by simp; omega), by simp⟩)

end DegreeRatio
