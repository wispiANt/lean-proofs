module

public import Diamond6.Links
public import Diamond6.Colourings
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Diamond6

open SimpleGraph Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An induced copy with no edges from its image to the rest of the host. -/
structure ClosedCopy {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) where
  vertex : W ↪ V
  adj_iff : ∀ i j, G.Adj (vertex i) (vertex j) ↔ H.Adj i j
  closed : ∀ i x, G.Adj (vertex i) x → ∃ j, vertex j = x

private def modelCap (k : Fin 4) : ℕ := if k = 1 ∨ k = 2 then 11 else 12

private theorem model_ceiling : ∀ k i, ceiling (modelLink k) i = modelCap k := by decide +kernel

private theorem model_residual : ∀ (k : Fin 4), k ≠ 2 → ∀ i,
    5 - linkDegree (modelLink k) i = if k = 3 then 1 else 2 := by decide +kernel

private def enoughNeighbours (k : Fin 4) (S : Finset (Fin 6)) : Prop :=
  ∀ i, i ∈ S → linkDegree (modelLink k) i ≤
    ((linkNeighbours (modelLink k) i) ∩ S).card + (modelCap k - 11)

private instance (k : Fin 4) (S : Finset (Fin 6)) : Decidable (enoughNeighbours k S) := by
  unfold enoughNeighbours
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- An equality class of exterior lists must contain at least four vertices:
for `K₃,₃` it meets both parts in at least two points, and for the other two
uniform cases it contains a vertex and at least three of its neighbours. -/
private theorem class_size (k : Fin 4) (S : Finset (Fin 6)) :
    k ≠ 2 → S.Nonempty → enoughNeighbours k S → 4 ≤ S.card := by
  fin_cases k <;> revert S <;> decide +kernel

namespace RootLink

variable {u : V} (R : RootLink G u)

/-- A labelling by six distinct neighbours is exhaustive under the degree bound. -/
noncomputable def fromSix (hd : DegreeLE G 6) (f : Fin 6 ↪ V) (hf : ∀ i, G.Adj u (f i)) : RootLink G u := by
  let A := (univ : Finset (Fin 6)).map f
  have hA : A ⊆ G.neighborFinset u := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (G.mem_neighborFinset _ _).mpr (hf i)
  have hcard : A.card = 6 := by simp [A]
  have he := eq_of_subset_of_card_le hA (by rw [hcard, card_neighborFinset_eq_degree]; exact hd u)
  refine ⟨f,fun x => ?_⟩
  rw [← G.mem_neighborFinset u x, ← he]
  simp [A]

private theorem neighbours_of_exterior (hd : DegreeLE G 6) {x : V} (hx : ∀ i, x ∈ R.outside i) (y : V) :
    G.Adj x y ↔ G.Adj u y := by
  let A := (univ : Finset (Fin 6)).map R.vertex
  have ha : A.card = 6 := by simp [A]
  have h (v : V) (hv : ∀ i, G.Adj v (R.vertex i)) : A = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact (G.mem_neighborFinset _ _).mpr (hv i)
    · rw [ha, card_neighborFinset_eq_degree]
      exact hd v
  rw [← G.mem_neighborFinset x y, ← G.mem_neighborFinset u y, ← h u R.adj,
    ← h x (fun i => ((R.mem_outside).mp (hx i)).2.1.symm)]

private def loss (i j : Fin 6) : ℕ :=
  min (5 - linkDegree R.table i) (5 - linkDegree R.table j) - (R.outside i ∩ R.outside j).card

private theorem loss_symm (i j : Fin 6) : R.loss i j = R.loss j i := by
  simp only [loss, min_comm (5 - linkDegree R.table i), inter_comm (R.outside i)]

private theorem loss_sum (hd : DegreeLE G 6) (i : Fin 6) :
    (∑ j ∈ linkNeighbours R.table i, R.loss i j) + q G u (R.vertex i) = ceiling R.table i := by
  rw [R.link_count, ceiling]
  rw [Nat.add_left_comm, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  apply Nat.sub_add_cancel
  exact le_min ((card_le_card inter_subset_left).trans (R.outside_cap hd i))
    ((card_le_card inter_subset_right).trans (R.outside_cap hd j))

private theorem loss_small {k : Fin 4} (hR : R.table = modelLink k) (hd : DegreeLE G 6) (hb : ¬Good G u) (i : Fin 6) :
    (∑ j ∈ linkNeighbours R.table i, R.loss i j) ≤ modelCap k - 11 := by
  have hc (i : Fin 6) := R.loss_sum hd i
  simp only [hR, model_ceiling] at hc
  rcases R.countTest_of_bad hd hb with h | h
  · have he := hc i
    rw [← hR] at he
    have hh := h i
    change 11 ≤ q G u (R.vertex i) at hh
    omega
  · change 5 ≤ (univ.filter fun p => 12 ≤ q G u (R.vertex p)).card at h
    unfold modelCap
    by_cases hk : k = 1 ∨ k = 2
    · have hn (j : Fin 6) : ¬12 ≤ q G u (R.vertex j) := by
        have hh := hc j
        simp [modelCap,hk] at hh
        omega
      simp [hn] at h
    · simp [hk]
      by_contra! hn
      have hp : ∃ j ∈ linkNeighbours R.table i, 0 < R.loss i j := by
        by_contra! hh
        have hzero : (∑ j ∈ linkNeighbours R.table i, R.loss i j) = 0 :=
          sum_eq_zero (fun j hj => Nat.eq_zero_of_le_zero (hh j hj))
        omega
      obtain ⟨j,hji,hpos⟩ := hp
      have hij : i ∈ linkNeighbours R.table j := by
        rw [linkNeighbours, mem_filter] at hji ⊢
        exact ⟨mem_univ _, (R.table_symm i j) ▸ hji.2⟩
      have hne : i ≠ j := by
        rintro rfl
        simp [linkNeighbours] at hji
      have h₁ := single_le_sum (f := fun t => R.loss i t) (fun _ _ => Nat.zero_le _) hji
      have h₂ := single_le_sum (f := fun t => R.loss j t) (fun _ _ => Nat.zero_le _) hij
      rw [R.loss_symm j i] at h₂
      rw [hR] at h₁ h₂
      have hci := hc i
      have hcj := hc j
      simp only [modelCap, if_neg hk] at hci hcj
      have hsub : (univ.filter fun p => 12 ≤ q G u (R.vertex p)) ⊆ ((univ.erase i).erase j) := by
        intro p hp
        have hh := (mem_filter.mp hp).2
        refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
        · rintro rfl
          omega
        · rintro rfl
          omega
      have hx := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _)] at hx
      simp at hx
      omega

private theorem tight {k : Fin 4} (hR : R.table = modelLink k) (hd : DegreeLE G 6) (hb : ¬Good G u)
    (hk : k = 1 ∨ k = 2) {i j : Fin 6} (hij : G.Adj (R.vertex i) (R.vertex j)) :
    (R.outside i ∩ R.outside j).card = min (5 - linkDegree R.table i) (5 - linkDegree R.table j) := by
  have hh := R.loss_small hR hd hb i
  rw [show modelCap k - 11 = 0 by simp [modelCap,hk]] at hh
  have hj : j ∈ linkNeighbours R.table i := mem_filter.mpr ⟨mem_univ _,(R.table_true _ _).mpr hij⟩
  have h := single_le_sum (f := fun t => R.loss i t) (fun _ _ => Nat.zero_le _) hj
  have hc := le_min ((card_le_card (inter_subset_left : R.outside i ∩ R.outside j ⊆ R.outside i)).trans
    (R.outside_cap hd i)) ((card_le_card inter_subset_right).trans (R.outside_cap hd j))
  have hz : R.loss i j = 0 := Nat.eq_zero_of_le_zero (h.trans hh)
  unfold loss at hz
  exact le_antisymm hc (Nat.sub_eq_zero_iff_le.mp hz)

private theorem exterior_equal {k : Fin 4} (hR : R.table = modelLink k) (hk : k ≠ 2)
    (hd : DegreeLE G 6) (hr : ∀ x, G.degree x = 6) (hb : ¬Good G u) (i j : Fin 6) :
    R.outside i = R.outside j := by
  classical
  have hcard (p : Fin 6) : (R.outside p).card = if k = 3 then 1 else 2 := by
    have hh := R.outside_card p
    have hd' := hr (R.vertex p)
    rw [← model_residual k hk p, ← hR]
    omega
  have hpos (p t : Fin 6) (hne : R.outside p ≠ R.outside t) : 1 ≤ R.loss p t := by
    have hs : (R.outside p ∩ R.outside t).card < (R.outside p).card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩)
      intro he
      apply hne
      apply eq_of_subset_of_card_le
      · rw [← he]
        exact inter_subset_right
      · rw [hcard,hcard]
    have hc (p : Fin 6) : (R.outside p).card = 5 - linkDegree R.table p := by
      have := R.outside_card p
      have := hr (R.vertex p)
      omega
    have he : 5 - linkDegree R.table t = 5 - linkDegree R.table p := by
      rw [hR,model_residual k hk t,model_residual k hk p]
    simp only [loss,he,min_self,← hc p]
    omega
  let S (p : Fin 6) := univ.filter fun t => R.outside t = R.outside p
  have hm (p t : Fin 6) : t ∈ S p ↔ R.outside t = R.outside p := by simp [S]
  have hbig (p : Fin 6) : 4 ≤ (S p).card := by
    refine class_size k (S p) hk ⟨p,(hm _ _).mpr rfl⟩ ?_
    intro t ht
    have he := (hm _ _).mp ht
    let N := linkNeighbours R.table t
    have hdiff : (N \ S p).card ≤ ∑ z ∈ N, R.loss t z := by
      calc
        _ = ∑ _ ∈ N \ S p, 1 := by simp
        _ ≤ ∑ z ∈ N \ S p, R.loss t z := by
          apply sum_le_sum
          intro z hz
          exact hpos _ _ (fun hh => (mem_sdiff.mp hz).2 ((hm _ _).mpr (hh.symm.trans he)))
        _ ≤ ∑ z ∈ N, R.loss t z := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    have hp := R.loss_small hR hd hb t
    have hx : (N \ S p).card + (N ∩ S p).card = N.card := by
      have hh := card_sdiff_add_card_eq_card (inter_subset_left : N ∩ S p ⊆ N)
      have hh' : N \ (N ∩ S p) = N \ S p := by ext z; simp only [mem_sdiff,mem_inter]; tauto
      rwa [hh'] at hh
    rw [← hR]
    change N.card ≤ (N ∩ S p).card + (modelCap k - 11)
    change (∑ z ∈ N, R.loss t z) ≤ _ at hp
    omega
  by_contra hne
  have hd' : Disjoint (S i) (S j) := by
    rw [Finset.disjoint_left]
    intro t hi hj
    exact hne (((hm _ _).mp hi).symm.trans ((hm _ _).mp hj))
  have hh := card_le_card (subset_univ (S i ∪ S j))
  rw [card_union_of_disjoint hd'] at hh
  simp at hh
  have := hbig i
  have := hbig j
  omega

/-- The whole saturated shell in the three uniform cases. -/
def uniformShell (k : Fin 4) (r : ℕ) : SimpleGraph (Fin 6 ⊕ Fin r) where
  Adj i j := match i, j with
    | .inl i, .inl j => modelLink k i j = true
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | i) (j | j) h
    · change modelLink k i j = true at h
      change modelLink k j i = true
      have hsym : ∀ (k : Fin 4) (a b : Fin 6), modelLink k a b = modelLink k b a := by decide +kernel
      rw [← hsym k i j]
      exact h
    · trivial
    · trivial
    · exact h⟩
  loopless := ⟨by
    rintro (i | i) h
    · have he := (show ∀ (k : Fin 4) (i : Fin 6), modelLink k i i = false from by decide +kernel) k i
      change modelLink k i i = true at h
      simp [he] at h
    · exact h⟩

instance (k : Fin 4) (r : ℕ) : DecidableRel (uniformShell k r).Adj := by
  rintro (i | i) (j | j)
  · exact inferInstanceAs (Decidable (modelLink k i j = true))
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isFalse id

private theorem uniform_copy {k : Fin 4} (hR : R.table = modelLink k) (hk : k ≠ 2)
    (hd : DegreeLE G 6) (hr : ∀ x, G.degree x = 6) (hb : ¬Good G u) :
    Nonempty (ClosedCopy (uniformShell k (if k = 3 then 2 else 3)) G) := by
  classical
  let X := R.outside 0
  let J := insert u X
  have hX (i : Fin 6) : R.outside i = X := R.exterior_equal hR hk hd hr hb i 0
  have hy (y : V) (hy : y ∈ J) (z : V) : G.Adj y z ↔ G.Adj u z := by
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · exact R.neighbours_of_exterior hd (fun i => hX i ▸ hy) z
  have hj (y : V) (hy : y ∈ J) : ¬G.Adj u y := by
    rcases mem_insert.mp hy with rfl | hy
    · exact G.irrefl
    · exact ((R.mem_outside).mp hy).2.2
  have hu : u ∉ X := fun he => ((R.mem_outside).mp he).1 rfl
  have hcard : Fintype.card ↥J = if k = 3 then 2 else 3 := by
    rw [Fintype.card_coe, card_insert_of_notMem hu]
    have hh := R.outside_card 0
    rw [hr, hR] at hh
    change X.card + linkDegree (modelLink k) 0 + 1 = 6 at hh
    have hx : X.card = 5 - linkDegree (modelLink k) 0 := by omega
    rw [hx, model_residual k hk 0]
    by_cases hk' : k = 3 <;> simp [hk']
  let f := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin 6 ⊕ Fin (if k = 3 then 2 else 3) → V := Sum.elim R.vertex (fun i => (f i).val)
  have hvinj : Function.Injective v := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (R.vertex.injective h)
    · change R.vertex i = (f j).val at h
      exact (hj _ (f j).property (h ▸ R.adj i)).elim
    · change (f i).val = R.vertex j at h
      exact (hj _ (f i).property (h.symm ▸ R.adj j)).elim
    · exact congrArg Sum.inr (f.injective (Subtype.ext h))
  refine ⟨⟨⟨v,hvinj⟩, ?_,?_⟩⟩
  · rintro (i | i) (j | j)
    · change G.Adj (R.vertex i) (R.vertex j) ↔ modelLink k i j = true
      rw [← hR,R.table_true]
    · change G.Adj (R.vertex i) (f j).val ↔ True
      exact iff_true_intro (((hy _ (f j).property _).mpr (R.adj i)).symm)
    · change G.Adj (f i).val (R.vertex j) ↔ True
      exact iff_true_intro ((hy _ (f i).property _).mpr (R.adj j))
    · change G.Adj (f i).val (f j).val ↔ False
      exact ⟨fun h => hj _ (f j).property ((hy _ (f i).property _).mp h), False.elim⟩
  · rintro (i | i) y hh
    · change G.Adj (R.vertex i) y at hh
      by_cases h : G.Adj u y
      · obtain ⟨j,rfl⟩ := (R.adj_iff _).mp h
        exact ⟨.inl j,rfl⟩
      · have he : y ∈ J := by
          by_cases hyu : y = u
          · simp [hyu,J]
          · exact mem_insert_of_mem (hX i ▸ (R.mem_outside).mpr ⟨hyu,hh,h⟩)
        exact ⟨.inr (f.symm ⟨y,he⟩), congrArg Subtype.val (f.apply_symm_apply ⟨y,he⟩)⟩
    · obtain ⟨j,rfl⟩ := (R.adj_iff _).mp ((hy _ (f i).property _).mp hh)
      exact ⟨.inl j,rfl⟩

/-- In the cycle-complement shell, the link of vertex 0 has the excluded
complement `C₃ + P₃`: the first triple is independent, and the second has one edge. -/
private theorem cycle_impossible (hs : ClosedCopy (uniformShell 1 3) G)
    (hd : DegreeLE G 6) (hb : ∀ x, ¬Good G x) : False := by
  let p : Fin 6 → Fin 6 ⊕ Fin 3 := ![.inr 0,.inr 1,.inr 2,.inl 2,.inl 3,.inl 4]
  have hp : Function.Injective p := by
    unfold Function.Injective
    dsimp only [p]
    decide +kernel
  have ha : ∀ i, (uniformShell 1 3).Adj (.inl 0) (p i) := by
    intro i
    dsimp only [p]
    fin_cases i <;> decide +kernel
  let R := fromSix (u := hs.vertex (.inl 0)) hd (Function.Embedding.trans ⟨p,hp⟩ hs.vertex)
    (fun i => (hs.adj_iff _ _).mpr (ha i))
  let A := maskLink 15864
  have hA : ¬ ceilingTest A := by dsimp only [A]; decide +kernel
  have ht : R.table = A := by
    funext i j
    rw [Bool.eq_iff_iff, R.table_true]
    change G.Adj (hs.vertex (p i)) (hs.vertex (p j)) ↔ A i j = true
    rw [hs.adj_iff]
    dsimp only [p, A]
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact hA (ht ▸ R.ceilingTest_of_bad hd (hb _))

private theorem paths_impossible (checkMasks : MaskTableChecked) (hR : R.table = modelLink 2) (hd : DegreeLE G 6)
    (hr : ∀ x, G.degree x = 6) (hb : ∀ x, ¬Good G x) : False := by
  classical
  have hD (i : Fin 6) : (R.outside i).card = if i = 0 ∨ i = 3 then 2 else 1 := by
    have hh := R.outside_card i
    rw [hr,hR] at hh
    have he : ∀ i : Fin 6, linkDegree (modelLink 2) i = if i = 0 ∨ i = 3 then 3 else 4 := by decide +kernel
    rw [he] at hh
    split_ifs at * <;> omega
  have adj_between {i j : Fin 6} (h : modelLink 2 i j = true) : G.Adj (R.vertex i) (R.vertex j) :=
    (R.table_true _ _).mp (hR ▸ h)
  have hinter {i j : Fin 6} (h : modelLink 2 i j = true) :
      (R.outside i ∩ R.outside j).card = min (R.outside i).card (R.outside j).card := by
    rw [R.tight hR hd (hb u) (Or.inr rfl) (adj_between h)]
    have he (p : Fin 6) : (R.outside p).card = 5 - linkDegree R.table p := by
      have hh := R.outside_card p
      rw [hr] at hh
      omega
    rw [← he, ← he]
  have sub {i j : Fin 6} (hle : (R.outside i).card ≤ (R.outside j).card)
      (h : modelLink 2 i j = true) : R.outside i ⊆ R.outside j := by
    have he := eq_of_subset_of_card_le (inter_subset_left : R.outside i ∩ R.outside j ⊆ R.outside i)
      (by rw [hinter h, min_eq_left hle])
    rw [← he]
    exact inter_subset_right
  obtain ⟨x,hx⟩ := card_eq_one.mp (by simp [hD] : (R.outside 1).card = 1)
  have hleaf (i : Fin 6) (hi : i ≠ 0 ∧ i ≠ 3) : R.outside i = {x} := by
    by_cases he : i = 1
    · rwa [he]
    · have hh : ∀ i : Fin 6, i ≠ 1 → i ≠ 0 → i ≠ 3 → modelLink 2 1 i = true := by decide +kernel
      have hAdj := hh i he hi.1 hi.2
      have hh := sub (i := 1) (j := i) (by simp [hD, hi.1,hi.2]) hAdj
      rw [← hx]
      exact (eq_of_subset_of_card_le hh (by simp [hD, hi.1,hi.2])).symm
  have hx3 : x ∈ R.outside 3 := sub (i := 1) (j := 3) (by simp [hD]) (by decide) (hx ▸ mem_singleton_self _)
  have h03 : R.outside 0 = R.outside 3 := by
    apply eq_of_subset_of_card_le (sub (i := 0) (j := 3) (by simp [hD]) (by decide))
    simp [hD]
  have hx0 : x ∈ R.outside 0 := h03 ▸ hx3
  have hxAll (i : Fin 6) : x ∈ R.outside i := by
    by_cases hi : i = 0 ∨ i = 3
    · rcases hi with rfl | rfl <;> assumption
    · rw [hleaf i (by tauto)]
      exact mem_singleton_self _
  have hc : ({x} : Finset V).card < (R.outside 0).card := by simp [hD]
  obtain ⟨y,hy,hyx⟩ := exists_mem_notMem_of_card_lt_card hc
  have hyx' : y ≠ x := by simpa using hyx
  have hxy : ¬G.Adj x y := fun h => ((R.mem_outside).mp hy).2.2 ((R.neighbours_of_exterior hd hxAll y).mp h)
  have hyu : ¬G.Adj u y := ((R.mem_outside).mp hy).2.2
  have hys : R.outside 0 = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hyx'.symm]),card_singleton]
      simp [hD]
  have hsy : common G (R.vertex 0) y ⊆ {R.vertex 3} := by
    intro z hz
    obtain ⟨h0,hyz⟩ := mem_common.mp hz
    change z ∈ ({R.vertex 3} : Finset V)
    by_cases hzu : z = u
    · subst z
      exact (hyu hyz.symm).elim
    · by_cases hn : G.Adj u z
      · obtain ⟨i,rfl⟩ := (R.adj_iff _).mp hn
        by_cases hi : i = 0 ∨ i = 3
        · rcases hi with rfl | rfl
          · exact (h0.ne rfl).elim
          · exact mem_singleton_self _
        · have hh : y ∈ R.outside i := (R.mem_outside).mpr ⟨((R.mem_outside).mp hy).1,hyz.symm,hyu⟩
          rw [hleaf i (by tauto),mem_singleton] at hh
          exact (hyx' hh).elim
      · have hh : z ∈ R.outside 0 := (R.mem_outside).mpr ⟨hzu,h0,hn⟩
        rw [hys,mem_insert,mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact (hxy hyz.symm).elim
        · exact (hyz.ne rfl).elim
  have hle := card_le_card hsy
  rw [card_singleton] at hle
  have := triangles_of_bad checkMasks hd (hb (R.vertex 0)) ((R.mem_outside).mp hy).2.1
  omega

end RootLink

private def convert_uniform {k : Fin 4} {r t : ℕ} (C : ClosedCopy (RootLink.uniformShell k r) G)
    (hd : ∀ i j : Fin 6 ⊕ Fin r, (RootLink.uniformShell k r).Adj i j ↔
      (partite (6+r) t).Adj (finSumFinEquiv i) (finSumFinEquiv j)) : ClosedCopy (partite (6+r) t) G := by
  let f : Fin 6 ⊕ Fin r ≃ Fin (6+r) := finSumFinEquiv
  refine ⟨f.symm.toEmbedding.trans C.vertex, ?_, ?_⟩
  · intro i j
    change G.Adj (C.vertex (f.symm i)) (C.vertex (f.symm j)) ↔ _
    rw [C.adj_iff]
    have hh := hd (f.symm i) (f.symm j)
    change _ ↔ (partite (6+r) t).Adj (f (f.symm i)) (f (f.symm j)) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  · intro i x hx
    obtain ⟨j,hj⟩ := C.closed (f.symm i) x hx
    exact ⟨f j,by change C.vertex (f.symm (f j)) = x; simpa using hj⟩

/-- Lemma 7 in component form: an everywhere-bad graph has a closed induced
multipartite copy through any prescribed root. Connectedness is not needed
for this form; it is used only to say the copy exhausts a component. -/
theorem closed_copy_of_bad (checkMasks : MaskTableChecked) (hd : DegreeLE G 6) (hb : ∀ u, ¬Good G u) (u : V) :
    Nonempty (ClosedCopy (partite 8 2) G) ∨ Nonempty (ClosedCopy (partite 9 3) G) := by
  have hr (x : V) := (bad_subset hd (hb x)).1
  obtain ⟨k,R,hR⟩ := RootLink.normalized_of_bad checkMasks hd (hb u)
  fin_cases k
  · obtain ⟨C⟩ := R.uniform_copy hR (by decide) hd hr (hb u)
    exact Or.inr ⟨convert_uniform (t := 3) C (by decide +kernel)⟩
  · obtain ⟨C⟩ := R.uniform_copy hR (by decide) hd hr (hb u)
    exact (RootLink.cycle_impossible C hd hb).elim
  · exact (R.paths_impossible checkMasks hR hd hr hb).elim
  · obtain ⟨C⟩ := R.uniform_copy hR (by decide) hd hr (hb u)
    exact Or.inl ⟨convert_uniform (t := 2) C (by decide +kernel)⟩

end Diamond6
