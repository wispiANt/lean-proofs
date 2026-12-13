module

public import BryantHorsley.Sec5
public import BryantHorsley.L611
public import BryantHorsley.Small

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset BryantHorsley.Graph

variable {V X : Type*}

private def inc (S : Finset V) : {x // x ∈ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

private def restrict [DecidableEq V] (A : PSTS V) (S : Finset V) : PSTS {x // x ∈ S} :=
  {
    blocks := univ.filter fun t => t.map (inc S) ∈ A.blocks
    triple := by
      intro t ht
      exact (card_map _).symm.trans (A.triple (mem_filter.mp ht).2)
    pair_unique := by
      intro s t x y hs ht hxy hx hy hx' hy'
      exact map_injective _ (A.pair_unique (mem_filter.mp hs).2 (mem_filter.mp ht).2
        ((inc S).injective.ne hxy) (mem_map_of_mem _ hx) (mem_map_of_mem _ hy)
        (mem_map_of_mem _ hx') (mem_map_of_mem _ hy')) }

private theorem lift_block [DecidableEq V] (A : PSTS V) {S t : Finset V} (ht : t ∈ A.blocks) (hs : t ⊆ S) :
    ∃ r ∈ (restrict A S).blocks, r.map (inc S) = t := by
  classical
  let r : Finset {x // x ∈ S} := univ.filter fun x => x.val ∈ t
  have he : r.map (inc S) = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_map_of_mem (inc S) (mem_filter.mpr ⟨mem_univ _, hx⟩ : (⟨x, hs hx⟩ : {x // x ∈ S}) ∈ r)
  refine ⟨r, ?_, he⟩
  change r ∈ univ.filter (fun b => b.map (inc S) ∈ A.blocks)
  exact mem_filter.mpr ⟨mem_univ _, he.symm ▸ ht⟩

private theorem restrict_complete [DecidableEq V] (A : PSTS V) {S : Finset V}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ t ∈ A.blocks, x ∈ t ∧ y ∈ t ∧ t ⊆ S) :
    (restrict A S).Complete := by
  intro x y hxy
  obtain ⟨t, ht, hx, hy, hs⟩ := h x x.property y y.property (fun he => hxy (Subtype.ext he))
  obtain ⟨r, hr, he⟩ := lift_block A ht hs
  exact ⟨r, hr, (mem_map' _).mp (he.symm ▸ hx), (mem_map' _).mp (he.symm ▸ hy)⟩

private theorem compose {Y : Type*} {A : PSTS V} {B : PSTS X} {C : PSTS Y}
    (e : A.Embedding B) (f : B.Embedding C) : Nonempty (A.Embedding C) :=
  ⟨⟨e.points.trans f.points, by
    intro t ht
    rw [← Finset.map_map]
    exact f.block_mem (e.block_mem ht)⟩⟩

/-- Glue two embeddings on complementary point sets when every input block stays on one side. -/
private theorem glue [Fintype V] {A : PSTS V} {B : PSTS X} (S : Finset V) [DecidableEq V]
    (e : (restrict A S).Embedding B) (f : (restrict A Sᶜ).Embedding B)
    (hd : ∀ x y, e.points x ≠ f.points y)
    (hblocks : ∀ t ∈ A.blocks, t ⊆ S ∨ t ⊆ Sᶜ) : Nonempty (A.Embedding B) := by
  let g (x : V) : X := if hx : x ∈ S then e.points ⟨x, hx⟩ else f.points ⟨x, mem_compl.mpr hx⟩
  have ge (x : {x // x ∈ S}) : g x = e.points x := dite_eq_left x.property
  have gf (x : {x // x ∈ Sᶜ}) : g x = f.points x := dite_eq_right (mem_compl.mp x.property)
  let E : V ↪ X := ⟨g, by
    intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact congrArg Subtype.val (e.points.injective ((ge ⟨x,hx⟩).symm.trans (hxy.trans (ge ⟨y,hy⟩))))
    · exact (hd ⟨x,hx⟩ ⟨y,mem_compl.mpr hy⟩ ((ge ⟨x,hx⟩).symm.trans (hxy.trans (gf ⟨y,mem_compl.mpr hy⟩)))).elim
    · exact (hd ⟨y,hy⟩ ⟨x,mem_compl.mpr hx⟩ ((ge ⟨y,hy⟩).symm.trans (hxy.symm.trans (gf ⟨x,mem_compl.mpr hx⟩)))).elim
    · exact congrArg Subtype.val (f.points.injective ((gf ⟨x,mem_compl.mpr hx⟩).symm.trans
        (hxy.trans (gf ⟨y,mem_compl.mpr hy⟩))))⟩
  refine ⟨⟨E, ?_⟩⟩
  intro t ht
  rcases hblocks t ht with h | h
  · obtain ⟨r, hr, rfl⟩ := lift_block A ht h
    have he : (inc S).trans E = e.points := DFunLike.ext _ _ ge
    rw [map_map, he]
    exact e.block_mem hr
  · obtain ⟨r, hr, rfl⟩ := lift_block A ht h
    have hf : (inc Sᶜ).trans E = f.points := DFunLike.ext _ _ gf
    rw [map_map, hf]
    exact f.block_mem hr

private theorem complete_of_side {A : PSTS V} [DecidableEq V] {S : Finset V}
    (hcross : ∀ x ∈ S, ∀ y ∉ S, A.leave.Adj x y)
    (hin : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A.leave.Adj x y) :
    (restrict A S).Complete := by
  apply restrict_complete A
  intro x hx y hy hxy
  have hc : A.Covered x y := by
    by_contra hn
    exact hin x hx y hy hxy ⟨hxy, hn⟩
  obtain ⟨t, ht, hxt, hyt⟩ := hc
  exact ⟨t, ht, hxt, hyt, fun z hz => by
    by_contra hn
    exact (hcross x hx z hn).2 ⟨t, ht, hxt, hz⟩⟩

private theorem separated [Fintype V] {A : PSTS V} [DecidableEq V] {S : Finset V}
    (hcross : ∀ x ∈ S, ∀ y ∉ S, A.leave.Adj x y) (t : Finset V) (ht : t ∈ A.blocks) :
    t ⊆ S ∨ t ⊆ Sᶜ := by
  by_cases hs : ∃ x ∈ t, x ∈ S
  · obtain ⟨x, hx, hxs⟩ := hs
    exact Or.inl fun y hy => by
      by_contra hys
      exact (hcross x hxs y hys).2 ⟨t, ht, hx, hy⟩
  · exact Or.inr fun y hy => mem_compl.mpr (fun h => hs ⟨y, hy, h⟩)

private theorem outside_block [Fintype V] [Fintype X] {A : PSTS V} {B : PSTS X} (hB : B.Complete) (e : A.Embedding B)
    (hsize : 2 * Fintype.card V + 1 < Fintype.card X) :
    ∃ t ∈ B.blocks, ∀ x ∈ t, x ∉ Set.range e.points := by
  classical
  let I : Finset X := univ.map e.points
  let O : Finset X := Iᶜ
  have hi : I.card = Fintype.card V := by simp [I]
  have ho : O.card = Fintype.card X - Fintype.card V := by simp only [O, card_compl, hi]
  have hr (x : X) : x ∈ I ↔ x ∈ Set.range e.points := by simp [I, Set.mem_range]
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < O.card by omega)
  have hp' : p ∉ I := mem_compl.mp hp
  by_contra! hn
  have get (q : {x // x ∈ O.erase p}) : ∃ z : V, ∃ t ∈ B.blocks,
      p ∈ t ∧ q.val ∈ t ∧ e.points z ∈ t := by
    have hq := mem_erase.mp q.property
    obtain ⟨t, ht, hpt, hqt⟩ := hB hq.1.symm
    obtain ⟨x, hxt, z, rfl⟩ := hn t ht
    exact ⟨z, t, ht, hpt, hqt, hxt⟩
  choose f T hT hP hQ hF using get
  have inj : Function.Injective f := by
    intro q r hqr
    have hq := mem_erase.mp q.property
    have h₁ : p ≠ e.points (f q) := fun he => hp' ((hr p).mpr ⟨f q, he.symm⟩)
    have h₂ : q.val ≠ e.points (f q) := fun he =>
      (mem_compl.mp hq.2) ((hr q.val).mpr ⟨f q, he.symm⟩)
    have ht := B.pair_unique (hT q) (hT r) h₁ (hP q) (hF q) (hP r) (hqr.symm ▸ hF r)
    have hh := B.eq_triple (hT q) hq.1.symm h₁ h₂ (hP q) (hQ q) (hF q)
    have hm : r.val ∈ {p, q.val, e.points (f q)} := hh ▸ (ht.symm ▸ hQ r)
    apply Subtype.ext
    have hr' := mem_erase.mp r.property
    rcases mem_insert.mp hm with he | he
    · exact (hr'.1 he).elim
    rcases mem_insert.mp he with he | he
    · exact he.symm
    · exact ((mem_compl.mp hr'.2) ((hr _).mpr ⟨f q, (mem_singleton.mp he).symm⟩)).elim
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, card_erase_of_mem hp, ho] at hc
  omega

variable [Fintype V]

private theorem max_degree_star (A : PSTS V) [DecidableEq V] (hm : A.Maximal)
    (hu : 9 ≤ Fintype.card V) (hmod : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1)
    {a : V} (ha : degree A.leave a = Fintype.card V - 1) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 1)), B.Complete ∧ Nonempty (A.Embedding B) := by
  classical
  let S : Finset V := {a}ᶜ
  have hnone : (A.through a).card = 0 := by have := A.leave_degree_add a; omega
  have hstar {x : V} (hx : x ≠ a) : A.leave.Adj a x := by
    refine ⟨hx.symm, ?_⟩
    rintro ⟨t, ht, hat, _⟩
    exact (not_lt_of_ge (Nat.le_of_eq hnone)) (card_pos.mpr ⟨t, PSTS.mem_through.mpr ⟨ht, hat⟩⟩)
  have hS (x : V) : x ∈ S ↔ x ≠ a := by simp [S]
  have hcross (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) : A.leave.Adj x y := by
    have hy' : y = a := by simpa [hS] using hy
    subst y
    exact (hstar ((hS x).mp hx)).symm
  have hind (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : ¬ A.leave.Adj x y := fun h =>
    A.maximal_iff_no_triangle.mp hm ⟨a, x, y, hstar ((hS x).mp hx), h, (hstar ((hS y).mp hy)).symm⟩
  let P := restrict A S
  have hP : P.Complete := complete_of_side (A := A) hcross (fun x hx y hy _ => hind x hx y hy)
  have hc : Fintype.card {x // x ∈ S} = Fintype.card V - 1 := by simp [S]
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < S.card by rw [← Fintype.card_coe, hc]; omega)
  have hdeg : degree A.leave b = 1 := by
    have he : neighborsWithin A.leave univ b = {a} := by
      ext x
      simp only [mem_neighborsWithin, mem_univ, true_and, mem_singleton]
      by_cases hx : x = a
      · subst x; exact ⟨fun _ => rfl, fun _ => (hstar ((hS b).mp hb)).symm⟩
      · exact iff_of_false (hind b hb x ((hS x).mpr hx)) hx
    simp [degree, he]
  have hpar := A.leave_degree_parity b
  rw [hdeg] at hpar
  have hedges : edgeCount A.leave = Fintype.card V - 1 := by
    have he : A.leave = cross A.leave ({a} : Finset V) := by
      ext x y
      change A.leave.Adj x y ↔ A.leave.Adj x y ∧ (x ∈ ({a} : Finset V) ↔ y ∉ ({a} : Finset V))
      simp only [mem_singleton]
      refine ⟨fun h => ?_, And.left⟩
      by_cases hx : x = a <;> by_cases hy : y = a
      · exact (h.1 (hx.trans hy.symm)).elim
      · exact ⟨h, by simp [hx, hy]⟩
      · exact ⟨h, by simp [hx, hy]⟩
      · exact (hind x ((hS x).mpr hx) y ((hS y).mpr hy) h).elim
    conv_lhs => rw [he]
    rw [cross_count, ← he, sum_singleton]
    exact ha
  have hdiv := choose_two_dvd hmod
  have hcount := A.leave_edge_add
  rw [hedges] at hcount
  have hres : Fintype.card {x // x ∈ S} % 6 = 3 := by omega
  obtain ⟨B, hB, ⟨e⟩⟩ := PSTS.doyenWilson_plusThree hP hres
  have hfree : ∃ x, x ∉ Set.range e.points := by
    by_contra! h
    have hle := Fintype.card_le_of_surjective e.points h
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨p, hp⟩ := hfree
  let f : (restrict A Sᶜ).Embedding B := {
    points := ⟨fun _ => p, by
      intro x y _
      apply Subtype.ext
      have hx : x.val = a := by simpa [hS] using (mem_compl.mp x.property)
      have hy : y.val = a := by simpa [hS] using (mem_compl.mp y.property)
      exact hx.trans hy.symm⟩
    block_mem := by
      intro t ht
      have hm' : t.map (inc Sᶜ) ∈ A.blocks := (mem_filter.mp ht).2
      have he : (t.map (inc Sᶜ)).card = 3 := A.triple hm'
      have hl : t.map (inc Sᶜ) ⊆ {a} := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := mem_map.mp hy
        simpa [inc, hS] using (mem_compl.mp x.property)
      have hh := card_le_card hl
      rw [he, card_singleton] at hh
      omega }
  have emb := glue S e f (fun x _ h => hp ⟨x, h⟩) (separated hcross)
  have horder : 2 * Fintype.card {x // x ∈ S} + 3 = 2 * Fintype.card V + 1 := by omega
  rw [← horder]
  exact ⟨B, hB, emb⟩

private theorem complete_bipartite_leave (A : PSTS V) [DecidableEq V]
    (hu : 10 ≤ Fintype.card V) (heven : Fintype.card V % 2 = 0)
    {T : Finset V} (ht : T ∈ A.blocks) (hbip : A.leave = cross A.leave T)
    (hdeg : ∀ x ∈ T, degree A.leave x = Fintype.card V - 3) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 1)), B.Complete ∧ Nonempty (A.Embedding B) := by
  classical
  let S := Tᶜ
  have hT := A.triple ht
  have hS : S.card = Fintype.card V - 3 := by simp only [S, card_compl, hT]
  have hc : Fintype.card {x // x ∈ S} = Fintype.card V - 3 := by simpa using hS
  have hsep (x y : V) (hadj : A.leave.Adj x y) : x ∈ T ↔ y ∉ T := by
    have h := hadj
    rw [hbip] at h
    exact h.2
  have hcross (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) : A.leave.Adj x y := by
    have hyt : y ∈ T := by simpa [S] using hy
    have hsub : neighborsWithin A.leave univ y ⊆ S := fun z hz =>
      mem_compl.mpr ((hsep y z (mem_neighborsWithin.mp hz).2).mp hyt)
    have hcard : (neighborsWithin A.leave univ y).card = S.card := (hdeg y hyt).trans hS.symm
    have he := eq_of_subset_of_card_le hsub hcard.ge
    exact ((mem_neighborsWithin.mp (he.symm ▸ hx)).2 : A.leave.Adj y x).symm
  have hP : (restrict A S).Complete := complete_of_side (A := A) hcross (by
    intro x hx y hy _ ha
    exact (mem_compl.mp hx) ((hsep x y ha).mpr (mem_compl.mp hy)))
  obtain ⟨B, hB, ⟨e⟩⟩ := PSTS.doyenWilson_plusSeven hP (by omega) (by omega)
  obtain ⟨D, hD, hDout⟩ := outside_block hB e (by simp)
  have hTD : Fintype.card {x // x ∈ Sᶜ} = Fintype.card {x // x ∈ D} := by
    simp [S, hT, B.triple hD]
  let g : {x // x ∈ Sᶜ} ≃ {x // x ∈ D} := Fintype.equivOfCardEq hTD
  let f : (restrict A Sᶜ).Embedding B := {
    points := g.toEmbedding.trans (inc D)
    block_mem := by
      intro r hr
      have hcard := (restrict A Sᶜ).triple hr
      have hsub : r.map (g.toEmbedding.trans (inc D)) ⊆ D := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact (g y).property
      have he := eq_of_subset_of_card_le hsub (by rw [card_map, hcard, B.triple hD])
      exact he.symm ▸ hD }
  have emb := glue S e f (fun x y h => hDout _ (g y).property ⟨x, h⟩) (separated hcross)
  have horder : 2 * Fintype.card {x // x ∈ S} + 7 = 2 * Fintype.card V + 1 := by omega
  rw [← horder]
  exact ⟨B, hB, emb⟩

private theorem complete_maximal (A : PSTS V) (hm : A.Maximal)
    (hmod : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 1)), B.Complete ∧ Nonempty (A.Embedding B) := by
  classical
  let u := Fintype.card V
  change u % 3 = 0 ∨ u % 3 = 1 at hmod
  by_cases hsmall : u ≤ 8
  · by_cases h0 : u = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      exact PSTS.doyenWilson_double (A := A) (fun {x} => isEmptyElim x)
    · exact lemma7_3 A hm (by change u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 6 ∨ u = 7; omega)
  have hu : 9 ≤ u := by omega
  have small_leave (hd : maxDegree A.leave ≤ u - 3) (he : edgeCount A.leave ≤ 3*u-21) :=
    lemma_6_11 A hm hu hmod hd he
  have d_le (x : V) : degree A.leave x ≤ maxDegree A.leave := le_sup (f := degree A.leave) (mem_univ x)
  by_cases hlo : maxDegree A.leave ≤ u - 5
  · by_cases he : 3*u-18 ≤ edgeCount A.leave
    · exact Sec5.lemma_5_5 A hm hu (by omega) (fun x => (d_le x).trans hlo) he
    · have hdiv := choose_two_dvd hmod
      have hcount := A.leave_edge_add
      change edgeCount A.leave + 3 * A.blocks.card = u.choose 2 at hcount
      exact small_leave (by omega) (by omega)
  have : Nonempty V := Fintype.card_pos_iff.mp (show 0 < u by omega)
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup univ univ_nonempty (degree A.leave)
  change maxDegree A.leave = degree A.leave a at ha
  have hda := A.leave_degree_add a
  change degree A.leave a + 2 * (A.through a).card = u - 1 at hda
  by_cases htop : maxDegree A.leave = u - 1
  · exact max_degree_star A hm hu hmod (ha.symm.trans htop)
  have hd : maxDegree A.leave = u - 3 := by omega
  obtain ⟨a, b, c, T, ht, _, _, _, hmem, hN, hcross, hdeg, hodd, heven⟩ :=
    lemma7_2 A hm (by omega) hmod hd
  by_cases ho : u % 2 = 1
  · obtain ⟨h6, he⟩ := hodd ho
    change u % 6 = 3 at h6
    change edgeCount A.leave = 2*(u-3) at he
    by_cases h9 : u = 9
    · have hcard : Fintype.card V = 9 := h9
      rw [hcard]
      exact lemma7_4 A hm hcard (hd.trans (by rw [h9]))
    · exact small_leave (by omega) (by omega)
  · have heven' : Fintype.card V % 2 = 0 := show u % 2 = 0 by omega
    have hu' : 10 ≤ Fintype.card V := show 10 ≤ u by omega
    obtain ⟨t, _, hb, hc, he⟩ := heven heven'
    change edgeCount A.leave = 3*u-9-12*t at he
    by_cases ht0 : t = 0
    · subst t
      apply complete_bipartite_leave A hu' heven' ht hcross
      intro x hx
      rcases (hmem x).mp hx with rfl | rfl | rfl
      · exact hdeg
      · simpa using hb
      · simpa using hc
    · exact small_leave (by omega) (by omega)

/-- Bryant–Horsley, Theorem 7.5: every partial Steiner triple system of order `u` embeds into a
Steiner triple system of order `v` if `v ≡ 1, 3 (mod 6)` and `v ≥ 2*u+1`. -/
theorem lemma7_5 (u v : ℕ) (hv : v % 6 = 1 ∨ v % 6 = 3) (huv : 2*u+1 ≤ v)
    (A : PSTS (Fin u)) : ∃ B : PSTS (Fin v), B.Complete ∧ Nonempty (A.Embedding B) := by
  classical
  -- Pad the partial input, not the completed system, to reach the requested order.
  let n := (v-1)/2
  have hnv : 2*n+1 = v := by dsimp [n]; omega
  let f : Fin u ↪ Fin n := Fin.castLEEmb (by omega)
  let P := AHM.mapPSTS A f
  let _ : Finite (PSTS (Fin n)) := Finite.of_injective (fun Q : PSTS (Fin n) => Q.blocks) (by
    intro Q R h
    cases Q; cases R; cases h; rfl)
  let _ := Fintype.ofFinite (PSTS (Fin n))
  let family := (univ : Finset (PSTS (Fin n))).filter fun Q => P.blocks ⊆ Q.blocks
  have hfamily : family.Nonempty := ⟨P, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image family (fun Q => Q.blocks.card) hfamily
  have hsub := (mem_filter.mp hQ).2
  have hQmax : Q.Maximal := by
    intro R hR
    exact (eq_of_subset_of_card_le hR (hmax R (mem_filter.mpr ⟨mem_univ _, hsub.trans hR⟩))).symm
  obtain ⟨B, hB, ⟨e⟩⟩ := complete_maximal Q hQmax (by simp only [Fintype.card_fin]; omega)
  have h : A.Embedding Q := ⟨f, by
    intro t ht
    exact hsub (AHM.mem_mapPSTS.mpr ⟨t, ht, rfl⟩)⟩
  obtain ⟨he⟩ := compose h e
  exact PSTS.embedsAtOrder hB he (by simpa only [Fintype.card_fin] using hnv)

#print axioms lemma7_5

end BryantHorsley
