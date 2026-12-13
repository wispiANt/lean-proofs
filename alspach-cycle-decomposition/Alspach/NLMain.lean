module

public import Alspach.NLFrame

@[expose] public section

/-!
# V Lemma 41 (NotLasso), `n` odd

Bryant–Horsley–Pettersson (V), Lemma 41 (p. 21): `|U| ≥ 10`, `m ∈ {3, 4, 5}`, `P` an
`(M)`-packing of `K_V` whose leave `L` lies in `U` and has `|E(L)| ≥ |U| + m`. Then there is an
`(M, m)`-packing equivalent to `P` on `V \ U` (`GrowLoc U P m`).

V's proof decomposes `L` by Lemma 39 (`egd_list`) into cycles `D` pairwise sharing at most two
vertices (`Fam`), then picks two or three cycles of `D` as the spanning even subgraph `G` of
Lemma 40 (`snl_i`, `snl_ii`, and cases (iii), (iv)).

Cases (iii) and (iv) of Lemma 40 are the statements `SNL3 U` and `SNL4 U` below, in exactly the
form Lemma 41's proof calls them; `lemma41_of` takes them as hypotheses for `m = 4` and `m = 5`
only. `m = 3` uses cases (i) and (ii) alone. `Alspach.NL.lemma41` supplies those cases for odd order.
-/

namespace Alspach

namespace NL

open Finset

variable {V : Type*} [DecidableEq V]

/-! ## Two and three cycles -/

theorem deg_cycs2 {c d : List V} (hS : ∀ g ∈ [c, d], IsCycleList g)
    (hn : (edgesOf [c, d]).Nodup) (x : V) :
    deg (cycs [c, d]) x = (if x ∈ c then 2 else 0) + (if x ∈ d then 2 else 0) := by
  rw [deg_cycs hS hn]
  by_cases h1 : x ∈ c <;> by_cases h2 : x ∈ d <;> simp [List.countP_cons, h1, h2]

theorem deg_cycs3 {c d f : List V} (hS : ∀ g ∈ [c, d, f], IsCycleList g)
    (hn : (edgesOf [c, d, f]).Nodup) (x : V) :
    deg (cycs [c, d, f]) x =
      (if x ∈ c then 2 else 0) + (if x ∈ d then 2 else 0) + (if x ∈ f then 2 else 0) := by
  rw [deg_cycs hS hn]
  by_cases h1 : x ∈ c <;> by_cases h2 : x ∈ d <;> by_cases h3 : x ∈ f <;>
    simp [List.countP_cons, h1, h2, h3]

theorem card_cycs2 {c d : List V} (hn : (edgesOf [c, d]).Nodup) :
    (cycs [c, d]).card = c.length + d.length := by
  rw [card_cycs hn]
  simp

theorem card_cycs3 {c d f : List V} (hn : (edgesOf [c, d, f]).Nodup) :
    (cycs [c, d, f]).card = c.length + d.length + f.length := by
  rw [card_cycs hn]
  simp [Nat.add_assoc]

theorem nodup_edges2 {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    (hcd : ∀ e ∈ cycleEdges c, e ∉ cycleEdges d) : (edgesOf [c, d]).Nodup := by
  simp only [edgesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.nodup_append]
  exact ⟨nodup_cycleEdges hc, nodup_cycleEdges hd,
    fun a ha b hb hab => hcd a ha (by rw [hab]; exact hb)⟩

theorem nodup_edges3 {c d f : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    (hf : IsCycleList f) (hcd : ∀ e ∈ cycleEdges c, e ∉ cycleEdges d)
    (hcf : ∀ e ∈ cycleEdges c, e ∉ cycleEdges f) (hdf : ∀ e ∈ cycleEdges d, e ∉ cycleEdges f) :
    (edgesOf [c, d, f]).Nodup := by
  simp only [edgesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨nodup_cycleEdges hc, ⟨nodup_cycleEdges hd, nodup_cycleEdges hf,
    fun a ha b hb hab => hdf a ha (by rw [hab]; exact hb)⟩, ?_⟩
  intro a ha b hb hab
  rcases List.mem_append.1 hb with hb | hb
  · exact hcd a ha (by rw [hab]; exact hb)
  · exact hcf a ha (by rw [hab]; exact hb)

theorem cycs_sub2 {c d : List V} {L : Finset (Sym2 V)} (hc : cyc c ⊆ L) (hd : cyc d ⊆ L) :
    cycs [c, d] ⊆ L := by
  rw [cycs_cons, cycs_cons, cycs_nil, Finset.union_empty]
  exact Finset.union_subset hc hd

theorem cycs_sub3 {c d f : List V} {L : Finset (Sym2 V)} (hc : cyc c ⊆ L) (hd : cyc d ⊆ L)
    (hf : cyc f ⊆ L) : cycs [c, d, f] ⊆ L := by
  rw [cycs_cons, cycs_cons, cycs_cons, cycs_nil, Finset.union_empty]
  exact Finset.union_subset hc (Finset.union_subset hd hf)

theorem cyc_list2 {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d) :
    ∀ g ∈ [c, d], IsCycleList g := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact hc
  · exact hd

theorem cyc_list3 {c d f : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    (hf : IsCycleList f) : ∀ g ∈ [c, d, f], IsCycleList g := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact hc
  · exact hd
  · exact hf

theorem oneComp2 {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d) {w : V}
    (hwc : w ∈ c) (hwd : w ∈ d) : OneComp (cycs [c, d]) := by
  refine oneComp_cycs [c, d] (by simp) (cyc_list2 hc hd) fun i hi => ?_
  obtain rfl : i = 0 := by simp at hi; omega
  exact ⟨w, by simpa using hwc, by simpa using hwd⟩

theorem oneComp3 {c d f : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    (hf : IsCycleList f) {w b : V} (hwc : w ∈ c) (hwd : w ∈ d) (hbd : b ∈ d) (hbf : b ∈ f) :
    OneComp (cycs [c, d, f]) := by
  refine oneComp_cycs [c, d, f] (by simp) (cyc_list3 hc hd hf) fun i hi => ?_
  have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases hi' with rfl | rfl
  · exact ⟨w, by simpa using hwc, by simpa using hwd⟩
  · exact ⟨b, by simpa using hbd, by simpa using hbf⟩

theorem ncomp_one {G : Finset (Sym2 V)} (h : OneComp G) : NComp G 1 :=
  ⟨[G], rfl, by simpa using h, List.pairwise_singleton _ _, by simp⟩

theorem ncomp_two {K M : Finset (Sym2 V)} (hK : OneComp K) (hM : OneComp M) (hsep : VSep K M) :
    NComp (K ∪ M) 2 :=
  ⟨[K, M], rfl, by simp [hK, hM], by simpa using hsep, by simp⟩

theorem mem_of_mem_cycs {A : List (List V)} {e : Sym2 V} (he : e ∈ cycs A) {x : V} (hx : x ∈ e) :
    ∃ c ∈ A, x ∈ c := by
  obtain ⟨c, hc, hce⟩ := mem_cycs.1 he
  exact ⟨c, hc, mem_of_mem_cycleEdges hce hx⟩

/-- `L - G` is even when `L` is even and `G` is a union of edge-disjoint cycles in `L`. -/
theorem even_rest {L : Finset (Sym2 V)} (hLev : ∀ v, Even (deg L v)) {S : List (List V)}
    (hS : ∀ c ∈ S, IsCycleList c) (hn : (edgesOf S).Nodup) (hsub : cycs S ⊆ L) (v : V) :
    Even (deg (L \ cycs S) v) := by
  have h1 := deg_sdiff hsub v
  rw [deg_cycs hS hn] at h1
  obtain ⟨r, hr⟩ := hLev v
  exact ⟨deg (L \ cycs S) v / 2, by omega⟩

theorem card_union3_ge (X Y Z : Finset V) :
    X.card + Y.card + Z.card ≤ (X ∪ Y ∪ Z).card + (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card := by
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  have h3 : ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  omega

theorem exists_out {U S : Finset V} (h : S.card < U.card) : ∃ x ∈ U, x ∉ S := by
  by_contra hno
  push_neg at hno
  have := Finset.card_le_card (fun x hx => hno x hx : U ⊆ S)
  omega

theorem sum_le_of_mem : ∀ {A : List (List V)}, A.Nodup → ∀ (T : Finset (List V)),
    (∀ c ∈ A, c ∈ T) → (A.map List.length).sum ≤ ∑ c ∈ T, c.length
  | [], _, T, _ => by simp
  | a :: A, hA, T, h => by
    rw [List.nodup_cons] at hA
    have haT : a ∈ T := h a (by simp)
    have := sum_le_of_mem hA.2 (T.erase a) (fun c hc => Finset.mem_erase.2
      ⟨fun h' => hA.1 (h' ▸ hc), h c (List.mem_cons_of_mem _ hc)⟩)
    rw [← Finset.add_sum_erase T _ haT]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem pw_mem {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact h.1 b hb'
    · exact hR _ _ (h.1 a ha')
    · exact pw_mem hR h.2 ha' hb' hab

/-! ## The cycles of Lemma 39 -/

variable [Fintype V]

/-- The decomposition `D` of V's proof of Lemma 41: cycles of `L` inside `U`, pairwise
edge-disjoint, pairwise sharing at most two vertices, with total length `|E(L)|`. -/
structure Fam (U : Finset V) (L : Finset (Sym2 V)) (A : List (List V)) : Prop where
  isCyc : ∀ c ∈ A, IsCycleList c
  nodup : A.Nodup
  edisj : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → ∀ e ∈ cycleEdges c, e ∉ cycleEdges d
  meet2 : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (c.toFinset ∩ d.toFinset).card ≤ 2
  sub : ∀ c ∈ A, cyc c ⊆ L
  inU : ∀ c ∈ A, ∀ x ∈ c, x ∈ U
  sum : (A.map List.length).sum = L.card

theorem fam_of_egd (U : Finset V) {P : List (List V)} (hU : LeaveIn (↑U : Set V) P)
    {A : List (List V)} (hAc : ∀ c ∈ A, IsCycleList c) (hAn : (edgesOf A).Nodup)
    (hAL : cycs A = leave (completeEdges V) P)
    (hpair : A.Pairwise (fun c d => (c.toFinset ∩ d.toFinset).card ≤ 2)) :
    Fam U (leave (completeEdges V) P) A := by
  have hn2 := List.nodup_flatMap.1 (show (A.flatMap cycleEdges).Nodup from hAn)
  have hdis : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (cycleEdges c).Disjoint (cycleEdges d) :=
    fun c hc d hd hcd => pw_mem (fun _ _ h => h.symm) hn2.2 hc hd hcd
  refine ⟨hAc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hn2.2.imp_of_mem fun {a b} ha _ h hab => ?_
    subst hab
    have hl : 0 < (cycleEdges a).length := by
      rw [length_cycleEdges]
      have := (hAc a ha).2
      omega
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hl
    exact h he he
  · intro c hc d hd hcd e he he'
    exact hdis c hc d hd hcd he he'
  · intro c hc d hd hcd
    exact pw_mem (fun a b h => by rwa [Finset.inter_comm]) hpair hc hd hcd
  · intro c hc
    rw [← hAL]
    exact cyc_subset_cycs hc
  · intro c hc x hx
    obtain ⟨e, he, hxe⟩ := exists_edge_of_mem (hAc c hc) hx
    have : e ∈ leave (completeEdges V) P := by
      rw [← hAL]
      exact cyc_subset_cycs hc he
    exact Finset.mem_coe.1 (hU e this x hxe)
  · rw [← hAL, card_cycs hAn]

variable {U : Finset V} {L : Finset (Sym2 V)} {A : List (List V)}

theorem Fam.card_toFinset (hF : Fam U L A) {c : List V} (hc : c ∈ A) :
    c.toFinset.card = c.length :=
  List.toFinset_card_of_nodup (hF.isCyc c hc).1

theorem Fam.toFinset_sub (hF : Fam U L A) {c : List V} (hc : c ∈ A) : c.toFinset ⊆ U :=
  fun x hx => hF.inU c hc x (List.mem_toFinset.1 hx)

/-- If `|E(L)| > |U|`, two cycles of `D` intersect. -/
theorem Fam.exists_meet (hF : Fam U L A) (h : U.card < L.card) :
    ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ ∃ x, x ∈ c ∧ x ∈ d := by
  by_contra hno
  push_neg at hno
  have hpw : A.Pairwise List.Disjoint := hF.nodup.pairwise_of_forall_ne fun c hc d hd hcd => by
    intro x hx1 hx2
    exact hno c hc d hd hcd x hx1 hx2
  have hnd : A.flatten.Nodup := List.nodup_flatten.2 ⟨fun c hc => (hF.isCyc c hc).1, hpw⟩
  have hlen : A.flatten.length = L.card := by rw [List.length_flatten, hF.sum]
  have hsub : A.flatten.toFinset ⊆ U := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := List.mem_flatten.1 (List.mem_toFinset.1 hx)
    exact hF.inU c hc x hxc
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, hlen] at this
  omega

/-- If `|E(L)|` exceeds the total length of the cycles in `T`, some cycle of `D` is not in `T`. -/
theorem Fam.exists_other (hF : Fam U L A) (T : Finset (List V)) (h : ∑ c ∈ T, c.length < L.card) :
    ∃ c ∈ A, c ∉ T := by
  by_contra hno
  push_neg at hno
  have := sum_le_of_mem hF.nodup T hno
  rw [hF.sum] at this
  omega

theorem Fam.union2 (hF : Fam U L A) {c d : List V} (hc : c ∈ A) (hd : d ∈ A) :
    (c.toFinset ∪ d.toFinset).card + (c.toFinset ∩ d.toFinset).card = c.length + d.length := by
  rw [Finset.card_union_add_card_inter, hF.card_toFinset hc, hF.card_toFinset hd]

theorem Fam.union2_le (hF : Fam U L A) {c d : List V} (hc : c ∈ A) (hd : d ∈ A) :
    (c.toFinset ∪ d.toFinset).card ≤ U.card :=
  Finset.card_le_card (Finset.union_subset (hF.toFinset_sub hc) (hF.toFinset_sub hd))

theorem mem_inter_toFinset {c d : List V} {x : V} :
    x ∈ c.toFinset ∩ d.toFinset ↔ x ∈ c ∧ x ∈ d := by
  simp

theorem inter_pos {c d : List V} {x : V} (h1 : x ∈ c) (h2 : x ∈ d) :
    0 < (c.toFinset ∩ d.toFinset).card :=
  Finset.card_pos.2 ⟨x, mem_inter_toFinset.2 ⟨h1, h2⟩⟩

/-! ## Growing from two or three cycles of `D` -/

variable {P : List (List V)}

/-- Lemma 40 (i) with `G` two cycles of `D` sharing one vertex (`m` odd). -/
theorem grow_pair1 (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P)
    (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A) {m : ℕ} (hm3 : 3 ≤ m) (hmo : m % 2 = 1)
    {c d : List V} (hc : c ∈ A) (hd : d ∈ A) (hcd : c ≠ d)
    (h1 : (c.toFinset ∩ d.toFinset).card = 1) (hlen : m + 3 ≤ c.length + d.length) :
    GrowLoc U P m := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
  have hwcd : w ∈ c ∧ w ∈ d := mem_inter_toFinset.1 (by rw [hw]; simp)
  have hin : ∀ x, x ∈ c → x ∈ d → x = w := fun x hx1 hx2 => by
    have : x ∈ c.toFinset ∩ d.toFinset := mem_inter_toFinset.2 ⟨hx1, hx2⟩
    rw [hw] at this
    simpa using this
  have hcc := hF.isCyc c hc
  have hdc := hF.isCyc d hd
  have hS := cyc_list2 hcc hdc
  have hn := nodup_edges2 hcc hdc (hF.edisj c hc d hd hcd)
  have hsub := cycs_sub2 (hF.sub c hc) (hF.sub d hd)
  refine snl_i U hP hU hm3 hsub (even_rest hLev hS hn hsub) (w := w) ?_ ?_ (k := 1)
    (ncomp_one (oneComp2 hcc hdc hwcd.1 hwcd.2)) (by norm_num) ?_ ?_
  · rw [deg_cycs2 hS hn]
    simp [hwcd.1, hwcd.2]
  · intro v hv
    rw [deg_cycs2 hS hn]
    by_cases h1 : v ∈ c <;> by_cases h2 : v ∈ d
    · exact absurd (hin v h1 h2) hv
    all_goals simp [h1, h2]
  · rw [card_cycs2 hn]
    exact hlen
  · intro h
    omega

/-- Lemma 40 (ii) with `G` two cycles of `D` sharing two vertices. -/
theorem grow_pair2 (hU10 : 10 ≤ U.card) (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A) {m : ℕ} (hm3 : 3 ≤ m) (hm5 : m ≤ 5)
    {c d : List V} (hc : c ∈ A) (hd : d ∈ A) (hcd : c ≠ d)
    (h2 : (c.toFinset ∩ d.toFinset).card = 2) (hlen : m + 3 ≤ c.length + d.length)
    (hy : m = 3 → ∃ x ∈ U, x ∉ c ∧ x ∉ d) : GrowLoc U P m := by
  obtain ⟨u, v, huv, huvs⟩ := Finset.card_eq_two.1 h2
  have hu : u ∈ c ∧ u ∈ d := mem_inter_toFinset.1 (by rw [huvs]; simp)
  have hv : v ∈ c ∧ v ∈ d := mem_inter_toFinset.1 (by rw [huvs]; simp)
  have hin : ∀ x, x ∈ c → x ∈ d → x = u ∨ x = v := fun x hx1 hx2 => by
    have : x ∈ c.toFinset ∩ d.toFinset := mem_inter_toFinset.2 ⟨hx1, hx2⟩
    rw [huvs] at this
    simpa using this
  have hcc := hF.isCyc c hc
  have hdc := hF.isCyc d hd
  have hS := cyc_list2 hcc hdc
  have hn := nodup_edges2 hcc hdc (hF.edisj c hc d hd hcd)
  have hsub := cycs_sub2 (hF.sub c hc) (hF.sub d hd)
  refine snl_ii U hU10 hP hU hm3 hm5 hsub (even_rest hLev hS hn hsub) huv ?_ ?_ ?_
    (oneComp2 hcc hdc hu.1 hu.2) ?_ ?_
  · rw [deg_cycs2 hS hn]
    simp [hu.1, hu.2]
  · rw [deg_cycs2 hS hn]
    simp [hv.1, hv.2]
  · intro x hxu hxv
    rw [deg_cycs2 hS hn]
    by_cases h1 : x ∈ c <;> by_cases h2 : x ∈ d
    · rcases hin x h1 h2 with h | h
      · exact absurd h hxu
      · exact absurd h hxv
    all_goals simp [h1, h2]
  · rw [card_cycs2 hn]
    exact hlen
  · intro hm
    obtain ⟨x, hxU, hxc, hxd⟩ := hy hm
    refine ⟨x, hxU, ?_⟩
    rw [deg_cycs2 hS hn]
    simp [hxc, hxd]

/-- Lemma 40 (i) with `G` two cycles of `D` sharing one vertex plus a third cycle disjoint from
both (two non-trivial components). -/
theorem grow_two_plus_one (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P)
    (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A) {m : ℕ} (hm3 : 3 ≤ m)
    {c d f : List V} (hc : c ∈ A) (hd : d ∈ A) (hf : f ∈ A) (hcd : c ≠ d) (hcf : c ≠ f)
    (hdf : d ≠ f) (h1 : (c.toFinset ∩ d.toFinset).card = 1) (hfc : ∀ x ∈ f, x ∉ c)
    (hfd : ∀ x ∈ f, x ∉ d) (hlen : m + 3 ≤ c.length + d.length + f.length) :
    GrowLoc U P m := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
  have hwcd : w ∈ c ∧ w ∈ d := mem_inter_toFinset.1 (by rw [hw]; simp)
  have hin : ∀ x, x ∈ c → x ∈ d → x = w := fun x hx1 hx2 => by
    have : x ∈ c.toFinset ∩ d.toFinset := mem_inter_toFinset.2 ⟨hx1, hx2⟩
    rw [hw] at this
    simpa using this
  have hcc := hF.isCyc c hc
  have hdc := hF.isCyc d hd
  have hfc' := hF.isCyc f hf
  have hS := cyc_list3 hcc hdc hfc'
  have hn := nodup_edges3 hcc hdc hfc' (hF.edisj c hc d hd hcd) (hF.edisj c hc f hf hcf)
    (hF.edisj d hd f hf hdf)
  have hsub := cycs_sub3 (hF.sub c hc) (hF.sub d hd) (hF.sub f hf)
  have hG : cycs [c, d, f] = cycs [c, d] ∪ cyc f := by
    ext e
    simp only [cycs_cons, cycs_nil, Finset.union_empty, Finset.mem_union]
    tauto
  have hk : NComp (cycs [c, d, f]) 2 := by
    rw [hG]
    refine ncomp_two (oneComp2 hcc hdc hwcd.1 hwcd.2) (oneComp_cyc hfc') ?_
    intro e he g hg a hae hag
    obtain ⟨c', hc', hac'⟩ := mem_of_mem_cycs he hae
    have haf : a ∈ f := mem_of_mem_cycleEdges (mem_cyc.1 hg) hag
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact hfc a haf hac'
    · exact hfd a haf hac'
  have hwf : w ∉ f := fun h => hfc w h hwcd.1
  refine snl_i U hP hU hm3 hsub (even_rest hLev hS hn hsub) (w := w) ?_ ?_ hk (by norm_num) ?_ ?_
  · rw [deg_cycs3 hS hn]
    simp [hwcd.1, hwcd.2, hwf]
  · intro v hv
    rw [deg_cycs3 hS hn]
    by_cases h1 : v ∈ c <;> by_cases h2 : v ∈ d
    · exact absurd (hin v h1 h2) hv
    · have h3 : v ∉ f := fun h => hfc v h h1
      simp [h1, h2, h3]
    · have h3 : v ∉ f := fun h => hfd v h h2
      simp [h1, h2, h3]
    · by_cases h3 : v ∈ f <;> simp [h1, h2, h3]
  · rw [card_cycs3 hn]
    exact hlen
  · intro _ _ ⟨a, b, hch, _⟩
    have := NComp.unique (ncomp_one hch.oneComp) hk
    omega

/-- Lemma 40 (ii) with `G` a chain of three cycles of `D`: `c` and `d` share one vertex, `d` and
`f` share one vertex, `c` and `f` are disjoint. -/
theorem grow_chain3 (hU10 : 10 ≤ U.card) (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A) {m : ℕ} (hm3 : 3 ≤ m) (hm5 : m ≤ 5)
    {c d f : List V} (hc : c ∈ A) (hd : d ∈ A) (hf : f ∈ A) (hcd : c ≠ d) (hcf : c ≠ f)
    (hdf : d ≠ f) (h1 : (c.toFinset ∩ d.toFinset).card = 1)
    (h2 : (d.toFinset ∩ f.toFinset).card = 1) (hfc : ∀ x ∈ f, x ∉ c)
    (hlen : m + 3 ≤ c.length + d.length + f.length)
    (hy : m = 3 → ∃ x ∈ U, x ∉ c ∧ x ∉ d ∧ x ∉ f) : GrowLoc U P m := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h2
  have hwcd : w ∈ c ∧ w ∈ d := mem_inter_toFinset.1 (by rw [hw]; simp)
  have hbdf : b ∈ d ∧ b ∈ f := mem_inter_toFinset.1 (by rw [hb]; simp)
  have hin1 : ∀ x, x ∈ c → x ∈ d → x = w := fun x hx1 hx2 => by
    have : x ∈ c.toFinset ∩ d.toFinset := mem_inter_toFinset.2 ⟨hx1, hx2⟩
    rw [hw] at this
    simpa using this
  have hin2 : ∀ x, x ∈ d → x ∈ f → x = b := fun x hx1 hx2 => by
    have : x ∈ d.toFinset ∩ f.toFinset := mem_inter_toFinset.2 ⟨hx1, hx2⟩
    rw [hb] at this
    simpa using this
  have hwf : w ∉ f := fun h => hfc w h hwcd.1
  have hbc : b ∉ c := hfc b hbdf.2
  have hwb : w ≠ b := fun h => hbc (h ▸ hwcd.1)
  have hcc := hF.isCyc c hc
  have hdc := hF.isCyc d hd
  have hfc' := hF.isCyc f hf
  have hS := cyc_list3 hcc hdc hfc'
  have hn := nodup_edges3 hcc hdc hfc' (hF.edisj c hc d hd hcd) (hF.edisj c hc f hf hcf)
    (hF.edisj d hd f hf hdf)
  have hsub := cycs_sub3 (hF.sub c hc) (hF.sub d hd) (hF.sub f hf)
  refine snl_ii U hU10 hP hU hm3 hm5 hsub (even_rest hLev hS hn hsub) hwb ?_ ?_ ?_
    (oneComp3 hcc hdc hfc' hwcd.1 hwcd.2 hbdf.1 hbdf.2) ?_ ?_
  · rw [deg_cycs3 hS hn]
    simp [hwcd.1, hwcd.2, hwf]
  · rw [deg_cycs3 hS hn]
    simp [hbdf.1, hbdf.2, hbc]
  · intro x hxw hxb
    rw [deg_cycs3 hS hn]
    by_cases h1 : x ∈ c <;> by_cases h2 : x ∈ d <;> by_cases h3 : x ∈ f
    · exact absurd (hin1 x h1 h2) hxw
    · exact absurd (hin1 x h1 h2) hxw
    · exact absurd h1 (hfc x h3)
    · simp [h1, h2, h3]
    · exact absurd (hin2 x h2 h3) hxb
    all_goals simp [h1, h2, h3]
  · rw [card_cycs3 hn]
    exact hlen
  · intro hm
    obtain ⟨x, hxU, hxc, hxd, hxf⟩ := hy hm
    refine ⟨x, hxU, ?_⟩
    rw [deg_cycs3 hS hn]
    simp [hxc, hxd, hxf]

/-! ## Lemma 40 (iii) and (iv), as Lemma 41 calls them -/

/-- **V Lemma 40 (iii)**, as Lemma 41's proof (Case 2) calls it: `m = 4`; `G` is three cycles
`B₁, B₂, B₃` of `L` (edge-disjoint, `L - G` even), each pair of which meet in exactly one vertex
(so `G` has one non-trivial component), and some vertex of `U` is on none of them. -/
def SNL3 (U : Finset V) : Prop :=
  ∀ (P : List (List V)), IsPacking (completeEdges V) P → LeaveIn (↑U : Set V) P →
  ∀ (B₁ B₂ B₃ : List V), IsCycleList B₁ → IsCycleList B₂ → IsCycleList B₃ →
    (edgesOf [B₁, B₂, B₃]).Nodup → cycs [B₁, B₂, B₃] ⊆ leave (completeEdges V) P →
    (∀ v, Even (deg (leave (completeEdges V) P \ cycs [B₁, B₂, B₃]) v)) →
    (B₁.toFinset ∩ B₂.toFinset).card = 1 → (B₁.toFinset ∩ B₃.toFinset).card = 1 →
    (B₂.toFinset ∩ B₃.toFinset).card = 1 → (∃ x ∈ U, x ∉ B₁ ∧ x ∉ B₂ ∧ x ∉ B₃) →
    GrowLoc U P 4

/-- **V Lemma 40 (iv)**, as Lemma 41's proof (Case 3) calls it: `m = 5`; `G` is three cycles
`B₁, B₂, B₃` of `L` (edge-disjoint, `L - G` even), any two sharing at most two vertices, any two
that intersect having lengths adding to at most 7 (V: "6 or 7"; cycles have length `≥ 3`), and
`Δ(G) ≥ 4`. One hypothesis is added to V's: some vertex of `U` is off `G`, or every `Bᵢ` meets
another. (V's Case 4a with `|V(B₁) ∩ V(B₂)| = 2` and `V(G) = U` needs a connectivity argument
after the switch; Lemma 41 never needs that case, see `nl5`.) -/
def SNL4 (U : Finset V) : Prop :=
  ∀ (P : List (List V)), IsPacking (completeEdges V) P → LeaveIn (↑U : Set V) P →
  ∀ (B₁ B₂ B₃ : List V), IsCycleList B₁ → IsCycleList B₂ → IsCycleList B₃ →
    (edgesOf [B₁, B₂, B₃]).Nodup → cycs [B₁, B₂, B₃] ⊆ leave (completeEdges V) P →
    (∀ v, Even (deg (leave (completeEdges V) P \ cycs [B₁, B₂, B₃]) v)) →
    (B₁.toFinset ∩ B₂.toFinset).card ≤ 2 → (B₁.toFinset ∩ B₃.toFinset).card ≤ 2 →
    (B₂.toFinset ∩ B₃.toFinset).card ≤ 2 →
    ((∃ x, x ∈ B₁ ∧ x ∈ B₂) → B₁.length + B₂.length ≤ 7) →
    ((∃ x, x ∈ B₁ ∧ x ∈ B₃) → B₁.length + B₃.length ≤ 7) →
    ((∃ x, x ∈ B₂ ∧ x ∈ B₃) → B₂.length + B₃.length ≤ 7) →
    (∃ x, 4 ≤ deg (cycs [B₁, B₂, B₃]) x) →
    ((∃ a ∈ U, a ∉ B₁ ∧ a ∉ B₂ ∧ a ∉ B₃) ∨
      ((∃ y, y ∈ B₁ ∧ (y ∈ B₂ ∨ y ∈ B₃)) ∧ (∃ y, y ∈ B₂ ∧ (y ∈ B₁ ∨ y ∈ B₃)) ∧
        (∃ y, y ∈ B₃ ∧ (y ∈ B₁ ∨ y ∈ B₂)))) → GrowLoc U P 5

/-! ## Lemma 41, `m = 3` (V Case 1) -/

theorem nl3 (hU10 : 10 ≤ U.card) (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A)
    (hcard : U.card + 3 ≤ (leave (completeEdges V) P).card) : GrowLoc U P 3 := by
  by_cases h3 : ∃ c ∈ A, c.length = 3
  · obtain ⟨c, hc, hl⟩ := h3
    have := grow_of_cycle U hP hU (hF.isCyc c hc) (hF.sub c hc) (hF.inU c hc)
    rwa [hl] at this
  push_neg at h3
  have h4 : ∀ c ∈ A, 4 ≤ c.length := fun c hc => by
    have := (hF.isCyc c hc).2
    have := h3 c hc
    omega
  obtain ⟨C1, hC1, C2, hC2, h12, x, hx1, hx2⟩ := hF.exists_meet (by omega)
  have hle2 := hF.meet2 C1 hC1 C2 hC2 h12
  have hpos := inter_pos hx1 hx2
  have hl1 := h4 C1 hC1
  have hl2 := h4 C2 hC2
  rcases (by omega : (C1.toFinset ∩ C2.toFinset).card = 1 ∨
      (C1.toFinset ∩ C2.toFinset).card = 2) with h1 | h2
  · exact grow_pair1 hP hU hLev hF (by norm_num) (by norm_num) hC1 hC2 h12 h1 (by omega)
  have hu := hF.union2 hC1 hC2
  have hule := hF.union2_le hC1 hC2
  by_cases hsmall : C1.length + C2.length ≤ U.card + 1
  · refine grow_pair2 hU10 hP hU hLev hF (by norm_num) (by norm_num) hC1 hC2 h12 h2 (by omega)
      fun _ => ?_
    obtain ⟨y, hyU, hy⟩ := exists_out (U := U) (S := C1.toFinset ∪ C2.toFinset) (by omega)
    exact ⟨y, hyU, fun h => hy (by simp [h]), fun h => hy (by simp [h])⟩
  -- `V(C₁) ∪ V(C₂) = U`
  have hUeq : C1.toFinset ∪ C2.toFinset = U :=
    Finset.eq_of_subset_of_card_le
      (Finset.union_subset (hF.toFinset_sub hC1) (hF.toFinset_sub hC2)) (by omega)
  obtain ⟨C3, hC3, hC3T⟩ := hF.exists_other {C1, C2} (by
    rw [Finset.sum_pair h12]
    omega)
  have h31 : C3 ≠ C1 := fun h => hC3T (by simp [h])
  have h32 : C3 ≠ C2 := fun h => hC3T (by simp [h])
  have hl3 := h4 C3 hC3
  have hm31 := hF.meet2 C3 hC3 C1 hC1 h31
  have hm32 := hF.meet2 C3 hC3 C2 hC2 h32
  have hsub3 : C3.toFinset ⊆ (C3.toFinset ∩ C1.toFinset) ∪ (C3.toFinset ∩ C2.toFinset) := by
    intro y hy
    have hyU : y ∈ U := hF.toFinset_sub hC3 hy
    rw [← hUeq, Finset.mem_union] at hyU
    rcases hyU with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hy, h⟩)
  have hc3 := (Finset.card_le_card hsub3).trans (Finset.card_union_le _ _)
  rw [hF.card_toFinset hC3] at hc3
  -- `C₃` is a 4-cycle meeting each of `C₁`, `C₂` in two vertices; pair it with the shorter one
  have finish : ∀ Ci ∈ A, Ci ≠ C3 → (C3.toFinset ∩ Ci.toFinset).card = 2 →
      2 * Ci.length ≤ U.card + 2 → GrowLoc U P 3 := by
    intro Ci hCi hne hm hlen
    have hm' : (Ci.toFinset ∩ C3.toFinset).card = 2 := by rwa [Finset.inter_comm]
    have hu' := hF.union2 hCi hC3
    have hli := h4 Ci hCi
    refine grow_pair2 hU10 hP hU hLev hF (by norm_num) (by norm_num) hCi hC3 hne hm' (by omega)
      fun _ => ?_
    obtain ⟨y, hyU, hy⟩ := exists_out (U := U) (S := Ci.toFinset ∪ C3.toFinset) (by omega)
    exact ⟨y, hyU, fun h => hy (by simp [h]), fun h => hy (by simp [h])⟩
  by_cases hle : C1.length ≤ C2.length
  · exact finish C1 hC1 (Ne.symm h31) (by omega) (by omega)
  · exact finish C2 hC2 (Ne.symm h32) (by omega) (by omega)

/-- Lemma 40 (iv) applied to three cycles of `D`. -/
theorem apply_snl4 (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P)
    (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A) (h4 : SNL4 U) {C1 C2 C3 : List V}
    (hC1 : C1 ∈ A) (hC2 : C2 ∈ A) (hC3 : C3 ∈ A) (h12 : C1 ≠ C2) (h13 : C1 ≠ C3)
    (h23 : C2 ≠ C3) {x : V} (hx1 : x ∈ C1) (hx2 : x ∈ C2)
    (s12 : (∃ x, x ∈ C1 ∧ x ∈ C2) → C1.length + C2.length ≤ 7)
    (s13 : (∃ x, x ∈ C1 ∧ x ∈ C3) → C1.length + C3.length ≤ 7)
    (s23 : (∃ x, x ∈ C2 ∧ x ∈ C3) → C2.length + C3.length ≤ 7)
    (hiso : (∃ a ∈ U, a ∉ C1 ∧ a ∉ C2 ∧ a ∉ C3) ∨
      ((∃ y, y ∈ C1 ∧ (y ∈ C2 ∨ y ∈ C3)) ∧ (∃ y, y ∈ C2 ∧ (y ∈ C1 ∨ y ∈ C3)) ∧
        (∃ y, y ∈ C3 ∧ (y ∈ C1 ∨ y ∈ C2)))) : GrowLoc U P 5 := by
  have hc1 := hF.isCyc C1 hC1
  have hc2 := hF.isCyc C2 hC2
  have hc3 := hF.isCyc C3 hC3
  have hS := cyc_list3 hc1 hc2 hc3
  have hn := nodup_edges3 hc1 hc2 hc3 (hF.edisj C1 hC1 C2 hC2 h12) (hF.edisj C1 hC1 C3 hC3 h13)
    (hF.edisj C2 hC2 C3 hC3 h23)
  have hsub := cycs_sub3 (hF.sub C1 hC1) (hF.sub C2 hC2) (hF.sub C3 hC3)
  refine h4 P hP hU C1 C2 C3 hc1 hc2 hc3 hn hsub (even_rest hLev hS hn hsub)
    (hF.meet2 C1 hC1 C2 hC2 h12) (hF.meet2 C1 hC1 C3 hC3 h13) (hF.meet2 C2 hC2 C3 hC3 h23)
    s12 s13 s23 ⟨x, ?_⟩ hiso
  rw [deg_cycs3 hS hn, if_pos hx1, if_pos hx2]
  split_ifs <;> omega

/-- Lemma 40 (iii) applied to three cycles of `D`. -/
theorem apply_snl3 (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P)
    (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A) (h3 : SNL3 U) {C1 C2 C3 : List V}
    (hC1 : C1 ∈ A) (hC2 : C2 ∈ A) (hC3 : C3 ∈ A) (h12 : C1 ≠ C2) (h13 : C1 ≠ C3)
    (h23 : C2 ≠ C3) (m12 : (C1.toFinset ∩ C2.toFinset).card = 1)
    (m13 : (C1.toFinset ∩ C3.toFinset).card = 1) (m23 : (C2.toFinset ∩ C3.toFinset).card = 1)
    (hfree : ∃ x ∈ U, x ∉ C1 ∧ x ∉ C2 ∧ x ∉ C3) : GrowLoc U P 4 := by
  have hc1 := hF.isCyc C1 hC1
  have hc2 := hF.isCyc C2 hC2
  have hc3 := hF.isCyc C3 hC3
  have hS := cyc_list3 hc1 hc2 hc3
  have hn := nodup_edges3 hc1 hc2 hc3 (hF.edisj C1 hC1 C2 hC2 h12) (hF.edisj C1 hC1 C3 hC3 h13)
    (hF.edisj C2 hC2 C3 hC3 h23)
  have hsub := cycs_sub3 (hF.sub C1 hC1) (hF.sub C2 hC2) (hF.sub C3 hC3)
  exact h3 P hP hU C1 C2 C3 hc1 hc2 hc3 hn hsub (even_rest hLev hS hn hsub) m12 m13 m23 hfree

/-- Two edge-disjoint triangles share at most one vertex. -/
theorem triangle_edge {c : List V} (hc : IsCycleList c) (h3 : c.length = 3) {u v : V}
    (hu : u ∈ c) (hv : v ∈ c) (huv : u ≠ v) : s(u, v) ∈ cycleEdges c := by
  match c, h3 with
  | [a, b, d], _ =>
    have he : cycleEdges [a, b, d] = [s(a, b), s(b, d), s(d, a)] := rfl
    rw [he]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv ⊢
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | simp [Sym2.eq_swap]

theorem len7_of_meet2 {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    (hcd : ∀ e ∈ cycleEdges c, e ∉ cycleEdges d) (h2 : (c.toFinset ∩ d.toFinset).card = 2) :
    7 ≤ c.length + d.length := by
  obtain ⟨u, v, huv, huvs⟩ := Finset.card_eq_two.1 h2
  have hu : u ∈ c ∧ u ∈ d := mem_inter_toFinset.1 (by rw [huvs]; simp)
  have hv : v ∈ c ∧ v ∈ d := mem_inter_toFinset.1 (by rw [huvs]; simp)
  have hc3 := hc.2
  have hd3 := hd.2
  by_contra hlt
  have e1 : c.length = 3 := by omega
  have e2 : d.length = 3 := by omega
  exact hcd _ (triangle_edge hc e1 hu.1 hv.1 huv) (triangle_edge hd e2 hu.2 hv.2 huv)

/-! ## Lemma 41, `m = 4` (V Case 2) -/

theorem nl4 (hU10 : 10 ≤ U.card) (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A)
    (hcard : U.card + 4 ≤ (leave (completeEdges V) P).card) (h3 : SNL3 U) : GrowLoc U P 4 := by
  classical
  by_cases hpair2 : ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ (c.toFinset ∩ d.toFinset).card = 2
  · obtain ⟨c, hc, d, hd, hcd, h2⟩ := hpair2
    exact grow_pair2 hU10 hP hU hLev hF (by norm_num) (by norm_num) hc hd hcd h2
      (len7_of_meet2 (hF.isCyc c hc) (hF.isCyc d hd) (hF.edisj c hc d hd hcd) h2) (by norm_num)
  push_neg at hpair2
  have hle1 : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (c.toFinset ∩ d.toFinset).card ≤ 1 := by
    intro c hc d hd hcd
    have := hF.meet2 c hc d hd hcd
    have := hpair2 c hc d hd hcd
    omega
  have hone : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (∃ x, x ∈ c ∧ x ∈ d) →
      (c.toFinset ∩ d.toFinset).card = 1 := by
    intro c hc d hd hcd ⟨x, h1, h2⟩
    have := hle1 c hc d hd hcd
    have := inter_pos h1 h2
    omega
  -- a pair of intersecting cycles with `|E(C₁ ∪ C₂)|` least
  have hQ : ∃ s, ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ (∃ x, x ∈ c ∧ x ∈ d) ∧ c.length + d.length = s := by
    obtain ⟨c, hc, d, hd, hcd, hx⟩ := hF.exists_meet (by omega)
    exact ⟨_, c, hc, d, hd, hcd, hx, rfl⟩
  obtain ⟨C1, hC1, C2, hC2, h12, ⟨w, hw1, hw2⟩, hs⟩ := Nat.find_spec hQ
  have hmin : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (∃ x, x ∈ c ∧ x ∈ d) →
      C1.length + C2.length ≤ c.length + d.length := by
    intro c hc d hd hcd hx
    rw [hs]
    exact Nat.find_min' hQ ⟨c, hc, d, hd, hcd, hx, rfl⟩
  have m12 := hone C1 hC1 C2 hC2 h12 ⟨w, hw1, hw2⟩
  have l1 := (hF.isCyc C1 hC1).2
  have l2 := (hF.isCyc C2 hC2).2
  -- a cycle disjoint from `C₁ ∪ C₂`: Lemma 40 (i), two components
  by_cases hdisj : ∃ C ∈ A, C ≠ C1 ∧ C ≠ C2 ∧ (∀ x ∈ C, x ∉ C1) ∧ (∀ x ∈ C, x ∉ C2)
  · obtain ⟨C, hC, hC1', hC2', hd1, hd2⟩ := hdisj
    have l3 := (hF.isCyc C hC).2
    exact grow_two_plus_one hP hU hLev hF (by norm_num) hC1 hC2 hC h12 (Ne.symm hC1')
      (Ne.symm hC2') m12 hd1 hd2 (by omega)
  push_neg at hdisj
  -- a cycle meeting exactly one of `C₁`, `C₂`: Lemma 40 (ii), a chain of three cycles
  by_cases hex1 : ∃ C ∈ A, C ≠ C1 ∧ C ≠ C2 ∧ (∃ x, x ∈ C ∧ x ∈ C1) ∧ (∀ x ∈ C, x ∉ C2)
  · obtain ⟨C, hC, hC1', hC2', ⟨y, hy, hy1⟩, hd2⟩ := hex1
    have l3 := (hF.isCyc C hC).2
    exact grow_chain3 hU10 hP hU hLev hF (by norm_num) (by norm_num) hC2 hC1 hC (Ne.symm h12)
      (Ne.symm hC2') (Ne.symm hC1') (by rw [Finset.inter_comm]; exact m12)
      (hone C1 hC1 C hC (Ne.symm hC1') ⟨y, hy1, hy⟩) hd2 (by omega) (by norm_num)
  by_cases hex2 : ∃ C ∈ A, C ≠ C1 ∧ C ≠ C2 ∧ (∃ x, x ∈ C ∧ x ∈ C2) ∧ (∀ x ∈ C, x ∉ C1)
  · obtain ⟨C, hC, hC1', hC2', ⟨y, hy, hy2⟩, hd1⟩ := hex2
    have l3 := (hF.isCyc C hC).2
    exact grow_chain3 hU10 hP hU hLev hF (by norm_num) (by norm_num) hC1 hC2 hC h12
      (Ne.symm hC1') (Ne.symm hC2') m12
      (hone C2 hC2 C hC (Ne.symm hC2') ⟨y, hy2, hy⟩) hd1 (by omega) (by norm_num)
  -- every other cycle meets both `C₁` and `C₂`
  have hboth : ∀ C ∈ A, C ≠ C1 → C ≠ C2 → (∃ x, x ∈ C ∧ x ∈ C1) ∧ (∃ x, x ∈ C ∧ x ∈ C2) := by
    intro C hC h1 h2
    by_cases a1 : ∃ x, x ∈ C ∧ x ∈ C1
    · refine ⟨a1, ?_⟩
      by_contra a2
      push_neg at a2
      exact hex1 ⟨C, hC, h1, h2, a1, a2⟩
    · push_neg at a1
      obtain ⟨y, hy, hy2⟩ := hdisj C hC h1 h2 a1
      exact absurd ⟨C, hC, h1, h2, ⟨y, hy, hy2⟩, a1⟩ hex2
  have hu := hF.union2 hC1 hC2
  have hule := hF.union2_le hC1 hC2
  -- a shortest other cycle `C₃`
  have hR : ∃ s, ∃ C ∈ A, C ≠ C1 ∧ C ≠ C2 ∧ C.length = s := by
    obtain ⟨C, hC, hCT⟩ := hF.exists_other {C1, C2} (by
      rw [Finset.sum_pair h12]
      omega)
    exact ⟨_, C, hC, fun h => hCT (by simp [h]), fun h => hCT (by simp [h]), rfl⟩
  obtain ⟨C3, hC3, h31, h32, hs3⟩ := Nat.find_spec hR
  have hmin3 : ∀ C ∈ A, C ≠ C1 → C ≠ C2 → C3.length ≤ C.length := by
    intro C hC h1 h2
    rw [hs3]
    exact Nat.find_min' hR ⟨C, hC, h1, h2, rfl⟩
  obtain ⟨⟨y1, hy1, hy1'⟩, ⟨y2, hy2, hy2'⟩⟩ := hboth C3 hC3 h31 h32
  have m13 := hone C1 hC1 C3 hC3 (Ne.symm h31) ⟨y1, hy1', hy1⟩
  have m23 := hone C2 hC2 C3 hC3 (Ne.symm h32) ⟨y2, hy2', hy2⟩
  have hl13 := hmin C2 hC2 C3 hC3 (Ne.symm h32) ⟨y2, hy2', hy2⟩
  have hl23 := hmin C1 hC1 C3 hC3 (Ne.symm h31) ⟨y1, hy1', hy1⟩
  by_cases hfree : ∃ x ∈ U, x ∉ C1 ∧ x ∉ C2 ∧ x ∉ C3
  · exact apply_snl3 hP hU hLev hF h3 hC1 hC2 hC3 h12 (Ne.symm h31) (Ne.symm h32) m12 m13 m23
      hfree
  push_neg at hfree
  -- `V(C₁ ∪ C₂ ∪ C₃) = U`: a fourth cycle is a triangle, so all three are triangles
  have hUsub : U ⊆ C1.toFinset ∪ C2.toFinset ∪ C3.toFinset := by
    intro x hx
    by_cases a1 : x ∈ C1
    · simp [a1]
    by_cases a2 : x ∈ C2
    · simp [a2]
    simp [hfree x hx a1 a2]
  have hb := card_union3_ge C1.toFinset C2.toFinset C3.toFinset
  rw [hF.card_toFinset hC1, hF.card_toFinset hC2, hF.card_toFinset hC3, m12, m13, m23] at hb
  have hun : (C1.toFinset ∪ C2.toFinset ∪ C3.toFinset).card ≤ U.card :=
    Finset.card_le_card (Finset.union_subset (Finset.union_subset (hF.toFinset_sub hC1)
      (hF.toFinset_sub hC2)) (hF.toFinset_sub hC3))
  have hUc := Finset.card_le_card hUsub
  obtain ⟨C4, hC4, hC4T⟩ := hF.exists_other {C1, C2, C3} (by
    rw [Finset.sum_insert (by simp [h12, Ne.symm h31]), Finset.sum_pair (Ne.symm h32)]
    omega)
  have h41 : C4 ≠ C1 := fun h => hC4T (by simp [h])
  have h42 : C4 ≠ C2 := fun h => hC4T (by simp [h])
  have h43 : C4 ≠ C3 := fun h => hC4T (by simp [h])
  have hsub4 : C4.toFinset ⊆ (C4.toFinset ∩ C1.toFinset) ∪ (C4.toFinset ∩ C2.toFinset) ∪
      (C4.toFinset ∩ C3.toFinset) := by
    intro y hy
    have := hUsub (hF.toFinset_sub hC4 hy)
    simp only [Finset.mem_union, Finset.mem_inter] at this ⊢
    tauto
  have hc4 := (Finset.card_le_card hsub4).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [hF.card_toFinset hC4] at hc4
  have k1 := hle1 C4 hC4 C1 hC1 h41
  have k2 := hle1 C4 hC4 C2 hC2 h42
  have k3 := hle1 C4 hC4 C3 hC3 h43
  have l4 := (hF.isCyc C4 hC4).2
  have l3 := (hF.isCyc C3 hC3).2
  have hm4 := hmin3 C4 hC4 h41 h42
  have q1 : C1.length ≤ C3.length := by omega
  have q2 : C2.length ≤ C3.length := by omega
  have a1 := Finset.card_union_le (C1.toFinset ∪ C2.toFinset) C3.toFinset
  have a2 := Finset.card_union_le C1.toFinset C2.toFinset
  have c1 := hF.card_toFinset hC1
  have c2 := hF.card_toFinset hC2
  have c3 := hF.card_toFinset hC3
  omega

/-! ## Lemma 41, `m = 5` (V Case 3) -/

theorem nl5 (hU10 : 10 ≤ U.card) (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hF : Fam U (leave (completeEdges V) P) A)
    (hcard : U.card + 5 ≤ (leave (completeEdges V) P).card) (h4 : SNL4 U) : GrowLoc U P 5 := by
  by_cases h5 : ∃ c ∈ A, c.length = 5
  · obtain ⟨c, hc, hl⟩ := h5
    have := grow_of_cycle U hP hU (hF.isCyc c hc) (hF.sub c hc) (hF.inU c hc)
    rwa [hl] at this
  -- an intersecting pair whose lengths add to at least 8 gives (i) or (ii)
  have key : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (∃ x, x ∈ c ∧ x ∈ d) → 8 ≤ c.length + d.length →
      GrowLoc U P 5 := by
    intro c hc d hd hcd ⟨x, hx1, hx2⟩ h8
    have hle2 := hF.meet2 c hc d hd hcd
    have hpos := inter_pos hx1 hx2
    rcases (by omega : (c.toFinset ∩ d.toFinset).card = 1 ∨
        (c.toFinset ∩ d.toFinset).card = 2) with h1 | h2
    · exact grow_pair1 hP hU hLev hF (by norm_num) (by norm_num) hc hd hcd h1 h8
    · exact grow_pair2 hU10 hP hU hLev hF (by norm_num) (by norm_num) hc hd hcd h2 h8
        (by norm_num)
  obtain ⟨C1, hC1, C2, hC2, h12, x, hx1, hx2⟩ := hF.exists_meet (by omega)
  have hu := hF.union2 hC1 hC2
  have hule := hF.union2_le hC1 hC2
  have hle2 := hF.meet2 C1 hC1 C2 hC2 h12
  -- a third cycle meeting `C₁ ∪ C₂` if there is one; otherwise some vertex of `U` is free
  have hex3 : ∃ C3 ∈ A, C3 ≠ C1 ∧ C3 ≠ C2 ∧ ((∃ a ∈ U, a ∉ C1 ∧ a ∉ C2 ∧ a ∉ C3) ∨
      ((∃ y, y ∈ C3 ∧ y ∈ C1) ∨ (∃ y, y ∈ C3 ∧ y ∈ C2))) := by
    by_cases hm : ∃ C ∈ A, C ≠ C1 ∧ C ≠ C2 ∧ ((∃ y, y ∈ C ∧ y ∈ C1) ∨ (∃ y, y ∈ C ∧ y ∈ C2))
    · obtain ⟨C, hC, h1, h2, h⟩ := hm
      exact ⟨C, hC, h1, h2, Or.inr h⟩
    have hm' : ∀ C ∈ A, C ≠ C1 → C ≠ C2 → ∀ y ∈ C, y ∉ C1 ∧ y ∉ C2 := by
      intro C hC h1 h2 y hy
      exact ⟨fun h => hm ⟨C, hC, h1, h2, Or.inl ⟨y, hy, h⟩⟩,
        fun h => hm ⟨C, hC, h1, h2, Or.inr ⟨y, hy, h⟩⟩⟩
    obtain ⟨C3, hC3, hC3T⟩ := hF.exists_other {C1, C2} (by
      rw [Finset.sum_pair h12]
      omega)
    have h31 : C3 ≠ C1 := fun h => hC3T (by simp [h])
    have h32 : C3 ≠ C2 := fun h => hC3T (by simp [h])
    refine ⟨C3, hC3, h31, h32, Or.inl ?_⟩
    by_contra hno
    push_neg at hno
    have hd3 := hm' C3 hC3 h31 h32
    have hdisj : Disjoint (C1.toFinset ∪ C2.toFinset) C3.toFinset := by
      rw [Finset.disjoint_left]
      intro y hy hy3
      have := hd3 y (List.mem_toFinset.1 hy3)
      simp only [Finset.mem_union, List.mem_toFinset] at hy
      tauto
    have hU3 : (C1.toFinset ∪ C2.toFinset ∪ C3.toFinset).card ≤ U.card :=
      Finset.card_le_card (Finset.union_subset (Finset.union_subset (hF.toFinset_sub hC1)
        (hF.toFinset_sub hC2)) (hF.toFinset_sub hC3))
    have hc := Finset.card_union_add_card_inter (C1.toFinset ∪ C2.toFinset) C3.toFinset
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty,
      hF.card_toFinset hC3] at hc
    obtain ⟨C4, hC4, hC4T⟩ := hF.exists_other {C1, C2, C3} (by
      rw [Finset.sum_insert (by simp [h12, Ne.symm h31]), Finset.sum_pair (Ne.symm h32)]
      omega)
    have h41 : C4 ≠ C1 := fun h => hC4T (by simp [h])
    have h42 : C4 ≠ C2 := fun h => hC4T (by simp [h])
    have h43 : C4 ≠ C3 := fun h => hC4T (by simp [h])
    have hd4 := hm' C4 hC4 h41 h42
    have hsub4 : C4.toFinset ⊆ C4.toFinset ∩ C3.toFinset := by
      intro y hy
      have hy' := List.mem_toFinset.1 hy
      exact Finset.mem_inter.2 ⟨hy, List.mem_toFinset.2
        (hno y (hF.inU C4 hC4 y hy') (hd4 y hy').1 (hd4 y hy').2)⟩
    have := Finset.card_le_card hsub4
    rw [hF.card_toFinset hC4] at this
    have := hF.meet2 C4 hC4 C3 hC3 h43
    have := (hF.isCyc C4 hC4).2
    omega
  obtain ⟨C3, hC3, h31, h32, hiso3⟩ := hex3
  have hiso : (∃ a ∈ U, a ∉ C1 ∧ a ∉ C2 ∧ a ∉ C3) ∨
      ((∃ y, y ∈ C1 ∧ (y ∈ C2 ∨ y ∈ C3)) ∧ (∃ y, y ∈ C2 ∧ (y ∈ C1 ∨ y ∈ C3)) ∧
        (∃ y, y ∈ C3 ∧ (y ∈ C1 ∨ y ∈ C2))) := by
    rcases hiso3 with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨x, hx1, Or.inl hx2⟩, ⟨x, hx2, Or.inl hx1⟩, ?_⟩
      rcases h with ⟨y, hy, hy1⟩ | ⟨y, hy, hy2⟩
      · exact ⟨y, hy, Or.inl hy1⟩
      · exact ⟨y, hy, Or.inr hy2⟩
  have hp : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → (∃ x, x ∈ c ∧ x ∈ d) → c.length + d.length ≤ 7 ∨
      GrowLoc U P 5 := by
    intro c hc d hd hcd hx
    by_cases h8 : 8 ≤ c.length + d.length
    · exact Or.inr (key c hc d hd hcd hx h8)
    · exact Or.inl (by omega)
  have fin := fun s12 s13 s23 => apply_snl4 hP hU hLev hF h4 hC1 hC2 hC3 h12 (Ne.symm h31)
    (Ne.symm h32) hx1 hx2 s12 s13 s23 hiso
  rcases hp C1 hC1 C2 hC2 h12 ⟨x, hx1, hx2⟩ with s12 | g
  swap
  · exact g
  by_cases i13 : ∃ y, y ∈ C1 ∧ y ∈ C3
  · rcases hp C1 hC1 C3 hC3 (Ne.symm h31) i13 with s13 | g
    swap
    · exact g
    by_cases i23 : ∃ y, y ∈ C2 ∧ y ∈ C3
    · rcases hp C2 hC2 C3 hC3 (Ne.symm h32) i23 with s23 | g
      swap
      · exact g
      exact fin (fun _ => s12) (fun _ => s13) (fun _ => s23)
    · exact fin (fun _ => s12) (fun _ => s13) (fun h => absurd h i23)
  · by_cases i23 : ∃ y, y ∈ C2 ∧ y ∈ C3
    · rcases hp C2 hC2 C3 hC3 (Ne.symm h32) i23 with s23 | g
      swap
      · exact g
      exact fin (fun _ => s12) (fun h => absurd h i13) (fun _ => s23)
    · exact fin (fun _ => s12) (fun h => absurd h i13) (fun h => absurd h i23)

/-! ## Lemma 41 -/

/-- **V Lemma 41** (`n` odd), with Lemma 40 (iii) and (iv) as hypotheses for `m = 4`, `m = 5`.
`|U| ≥ 10`, `m ∈ {3, 4, 5}`, `P` an `(M)`-packing of `K_V` whose leave `L` is even (automatic for
`|V|` odd, `leave_even`), lies in `U`, and has `|E(L)| ≥ |U| + m`. Then there is an
`(M, m)`-packing of `K_V` equivalent to `P` on `V \ U` whose leave lies in `U`. -/
theorem lemma41_of (U : Finset V) (hU10 : 10 ≤ U.card) {P : List (List V)}
    (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P)
    (hLev : ∀ v, Even (deg (leave (completeEdges V) P) v)) {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5)
    (hcard : U.card + m ≤ (leave (completeEdges V) P).card) (h3 : m = 4 → SNL3 U)
    (h4 : m = 5 → SNL4 U) : GrowLoc U P m := by
  obtain ⟨A, hAc, hAn, hAL, hpair⟩ := egd_list (noLoop_leave P) hLev
  have hF := fam_of_egd U hU hAc hAn hAL hpair
  rcases hm with rfl | rfl | rfl
  · exact nl3 hU10 hP hU hLev hF hcard
  · exact nl4 hU10 hP hU hLev hF hcard (h3 rfl)
  · exact nl5 hU10 hP hU hLev hF hcard (h4 rfl)

end NL

end Alspach
