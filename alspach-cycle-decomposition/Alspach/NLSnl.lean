module

public import Alspach.NLMain
public import Alspach.AsymEquitFull

@[expose] public section

/-!
# V Lemma 40 (iii) and (iv), and V Lemma 41 for `m = 4, 5`, `n` odd

Bryant–Horsley–Pettersson (V), Lemma 40 (p. 20), cases (iii) and (iv), in the form V Lemma 41
calls them (`SNL3 U`, `SNL4 U`, NLMain.lean). Proof as V's, with V Lemma 25 = Asym 2.15
(`EF.asym_2_15_full`), V Lemma 26 = Asym 2.14 (`OD4.asym_2_14_local`), V Lemma 27 = Asym 2.11
(`asym_2_11_local`).

* `snl3` (Case 3): `G = B₁ ∪ B₂ ∪ B₃`, pairwise meeting in one vertex. One common vertex `b`
  (degree 6): switch `(a, b)` with `a` a neighbour of `b` (2.15 (i) keeps one component). Three
  meeting points: switch `(x, b)` with `x ∈ U` isolated and `b` a meeting point (2.15 (ii);
  `b` is not a cut-vertex, `notCut3`). Then Lemma 27 with `(4, e - 4)`.
* `snl4` (Case 4): if some `Bᵢ` meets neither other (V's 4a), `G` has two components; with one
  meeting point Lemma 26 applies at once, with two meeting points one switch `(a, p)` with the
  free vertex `a ∈ U` (2.15 (ii)) first. Otherwise `G` is connected (V's 4b) with `9 ≤ e ≤ 11`:
  switch `(a, b)` with `a ∈ U` isolated and `deg b ≥ 4` until exactly one vertex has degree 4
  (`loopA`, measure `exc`); each switch adds at most one component (2.15 (iii)), and at the end
  `e ≤ 11` leaves at most two (`ncomp_le_two`); then Lemma 26 with `(5, e - 5)`.
* `lemma41` : V Lemma 41 (`n` odd, `|U| ≥ 10`, `m ∈ {3, 4, 5}`), unconditional.
-/

namespace Alspach

namespace NL

open Finset

variable {V : Type*} [DecidableEq V]

/-! ## Cuts at a vertex -/

theorem diag_of_all {e : Sym2 V} {v : V} (h : ∀ a ∈ e, a = v) : e.IsDiag := by
  induction e using Sym2.ind with
  | h a b => rw [Sym2.mk_isDiag_iff, h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)]

/-- A cycle lies on one side of a split of the edges that shares only `v`. -/
theorem cyc_one_side {c : List V} (hc : IsCycleList c) {K M : Finset (Sym2 V)} {v : V}
    (hcov : cyc c ⊆ K ∪ M) (hs : ∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∈ f → a = v) :
    cyc c ⊆ K ∨ cyc c ⊆ M := by
  have hnl : NoLoop (cyc c) := fun e he => not_isDiag_of_mem_cycleEdges hc (mem_cyc.1 he)
  have hall : ∀ e ∈ cyc c, ∀ a ∈ e, a ∈ c :=
    fun e he a ha => mem_of_mem_cycleEdges (mem_cyc.1 he) ha
  have hu : cyc c ∩ K ∪ cyc c ∩ M = cyc c := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.2 hcov
  rcases EF.notCut_of_cycle hnl hc (Finset.Subset.refl _) hall v (cyc c ∩ K) (cyc c ∩ M) hu
    (fun e he f hf a hae haf => hs e (Finset.mem_inter.1 he).2 f (Finset.mem_inter.1 hf).2 a
      hae haf) with h | h
  · have hcov' : cyc c ⊆ cyc c ∩ K ∪ M := fun e he => by
      rcases Finset.mem_union.1 (hcov he) with h' | h'
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨he, h'⟩)
      · exact Finset.mem_union_right _ h'
    rcases (oneComp_cyc hc).subset_or hcov' (fun e he f hf a hae haf => by
        have := hs e (Finset.mem_inter.1 he).2 f hf a hae haf
        subst this
        exact h e he hae) with h1 | h1
    · exact Or.inl fun e he => (Finset.mem_inter.1 (h1 he)).2
    · exact Or.inr h1
  · have hcov' : cyc c ⊆ K ∪ cyc c ∩ M := fun e he => by
      rcases Finset.mem_union.1 (hcov he) with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨he, h'⟩)
    rcases (oneComp_cyc hc).subset_or hcov' (fun e he f hf a hae haf => by
        have := hs e he f (Finset.mem_inter.1 hf).2 a hae haf
        subst this
        exact h f hf haf) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun e he => (Finset.mem_inter.1 (h1 he)).2

theorem link_side {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    {K M : Finset (Sym2 V)} {v z : V} (hs : ∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∈ f → a = v)
    (hzv : z ≠ v) (hzc : z ∈ c) (hzd : z ∈ d) (hcK : cyc c ⊆ K) (hdM : cyc d ⊆ M) : False := by
  obtain ⟨e, he, hze⟩ := exists_edge_of_mem hc hzc
  obtain ⟨f, hf, hzf⟩ := exists_edge_of_mem hd hzd
  exact hzv (hs e (hcK he) f (hdM hf) z hze hzf)

/-- Three cycles, `v` on `B₁` and `B₂` only, `B₁` and `B₂` linked away from `v` (directly, or
both through `B₃`): `v` is not a cut-vertex of `B₁ ∪ B₂ ∪ B₃`. -/
theorem notCut3 {B₁ B₂ B₃ : List V} (h1 : IsCycleList B₁) (h2 : IsCycleList B₂)
    (h3 : IsCycleList B₃) {v : V} (hv3 : v ∉ B₃)
    (hlink : (∃ z, z ≠ v ∧ z ∈ B₁ ∧ z ∈ B₂) ∨
      ((∃ z, z ≠ v ∧ z ∈ B₁ ∧ z ∈ B₃) ∧ (∃ z, z ≠ v ∧ z ∈ B₂ ∧ z ∈ B₃))) :
    EF.NotCut (cyc B₁ ∪ cyc B₂ ∪ cyc B₃) v := by
  intro K M hKM hs
  have hin : ∀ c, cyc c ⊆ cyc B₁ ∪ cyc B₂ ∪ cyc B₃ → cyc c ⊆ K ∪ M := fun c h => by
    rw [hKM]
    exact h
  have s1 := cyc_one_side h1 (hin _ fun e he => by simp [he]) hs
  have s2 := cyc_one_side h2 (hin _ fun e he => by simp [he]) hs
  have s3 := cyc_one_side h3 (hin _ fun e he => by simp [he]) hs
  have same : (cyc B₁ ⊆ K ∧ cyc B₂ ⊆ K) ∨ (cyc B₁ ⊆ M ∧ cyc B₂ ⊆ M) := by
    rcases hlink with ⟨z, hzv, hz1, hz2⟩ | ⟨⟨z, hzv, hz1, hz3⟩, ⟨z', hzv', hz2, hz3'⟩⟩
    · rcases s1 with a | a <;> rcases s2 with b | b
      · exact Or.inl ⟨a, b⟩
      · exact (link_side h1 h2 hs hzv hz1 hz2 a b).elim
      · exact (link_side h2 h1 hs hzv hz2 hz1 b a).elim
      · exact Or.inr ⟨a, b⟩
    · rcases s1 with a | a <;> rcases s2 with b | b <;> rcases s3 with c | c <;>
        first
        | exact Or.inl ⟨a, b⟩
        | exact Or.inr ⟨a, b⟩
        | exact (link_side h1 h3 hs hzv hz1 hz3 a c).elim
        | exact (link_side h3 h1 hs hzv hz3 hz1 c a).elim
        | exact (link_side h2 h3 hs hzv' hz2 hz3' b c).elim
        | exact (link_side h3 h2 hs hzv' hz3' hz2 c b).elim
  have hG : ∀ e, e ∈ K ∨ e ∈ M → e ∈ cyc B₁ ∪ cyc B₂ ∪ cyc B₃ := fun e he => by
    rw [← hKM]
    exact Finset.mem_union.2 he
  have hloop : ∀ e, e ∈ cyc B₁ ∨ e ∈ cyc B₂ → ¬ e.IsDiag := by
    rintro e (he | he)
    · exact not_isDiag_of_mem_cycleEdges h1 (mem_cyc.1 he)
    · exact not_isDiag_of_mem_cycleEdges h2 (mem_cyc.1 he)
  rcases same with ⟨a, b⟩ | ⟨a, b⟩
  · right
    intro e he hve
    rcases Finset.mem_union.1 (hG e (Or.inr he)) with h12 | h3'
    · have h12' := Finset.mem_union.1 h12
      have heK : e ∈ K := by
        rcases h12' with x | x
        · exact a x
        · exact b x
      exact hloop e h12' (diag_of_all fun x hx => hs e heK e he x hx hx)
    · exact hv3 (mem_of_mem_cycleEdges (mem_cyc.1 h3') hve)
  · left
    intro e he hve
    rcases Finset.mem_union.1 (hG e (Or.inl he)) with h12 | h3'
    · have h12' := Finset.mem_union.1 h12
      have heM : e ∈ M := by
        rcases h12' with x | x
        · exact a x
        · exact b x
      exact hloop e h12' (diag_of_all fun x hx => hs e he e heM x hx hx)
    · exact hv3 (mem_of_mem_cycleEdges (mem_cyc.1 h3') hve)

/-! ## Small facts -/

theorem inter_mem {X Y : List V} {s : Finset V} (h : X.toFinset ∩ Y.toFinset = s) {x : V} :
    (x ∈ X ∧ x ∈ Y) ↔ x ∈ s := by
  rw [← h, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]

theorem oc_pair {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d) {x : V} (hxc : x ∈ c)
    (hxd : x ∈ d) : OneComp (cyc c ∪ cyc d) :=
  oneComp_union (oneComp_cyc hc) (oneComp_cyc hd) (exists_edge_of_mem hc hxc)
    (exists_edge_of_mem hd hxd)

theorem oneComp_of_ncomp_one {L : Finset (Sym2 V)} (h : NComp L 1) : OneComp L := by
  obtain ⟨Ps, hl, h1, -, hL⟩ := h
  rcases Ps with _ | ⟨P, _ | ⟨Q, Ps⟩⟩
  · simp at hl
  · have : L = P := by simpa using hL
    subst this
    exact h1 _ (by simp)
  · simp at hl

theorem three_mul_le_sum : ∀ (B : List (List V)), (∀ c ∈ B, IsCycleList c) →
    3 * B.length ≤ (B.map List.length).sum
  | [], _ => by simp
  | c :: B, h => by
    have h1 := (h c (by simp)).2
    have h2 := three_mul_le_sum B (fun d hd => h d (by simp [hd]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem grow_of_decLoc [Fintype V] (U : Finset V) {P A : List (List V)} {m e : ℕ}
    (hA : ∀ c ∈ A, ∀ x ∈ c, x ∈ U) (h : DecLoc (↑U : Set V) (P ++ A) m e) : GrowLoc U P m := by
  obtain ⟨Q, D₁, D₂, h1, h2, h3, -, h5, h6, h7⟩ := h
  exact grow_of_dec U hA h1 h2 h3 (fun x hx => Finset.mem_coe.1 (h5 x hx))
    (fun x hx => Finset.mem_coe.1 (h6 x hx)) h7

/-! ## The excess `∑ (deg / 2 - 1)` -/

section Exc

variable [Fintype V]

/-- How far `L` is from `Δ ≤ 2`: `∑ₓ (deg x / 2 - 1)`. -/
def exc (L : Finset (Sym2 V)) : ℕ := ∑ x, (deg L x / 2 - 1)

theorem le_exc (L : Finset (Sym2 V)) (x : V) : deg L x / 2 - 1 ≤ exc L :=
  Finset.single_le_sum (f := fun x => deg L x / 2 - 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)

theorem exists_deg4 {L : Finset (Sym2 V)} (h : 1 ≤ exc L) : ∃ v, 4 ≤ deg L v := by
  by_contra hc
  push_neg at hc
  have : exc L = 0 := Finset.sum_eq_zero fun x _ => by
    have := hc x
    omega
  omega

theorem exc_one {L : Finset (Sym2 V)} (hev : ∀ v, Even (deg L v)) (h : exc L = 1) :
    ∃ w, deg L w = 4 ∧ ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2 := by
  obtain ⟨w, hw⟩ := exists_deg4 (L := L) (by omega)
  have hsplit := Finset.add_sum_erase Finset.univ (fun x => deg L x / 2 - 1) (Finset.mem_univ w)
  have hsum : ∑ x, (deg L x / 2 - 1) = 1 := h
  rw [hsum] at hsplit
  have hw1 : deg L w / 2 - 1 = 1 := by omega
  have hrest : ∑ x ∈ Finset.univ.erase w, (deg L x / 2 - 1) = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hrest
  refine ⟨w, ?_, fun v hv => ?_⟩
  · obtain ⟨r, hr⟩ := hev w
    omega
  · have := hrest v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
    obtain ⟨r, hr⟩ := hev v
    omega

theorem exc_step {L L' : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (hu0 : deg L u = 0)
    (hu : deg L' u = deg L u + 2) (hv4 : 4 ≤ deg L v) (hv : deg L' v + 2 = deg L v)
    (ho : ∀ x, x ≠ u → x ≠ v → deg L' x = deg L x) : exc L' + 1 = exc L := by
  have key : ∀ x ∈ (Finset.univ : Finset V),
      (deg L' x / 2 - 1) + (if x = v then 1 else 0) = deg L x / 2 - 1 := by
    intro x _
    by_cases hxv : x = v
    · rw [if_pos hxv, hxv]
      omega
    · rw [if_neg hxv]
      by_cases hxu : x = u
      · rw [hxu]
        omega
      · rw [ho x hxu hxv]
        omega
  have h := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ, if_true] at h
  exact h

/-- V's "a suitable choice for `a` will exist each time since `e ≤ 11` and `|U| ≥ 10`". -/
theorem exists_iso_U (U : Finset V) {L : Finset (Sym2 V)} (hL : NoLoop L)
    (hLU : ∀ e ∈ L, ∀ x ∈ e, x ∈ U) (hev : ∀ v, Even (deg L v)) (h2 : 2 ≤ exc L)
    (hcard : L.card ≤ U.card + 1) : ∃ a ∈ U, deg L a = 0 := by
  by_contra hno
  push_neg at hno
  have hout : ∀ x, x ∉ U → deg L x = 0 := fun x hx => by
    by_contra h0
    obtain ⟨e, he, hxe⟩ := deg_pos_iff.1 (Nat.pos_of_ne_zero h0)
    exact hx (hLU e he x hxe)
  have hsum : ∑ x ∈ U, deg L x = 2 * L.card := by
    rw [← sum_deg L hL]
    refine Finset.sum_subset (Finset.subset_univ U) ?_
    intro x _ hx
    exact hout x hx
  have hexc : ∑ x ∈ U, (deg L x / 2 - 1) = exc L := by
    unfold exc
    refine Finset.sum_subset (Finset.subset_univ U) ?_
    intro x _ hx
    rw [hout x hx]
    simp
  have hpt : ∀ x ∈ U, 2 + 2 * (deg L x / 2 - 1) = deg L x := by
    intro x hx
    have := hno x hx
    obtain ⟨r, hr⟩ := hev x
    omega
  have h3 : ∑ x ∈ U, (2 + 2 * (deg L x / 2 - 1)) = 2 * U.card + 2 * exc L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hexc]
    ring
  rw [Finset.sum_congr rfl hpt, hsum] at h3
  omega

/-- With exactly one vertex of degree 4 and `|E| ≤ 11`, there are at most two non-trivial
components (a 2-chain has at least 6 edges, a cycle at least 3). -/
theorem ncomp_le_two {L : Finset (Sym2 V)} (hL : NoLoop L) {w : V} (hw : deg L w = 4)
    (h02 : ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2) {k : ℕ} (hk : NComp L k)
    (h11 : L.card ≤ 11) : k ≤ 2 := by
  obtain ⟨x, y, B, hnd, hch, hBc, hvd, hoff, hLe, hBk⟩ := classify_one_deg4_ncomp hL hw h02 hk
  have hoff' : ∀ c ∈ B, ∀ a ∈ c, ∀ D ∈ chain2 x w y, a ∉ D := by
    intro c hc a ha D hD haD
    apply hoff c hc a ha
    simp only [chain2, List.mem_cons, List.not_mem_nil, or_false] at hD
    simp only [List.mem_append, List.mem_cons]
    rcases hD with rfl | rfl
    · simp only [List.mem_append, List.mem_singleton] at haD; tauto
    · simp only [List.mem_cons] at haD; tauto
  have hS0 : OD4.Shape L (chain2 x w y) [w] B := ⟨hch, hBc, hvd, hoff', hLe⟩
  have hcL := OD4.card_shape hS0
  simp only [chain2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hcL
  have hx2 : 2 ≤ x.length := by
    have := (hch.isCycle (x ++ [w]) (by simp [chain2])).2
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hy2 : 2 ≤ y.length := by
    have := (hch.isCycle (w :: y) (by simp [chain2])).2
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hB3 := three_mul_le_sum B hBc
  omega

end Exc

/-! ## The switch (V Lemma 25 = Asym 2.15), inside `U` -/

section Steps

variable [Fintype V]

theorem memU_of_deg (U : Finset V) {P : List (List V)} (hU : LeaveIn (↑U : Set V) P) {x : V}
    (h : 0 < deg (leave (completeEdges V) P) x) : x ∈ U := by
  obtain ⟨e, he, hxe⟩ := deg_pos_iff.1 h
  exact Finset.mem_coe.1 (hU e he x hxe)

/-- One switch `(u, v)` of V Lemma 25 with `u, v ∈ U`: the new packing has its leave in `U`, the
same leave size, and a decomposition from it gives one from `P` (equivalent off `U`). -/
theorem switch_step (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hdeg : deg (leave (completeEdges V) P) u + 2 ≤ deg (leave (completeEdges V) P) v) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧ LeaveIn (↑U : Set V) P' ∧
      (∀ m₁ m₂, DecLoc (↑U : Set V) P' m₁ m₂ → DecLoc (↑U : Set V) P m₁ m₂) ∧
      (leave (completeEdges V) P').card = (leave (completeEdges V) P).card ∧
      deg (leave (completeEdges V) P') u = deg (leave (completeEdges V) P) u + 2 ∧
      deg (leave (completeEdges V) P') v + 2 = deg (leave (completeEdges V) P) v ∧
      (∀ x, x ≠ u → x ≠ v →
        deg (leave (completeEdges V) P') x = deg (leave (completeEdges V) P) x) ∧
      (s(u, v) ∈ leave (completeEdges V) P → ∀ k, NComp (leave (completeEdges V) P) k →
        NComp (leave (completeEdges V) P') k) ∧
      (deg (leave (completeEdges V) P) u = 0 → EF.NotCut (leave (completeEdges V) P) v →
        ∀ k, NComp (leave (completeEdges V) P) k → NComp (leave (completeEdges V) P') k) ∧
      (deg (leave (completeEdges V) P) u = 0 → ∀ k, NComp (leave (completeEdges V) P) k →
        NComp (leave (completeEdges V) P') k ∨ NComp (leave (completeEdges V) P') (k + 1)) := by
  obtain ⟨P', y, z, hP', hlen, heq, -, -, -, -, -, hvy, hvz, -, -, hL', hd1, hd2, hd3, hi, hii,
    hiii⟩ := EF.asym_2_15_full hP hdeg
  have hyU : y ∈ U := Finset.mem_coe.1 (hU _ hvy y (Sym2.mem_mk_right v y))
  have hzU : z ∈ U := Finset.mem_coe.1 (hU _ hvz z (Sym2.mem_mk_right v z))
  refine ⟨P', hP', ?_, fun m₁ m₂ h => decLoc_step hlen
    (Loc.equivOff_of_switch (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) heq) h,
    RG.card_leave_eq hP hP' hlen, hd1, hd2, hd3, hi, hii, hiii⟩
  intro e he x hx
  rw [hL'] at he
  rcases Finset.mem_symmDiff.1 he with ⟨he1, -⟩ | ⟨he2, -⟩
  · exact hU e he1 x hx
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he2
    rcases he2 with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hx with h | h <;> rw [h] <;>
      exact Finset.mem_coe.2 (by assumption)

/-- V Lemma 27 (Asym 2.11) with `(m₁, m₂) = (4, e - 4)`. -/
theorem fin27 (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) (hc : OneComp (leave (completeEdges V) P)) {u v : V}
    (huv : u ≠ v) (hu : deg (leave (completeEdges V) P) u = 4)
    (hv : deg (leave (completeEdges V) P) v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v →
      deg (leave (completeEdges V) P) w = 0 ∨ deg (leave (completeEdges V) P) w = 2)
    (h9 : 9 ≤ (leave (completeEdges V) P).card) :
    DecLoc (↑U : Set V) P 4 ((leave (completeEdges V) P).card - 4) :=
  asym_2_11_local (↑U : Set V) hP hU (m₁ := 4) (m₂ := (leave (completeEdges V) P).card - 4)
    (by norm_num) (by omega) (by omega) hc huv hu hv h02 (fun h => by exfalso; omega)

/-- V Lemma 26 (Asym 2.14) with `(m₁, m₂) = (5, e - 5)` and at most two components. -/
theorem fin26 (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {w : V} (hw : deg (leave (completeEdges V) P) w = 4)
    (h02 : ∀ v, v ≠ w →
      deg (leave (completeEdges V) P) v = 0 ∨ deg (leave (completeEdges V) P) v = 2)
    {k : ℕ} (hk : NComp (leave (completeEdges V) P) k) (hk2 : k ≤ 2)
    (h8 : 8 ≤ (leave (completeEdges V) P).card) :
    DecLoc (↑U : Set V) P 5 ((leave (completeEdges V) P).card - 5) := by
  refine OD4.asym_2_14_local U hP hU (k := k) (by norm_num) (by omega) (by omega) (by omega)
    (by omega) hw h02 hk ?_
  intro _ as hch hco
  obtain ⟨a, b, rfl⟩ := chain_two h02 hch
  have hc : (leave (completeEdges V) P).card = a + b := by rw [hch.card]; simp
  have ha : a % 2 = 1 := hco.1 a rfl
  have hb : b % 2 = 1 := hco.2 b (by simp)
  omega

/-- V Case 4b: switch `(a, b)` (`a ∈ U` isolated, `deg b ≥ 4`) until one vertex of degree 4. -/
theorem loopA (hn : Odd (Fintype.card V)) (U : Finset V) (hU10 : 10 ≤ U.card) :
    ∀ (s : ℕ) (P : List (List V)), IsPacking (completeEdges V) P → LeaveIn (↑U : Set V) P →
      exc (leave (completeEdges V) P) = s + 1 → 9 ≤ (leave (completeEdges V) P).card →
      (leave (completeEdges V) P).card ≤ 11 → (∃ k, NComp (leave (completeEdges V) P) k) →
      DecLoc (↑U : Set V) P 5 ((leave (completeEdges V) P).card - 5) := by
  intro s
  induction s with
  | zero =>
    intro P hP hU hexc h9 h11 hk
    obtain ⟨k, hk⟩ := hk
    obtain ⟨w, hw, h02⟩ := exc_one (leave_even hn hP) hexc
    exact fin26 U hP hU hw h02 hk (ncomp_le_two (noLoop_leave P) hw h02 hk h11) (by omega)
  | succ s ih =>
    intro P hP hU hexc h9 h11 hk
    obtain ⟨k, hk⟩ := hk
    have hLU : ∀ e ∈ leave (completeEdges V) P, ∀ x ∈ e, x ∈ U :=
      fun e he x hx => Finset.mem_coe.1 (hU e he x hx)
    obtain ⟨a, haU, ha0⟩ := exists_iso_U U (noLoop_leave P) hLU (leave_even hn hP) (by omega)
      (by omega)
    obtain ⟨v, hv4⟩ := exists_deg4 (L := leave (completeEdges V) P) (by omega)
    have hvU : v ∈ U := memU_of_deg U hU (by omega)
    have hav : a ≠ v := by
      rintro rfl
      omega
    obtain ⟨P', hP', hU', hpull, hc', hd1, hd2, hd3, -, -, hiii⟩ :=
      switch_step U hP hU haU hvU (by omega)
    have hexc' := exc_step hav ha0 hd1 hv4 hd2 hd3
    have hk' : ∃ k', NComp (leave (completeEdges V) P') k' := by
      rcases hiii ha0 k hk with h | h
      · exact ⟨k, h⟩
      · exact ⟨k + 1, h⟩
    have := ih P' hP' hU' (by omega) (by rw [hc']; exact h9) (by rw [hc']; exact h11) hk'
    rw [hc'] at this
    exact hpull _ _ this

/-- V Case 4a: `Z` meets neither `X` nor `Y`, `X` and `Y` meet, `a ∈ U` is off `G`. -/
theorem caseB (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {X Y Z : List V} (hX : IsCycleList X) (hY : IsCycleList Y)
    (hZ : IsCycleList Z) (hL : leave (completeEdges V) P = cyc X ∪ cyc Y ∪ cyc Z)
    (hdeg : ∀ x, deg (leave (completeEdges V) P) x =
      (if x ∈ X then 2 else 0) + (if x ∈ Y then 2 else 0) + (if x ∈ Z then 2 else 0))
    (h8 : 8 ≤ (leave (completeEdges V) P).card) (hXY : (X.toFinset ∩ Y.toFinset).card ≤ 2)
    (hmeet : ∃ x, x ∈ X ∧ x ∈ Y) (hZX : ∀ x ∈ Z, x ∉ X) (hZY : ∀ x ∈ Z, x ∉ Y)
    {a : V} (haU : a ∈ U) (haX : a ∉ X) (haY : a ∉ Y) (haZ : a ∉ Z) :
    DecLoc (↑U : Set V) P 5 ((leave (completeEdges V) P).card - 5) := by
  obtain ⟨x0, hx0X, hx0Y⟩ := hmeet
  have hk : NComp (leave (completeEdges V) P) 2 := by
    rw [hL]
    refine ncomp_two (oc_pair hX hY hx0X hx0Y) (oneComp_cyc hZ) ?_
    intro e he f hf b hbe hbf
    have hbZ : b ∈ Z := mem_of_mem_cycleEdges (mem_cyc.1 hf) hbf
    rcases Finset.mem_union.1 he with he | he
    · exact hZX b hbZ (mem_of_mem_cycleEdges (mem_cyc.1 he) hbe)
    · exact hZY b hbZ (mem_of_mem_cycleEdges (mem_cyc.1 he) hbe)
  have hpos : 0 < (X.toFinset ∩ Y.toFinset).card :=
    Finset.card_pos.2 ⟨x0, Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx0X,
      List.mem_toFinset.2 hx0Y⟩⟩
  rcases (by omega : (X.toFinset ∩ Y.toFinset).card = 1 ∨
      (X.toFinset ∩ Y.toFinset).card = 2) with h1 | h2
  · -- one meeting point: Lemma 26 at once
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
    have hwXY := (inter_mem hw (x := w)).2 (Finset.mem_singleton_self w)
    have hwZ : w ∉ Z := fun h => hZX w h hwXY.1
    refine fin26 U hP hU (w := w) (by rw [hdeg]; simp [hwXY.1, hwXY.2, hwZ]) ?_ hk
      (by norm_num) h8
    intro v hv
    rw [hdeg]
    by_cases vX : v ∈ X <;> by_cases vY : v ∈ Y <;> by_cases vZ : v ∈ Z <;>
      simp [vX, vY, vZ] <;>
      first
      | exact hv (Finset.mem_singleton.1 ((inter_mem hw).1 ⟨vX, vY⟩))
      | exact hZX v vZ vX
      | exact hZY v vZ vY
  · -- two meeting points `p`, `q`: switch `(a, p)` first
    obtain ⟨p, q, hpq, hw⟩ := Finset.card_eq_two.1 h2
    have hpXY := (inter_mem hw (x := p)).2 (by simp)
    have hqXY := (inter_mem hw (x := q)).2 (by simp)
    have hpZ : p ∉ Z := fun h => hZX p h hpXY.1
    have hqZ : q ∉ Z := fun h => hZX q h hqXY.1
    have hXYm : ∀ v, v ∈ X → v ∈ Y → v = p ∨ v = q := fun v h1 h2 => by
      have := (inter_mem hw).1 ⟨h1, h2⟩
      simpa using this
    have ha0 : deg (leave (completeEdges V) P) a = 0 := by rw [hdeg]; simp [haX, haY, haZ]
    have hp4 : deg (leave (completeEdges V) P) p = 4 := by rw [hdeg]; simp [hpXY.1, hpXY.2, hpZ]
    have hq4 : deg (leave (completeEdges V) P) q = 4 := by rw [hdeg]; simp [hqXY.1, hqXY.2, hqZ]
    have hpU : p ∈ U := memU_of_deg U hU (by omega)
    have hap : a ≠ p := fun h => haX (h ▸ hpXY.1)
    have haq : a ≠ q := fun h => haX (h ▸ hqXY.1)
    have hnc : EF.NotCut (leave (completeEdges V) P) p := by
      rw [hL]
      exact notCut3 hX hY hZ hpZ (Or.inl ⟨q, Ne.symm hpq, hqXY.1, hqXY.2⟩)
    obtain ⟨P', hP', hU', hpull, hc', hd1, hd2, hd3, -, hii, -⟩ :=
      switch_step U hP hU haU hpU (by omega)
    have hk' := hii ha0 hnc 2 hk
    have hq4' : deg (leave (completeEdges V) P') q = 4 := by
      rw [hd3 q (Ne.symm haq) (Ne.symm hpq)]
      exact hq4
    have h02 : ∀ v, v ≠ q →
        deg (leave (completeEdges V) P') v = 0 ∨ deg (leave (completeEdges V) P') v = 2 := by
      intro v hvq
      by_cases hva : v = a
      · subst hva
        omega
      by_cases hvp : v = p
      · subst hvp
        omega
      rw [hd3 v hva hvp, hdeg]
      by_cases vX : v ∈ X <;> by_cases vY : v ∈ Y <;> by_cases vZ : v ∈ Z <;>
        simp [vX, vY, vZ] <;>
        first
        | exact (hXYm v vX vY).elim hvp hvq
        | exact hZX v vZ vX
        | exact hZY v vZ vY
    have := fin26 U hP' hU' hq4' h02 hk' (by norm_num) (by rw [hc']; exact h8)
    rw [hc'] at this
    exact hpull _ _ this

end Steps

/-! ## Lemma 40 (iii) -/

section Main

variable [Fintype V]

theorem cycs3_eq (B₁ B₂ B₃ : List V) : cycs [B₁, B₂, B₃] = cyc B₁ ∪ cyc B₂ ∪ cyc B₃ := by
  rw [cycs_cons, cycs_cons, cycs_cons, cycs_nil, Finset.union_empty, Finset.union_assoc]

/-- **V Lemma 40 (iii)** (`n` any; `SNL3`, NLMain.lean). -/
theorem snl3 (U : Finset V) : SNL3 U := by
  intro P hP hU B₁ B₂ B₃ h1 h2 h3 hn hsub hev m12 m13 m23 hfree
  obtain ⟨A, hAU, hPA, hl, hUPA⟩ := extend_to U hP hU hsub hev
  have hS := cyc_list3 h1 h2 h3
  have hdeg : ∀ x, deg (leave (completeEdges V) (P ++ A)) x =
      (if x ∈ B₁ then 2 else 0) + (if x ∈ B₂ then 2 else 0) + (if x ∈ B₃ then 2 else 0) :=
    fun x => by rw [hl]; exact deg_cycs3 hS hn x
  have h9 : 9 ≤ (leave (completeEdges V) (P ++ A)).card := by
    rw [hl, card_cycs3 hn]
    have := h1.2
    have := h2.2
    have := h3.2
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 m12
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 m13
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 m23
  have hp12 := (inter_mem hp (x := p)).2 (Finset.mem_singleton_self p)
  have hq13 := (inter_mem hq (x := q)).2 (Finset.mem_singleton_self q)
  have hr23 := (inter_mem hr (x := r)).2 (Finset.mem_singleton_self r)
  have mem12 : ∀ x, x ∈ B₁ → x ∈ B₂ → x = p :=
    fun x a b => Finset.mem_singleton.1 ((inter_mem hp).1 ⟨a, b⟩)
  have mem13 : ∀ x, x ∈ B₁ → x ∈ B₃ → x = q :=
    fun x a b => Finset.mem_singleton.1 ((inter_mem hq).1 ⟨a, b⟩)
  have mem23 : ∀ x, x ∈ B₂ → x ∈ B₃ → x = r :=
    fun x a b => Finset.mem_singleton.1 ((inter_mem hr).1 ⟨a, b⟩)
  have hone : NComp (leave (completeEdges V) (P ++ A)) 1 := by
    rw [hl]
    exact ncomp_one (oneComp3 h1 h2 h3 hp12.1 hp12.2 hr23.1 hr23.2)
  have hL : leave (completeEdges V) (P ++ A) = cyc B₁ ∪ cyc B₂ ∪ cyc B₃ := by
    rw [hl, cycs3_eq]
  refine grow_of_decLoc U hAU (e := (leave (completeEdges V) (P ++ A)).card - 4) ?_
  by_cases hpq : p = q
  · -- one vertex `p` on all three cycles (degree 6): switch `(a, p)`, `a` a neighbour of `p`
    subst hpq
    have hp3 : p ∈ B₃ := hq13.2
    obtain ⟨e, he, hpe⟩ := exists_edge_of_mem h1 hp12.1
    have hea : s(p, Sym2.Mem.other hpe) = e := Sym2.other_spec hpe
    set a := Sym2.Mem.other hpe with ha_def
    have ha1 : a ∈ B₁ := mem_of_mem_cycleEdges (mem_cyc.1 he) (Sym2.other_mem hpe)
    have hap : a ≠ p := by
      intro h
      apply not_isDiag_of_mem_cycleEdges h1 (mem_cyc.1 he)
      rw [← hea, h]
      exact Sym2.mk_isDiag_iff.2 rfl
    have ha2 : a ∉ B₂ := fun h => hap (mem12 a ha1 h)
    have ha3 : a ∉ B₃ := fun h => hap (mem13 a ha1 h)
    have heL : e ∈ leave (completeEdges V) (P ++ A) := by
      rw [hL]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    have hda : deg (leave (completeEdges V) (P ++ A)) a = 2 := by
      rw [hdeg]; simp [ha1, ha2, ha3]
    have hdp : deg (leave (completeEdges V) (P ++ A)) p = 6 := by
      rw [hdeg]; simp [hp12.1, hp12.2, hp3]
    have haU : a ∈ U := memU_of_deg U hUPA (by omega)
    have hpU : p ∈ U := memU_of_deg U hUPA (by omega)
    obtain ⟨P', hP', hU', hpull, hc', hd1, hd2, hd3, hi, -, -⟩ :=
      switch_step U hPA hUPA haU hpU (by omega)
    have hk' := hi (by rw [Sym2.eq_swap, hea]; exact heL) 1 hone
    have h02 : ∀ w, w ≠ a → w ≠ p →
        deg (leave (completeEdges V) P') w = 0 ∨ deg (leave (completeEdges V) P') w = 2 := by
      intro w hwa hwp
      rw [hd3 w hwa hwp, hdeg]
      by_cases x1 : w ∈ B₁ <;> by_cases x2 : w ∈ B₂ <;> by_cases x3 : w ∈ B₃ <;>
        simp [x1, x2, x3] <;>
        first
        | exact hwp (mem12 w x1 x2)
        | exact hwp (mem13 w x1 x3)
        | exact hwp ((mem23 w x2 x3).trans (mem23 p hp12.2 hp3).symm)
    have := fin27 U hP' hU' (oneComp_of_ncomp_one hk') hap (by omega) (by omega) h02
      (by rw [hc']; exact h9)
    rw [hc'] at this
    exact hpull _ _ this
  · -- three meeting points `p`, `q`, `r`: switch `(x, p)`, `x ∈ U` off `G`
    have hp3 : p ∉ B₃ := fun h => hpq (mem13 p hp12.1 h)
    have hpr : p ≠ r := fun h => hp3 (h ▸ hr23.2)
    have hqr : q ≠ r := fun h => hpq (mem12 q hq13.1 (h ▸ hr23.1)).symm
    have hq2 : q ∉ B₂ := fun h => hpq (mem12 q hq13.1 h).symm
    have hr1 : r ∉ B₁ := fun h => hpr (mem12 r h hr23.1).symm
    obtain ⟨x, hxU, hx1, hx2, hx3⟩ := hfree
    have hdx : deg (leave (completeEdges V) (P ++ A)) x = 0 := by
      rw [hdeg]; simp [hx1, hx2, hx3]
    have hdp : deg (leave (completeEdges V) (P ++ A)) p = 4 := by
      rw [hdeg]; simp [hp12.1, hp12.2, hp3]
    have hdq : deg (leave (completeEdges V) (P ++ A)) q = 4 := by
      rw [hdeg]; simp [hq13.1, hq13.2, hq2]
    have hdr : deg (leave (completeEdges V) (P ++ A)) r = 4 := by
      rw [hdeg]; simp [hr23.1, hr23.2, hr1]
    have hpU : p ∈ U := memU_of_deg U hUPA (by omega)
    have hxp : x ≠ p := fun h => hx1 (h ▸ hp12.1)
    have hxq : x ≠ q := fun h => hx1 (h ▸ hq13.1)
    have hxr : x ≠ r := fun h => hx2 (h ▸ hr23.1)
    have hnc : EF.NotCut (leave (completeEdges V) (P ++ A)) p := by
      rw [hL]
      exact notCut3 h1 h2 h3 hp3 (Or.inr ⟨⟨q, fun h => hpq h.symm, hq13.1, hq13.2⟩,
        ⟨r, fun h => hpr h.symm, hr23.1, hr23.2⟩⟩)
    obtain ⟨P', hP', hU', hpull, hc', hd1, hd2, hd3, -, hii, -⟩ :=
      switch_step U hPA hUPA hxU hpU (by omega)
    have hk' := hii hdx hnc 1 hone
    have h02 : ∀ w, w ≠ q → w ≠ r →
        deg (leave (completeEdges V) P') w = 0 ∨ deg (leave (completeEdges V) P') w = 2 := by
      intro w hwq hwr
      by_cases hwx : w = x
      · subst hwx
        omega
      by_cases hwp : w = p
      · subst hwp
        omega
      rw [hd3 w hwx hwp, hdeg]
      by_cases x1 : w ∈ B₁ <;> by_cases x2 : w ∈ B₂ <;> by_cases x3 : w ∈ B₃ <;>
        simp [x1, x2, x3] <;>
        first
        | exact hwp (mem12 w x1 x2)
        | exact hwq (mem13 w x1 x3)
        | exact hwr (mem23 w x2 x3)
    have := fin27 U hP' hU' (oneComp_of_ncomp_one hk') hqr
      (by rw [hd3 q (Ne.symm hxq) (fun h => hpq h.symm)]; exact hdq)
      (by rw [hd3 r (Ne.symm hxr) (Ne.symm hpr)]; exact hdr) h02 (by rw [hc']; exact h9)
    rw [hc'] at this
    exact hpull _ _ this

/-! ## Lemma 40 (iv) -/

set_option maxHeartbeats 1000000 in
/-- **V Lemma 40 (iv)** (`n` odd, `|U| ≥ 10`; `SNL4`, NLMain.lean). -/
theorem snl4 (hn : Odd (Fintype.card V)) (U : Finset V) (hU10 : 10 ≤ U.card) : SNL4 U := by
  intro P hP hU B₁ B₂ B₃ h1 h2 h3 hnd hsub hev m12 m13 m23 s12 s13 s23 hΔ hiso
  obtain ⟨A, hAU, hPA, hl, hUPA⟩ := extend_to U hP hU hsub hev
  have hS := cyc_list3 h1 h2 h3
  have hdeg : ∀ x, deg (leave (completeEdges V) (P ++ A)) x =
      (if x ∈ B₁ then 2 else 0) + (if x ∈ B₂ then 2 else 0) + (if x ∈ B₃ then 2 else 0) :=
    fun x => by rw [hl]; exact deg_cycs3 hS hnd x
  have hcard : (leave (completeEdges V) (P ++ A)).card = B₁.length + B₂.length + B₃.length := by
    rw [hl, card_cycs3 hnd]
  have l1 := h1.2
  have l2 := h2.2
  have l3 := h3.2
  have hL : leave (completeEdges V) (P ++ A) = cyc B₁ ∪ cyc B₂ ∪ cyc B₃ := by
    rw [hl, cycs3_eq]
  refine grow_of_decLoc U hAU (e := (leave (completeEdges V) (P ++ A)).card - 5) ?_
  obtain ⟨x, hx⟩ := hΔ
  rw [← hl] at hx
  -- the connected case (V's 4b)
  have caseA : OneComp (leave (completeEdges V) (P ++ A)) →
      (leave (completeEdges V) (P ++ A)).card ≤ 11 →
      DecLoc (↑U : Set V) (P ++ A) 5 ((leave (completeEdges V) (P ++ A)).card - 5) := by
    intro hc h11
    have he := le_exc (leave (completeEdges V) (P ++ A)) x
    exact loopA hn U hU10 (exc (leave (completeEdges V) (P ++ A)) - 1) (P ++ A) hPA hUPA
      (by omega) (by omega) h11 ⟨1, ncomp_one hc⟩
  have hmid : ∀ y, ¬ (y ∈ B₁ ∧ y ∈ B₂) → ¬ (y ∈ B₁ ∧ y ∈ B₃) → ¬ (y ∈ B₂ ∧ y ∈ B₃) →
      deg (leave (completeEdges V) (P ++ A)) y ≤ 2 := by
    intro y n12 n13 n23
    rw [hdeg]
    by_cases y1 : y ∈ B₁ <;> by_cases y2 : y ∈ B₂ <;> by_cases y3 : y ∈ B₃ <;> simp_all
  by_cases c12 : ∃ y, y ∈ B₁ ∧ y ∈ B₂ <;> by_cases c13 : ∃ y, y ∈ B₁ ∧ y ∈ B₃ <;>
    by_cases c23 : ∃ y, y ∈ B₂ ∧ y ∈ B₃
  · -- all three pairs meet
    obtain ⟨y, hy1, hy2⟩ := c12
    obtain ⟨z, hz1, hz3⟩ := c13
    have := s12 ⟨y, hy1, hy2⟩
    have := s13 ⟨z, hz1, hz3⟩
    refine caseA ?_ (by omega)
    rw [hL]
    exact oneComp_union (oc_pair h1 h2 hy1 hy2) (oneComp_cyc h3)
      (by obtain ⟨e, he, hze⟩ := exists_edge_of_mem h1 hz1
          exact ⟨e, Finset.mem_union_left _ he, hze⟩) (exists_edge_of_mem h3 hz3)
  · -- `B₁` meets `B₂` and `B₃`
    obtain ⟨y, hy1, hy2⟩ := c12
    obtain ⟨z, hz1, hz3⟩ := c13
    have := s12 ⟨y, hy1, hy2⟩
    have := s13 ⟨z, hz1, hz3⟩
    refine caseA ?_ (by omega)
    rw [hL]
    exact oneComp_union (oc_pair h1 h2 hy1 hy2) (oneComp_cyc h3)
      (by obtain ⟨e, he, hze⟩ := exists_edge_of_mem h1 hz1
          exact ⟨e, Finset.mem_union_left _ he, hze⟩) (exists_edge_of_mem h3 hz3)
  · -- `B₂` meets `B₁` and `B₃`
    obtain ⟨y, hy1, hy2⟩ := c12
    obtain ⟨z, hz2, hz3⟩ := c23
    have := s12 ⟨y, hy1, hy2⟩
    have := s23 ⟨z, hz2, hz3⟩
    refine caseA ?_ (by omega)
    rw [hL]
    exact oneComp_union (oc_pair h1 h2 hy1 hy2) (oneComp_cyc h3)
      (by obtain ⟨e, he, hze⟩ := exists_edge_of_mem h2 hz2
          exact ⟨e, Finset.mem_union_right _ he, hze⟩) (exists_edge_of_mem h3 hz3)
  · -- only `B₁`, `B₂` meet: `B₃` is a component
    obtain ⟨a, haU, ha1, ha2, ha3⟩ : ∃ a ∈ U, a ∉ B₁ ∧ a ∉ B₂ ∧ a ∉ B₃ := by
      rcases hiso with h | ⟨-, -, ⟨y, hy3, hy⟩⟩
      · exact h
      · exfalso
        rcases hy with hy | hy
        · exact c13 ⟨y, hy, hy3⟩
        · exact c23 ⟨y, hy, hy3⟩
    exact caseB U hPA hUPA h1 h2 h3 hL hdeg (by omega) m12 c12
      (fun y hy h => c13 ⟨y, h, hy⟩) (fun y hy h => c23 ⟨y, h, hy⟩) haU ha1 ha2 ha3
  · -- `B₃` meets `B₁` and `B₂`
    obtain ⟨y, hy1, hy3⟩ := c13
    obtain ⟨z, hz2, hz3⟩ := c23
    have := s13 ⟨y, hy1, hy3⟩
    have := s23 ⟨z, hz2, hz3⟩
    refine caseA ?_ (by omega)
    have hL' : leave (completeEdges V) (P ++ A) = cyc B₁ ∪ cyc B₃ ∪ cyc B₂ := by
      rw [hL]
      exact Finset.union_right_comm _ _ _
    rw [hL']
    exact oneComp_union (oc_pair h1 h3 hy1 hy3) (oneComp_cyc h2)
      (by obtain ⟨e, he, hze⟩ := exists_edge_of_mem h3 hz3
          exact ⟨e, Finset.mem_union_right _ he, hze⟩) (exists_edge_of_mem h2 hz2)
  · -- only `B₁`, `B₃` meet: `B₂` is a component
    obtain ⟨a, haU, ha1, ha2, ha3⟩ : ∃ a ∈ U, a ∉ B₁ ∧ a ∉ B₂ ∧ a ∉ B₃ := by
      rcases hiso with h | ⟨-, ⟨y, hy2, hy⟩, -⟩
      · exact h
      · exfalso
        rcases hy with hy | hy
        · exact c12 ⟨y, hy, hy2⟩
        · exact c23 ⟨y, hy2, hy⟩
    have hL' : leave (completeEdges V) (P ++ A) = cyc B₁ ∪ cyc B₃ ∪ cyc B₂ := by
      rw [hL]
      exact Finset.union_right_comm _ _ _
    have hdeg' : ∀ y, deg (leave (completeEdges V) (P ++ A)) y =
        (if y ∈ B₁ then 2 else 0) + (if y ∈ B₃ then 2 else 0) + (if y ∈ B₂ then 2 else 0) :=
      fun y => by rw [hdeg y]; ac_rfl
    have h8 : 8 ≤ (leave (completeEdges V) (P ++ A)).card := by omega
    exact caseB (X := B₁) (Y := B₃) (Z := B₂) U hPA hUPA h1 h3 h2 hL' hdeg' h8 m13 c13
      (fun y hy h => c12 ⟨y, h, hy⟩) (fun y hy h => c23 ⟨y, hy, h⟩) haU ha1 ha3 ha2
  · -- only `B₂`, `B₃` meet: `B₁` is a component
    obtain ⟨a, haU, ha1, ha2, ha3⟩ : ∃ a ∈ U, a ∉ B₁ ∧ a ∉ B₂ ∧ a ∉ B₃ := by
      rcases hiso with h | ⟨⟨y, hy1, hy⟩, -, -⟩
      · exact h
      · exfalso
        rcases hy with hy | hy
        · exact c12 ⟨y, hy1, hy⟩
        · exact c13 ⟨y, hy1, hy⟩
    have hL' : leave (completeEdges V) (P ++ A) = cyc B₂ ∪ cyc B₃ ∪ cyc B₁ := by
      rw [hL, Finset.union_assoc]
      exact Finset.union_comm _ _
    have hdeg' : ∀ y, deg (leave (completeEdges V) (P ++ A)) y =
        (if y ∈ B₂ then 2 else 0) + (if y ∈ B₃ then 2 else 0) + (if y ∈ B₁ then 2 else 0) :=
      fun y => by rw [hdeg y]; ac_rfl
    have h8 : 8 ≤ (leave (completeEdges V) (P ++ A)).card := by omega
    exact caseB (X := B₂) (Y := B₃) (Z := B₁) U hPA hUPA h2 h3 h1 hL' hdeg' h8 m23 c23
      (fun y hy h => c12 ⟨y, hy, h⟩) (fun y hy h => c13 ⟨y, hy, h⟩) haU ha2 ha3 ha1
  · -- no pair meets: `Δ(G) ≤ 2`, against `Δ(G) ≥ 4`
    exfalso
    have := hmid x (fun h => c12 ⟨x, h⟩) (fun h => c13 ⟨x, h⟩) (fun h => c23 ⟨x, h⟩)
    omega

/-! ## Lemma 41 -/

/-- **V Lemma 41** (`n = |V|` odd), unconditional: `|U| ≥ 10`, `m ∈ {3, 4, 5}`, `P` an
`(M)`-packing of `K_V` whose leave lies in `U` and has `|E(L)| ≥ |U| + m`. Then there is an
`(M, m)`-packing of `K_V` equivalent to `P` on `V \ U` whose leave lies in `U`. -/
theorem lemma41 (hn : Odd (Fintype.card V)) (U : Finset V) (hU10 : 10 ≤ U.card)
    {P : List (List V)} (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P)
    {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5)
    (hcard : U.card + m ≤ (leave (completeEdges V) P).card) : GrowLoc U P m :=
  lemma41_of U hU10 hP hU (leave_even hn hP) hm hcard (fun _ => snl3 U)
    (fun _ => snl4 hn U hU10)

end Main

end NL

end Alspach
