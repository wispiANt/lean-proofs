module

public import Alspach.EvenNL
public import Alspach.C5T
public import Alspach.O4
public import Alspach.SDProof

@[expose] public section

/-!
# O5, shared pieces (V Lemmas 43 and 44)

* `c5_fin`: V Lemma 20 (`fiveCycleTrick`, C5T) in the edge-set world: an apex `a` joined to a cubic
  edge set `G` on `S` with a perfect matching `M ⊆ G` decomposes into 5-cycles.
* `matchP`: the two alternating perfect matchings of an even cycle (V: "a decomposition of `C₃`
  into two matchings").
* `countP_equivOn`: equivalent packings have equally many cycles of any shape that is read on `S`.
* `grow_list`: V Lemma 41 applied repeatedly (`n` odd).
* `equalize`: V Lemma 25 applied repeatedly until every vertex of `U` has leave degree `d` (`n` odd).
* `apex_convert`: the last step of V Lemma 43: the triangles through the apex `∞†` and the 2-regular
  leave on `U` become `|U|/2` 5-cycles (Lemma 20).
-/

open SimpleGraph Finset

namespace Alspach
namespace O5

section Star

variable {W : Type*} [DecidableEq W]

/-- The edges `a v`, `v ∈ S`. -/
def star (a : W) (S : Finset W) : Finset (Sym2 W) := S.image (fun v => s(a, v))

theorem mem_star {a : W} {S : Finset W} {e : Sym2 W} : e ∈ star a S ↔ ∃ v ∈ S, s(a, v) = e := by
  simp [star]

theorem card_star {a : W} {S : Finset W} : (star a S).card = S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.1 h)

theorem deg_eq_one_iff {M : Finset (Sym2 W)} {v : W} :
    deg M v = 1 ↔ ∃ e, M.filter (fun e => v ∈ e) = {e} := by
  unfold deg
  exact Finset.card_eq_one

/-- The degree after relabelling along an injection. -/
theorem deg_image {X : Type*} [DecidableEq X] {f : X → W} (hf : Function.Injective f)
    (E : Finset (Sym2 X)) (v : X) : deg (E.image (Sym2.map f)) (f v) = deg E v := by
  unfold deg
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (Sym2.map.injective hf)]
  congr 1
  ext e
  simp only [Finset.mem_filter, Function.comp, Sym2.mem_map]
  constructor
  · rintro ⟨he, w, hw, hfw⟩
    exact ⟨he, hf hfw ▸ hw⟩
  · rintro ⟨he, hv⟩
    exact ⟨he, v, hv, rfl⟩

end Star

/-! ## V Lemma 20 in the edge-set world -/

section C5

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- **V Lemma 20** (`fiveCycleTrick`), edge-set form. `G` is a loopless edge set on `S`, every
vertex of `S` has degree 3 in `G`, and `M ⊆ G` meets every vertex of `S` once. Then the edges of `G`
and the edges from `a ∉ S` to `S` decompose into 5-cycles. -/
theorem c5_fin (a : W) (S : Finset W) (ha : a ∉ S) (G M : Finset (Sym2 W))
    (hGS : ∀ e ∈ G, ∀ x ∈ e, x ∈ S) (hGl : NoLoop G) (hdeg : ∀ v ∈ S, deg G v = 3)
    (hMG : M ⊆ G) (hM : ∀ v ∈ S, deg M v = 1) :
    ∃ cs : List (List W), IsDecomp (G ∪ star a S) cs ∧ ∀ c ∈ cs, c.length = 5 := by
  classical
  let H : SimpleGraph {v // v ∈ S} :=
    { Adj := fun x y => s(x.1, y.1) ∈ G
      symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun x h => hGl _ h (Sym2.mk_isDiag_iff.2 rfl)⟩ }
  have hHdeg : ∀ v, H.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      ← hdeg v.1 v.2]
    unfold deg
    refine Finset.card_bij (fun w _ => s(v.1, w.1)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).2, Sym2.mem_mk_left _ _⟩
    · intro w1 _ w2 _ h
      exact Subtype.ext (Sym2.congr_right.1 h)
    · intro e he
      obtain ⟨heG, hve⟩ := Finset.mem_filter.1 he
      have hS : Sym2.Mem.other hve ∈ S := hGS e heG _ (Sym2.other_mem hve)
      refine ⟨⟨_, hS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Sym2.other_spec hve⟩
      show s(v.1, Sym2.Mem.other hve) ∈ G
      rw [Sym2.other_spec hve]
      exact heG
  let I : H.Subgraph :=
    { verts := Set.univ
      Adj := fun x y => s(x.1, y.1) ∈ M
      adj_sub := fun h => hMG h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩ }
  have hI : I.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨e, he⟩ := deg_eq_one_iff.1 (hM v.1 v.2)
    have heM : e ∈ M.filter (fun e => v.1 ∈ e) := by rw [he]; exact Finset.mem_singleton_self e
    obtain ⟨heM, hve⟩ := Finset.mem_filter.1 heM
    have hS : Sym2.Mem.other hve ∈ S := hGS e (hMG heM) _ (Sym2.other_mem hve)
    refine ⟨⟨_, hS⟩, ?_, ?_⟩
    · show s(v.1, Sym2.Mem.other hve) ∈ M
      rw [Sym2.other_spec hve]
      exact heM
    · intro w hw
      have hw' : s(v.1, w.1) ∈ M.filter (fun e => v.1 ∈ e) :=
        Finset.mem_filter.2 ⟨hw, Sym2.mem_mk_left _ _⟩
      rw [he, Finset.mem_singleton, ← Sym2.other_spec hve] at hw'
      exact Subtype.ext (Sym2.congr_right.1 hw')
  obtain ⟨cs, hcs, -, h5⟩ := fiveCycleTrick H hHdeg hI
  let f : Option {v // v ∈ S} → W := fun o => o.elim a Subtype.val
  have hf : Function.Injective f := by
    intro p q h
    rcases p with _ | p <;> rcases q with _ | q
    · rfl
    · have h' : a = q.1 := h
      exact absurd (h' ▸ q.2) ha
    · have h' : p.1 = a := h
      exact absurd (h' ▸ p.2) ha
    · exact congrArg some (Subtype.ext h)
  have hD := ((isCycleDecomp_iff_isDecomp _ cs).1 hcs).map hf
  have himg : (apexJoin H).edgeFinset.image (Sym2.map f) = G ∪ star a S := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_union]
    constructor
    · rintro ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with
      | h p q =>
        rw [SimpleGraph.mem_edgeSet] at he0
        rcases p with _ | p <;> rcases q with _ | q
        · exact absurd he0 (by simp [apexJoin])
        · exact Or.inr (mem_star.2 ⟨q.1, q.2, by simp [f]⟩)
        · exact Or.inr (mem_star.2 ⟨p.1, p.2, by simp [f, Sym2.eq_swap]⟩)
        · exact Or.inl (by simpa [f, apexJoin, H] using he0)
    · rintro (he | he)
      · induction e using Sym2.ind with
        | h p q =>
          have hp := hGS _ he p (Sym2.mem_mk_left _ _)
          have hq := hGS _ he q (Sym2.mem_mk_right _ _)
          exact ⟨s(some ⟨p, hp⟩, some ⟨q, hq⟩), by simpa [apexJoin, H] using he, by simp [f]⟩
      · obtain ⟨v, hv, rfl⟩ := mem_star.1 he
        exact ⟨s(none, some ⟨v, hv⟩), by simp [apexJoin], by simp [f]⟩
  rw [himg] at hD
  refine ⟨cs.map (List.map f), hD, ?_⟩
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  rw [List.length_map]
  exact h5 c0 hc0

end C5

/-! ## The two alternating matchings of an even cycle -/

section Match

variable {V : Type*} [DecidableEq V]

/-- Edge `i` of the cycle `c`: `c[i] c[i+1]`. -/
def edgeAt (c : List V) (i : Fin c.length) : Sym2 V :=
  s(c.get i, c.get ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (by have := i.2; omega)⟩)

/-- The edges of `c` at positions of parity `p`. -/
def matchP (c : List V) (p : ℕ) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun i : Fin c.length => i.1 % 2 = p)).image (edgeAt c)

theorem edgeAt_eq (c : List V) (i : Fin c.length) :
    edgeAt c i = (cycleEdges c)[i.1]'(by rw [length_cycleEdges]; exact i.2) := by
  rw [getElem_cycleEdges]
  rfl

theorem edgeAt_inj {c : List V} (hc : IsCycleList c) {i j : Fin c.length}
    (h : edgeAt c i = edgeAt c j) : i = j := by
  rw [edgeAt_eq, edgeAt_eq] at h
  exact Fin.ext ((nodup_cycleEdges hc).getElem_inj_iff.1 h)

theorem edgeAt_mem_cyc (c : List V) (i : Fin c.length) : edgeAt c i ∈ cyc c := by
  rw [edgeAt_eq, mem_cyc]
  exact List.getElem_mem _

theorem matchP_sub (c : List V) (p : ℕ) : matchP c p ⊆ cyc c := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
  exact edgeAt_mem_cyc c i

theorem mem_cyc_iff_edgeAt {c : List V} {e : Sym2 V} : e ∈ cyc c ↔ ∃ i, edgeAt c i = e := by
  rw [mem_cyc, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < c.length := by rw [length_cycleEdges] at hi; exact hi
    exact ⟨⟨i, hi'⟩, edgeAt_eq c _⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, by rw [length_cycleEdges]; exact i.2, (edgeAt_eq c i).symm⟩

theorem matchP_union (c : List V) : matchP c 0 ∪ matchP c 1 = cyc c := by
  ext e
  rw [Finset.mem_union, mem_cyc_iff_edgeAt]
  constructor
  · rintro (he | he) <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he <;> exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)

theorem matchP_disjoint {c : List V} (hc : IsCycleList c) : Disjoint (matchP c 0) (matchP c 1) := by
  rw [Finset.disjoint_left]
  intro e h0 h1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h0
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h1
  have := edgeAt_inj hc hji
  subst this
  have a := (Finset.mem_filter.1 hi).2
  have b := (Finset.mem_filter.1 hj).2
  omega

/-- In an even cycle each vertex lies on an edge of each parity. -/
theorem matchP_pos {c : List V} (hc : IsCycleList c) (hev : Even c.length) {p : ℕ} (hp : p < 2)
    {v : V} (hv : v ∈ c) : ∃ e ∈ matchP c p, v ∈ e := by
  obtain ⟨hnd, h3⟩ := isCycleList_iff.1 hc
  obtain ⟨r, hr⟩ := hev
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  by_cases hjp : j % 2 = p
  · refine ⟨edgeAt c ⟨j, hj⟩, Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hjp⟩, rfl⟩, ?_⟩
    simp only [edgeAt, List.get_eq_getElem]
    exact Sym2.mem_mk_left _ _
  · obtain ⟨i, hi, hip, hij⟩ : ∃ i, ∃ hi : i < c.length, i % 2 = p ∧ (i + 1) % c.length = j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · refine ⟨c.length - 1, by omega, by omega, ?_⟩
        rw [show c.length - 1 + 1 = c.length by omega, Nat.mod_self, h0]
      · refine ⟨j - 1, by omega, by omega, ?_⟩
        rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
    refine ⟨edgeAt c ⟨i, hi⟩, Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hip⟩, rfl⟩, ?_⟩
    simp only [edgeAt, List.get_eq_getElem]
    refine Sym2.mem_iff.2 (Or.inr ?_)
    simp only [hij]

/-- In an even cycle each vertex lies on exactly one edge of each parity. -/
theorem deg_matchP {c : List V} (hc : IsCycleList c) (hev : Even c.length) {p : ℕ} (hp : p < 2)
    (v : V) : deg (matchP c p) v = if v ∈ c then 1 else 0 := by
  split_ifs with hv
  · have hsum : deg (matchP c 0) v + deg (matchP c 1) v = 2 := by
      rw [← deg_union (matchP_disjoint hc), matchP_union, deg_cyc hc, if_pos hv]
    have pos : ∀ q < 2, 1 ≤ deg (matchP c q) v := fun q hq => by
      obtain ⟨e, he, hve⟩ := matchP_pos hc hev hq hv
      exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hve⟩⟩
    have a := pos 0 (by norm_num)
    have b := pos 1 (by norm_num)
    interval_cases p <;> omega
  · unfold deg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hve
    exact hv (mem_of_mem_cycleEdges (mem_cyc.1 (matchP_sub c p he)) hve)

end Match

/-! ## Equivalent packings: counting cycles of a shape read on `S` -/

section Count

variable {V : Type*} [DecidableEq V]

theorem countP_forall₂ {S : Set V} (p : List V → Bool)
    (hp : ∀ c c', CycAgreeOn S c c' → p c = p c') :
    ∀ {Q Q' : List (List V)}, List.Forall₂ (CycAgreeOn S) Q Q' → Q.countP p = Q'.countP p
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by
    rw [List.countP_cons, List.countP_cons, countP_forall₂ p hp t, hp _ _ h]

theorem countP_meeting {S : Set V} (P : List (List V)) (p : List V → Bool)
    (hm : ∀ c, p c = true → ∃ x ∈ c, x ∈ S) : (meeting S P).countP p = P.countP p := by
  unfold meeting
  rw [List.countP_filter]
  apply List.countP_congr
  intro c _
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    exact h.1
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h, hm c h⟩

/-- Equivalent packings (V §5.1) have equally many cycles of any shape that is read on `S`. -/
theorem countP_equivOn {S : Set V} {P P' : List (List V)} (h : EquivOn S P P') (p : List V → Bool)
    (hp : ∀ c c', CycAgreeOn S c c' → p c = p c') (hm : ∀ c, p c = true → ∃ x ∈ c, x ∈ S) :
    P.countP p = P'.countP p := by
  obtain ⟨Q, Q', hQ, hQ', h2⟩ := h
  rw [← countP_meeting P p hm, ← countP_meeting P' p hm, ← hQ.countP_eq, ← hQ'.countP_eq]
  exact countP_forall₂ p hp h2

end Count

/-! ## V Lemma 41 and V Lemma 25, repeated (`n` odd) -/

section Loops

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem leave_card_eq {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') {R : List ℕ}
    (hl : P'.map List.length = P.map List.length ++ R) :
    (leave (completeEdges V) P').card + R.sum = (leave (completeEdges V) P).card := by
  have h1 := hP.sum_add_card_leave
  have h2 := hP'.sum_add_card_leave
  rw [hl, List.sum_append] at h2
  omega

/-- V Lemma 41, applied once per entry of `R` (each `3`, `4` or `5`). -/
theorem grow_list (hn : Odd (Fintype.card V)) (U : Finset V) (hU10 : 10 ≤ U.card) :
    ∀ (R : List ℕ) (P : List (List V)), IsPacking (completeEdges V) P →
      LeaveIn (↑U : Set V) P → (∀ m ∈ R, m = 3 ∨ m = 4 ∨ m = 5) →
      U.card + R.sum ≤ (leave (completeEdges V) P).card →
      ∃ P', IsPacking (completeEdges V) P' ∧ P'.map List.length = P.map List.length ++ R ∧
        EquivOff (↑U : Set V) P P' ∧ LeaveIn (↑U : Set V) P'
  | [], P, hP, hU, _, _ => ⟨P, hP, by simp, EquivOn.refl, hU⟩
  | m :: R, P, hP, hU, hR, hc => by
    have hm := hR m (List.mem_cons_self ..)
    rw [List.sum_cons] at hc
    obtain ⟨P1, hP1, hl1, he1, hU1⟩ := NL.lemma41 hn U hU10 hP hU hm (by omega)
    have hc1 := leave_card_eq hP hP1 hl1
    simp only [List.sum_cons, List.sum_nil] at hc1
    obtain ⟨P2, hP2, hl2, he2, hU2⟩ := grow_list hn U hU10 R P1 hP1 hU1
      (fun x hx => hR x (List.mem_cons_of_mem _ hx)) (by omega)
    refine ⟨P2, hP2, by rw [hl2, hl1, List.append_assoc]; rfl, he1.trans he2, hU2⟩

/-- The degrees of the leave on `U` sum to twice its size when the leave lies in `U`. -/
theorem sum_deg_U {L : Finset (Sym2 V)} (hL : NoLoop L) (U : Finset V)
    (hLU : ∀ e ∈ L, ∀ x ∈ e, x ∈ U) : ∑ v ∈ U, deg L v = 2 * L.card := by
  rw [← sum_deg L hL]
  apply Finset.sum_subset (Finset.subset_univ U)
  intro x _ hx
  unfold deg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hxe
  exact hx (hLU e he x hxe)

/-- A step of the equalising loop: if the leave degrees on `U` sum to `d * |U|`, are even, and
not all equal to `d`, there are `u, v ∈ U` with `deg u + 2 ≤ d ≤ deg v - 2`. -/
theorem exists_unequal {L : Finset (Sym2 V)} (U : Finset V) (d : ℕ) (hd : Even d)
    (hev : ∀ v, Even (deg L v)) (hsum : ∑ v ∈ U, deg L v = d * U.card)
    (hne : ∃ v ∈ U, deg L v ≠ d) :
    ∃ u ∈ U, ∃ v ∈ U, deg L u + 2 ≤ d ∧ d + 2 ≤ deg L v := by
  have hsum' : ∑ v ∈ U, deg L v = ∑ _v ∈ U, d := by rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨w, hwU, hw⟩ := hne
  have hbig : ∃ v ∈ U, d < deg L v := by
    by_contra h
    push_neg at h
    have := Finset.sum_lt_sum h ⟨w, hwU, lt_of_le_of_ne (h w hwU) hw⟩
    omega
  have hsmall : ∃ u ∈ U, deg L u < d := by
    by_contra h
    push_neg at h
    obtain ⟨v, hvU, hv⟩ := hbig
    have := Finset.sum_lt_sum h ⟨v, hvU, hv⟩
    omega
  obtain ⟨u, huU, hu⟩ := hsmall
  obtain ⟨v, hvU, hv⟩ := hbig
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hev u
  obtain ⟨c, hc⟩ := hev v
  exact ⟨u, huU, v, hvU, by omega, by omega⟩

/-- The measure of the equalising loop. -/
def excess (L : Finset (Sym2 V)) (U : Finset V) (d : ℕ) : ℕ := ∑ v ∈ U, (deg L v - d)

/-- One switch lowers the excess. -/
theorem excess_lt {L L' : Finset (Sym2 V)} {U : Finset V} {d : ℕ} {u v : V} (huU : u ∈ U)
    (hvU : v ∈ U) (hu : deg L u + 2 ≤ d) (hv : d + 2 ≤ deg L v)
    (h1 : deg L' u = deg L u + 2) (h2 : deg L' v + 2 = deg L v)
    (h3 : ∀ x, x ≠ u → x ≠ v → deg L' x = deg L x) : excess L' U d < excess L U d := by
  unfold excess
  apply Finset.sum_lt_sum
  · intro x _
    by_cases hxu : x = u
    · subst hxu; omega
    by_cases hxv : x = v
    · subst hxv; omega
    rw [h3 x hxu hxv]
  · exact ⟨v, hvU, by omega⟩

/-- V Lemma 25, applied until every vertex of `U` has leave degree `d` (`n` odd). -/
theorem equalize (hn : Odd (Fintype.card V)) (U : Finset V) (d : ℕ) (hd : Even d) :
    ∀ (N : ℕ) (P : List (List V)), excess (leave (completeEdges V) P) U d ≤ N →
      IsPacking (completeEdges V) P → LeaveIn (↑U : Set V) P →
      2 * (leave (completeEdges V) P).card = d * U.card →
      ∃ P', IsPacking (completeEdges V) P' ∧ P'.map List.length = P.map List.length ∧
        EquivOff (↑U : Set V) P P' ∧ LeaveIn (↑U : Set V) P' ∧
        ∀ v ∈ U, deg (leave (completeEdges V) P') v = d := by
  intro N
  induction N with
  | zero =>
    intro P hN hP hU hc
    refine ⟨P, hP, rfl, EquivOn.refl, hU, ?_⟩
    by_contra hne
    push_neg at hne
    have hsum := sum_deg_U (noLoop_leave P) U hU
    obtain ⟨u, huU, v, hvU, hu, hv⟩ := exists_unequal U d hd (NL.leave_even hn hP)
      (by rw [hsum, hc]) hne
    have : deg (leave (completeEdges V) P) v - d ≤ excess (leave (completeEdges V) P) U d :=
      Finset.single_le_sum (f := fun x => deg (leave (completeEdges V) P) x - d)
        (fun _ _ => Nat.zero_le _) hvU
    omega
  | succ N ih =>
    intro P hN hP hU hc
    by_cases hall : ∀ v ∈ U, deg (leave (completeEdges V) P) v = d
    · exact ⟨P, hP, rfl, EquivOn.refl, hU, hall⟩
    push_neg at hall
    have hsum := sum_deg_U (noLoop_leave P) U hU
    obtain ⟨u, huU, v, hvU, hu, hv⟩ := exists_unequal U d hd (NL.leave_even hn hP)
      (by rw [hsum, hc]) hall
    obtain ⟨P1, y, z, hP1, hl1, he1, -, -, -, -, -, hvy, hvz, -, -, hL1, hd1, hd2, hd3⟩ :=
      asym_2_15 hP (u := u) (v := v) (by omega)
    have hex := excess_lt huU hvU hu hv hd1 hd2 hd3
    have hyU : y ∈ U := hU _ hvy y (Sym2.mem_mk_right _ _)
    have hzU : z ∈ U := hU _ hvz z (Sym2.mem_mk_right _ _)
    have hU1 : LeaveIn (↑U : Set V) P1 := by
      intro e he x hx
      rw [hL1] at he
      rcases Finset.mem_symmDiff.1 he with ⟨he, -⟩ | ⟨he, -⟩
      · exact hU e he x hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hx with rfl | rfl <;>
          first | exact huU | exact hvU | exact hyU | exact hzU
    have hc1 := leave_card_eq hP hP1 (R := []) (by rw [hl1, List.append_nil])
    simp only [List.sum_nil, add_zero] at hc1
    obtain ⟨P2, hP2, hl2, he2, hU2, hd⟩ := ih P1 (by omega) hP1 hU1 (by rw [hc1]; exact hc)
    refine ⟨P2, hP2, by rw [hl2, hl1], ?_, hU2, hd⟩
    refine (he1.mono ?_).trans he2
    intro x hx
    simp only [Set.mem_compl_iff, Finset.mem_coe] at hx
    exact ⟨fun h => hx (h ▸ huU), fun h => hx (h ▸ hvU)⟩

end Loops

/-! ## The apex conversion (last step of V Lemma 43) -/

section Apex

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem isDecomp_cycs {P : List (List V)} (hc : ∀ c ∈ P, IsCycleList c) (hn : (edgesOf P).Nodup) :
    IsDecomp (cycs P) P :=
  ⟨⟨hc, hn, fun e he => List.mem_toFinset.2 he⟩, fun e he => List.mem_toFinset.1 he⟩

/-- Splitting a packing by a predicate. -/
theorem edgesOf_filter_perm (P : List (List V)) (p : List V → Bool) :
    (edgesOf (P.filter p) ++ edgesOf (P.filter (fun c => !p c))).Perm (edgesOf P) := by
  rw [← edgesOf_append]
  exact (List.filter_append_perm p P).flatMap_right cycleEdges

/-- **Apex conversion.** `P` packs `K_V` with a leave `L` that lies in `U` and is 2-regular on `U`;
the cycles chosen by `τ` are triangles through `a ∉ U` with their other vertices in `U`, and there
are `|U|/2` of them. Then the triangles and `L` are replaced by `|U|/2` 5-cycles (V Lemma 20 on the
cubic graph `L ∪ M`, `M` the third edges of the triangles). -/
theorem apex_convert (a : V) (U : Finset V) (ha : a ∉ U) {E : Finset (Sym2 V)} (hE : NoLoop E)
    {P : List (List V)} (hP : IsPacking E P) (hL : ∀ e ∈ leave E P, ∀ x ∈ e, x ∈ U)
    (h2 : ∀ v ∈ U, deg (leave E P) v = 2) (τ : List V → Bool)
    (hτ : ∀ c ∈ P, τ c = true → a ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = a ∨ x ∈ U)
    (hcount : 2 * P.countP τ = U.card) :
    ∃ D : List (List V), D.map List.length = List.replicate (U.card / 2) 5 ∧
      IsDecomp E (P.filter (fun c => !τ c) ++ D) := by
  set L := leave E P with hLdef
  set X := P.filter τ with hXdef
  set Y := P.filter (fun c => !τ c) with hYdef
  have hperm := edgesOf_filter_perm P τ
  have hnd : (edgesOf X ++ edgesOf Y).Nodup := hperm.nodup_iff.2 hP.nodup
  have hXn : (edgesOf X).Nodup := (List.nodup_append.1 hnd).1
  have hYn : (edgesOf Y).Nodup := (List.nodup_append.1 hnd).2.1
  have hXY : Disjoint (cycs X) (cycs Y) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (List.nodup_append.1 hnd).2.2 e (List.mem_toFinset.1 h1) e (List.mem_toFinset.1 h2) rfl
  have hXc : ∀ c ∈ X, IsCycleList c := fun c hc => hP.isCycle c (List.mem_filter.1 hc).1
  have hYc : ∀ c ∈ Y, IsCycleList c := fun c hc => hP.isCycle c (List.mem_filter.1 hc).1
  have hXτ : ∀ c ∈ X, a ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = a ∨ x ∈ U := fun c hc =>
    hτ c (List.mem_filter.1 hc).1 (List.mem_filter.1 hc).2
  have hXlen : X.length = P.countP τ := (List.countP_eq_length_filter).symm
  -- every vertex of `U` lies on edges of `X` with degree 2, and `a` with degree `|U|`
  have hdegX : ∀ w, deg (cycs X) w = 2 * X.countP (fun c => decide (w ∈ c)) := deg_cycs hXc hXn
  have hdega : deg (cycs X) a = U.card := by
    rw [hdegX, List.countP_eq_length.2 (fun c hc => decide_eq_true (hXτ c hc).1), hXlen, hcount]
  have hcardX : (cycs X).card = 3 * X.length := by
    rw [card_cycs hXn]
    have : X.map List.length = List.replicate X.length 3 :=
      List.eq_replicate_iff.2 ⟨by simp, fun l hl => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact (hXτ c hc).2.1⟩
    rw [this, List.sum_replicate, smul_eq_mul, mul_comm]
  have hXloop : NoLoop (cycs X) := fun e he =>
    by obtain ⟨c, hc, hec⟩ := mem_cycs.1 he; exact not_isDiag_of_mem_cycleEdges (hXc c hc) hec
  have hXin : ∀ e ∈ cycs X, ∀ x ∈ e, x = a ∨ x ∈ U := by
    intro e he x hx
    obtain ⟨c, hc, hec⟩ := mem_cycs.1 he
    exact (hXτ c hc).2.2 x (mem_of_mem_cycleEdges hec hx)
  -- the edges of `X` at `a` are exactly the star of `a`
  have hstarX : ∀ v ∈ U, s(a, v) ∈ cycs X := by
    have hsub : (cycs X).filter (fun e => a ∈ e) ⊆ star a U := by
      intro e he
      obtain ⟨he, hae⟩ := Finset.mem_filter.1 he
      have hne := hXloop e he
      refine mem_star.2 ⟨Sym2.Mem.other hae, ?_, Sym2.other_spec hae⟩
      rcases hXin e he _ (Sym2.other_mem hae) with h | h
      · exfalso; apply hne
        rw [← Sym2.other_spec hae, h]; exact Sym2.mk_isDiag_iff.2 rfl
      · exact h
    have heq : (cycs X).filter (fun e => a ∈ e) = star a U :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_star]; exact hdega.ge)
    intro v hv
    have : s(a, v) ∈ star a U := mem_star.2 ⟨v, hv, rfl⟩
    rw [← heq] at this
    exact (Finset.mem_filter.1 this).1
  have hdegU : ∀ v ∈ U, deg (cycs X) v = 2 := by
    have hge : ∀ v ∈ U, 2 ≤ deg (cycs X) v := by
      intro v hv
      obtain ⟨c, hc, hec⟩ := mem_cycs.1 (hstarX v hv)
      rw [hdegX]
      have : 0 < X.countP (fun c => decide (v ∈ c)) :=
        List.countP_pos_iff.2 ⟨c, hc, decide_eq_true (mem_of_mem_cycleEdges hec
          (Sym2.mem_mk_right _ _))⟩
      omega
    have hsum : ∑ w ∈ insert a U, deg (cycs X) w = 2 * (cycs X).card :=
      sum_deg_U hXloop (insert a U) (fun e he x hx => by
        rcases hXin e he x hx with h | h
        · exact h ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert ha, hdega, hcardX, hXlen] at hsum
    have hle : ∑ v ∈ U, deg (cycs X) v ≤ ∑ _v ∈ U, 2 := by
      rw [Finset.sum_const, smul_eq_mul]; omega
    intro v hv
    by_contra hne
    have := Finset.sum_lt_sum (fun w hw => hge w hw) ⟨v, hv, lt_of_le_of_ne (hge v hv) (Ne.symm hne)⟩
    omega
  -- `M`: the third edges of the triangles
  set M := (cycs X).filter (fun e => a ∉ e) with hMdef
  have hMdeg : ∀ v ∈ U, deg M v = 1 := by
    intro v hv
    have hva : v ≠ a := fun h => ha (h ▸ hv)
    have hsplit : deg (cycs X) v = deg ((cycs X).filter (fun e => a ∈ e)) v +
        deg ((cycs X).filter (fun e => ¬ a ∈ e)) v := by
      rw [← deg_union (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    have hMv : deg M v = deg ((cycs X).filter (fun e => ¬ a ∈ e)) v := rfl
    have h1 : deg ((cycs X).filter (fun e => a ∈ e)) v = 1 := by
      unfold deg
      rw [Finset.card_eq_one]
      refine ⟨s(a, v), ?_⟩
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hae⟩, hve⟩
        rw [← Sym2.other_spec hae] at hve ⊢
        rcases Sym2.mem_iff.1 hve with h | h
        · exact absurd h hva
        · rw [h]
      · rintro rfl
        exact ⟨⟨hstarX v hv, Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_right _ _⟩
    have := hdegU v hv
    omega
  have hLX : Disjoint L (cycs X) := by
    rw [Finset.disjoint_left]
    intro e he hx
    obtain ⟨c, hc, hec⟩ := mem_cycs.1 hx
    exact (mem_leave.1 he).2 (mem_edgesOf.2 ⟨c, (List.mem_filter.1 hc).1, hec⟩)
  have hLY : Disjoint L (cycs Y) := by
    rw [Finset.disjoint_left]
    intro e he hx
    obtain ⟨c, hc, hec⟩ := mem_cycs.1 hx
    exact (mem_leave.1 he).2 (mem_edgesOf.2 ⟨c, (List.mem_filter.1 hc).1, hec⟩)
  have hLM : Disjoint L M := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hLX
  have hGS : ∀ e ∈ L ∪ M, ∀ x ∈ e, x ∈ U := by
    intro e he x hx
    rcases Finset.mem_union.1 he with he | he
    · exact hL e he x hx
    · obtain ⟨he, hae⟩ := Finset.mem_filter.1 he
      rcases hXin e he x hx with h | h
      · exact absurd (h ▸ hx) hae
      · exact h
  have hGl : NoLoop (L ∪ M) := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact hE e (leave_subset he)
    · exact hXloop e (Finset.mem_filter.1 he).1
  obtain ⟨D, hD, hD5⟩ := c5_fin a U ha (L ∪ M) M hGS hGl
    (fun v hv => by rw [deg_union hLM, h2 v hv, hMdeg v hv]) Finset.subset_union_right hMdeg
  -- the edge sets
  have hXeq : cycs X = M ∪ star a U := by
    ext e
    constructor
    · intro he
      by_cases hae : a ∈ e
      · refine Finset.mem_union_right _ (mem_star.2 ⟨Sym2.Mem.other hae, ?_, Sym2.other_spec hae⟩)
        rcases hXin e he _ (Sym2.other_mem hae) with h | h
        · exfalso; apply hXloop e he
          rw [← Sym2.other_spec hae, h]; exact Sym2.mk_isDiag_iff.2 rfl
        · exact h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, hae⟩)
    · intro he
      rcases Finset.mem_union.1 he with he | he
      · exact (Finset.mem_filter.1 he).1
      · obtain ⟨v, hv, rfl⟩ := mem_star.1 he
        exact hstarX v hv
  have hK : E = cycs Y ∪ ((L ∪ M) ∪ star a U) := by
    ext e
    constructor
    · intro he
      by_cases hu : e ∈ edgesOf P
      · have := hperm.mem_iff.2 hu
        rcases List.mem_append.1 this with h | h
        · have h' : e ∈ cycs X := List.mem_toFinset.2 h
          rw [hXeq] at h'
          rcases Finset.mem_union.1 h' with h' | h'
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_left _ (List.mem_toFinset.2 h)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_leave.2 ⟨he, hu⟩)))
    · intro he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨c, hc, hec⟩ := mem_cycs.1 he
        exact hP.subset e (mem_edgesOf.2 ⟨c, (List.mem_filter.1 hc).1, hec⟩)
      · rcases Finset.mem_union.1 he with he | he
        · rcases Finset.mem_union.1 he with he | he
          · exact leave_subset he
          · obtain ⟨c, hc, hec⟩ := mem_cycs.1 (Finset.mem_filter.1 he).1
            exact hP.subset e (mem_edgesOf.2 ⟨c, (List.mem_filter.1 hc).1, hec⟩)
        · have : e ∈ cycs X := by rw [hXeq]; exact Finset.mem_union_right _ he
          obtain ⟨c, hc, hec⟩ := mem_cycs.1 this
          exact hP.subset e (mem_edgesOf.2 ⟨c, (List.mem_filter.1 hc).1, hec⟩)
  have hdisj : Disjoint (cycs Y) ((L ∪ M) ∪ star a U) := by
    rw [Finset.union_assoc, Finset.disjoint_union_right]
    refine ⟨hLY.symm, ?_⟩
    rw [← hXeq]
    exact hXY.symm
  refine ⟨D, ?_, ?_⟩
  · -- counting: `5 |D| = |L| + |M| + |U|`
    have hall : D.map List.length = List.replicate D.length 5 :=
      List.eq_replicate_iff.2 ⟨by simp, fun l hl => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact hD5 c hc⟩
    have hs := hD.sum_length
    rw [hall, List.sum_replicate, smul_eq_mul] at hs
    have hLc : 2 * L.card = 2 * U.card := by
      rw [← sum_deg_U (fun e he => hE e (leave_subset he)) U hL, Finset.sum_congr rfl h2,
        Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hMc : 2 * M.card = U.card := by
      rw [← sum_deg_U (fun e he => hXloop e (Finset.mem_filter.1 he).1) U
        (fun e he x hx => hGS e (Finset.mem_union_right _ he) x hx), Finset.sum_congr rfl hMdeg,
        Finset.sum_const, smul_eq_mul, mul_one]
    have hc1 : ((L ∪ M) ∪ star a U).card = L.card + M.card + U.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hLM, card_star]
      rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_of_subset_right ?_ hLX, ?_⟩
      · rw [hXeq]; exact Finset.subset_union_right
      · rw [Finset.disjoint_left]
        intro e he hs
        obtain ⟨v, -, rfl⟩ := mem_star.1 hs
        exact (Finset.mem_filter.1 he).2 (Sym2.mem_mk_left _ _)
    rw [hc1] at hs
    rw [hall]
    congr 1
    omega
  · rw [hK]
    exact (isDecomp_cycs hYc hYn).append hD hdisj

end Apex

end O5
end Alspach
