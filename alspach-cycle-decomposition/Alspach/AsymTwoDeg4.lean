module

public import Alspach.AsymChainLocal

@[expose] public section

/-!
# Asym Lemma 2.11, plain and V's `U`-local form, `n` odd

Bryant-Horsley 2010, Lemma 2.11 (p. 1264): an `(M)*`-packing of `K_n` whose leave `L` has size
`e = m₁ + m₂ ≤ n + 1` (`m₁, m₂ ≥ 3`), exactly one non-trivial component, exactly two vertices of
degree 4 and every other vertex of degree 2 or 0 gives an `(M, m₁, m₂)*`-decomposition.
V (BHP 2014, §5.1, Lemma 27) states it `U`-locally: the leave lies in `U`, the size bound is
replaced by "some vertex of `U` has degree 0 when `3 ∈ {m₁, m₂}`", and the decomposition is
equivalent to `P` off `U`.

Lean forms (cycle packings of `K_V`, so `n = |V|` odd, as for `asym_2_3`):
* "exactly one non-trivial component": `OneComp L`; "exactly two vertices of degree 4, every other
  vertex degree 2 or 0": `u ≠ v`, `deg L u = 4`, `deg L v = 4`, `∀ w ≠ u, v, deg L w ∈ {0, 2}`;
  "size e": `L.card = m₁ + m₂`; "`deg_L(x) = 0` for `x ∉ U`": `LeaveIn U P`.
* `(M, m₁, m₂)*`-decomposition: `Q ++ [D₁, D₂]` decomposes `K_V`, `Q` has the lengths of `P`,
  `|D₁| = m₁`, `|D₂| = m₂` (the shape of `asym_2_9_local`, `LongLemma12`).

Main results: `asym_2_11_local` (V Lemma 27), `asym_2_11` (Asym 2.11).

Route (the paper's):
* Case (2), `u`, `v` not adjacent: a `u`-`v` path `u, x1, x2, …, v` in `L` (`exists_path`, from
  `OneComp`). If `ux2 ∈ L` the path shortens; otherwise the `(x1, u)`-switch with origin `x2`
  (the paper's switch read from the `u` end) keeps every degree, keeps one component
  (`oneComp_reroute`) and makes `ux2` an edge (`reduce_adj`, induction on the path).
* Case (1): `classify_two_adj_deg4` (CHN): a `(1, a, b, c)`-diamond or an `(a, b, c)`-chain.
  (1b) `m₁, m₂ ≥ 4`: 2.9 and 2.10 alternately (`diamond_loop`, induction on `a`) until `a ≤ 3`,
  then the 4-cycle (`uv` plus the `a`-path) and the rest share `u`, `v`: Lemma 2.2
  (`finish_pair_local`; `diamond_finish`). (1a) `3 ∈ {m₁, m₂}`: a chain goes to a diamond by
  2.10 (run with `U \ {y}`, so the isolated `y` stays isolated); on the diamond the `(u, y)`-switch
  with origin `v` gives a 2-chain whatever its terminus (`diamond_switch`, `reroute_chain`), and
  2.8 (`asym_2_8_local`) finishes.
* The isolated vertex for the plain form: `exists_isolated` (handshake `sum_deg`: if every vertex
  had degree ≥ 2, `2e ≥ 2n + 4`, against `e ≤ n + 1`).
-/

namespace Alspach

section A211

variable {V : Type*} [DecidableEq V]

/-! ## Graph facts -/

theorem edges_of_deg_two {L : Finset (Sym2 V)} {w : V} {a b : Sym2 V} (hd : deg L w = 2)
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) (hwa : w ∈ a) (hwb : w ∈ b) :
    ∀ e ∈ L, w ∈ e → e = a ∨ e = b := by
  intro e he hwe
  have hsub : ({a, b} : Finset (Sym2 V)) ⊆ L.filter (fun e => w ∈ e) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨ha, hwa⟩
    · exact Finset.mem_filter.2 ⟨hb, hwb⟩
  have heq : ({a, b} : Finset (Sym2 V)) = L.filter (fun e => w ∈ e) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_pair hab]
    unfold deg at hd
    omega
  have : e ∈ ({a, b} : Finset (Sym2 V)) := by
    rw [heq]; exact Finset.mem_filter.2 ⟨he, hwe⟩
  simpa using this

/-- Rerouting keeps one component: `L'` is `L` with `a1`, `a2` replaced by `b1`, `b2`, where an
edge `g` of `L'` meets `b1` and `b2`, and every end of `a1`, `a2` lies on `g`, `b1` or `b2`. -/
theorem oneComp_reroute {L L' : Finset (Sym2 V)} (hc : OneComp L) {g a1 a2 b1 b2 : Sym2 V}
    (hL' : ∀ e, e ∈ L' ↔ (e ∈ L ∧ e ≠ a1 ∧ e ≠ a2) ∨ e = b1 ∨ e = b2)
    (hg : g ∈ L') (ha1 : a1 ∈ L) (ha2 : a2 ∈ L)
    (hb1 : ∃ x ∈ b1, x ∈ g) (hb2 : ∃ x ∈ b2, x ∈ g)
    (hv1 : ∀ x ∈ a1, x ∈ g ∨ x ∈ b1 ∨ x ∈ b2) (hv2 : ∀ x ∈ a2, x ∈ g ∨ x ∈ b1 ∨ x ∈ b2) :
    OneComp L' := by
  have claim : ∀ K M : Finset (Sym2 V), K ∪ M = L' → (∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∉ f) →
      g ∈ K → M = ∅ := by
    intro K M hKM hsep hgK
    have inK : ∀ b, b ∈ L' → (∃ x ∈ b, x ∈ g) → b ∈ K := by
      intro b hb hbg
      have : b ∈ K ∪ M := by rw [hKM]; exact hb
      rcases Finset.mem_union.1 this with h | h
      · exact h
      · obtain ⟨x, hx1, hxg⟩ := hbg
        exact absurd hx1 (hsep g hgK b h x hxg)
    have hb1K : b1 ∈ K := inK b1 ((hL' b1).2 (Or.inr (Or.inl rfl))) hb1
    have hb2K : b2 ∈ K := inK b2 ((hL' b2).2 (Or.inr (Or.inr rfl))) hb2
    have hML : ∀ f ∈ M, f ∈ L := by
      intro f hf
      have hfL' : f ∈ L' := by rw [← hKM]; exact Finset.mem_union_right _ hf
      rcases (hL' f).1 hfL' with ⟨h, -, -⟩ | rfl | rfl
      · exact h
      · obtain ⟨x, hx1, -⟩ := hb1
        exact absurd hx1 (hsep _ hb1K _ hf x hx1)
      · obtain ⟨x, hx1, -⟩ := hb2
        exact absurd hx1 (hsep _ hb2K _ hf x hx1)
    have hKv : ∀ x, (x ∈ g ∨ x ∈ b1 ∨ x ∈ b2) → ∀ f ∈ M, x ∉ f := by
      rintro x (h | h | h) f hf
      · exact hsep g hgK f hf x h
      · exact hsep b1 hb1K f hf x h
      · exact hsep b2 hb2K f hf x h
    have h0 : (K.filter (· ∈ L) ∪ {a1, a2}) ∪ M = L := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((⟨-, h⟩ | h | h) | h)
        · exact h
        · rw [h]; exact ha1
        · rw [h]; exact ha2
        · exact hML e h
      · intro he
        by_cases e1 : e = a1
        · exact Or.inl (Or.inr (Or.inl e1))
        by_cases e2 : e = a2
        · exact Or.inl (Or.inr (Or.inr e2))
        have : e ∈ K ∪ M := by rw [hKM]; exact (hL' e).2 (Or.inl ⟨he, e1, e2⟩)
        rcases Finset.mem_union.1 this with h | h
        · exact Or.inl (Or.inl ⟨h, he⟩)
        · exact Or.inr h
    have hsep0 : ∀ e ∈ K.filter (· ∈ L) ∪ {a1, a2}, ∀ f ∈ M, ∀ a ∈ e, a ∉ f := by
      intro e he f hf x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with ⟨h, -⟩ | rfl | rfl
      · exact hsep e h f hf x hx
      · exact hKv x (hv1 x hx) f hf
      · exact hKv x (hv2 x hx) f hf
    rcases hc.2 _ M h0 hsep0 with h | h
    · exfalso
      have : a1 ∈ K.filter (· ∈ L) ∪ {a1, a2} := by simp
      rw [h] at this
      simp at this
    · exact h
  refine ⟨⟨g, hg⟩, fun K M hKM hsep => ?_⟩
  have : g ∈ K ∪ M := by rw [hKM]; exact hg
  rcases Finset.mem_union.1 this with h | h
  · exact Or.inr (claim K M hKM hsep h)
  · exact Or.inl (claim M K (by rw [Finset.union_comm]; exact hKM)
      (fun e he f hf a ha haf => hsep f hf e he a haf ha) h)

/-- A vertex of a list with at least two entries lies on one of its path edges. -/
theorem exists_pe_of_mem {w : V} (l : List V) (hl : 2 ≤ l.length) (hw : w ∈ l) :
    ∃ e ∈ pe l, w ∈ e := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp at hl
    · rw [pe_cons_cons]
      rcases List.mem_cons.1 hw with hwa | hw
      · exact ⟨s(a, b), List.mem_cons_self .., by rw [hwa]; exact Sym2.mem_mk_left _ _⟩
      · rcases t with _ | ⟨c, t⟩
        · rw [List.mem_singleton] at hw
          exact ⟨s(a, b), List.mem_cons_self .., by rw [hw]; exact Sym2.mem_mk_right _ _⟩
        · obtain ⟨e, he, hwe⟩ := ih (by simp) hw
          exact ⟨e, List.mem_cons_of_mem _ he, hwe⟩

/-- A walk in the graph of `L` gives a vertex list whose path edges lie in `L`. -/
theorem walk_pe {L : Finset (Sym2 V)} {a b : V}
    (q : (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Walk a b) :
    ∃ m, q.support = a :: m ∧ (∀ e ∈ pe (a :: m), e ∈ L) ∧
      ((m = [] ∧ a = b) ∨ ∃ m', m = m' ++ [b]) := by
  induction q with
  | nil => exact ⟨[], rfl, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | @cons a c b h q ih =>
    obtain ⟨m, hs, he, hend⟩ := ih
    refine ⟨c :: m, by rw [SimpleGraph.Walk.support_cons, hs], ?_, ?_⟩
    · intro e hmem
      rw [pe_cons_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1
      · exact he e hmem
    · right
      rcases hend with ⟨rfl, rfl⟩ | ⟨m', rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨c :: m', rfl⟩

/-- One non-trivial component: any two vertices on edges are joined by a path in `L`. -/
theorem exists_path {L : Finset (Sym2 V)} (hL : NoLoop L) (hc : OneComp L) {u v : V}
    (huv : u ≠ v) (hu : ∃ e ∈ L, u ∈ e) (hv : ∃ e ∈ L, v ∈ e) :
    ∃ m : List V, (u :: (m ++ [v])).Nodup ∧ ∀ e ∈ pe (u :: (m ++ [v])), e ∈ L := by
  classical
  have hadj : ∀ x y, s(x, y) ∈ L →
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u x →
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u y := by
    intro x y hxy hx
    by_cases h : x = y
    · rw [← h]; exact hx
    · exact hx.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 hxy, h⟩))
  have hall : ∀ e ∈ L, ∀ x ∈ e,
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u x →
      ∀ z ∈ e, (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u z := by
    intro e he x hx hr z hz
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hx
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hr
    · exact hadj _ _ he hr
  have hsep : ∀ e ∈ L.filter (fun e => ∀ x ∈ e,
        (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u x),
      ∀ f ∈ L.filter (fun e => ¬ ∀ x ∈ e,
        (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u x),
      ∀ a ∈ e, a ∉ f := by
    intro e he f hf a hae haf
    rw [Finset.mem_filter] at he hf
    exact hf.2 (hall f hf.1 a haf (he.2 a hae))
  have hreach : (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u v := by
    obtain ⟨e0, he0, hue0⟩ := hu
    have hK : e0 ∈ L.filter (fun e => ∀ x ∈ e,
        (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u x) :=
      Finset.mem_filter.2 ⟨he0, hall e0 he0 u hue0 (SimpleGraph.Reachable.refl _)⟩
    rcases hc.2 _ _ (by ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto) hsep with h | h
    · rw [h] at hK; simp at hK
    · obtain ⟨e1, he1, hve1⟩ := hv
      by_contra hn
      have : e1 ∈ L.filter (fun e => ¬ ∀ x ∈ e,
          (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).Reachable u x) :=
        Finset.mem_filter.2 ⟨he1, fun h' => hn (h' v hve1)⟩
      rw [h] at this; simp at this
  obtain ⟨p⟩ := hreach
  obtain ⟨m, hs, he, hend⟩ := walk_pe p.bypass
  rcases hend with ⟨-, h⟩ | ⟨m', rfl⟩
  · exact absurd h huv
  · exact ⟨m', by rw [← hs]; exact (p.bypass_isPath).support_nodup, he⟩

/-! ## Counting -/

theorem card_filter_mem_sym2 [Fintype V] {e : Sym2 V} (he : ¬ e.IsDiag) :
    (Finset.univ.filter (fun w => w ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rw [show Finset.univ.filter (fun w => w ∈ s(a, b)) = {a, b} by
      ext w; simp [Sym2.mem_iff]]
    exact Finset.card_pair hab

/-- Handshake: the degrees of a loopless edge set sum to twice its size. -/
theorem sum_deg [Fintype V] (L : Finset (Sym2 V)) (hL : NoLoop L) :
    ∑ w, deg L w = 2 * L.card := by
  unfold deg
  calc ∑ w, (L.filter (fun e => w ∈ e)).card
      = ∑ w, ∑ e ∈ L, (if w ∈ e then 1 else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]
    _ = ∑ e ∈ L, ∑ w, (if w ∈ e then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ L, 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.card_filter]
        exact card_filter_mem_sym2 (hL e he)
    _ = 2 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Asym 2.11, Case (1a): "let `y` be an isolated vertex in `L†` (one must exist since
`e ≤ n + 1`)". -/
theorem exists_isolated [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L) {u v : V}
    (huv : u ≠ v) (hu : deg L u = 4) (hv : deg L v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v → deg L w = 0 ∨ deg L w = 2)
    (hcard : L.card ≤ Fintype.card V + 1) : ∃ y, deg L y = 0 := by
  by_contra hno
  push_neg at hno
  have hle : ∑ w : V, (2 + (if w = u then 2 else 0) + (if w = v then 2 else 0)) ≤
      ∑ w, deg L w := by
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hwu : w = u
    · rw [hwu]; simp [huv, hu]
    by_cases hwv : w = v
    · rw [hwv]; simp [Ne.symm huv, hv]
    rcases h02 w hwu hwv with h | h
    · exact absurd h (hno w)
    · simp [hwu, hwv, h]
  rw [sum_deg L hL] at hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hle
  omega

/-! ## Diamonds -/

theorem IsDiamond.card' {L : Finset (Sym2 V)} {a b c : ℕ} (h : IsDiamond L 1 a b c) :
    L.card = a + b + c + 1 := by
  obtain ⟨u, v, W, X, Y, Z, hW, hX, hY, hZ, -, hEn, rfl⟩ := h
  rw [List.toFinset_card_of_nodup hEn]
  simp only [diamondEdges, List.length_append, length_pe, List.length_singleton,
    List.length_cons, List.length_nil] at *
  omega

/-- A `(1, a, b, c)`-diamond is an `(a+1)`-cycle and a `(b+c)`-cycle through `u` and `v`. -/
theorem diamond_pair {L : Finset (Sym2 V)} {a b c : ℕ} (h : IsDiamond L 1 a b c) (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ d1 d2 : List V, IsCycleList d1 ∧ IsCycleList d2 ∧ d1.length = a + 1 ∧
      d2.length = b + c ∧ Disjoint (cyc d1) (cyc d2) ∧ L = cyc d1 ∪ cyc d2 ∧
      2 ≤ (d1.toFinset ∩ d2.toFinset).card := by
  obtain ⟨u, v, W, X, Y, Z, hW, hX, hY, hZ, hnd, hEn, rfl⟩ := h
  have hW0 : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hW0
  have hperm : (cycleEdges (u :: (X ++ v :: [])) ++ cycleEdges (u :: (Y ++ v :: Z.reverse))).Perm
      (diamondEdges u v [] X Y Z) := by
    rw [cycleEdges_two, cycleEdges_two,
      show v :: (Z.reverse ++ [u]) = (u :: (Z ++ [v])).reverse by simp, pe_reverse]
    simp only [diamondEdges, List.nil_append, pe_cons_cons, pe_single]
    rw [Sym2.eq_swap (a := v) (b := u), List.perm_iff_count]
    count_tac
  have hE := hperm.nodup_iff.2 hEn
  have huv : u ≠ v := ne_of_count_le hnd (by count_tac)
  refine ⟨u :: (X ++ v :: []), u :: (Y ++ v :: Z.reverse),
    ⟨nodup_of_count_le hnd (by count_tac), by len_tac⟩,
    ⟨nodup_of_count_le hnd (by count_tac), by len_tac⟩, by len_tac, by len_tac, ?_, ?_,
    two_le_inter huv (by simp) (by simp) (by simp) (by simp)⟩
  · exact Finset.disjoint_left.2 fun e h1 h2 =>
      List.disjoint_of_nodup_append hE (mem_cyc.1 h1) (mem_cyc.1 h2)
  · rw [List.toFinset_eq_of_perm _ _ hperm.symm, List.toFinset_append]
    rfl

/-- Asym 2.11 (1a): rerouting two diamond paths through the isolated vertex `y`. The leave is
the edges `uv`, `ut`, the path `t … v` and the two `u`-`v` paths through `Y`, `Z`; replacing `uv`,
`ut` by `yv`, `yt` gives the 2-chain `(y, t, …, v) · (v, Z reversed, u, Y)`. -/
theorem reroute_chain {L : Finset (Sym2 V)} {u v y t : V} {T Y Z : List V}
    (hnd : (u :: v :: (t :: T ++ Y ++ Z)).Nodup) (hy : y ∉ u :: v :: (t :: T ++ Y ++ Z))
    (hYZ : 1 ≤ Y.length + Z.length)
    (hE : (s(u, v) :: s(u, t) :: (pe (t :: (T ++ [v])) ++ pe (u :: (Y ++ [v])) ++
      pe (u :: (Z ++ [v])))).Nodup)
    (hL : L = (s(u, v) :: s(u, t) :: (pe (t :: (T ++ [v])) ++ pe (u :: (Y ++ [v])) ++
      pe (u :: (Z ++ [v])))).toFinset) :
    IsChain (symmDiff L {s(u, v), s(y, v), s(u, t), s(y, t)})
      [T.length + 3, Y.length + Z.length + 2] := by
  have hN : (y :: u :: v :: (t :: T ++ Y ++ Z)).Nodup := List.nodup_cons.2 ⟨hy, hnd⟩
  have hyu : y ≠ u := ne_of_count_le hN (by count_tac)
  have hyv : y ≠ v := ne_of_count_le hN (by count_tac)
  have hyt : y ≠ t := ne_of_count_le hN (by count_tac)
  have nyT : y ∉ t :: (T ++ [v]) := not_mem_of_count_le hN (by count_tac)
  have nyY : y ∉ u :: (Y ++ [v]) := not_mem_of_count_le hN (by count_tac)
  have nyZ : y ∉ u :: (Z ++ [v]) := not_mem_of_count_le hN (by count_tac)
  have hmL : ∀ e, e ∈ L ↔ e = s(u, v) ∨ e = s(u, t) ∨ e ∈ pe (t :: (T ++ [v])) ∨
      e ∈ pe (u :: (Y ++ [v])) ∨ e ∈ pe (u :: (Z ++ [v])) := by
    intro e
    rw [hL, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append, or_assoc]
  have huvL : s(u, v) ∈ L := (hmL _).2 (Or.inl rfl)
  have hutL : s(u, t) ∈ L := (hmL _).2 (Or.inr (Or.inl rfl))
  have hyvL : s(y, v) ∉ L := by
    rw [hmL]
    rintro (h | h | h | h | h)
    · exact s_ne_left hyu hyv h
    · exact s_ne_left hyu hyt h
    · exact not_mem_pe_left nyT h
    · exact not_mem_pe_left nyY h
    · exact not_mem_pe_left nyZ h
  have hytL : s(y, t) ∉ L := by
    rw [hmL]
    rintro (h | h | h | h | h)
    · exact s_ne_left hyu hyv h
    · exact s_ne_left hyu hyt h
    · exact not_mem_pe_left nyT h
    · exact not_mem_pe_left nyY h
    · exact not_mem_pe_left nyZ h
  have hn := fun (l : List (Sym2 V)) (f : Sym2 V)
      (hc : ∀ e, (f :: l).count e ≤ (s(u, v) :: s(u, t) :: (pe (t :: (T ++ [v])) ++
        pe (u :: (Y ++ [v])) ++ pe (u :: (Z ++ [v])))).count e) => not_mem_of_count_le hE hc
  have a1 := hn (pe (t :: (T ++ [v]))) (s(u, v)) (by count_tac)
  have a2 := hn (pe (u :: (Y ++ [v]))) (s(u, v)) (by count_tac)
  have a3 := hn (pe (u :: (Z ++ [v]))) (s(u, v)) (by count_tac)
  have b1 := hn (pe (t :: (T ++ [v]))) (s(u, t)) (by count_tac)
  have b2 := hn (pe (u :: (Y ++ [v]))) (s(u, t)) (by count_tac)
  have b3 := hn (pe (u :: (Z ++ [v]))) (s(u, t)) (by count_tac)
  have hmA : ∀ e, e ∈ cyc ((y :: t :: T) ++ [v]) ↔
      e = s(y, t) ∨ e ∈ pe (t :: (T ++ [v])) ∨ e = s(v, y) := by
    intro e
    rw [List.cons_append, mem_cyc_snoc, List.cons_append, pe_cons_cons, List.mem_cons, or_assoc]
  have hmB : ∀ e, e ∈ cyc (v :: (Z.reverse ++ u :: Y)) ↔
      e ∈ pe (u :: (Z ++ [v])) ∨ e ∈ pe (u :: (Y ++ [v])) := by
    intro e
    rw [mem_cyc, cycleEdges_two, List.mem_append,
      show v :: (Z.reverse ++ [u]) = (u :: (Z ++ [v])).reverse by simp, pe_reverse,
      List.mem_reverse]
  refine isChain_two_iff.2 ⟨y :: t :: T, v, Z.reverse ++ u :: Y, by first | len_tac | simp, by len_tac, by len_tac,
    by len_tac, nodup_of_count_le hN (by count_tac), ?_⟩
  ext e
  rw [mem_symmDiff4, Finset.mem_union, hmA, hmB, hmL]
  constructor
  · rintro (⟨h | h | h | h | h, n1, n2, n3, n4⟩ | ⟨hn', h | h | h | h⟩)
    · exact absurd h n1
    · exact absurd h n3
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact absurd (Or.inl h) hn'
    · exact Or.inl (Or.inr (Or.inr (by rw [h, Sym2.eq_swap])))
    · exact absurd (Or.inr (Or.inl h)) hn'
    · exact Or.inl (Or.inl h)
  · rintro ((h | h | h) | (h | h))
    · refine Or.inr ⟨?_, Or.inr (Or.inr (Or.inr h))⟩
      rw [← hmL, h]; exact hytL
    · refine Or.inl ⟨Or.inr (Or.inr (Or.inl h)), fun h' => a1 (by rw [← h']; exact h), fun h' => ?_,
        fun h' => b1 (by rw [← h']; exact h), fun h' => ?_⟩
      · exact not_mem_pe_left (b := v) nyT (h' ▸ h)
      · exact not_mem_pe_left (b := t) nyT (h' ▸ h)
    · refine Or.inr ⟨?_, Or.inr (Or.inl (by rw [h, Sym2.eq_swap]))⟩
      rw [← hmL, h, Sym2.eq_swap]; exact hyvL
    · refine Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), fun h' => a3 (by rw [← h']; exact h), fun h' => ?_,
        fun h' => b3 (by rw [← h']; exact h), fun h' => ?_⟩
      · exact not_mem_pe_left (b := v) nyZ (h' ▸ h)
      · exact not_mem_pe_left (b := t) nyZ (h' ▸ h)
    · refine Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), fun h' => a2 (by rw [← h']; exact h), fun h' => ?_,
        fun h' => b2 (by rw [← h']; exact h), fun h' => ?_⟩
      · exact not_mem_pe_left (b := v) nyY (h' ▸ h)
      · exact not_mem_pe_left (b := t) nyY (h' ▸ h)

variable [Fintype V]

/-! ## The decomposition, `U`-local -/

/-- An `(M, m₁, m₂)*`-decomposition from `P`, equivalent to `P` off `U`, new cycles in `U`. -/
def DecLoc (U : Set V) (P : List (List V)) (m₁ m₂ : ℕ) : Prop :=
  ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
    Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ ∧
    (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U P Q

theorem decLoc_step {U : Set V} {P P' : List (List V)} {m₁ m₂ : ℕ}
    (hl : P'.map List.length = P.map List.length) (hE : EquivOff U P P')
    (h : DecLoc U P' m₁ m₂) : DecLoc U P m₁ m₂ := by
  obtain ⟨Q, D₁, D₂, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Q, D₁, D₂, h1, h2.trans hl, h3, h4, h5, h6, hE.trans h7⟩

theorem decLoc_mono {U U' : Set V} {P : List (List V)} {m₁ m₂ : ℕ} (h : DecLoc U' P m₁ m₂)
    (hs : U' ⊆ U) : DecLoc U P m₁ m₂ := by
  obtain ⟨Q, D₁, D₂, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Q, D₁, D₂, h1, h2, h3, h4, fun x hx => hs (h5 x hx), fun x hx => hs (h6 x hx),
    h7.mono (Set.compl_subset_compl.2 hs)⟩

theorem leaveIn_mono {U U' : Set V} {P : List (List V)} (h : LeaveIn U' P) (hs : U' ⊆ U) :
    LeaveIn U P := fun e he x hx => hs (h e he x hx)

theorem iso_of_deg {L : Finset (Sym2 V)} {y : V} (h : deg L y = 0) : ∀ e ∈ L, y ∉ e := by
  intro e he hy
  have := deg_pos_iff.2 ⟨e, he, hy⟩
  omega

/-- A diamond with `a ≤ m - 1`: the `(a+1)`-cycle and the `(b+c)`-cycle share `u`, `v`; Lemma 2.2
(`finish_pair_local`). -/
theorem diamond_finish (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {a b c m₁ m₂ : ℕ}
    (hD : IsDiamond (leave (completeEdges V) P) 1 a b c) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h1 : a + 1 ≤ m₁) (h2 : a + 1 ≤ m₂) (hm : m₁ + m₂ = a + b + c + 1) : DecLoc U P m₁ m₂ := by
  obtain ⟨d1, d2, hd1, hd2, hl1, hl2, hdj, hL, hsh⟩ := diamond_pair hD ha hb hc
  exact finish_pair_local U hP hU hd1 hd2 hdj hL hsh (by omega) (by omega) (by omega)

/-- Asym 2.11, Case (1b): alternate 2.9 and 2.10 (induction on the diamond's path `a`). -/
theorem diamond_loop (U : Set V) {m₁ m₂ : ℕ} (hm₁ : 4 ≤ m₁) (hm₂ : 4 ≤ m₂) :
    ∀ (a : ℕ) (P : List (List V)) (b c : ℕ), IsPacking (completeEdges V) P → LeaveIn U P →
      IsDiamond (leave (completeEdges V) P) 1 a b c → 2 ≤ a → 2 ≤ b → 2 ≤ c →
      m₁ + m₂ = a + b + c + 1 → DecLoc U P m₁ m₂ := by
  intro a
  induction a with
  | zero => intro P b c _ _ _ ha; omega
  | succ a ih =>
    intro P b c hP hU hD ha hb hc hm
    by_cases ha3 : a + 1 ≤ 3
    · exact diamond_finish U hP hU hD ha hb hc (by omega) (by omega) hm
    · rcases asym_2_9_local U hP hU (by omega : 4 ≤ a + 1) hb hc hm hm₁ hm₂ hD with
        hd | ⟨P', hP', hl, hC, hU', hE'⟩
      · exact hd
      · rcases asym_2_10_local U hP' hU' (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) (by omega)
          hC with hd | ⟨P'', hP'', hl', hD', hU'', hE''⟩
        · exact decLoc_step hl hE' hd
        · have hD2 : IsDiamond (leave (completeEdges V) P'') 1 a b (c + 1) := by
            simpa using hD'
          exact decLoc_step hl hE' (decLoc_step hl' hE''
            (ih P'' b (c + 1) hP'' hU'' hD2 (by omega) hb (by omega) (by omega)))

/-- Asym 2.11, Case (1a), the switch: a `(1, a, b, c)`-diamond leave and an isolated `y ∈ U`.
The `(u, y)`-switch with origin `v` turns the leave into a `(p, q)`-chain, `p + q = e`, whatever
its terminus (one of the other three neighbours of `u`). -/
theorem diamond_switch (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {y : V} (hyU : y ∈ U) (hy0 : ∀ e ∈ leave (completeEdges V) P, y ∉ e)
    {a b c : ℕ} (hD : IsDiamond (leave (completeEdges V) P) 1 a b c) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) :
    ∃ (P' : List (List V)) (p q : ℕ), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ LeaveIn U P' ∧ EquivOff U P P' ∧
      p + q = a + b + c + 1 ∧ IsChain (leave (completeEdges V) P') [p, q] := by
  obtain ⟨u, v, W, X, Y, Z, hW, hX, hY, hZ, hnd, hEn, hL⟩ := hD
  have hW0 : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hW0
  obtain ⟨x1, X', rfl⟩ : ∃ x1 X', X = x1 :: X' := by
    rcases X with _ | ⟨x1, X'⟩
    · simp at hX; omega
    · exact ⟨x1, X', rfl⟩
  obtain ⟨y1, Y', rfl⟩ : ∃ y1 Y', Y = y1 :: Y' := by
    rcases Y with _ | ⟨y1, Y'⟩
    · simp at hY; omega
    · exact ⟨y1, Y', rfl⟩
  obtain ⟨z1, Z', rfl⟩ : ∃ z1 Z', Z = z1 :: Z' := by
    rcases Z with _ | ⟨z1, Z'⟩
    · simp at hZ; omega
    · exact ⟨z1, Z', rfl⟩
  simp only [List.length_cons] at hX hY hZ
  set L := leave (completeEdges V) P with hLdef
  have hmL : ∀ e, e ∈ L ↔ e = s(u, v) ∨
      (e = s(u, x1) ∨ e ∈ pe (x1 :: (X' ++ [v]))) ∨ (e = s(u, y1) ∨ e ∈ pe (y1 :: (Y' ++ [v]))) ∨
      (e = s(u, z1) ∨ e ∈ pe (z1 :: (Z' ++ [v]))) := by
    intro e
    rw [hL, List.mem_toFinset]
    simp only [diamondEdges, List.nil_append, List.cons_append, pe_cons_cons, pe_single,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  -- vertices
  have huv : u ≠ v := ne_of_count_le hnd (by count_tac)
  have nuX : u ∉ x1 :: (X' ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have nuY : u ∉ y1 :: (Y' ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have nuZ : u ∉ z1 :: (Z' ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have huvL : s(u, v) ∈ L := (hmL _).2 (Or.inl rfl)
  have hyu : y ≠ u := fun h => hy0 _ huvL (by rw [h]; exact Sym2.mem_mk_left _ _)
  have hyv : y ≠ v := fun h => hy0 _ huvL (by rw [h]; exact Sym2.mem_mk_right _ _)
  -- `y` is off the diamond: every diamond vertex lies on a leave edge
  have hoff : ∀ (w : V) (l : List V), (∀ e ∈ pe (u :: (l ++ [v])), e ∈ L) → w ∈ l → w ≠ y := by
    intro w l hl hw hwy
    obtain ⟨e, he, hwe⟩ := exists_pe_of_mem (w := w) (u :: (l ++ [v])) (by len_tac) (by simp [hw])
    exact hy0 e (hl e he) (hwy ▸ hwe)
  have hXL : ∀ e ∈ pe (u :: (x1 :: X' ++ [v])), e ∈ L := by
    intro e he
    rw [List.cons_append, pe_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact (hmL _).2 (Or.inr (Or.inl (Or.inl rfl)))
    · exact (hmL _).2 (Or.inr (Or.inl (Or.inr he)))
  have hYL : ∀ e ∈ pe (u :: (y1 :: Y' ++ [v])), e ∈ L := by
    intro e he
    rw [List.cons_append, pe_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact (hmL _).2 (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
    · exact (hmL _).2 (Or.inr (Or.inr (Or.inl (Or.inr he))))
  have hZL : ∀ e ∈ pe (u :: (z1 :: Z' ++ [v])), e ∈ L := by
    intro e he
    rw [List.cons_append, pe_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact (hmL _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact (hmL _).2 (Or.inr (Or.inr (Or.inr (Or.inr he))))
  have hyX : ∀ w ∈ x1 :: X', w ≠ y := fun w hw => hoff w _ hXL hw
  have hyY : ∀ w ∈ y1 :: Y', w ≠ y := fun w hw => hoff w _ hYL hw
  have hyZ : ∀ w ∈ z1 :: Z', w ≠ y := fun w hw => hoff w _ hZL hw
  have hyall : ∀ (l : List V), (∀ w ∈ l, w ∈ x1 :: X' ∨ w ∈ y1 :: Y' ∨ w ∈ z1 :: Z') →
      y ∉ u :: v :: l := by
    intro l hl hm
    rcases List.mem_cons.1 hm with h | hm
    · exact hyu h
    rcases List.mem_cons.1 hm with h | hm
    · exact hyv h
    rcases hl y hm with h | h | h
    · exact hyX y h rfl
    · exact hyY y h rfl
    · exact hyZ y h rfl
  -- the switch
  have hZ0 : InZ L u y v :=
    ⟨Ne.symm huv, Ne.symm hyv, Or.inl ⟨huvL, fun h => hy0 _ h (Sym2.mem_mk_left _ _)⟩⟩
  obtain ⟨P', hP', hlen, heq, hZt, htv, hL', -⟩ := switch_spec (Ne.symm hyu) hP hZ0
  generalize htd : pairZ u y P v = t at hZt htv hL'
  obtain ⟨htu, hty, hxor⟩ := hZt
  have hutL : s(u, t) ∈ L := by
    rcases hxor with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (fun h' => hy0 _ h' (Sym2.mem_mk_left _ _))
  have huU : u ∈ U := hU _ huvL u (Sym2.mem_mk_left _ _)
  have hvU : v ∈ U := hU _ huvL v (Sym2.mem_mk_right _ _)
  have htU : t ∈ U := hU _ hutL t (Sym2.mem_mk_right _ _)
  have hUP' : LeaveIn U P' := fun e he => by
    rw [hL'] at he
    exact Loc.leaveIn_symmDiff hU (Loc.four_in huU hyU hvU htU) e he
  have hEqU : EquivOff U P P' := Loc.equivOff_of_switch huU hyU heq
  -- the terminus is a neighbour of `u` other than `v`
  have ht : t = x1 ∨ t = y1 ∨ t = z1 := by
    rcases (hmL _).1 hutL with h | (h | h) | (h | h) | (h | h)
    · exact absurd (Sym2.congr_right.1 h) htv
    · exact Or.inl (Sym2.congr_right.1 h)
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) nuX
    · exact Or.inr (Or.inl (Sym2.congr_right.1 h))
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) nuY
    · exact Or.inr (Or.inr (Sym2.congr_right.1 h))
    · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) nuZ
  have hDE : diamondEdges u v [] (x1 :: X') (y1 :: Y') (z1 :: Z') =
      s(u, v) :: (s(u, x1) :: pe (x1 :: (X' ++ [v])) ++ (s(u, y1) :: pe (y1 :: (Y' ++ [v]))) ++
        (s(u, z1) :: pe (z1 :: (Z' ++ [v])))) := by
    simp only [diamondEdges, List.nil_append, List.cons_append, pe_cons_cons, pe_single,
      List.append_assoc]
  rw [hDE] at hEn hL
  rcases ht with ht | ht | ht
  · -- terminus `x1`: reroute the `X` path
    subst ht
    have hperm : (s(u, v) :: s(u, t) :: (pe (t :: (X' ++ [v])) ++ pe (u :: (y1 :: Y' ++ [v])) ++
        pe (u :: (z1 :: Z' ++ [v])))).Perm (s(u, v) :: (s(u, t) :: pe (t :: (X' ++ [v])) ++
        (s(u, y1) :: pe (y1 :: (Y' ++ [v]))) ++ (s(u, z1) :: pe (z1 :: (Z' ++ [v]))))) := by
      simp only [List.cons_append, pe_cons_cons]
      first | done | exact List.Perm.refl _ | (rw [List.perm_iff_count]; count_tac)
    have hC := reroute_chain (L := L) (y := y) (T := X') (Y := y1 :: Y') (Z := z1 :: Z')
      (nodup_of_count_le hnd (by count_tac))
      (hyall _ (fun w hw => by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto))
      (by simp only [List.length_cons]; omega) (hperm.nodup_iff.2 hEn) (by rw [hL]; exact List.toFinset_eq_of_perm _ _ hperm.symm)
    rw [← hL'] at hC
    exact ⟨P', _, _, hP', hlen, hUP', hEqU, by simp only [List.length_cons]; omega, hC⟩
  · -- terminus `y1`
    subst ht
    have hperm : (s(u, v) :: s(u, t) :: (pe (t :: (Y' ++ [v])) ++ pe (u :: (x1 :: X' ++ [v])) ++
        pe (u :: (z1 :: Z' ++ [v])))).Perm (s(u, v) :: (s(u, x1) :: pe (x1 :: (X' ++ [v])) ++
        (s(u, t) :: pe (t :: (Y' ++ [v]))) ++ (s(u, z1) :: pe (z1 :: (Z' ++ [v]))))) := by
      simp only [List.cons_append, pe_cons_cons]
      first | done | exact List.Perm.refl _ | (rw [List.perm_iff_count]; count_tac)
    have hC := reroute_chain (L := L) (y := y) (T := Y') (Y := x1 :: X') (Z := z1 :: Z')
      (nodup_of_count_le hnd (by count_tac))
      (hyall _ (fun w hw => by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto))
      (by simp only [List.length_cons]; omega) (hperm.nodup_iff.2 hEn) (by rw [hL]; exact List.toFinset_eq_of_perm _ _ hperm.symm)
    rw [← hL'] at hC
    exact ⟨P', _, _, hP', hlen, hUP', hEqU, by simp only [List.length_cons]; omega, hC⟩
  · -- terminus `z1`
    subst ht
    have hperm : (s(u, v) :: s(u, t) :: (pe (t :: (Z' ++ [v])) ++ pe (u :: (x1 :: X' ++ [v])) ++
        pe (u :: (y1 :: Y' ++ [v])))).Perm (s(u, v) :: (s(u, x1) :: pe (x1 :: (X' ++ [v])) ++
        (s(u, y1) :: pe (y1 :: (Y' ++ [v]))) ++ (s(u, t) :: pe (t :: (Z' ++ [v]))))) := by
      simp only [List.cons_append, pe_cons_cons]
      first | done | exact List.Perm.refl _ | (rw [List.perm_iff_count]; count_tac)
    have hC := reroute_chain (L := L) (y := y) (T := Z') (Y := x1 :: X') (Z := y1 :: Y')
      (nodup_of_count_le hnd (by count_tac))
      (hyall _ (fun w hw => by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto))
      (by simp only [List.length_cons]; omega) (hperm.nodup_iff.2 hEn) (by rw [hL]; exact List.toFinset_eq_of_perm _ _ hperm.symm)
    rw [← hL'] at hC
    exact ⟨P', _, _, hP', hlen, hUP', hEqU, by simp only [List.length_cons]; omega, hC⟩

/-- Asym 2.11, Case (1a) on a diamond: the switch, then Lemma 2.8. -/
theorem case1a_diamond (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {y : V} (hyU : y ∈ U) (hy0 : ∀ e ∈ leave (completeEdges V) P, y ∉ e)
    {a b c m₁ m₂ : ℕ} (hD : IsDiamond (leave (completeEdges V) P) 1 a b c) (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hm : m₁ + m₂ = a + b + c + 1) (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (h3 : m₁ = 3 ∨ m₂ = 3) : DecLoc U P m₁ m₂ := by
  obtain ⟨P', p, q, hP', hl, hU', hE', hpq, hC⟩ := diamond_switch U hP hU hyU hy0 hD ha hb hc
  exact decLoc_step hl hE'
    (asym_2_8_local U hP' hU' hm₁ hm₂ (by omega) (fun _ _ => by omega) hC)

/-- Asym 2.11, Case (1): the two vertices of degree 4 are adjacent. -/
theorem case1 (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂)
    (hc : OneComp (leave (completeEdges V) P)) {u v : V}
    (huvL : s(u, v) ∈ leave (completeEdges V) P)
    (hu : deg (leave (completeEdges V) P) u = 4) (hv : deg (leave (completeEdges V) P) v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v →
      deg (leave (completeEdges V) P) w = 0 ∨ deg (leave (completeEdges V) P) w = 2)
    (hy : m₁ = 3 ∨ m₂ = 3 → ∃ y ∈ U, deg (leave (completeEdges V) P) y = 0) :
    DecLoc U P m₁ m₂ := by
  rcases classify_two_adj_deg4 (noLoop_leave P) hc huvL hu hv h02 with
    ⟨a, b, c, ha, hb, hc', hD⟩ | ⟨a, b, c, ha, hb, hc', hC⟩
  · have hcd := hD.card'
    by_cases h4 : 4 ≤ m₁ ∧ 4 ≤ m₂
    · exact diamond_loop U h4.1 h4.2 a P b c hP hU hD ha hb hc' (by omega)
    · obtain ⟨y, hyU, hy0⟩ := hy (by omega)
      exact case1a_diamond U hP hU hyU (iso_of_deg hy0) hD ha hb hc' (by omega) hm₁ hm₂
        (by omega)
  · have hcc := hC.card
    simp only [List.sum_cons, List.sum_nil] at hcc
    by_cases h4 : 4 ≤ m₁ ∧ 4 ≤ m₂
    · rcases asym_2_10_local U hP hU (m₁ := m₁) (m₂ := m₂) (by omega) hm₁ hm₂ hC with
        hd | ⟨P', hP', hl, hD', hU', hE'⟩
      · exact hd
      · exact decLoc_step hl hE' (diamond_loop U h4.1 h4.2 a P' (b - 1) c hP' hU' hD'
          (by omega) (by omega) (by omega) (by omega))
    · obtain ⟨y, hyU, hy0⟩ := hy (by omega)
      have hy0' := iso_of_deg hy0
      have hsub : U \ {y} ⊆ U := fun x hx => hx.1
      have hUy : LeaveIn (U \ {y}) P := fun e he x hx =>
        ⟨hU e he x hx, fun h => hy0' e he ((Set.mem_singleton_iff.1 h) ▸ hx)⟩
      rcases asym_2_10_local (U \ {y}) hP hUy (m₁ := m₁) (m₂ := m₂) (by omega) hm₁ hm₂ hC with
        hd | ⟨P', hP', hl, hD', hU', hE'⟩
      · exact decLoc_mono hd hsub
      · have hyP' : ∀ e ∈ leave (completeEdges V) P', y ∉ e := fun e he hye =>
          (hU' e he y hye).2 (Set.mem_singleton y)
        exact decLoc_step hl (hE'.mono (Set.compl_subset_compl.2 hsub))
          (case1a_diamond U hP' (leaveIn_mono hU' hsub) hyU hyP' hD' (by omega) (by omega)
            (by omega) (by omega) hm₁ hm₂ (by omega))

/-- Asym 2.11, Case (2): walk the two vertices of degree 4 together along a `u`-`v` path
`u :: (m ++ [v])`. Each step is the `(x1, u)`-switch with origin `x2` (or a shortcut when
`ux2 ∈ L`). Every degree is kept, the leave stays one component inside `U`, and at the end
`uv ∈ L`. -/
theorem reduce_adj (U : Set V) {u v : V} (m : List V) : ∀ (P : List (List V)),
    IsPacking (completeEdges V) P → LeaveIn U P → OneComp (leave (completeEdges V) P) →
    (∀ w, w ≠ u → w ≠ v →
      deg (leave (completeEdges V) P) w = 0 ∨ deg (leave (completeEdges V) P) w = 2) →
    (u :: (m ++ [v])).Nodup → (∀ e ∈ pe (u :: (m ++ [v])), e ∈ leave (completeEdges V) P) →
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOff U P P' ∧ LeaveIn U P' ∧
      OneComp (leave (completeEdges V) P') ∧
      (∀ w, deg (leave (completeEdges V) P') w = deg (leave (completeEdges V) P) w) ∧
      s(u, v) ∈ leave (completeEdges V) P' := by
  induction m with
  | nil =>
    intro P hP hU hc _ _ hpe
    exact ⟨P, hP, rfl, EquivOn.refl, hU, hc, fun _ => rfl, hpe _ (by simp)⟩
  | cons x1 m' ih =>
    intro P hP hU hc h02 hnd hpe
    obtain ⟨x2, r, hr⟩ : ∃ x2 r, m' ++ [v] = x2 :: r := by
      rcases h : m' ++ [v] with _ | ⟨x2, r⟩
      · simp at h
      · exact ⟨x2, r, rfl⟩
    have hpath : u :: (x1 :: m' ++ [v]) = u :: x1 :: x2 :: r := by rw [List.cons_append, hr]
    rw [hpath] at hnd hpe
    have hvr : v ∈ x2 :: r := by rw [← hr]; simp
    have hpe' : pe (u :: (m' ++ [v])) = s(u, x2) :: pe (x2 :: r) := by rw [hr, pe_cons_cons]
    have hnd' : (u :: (m' ++ [v])).Nodup := by rw [hr]; exact nodup_of_count_le hnd (by count_tac)
    have h_u_x1 : u ≠ x1 := ne_of_count_le hnd (by count_tac)
    have h_u_x2 : u ≠ x2 := ne_of_count_le hnd (by count_tac)
    have h_x1_x2 : x1 ≠ x2 := ne_of_count_le hnd (by count_tac)
    have hu_r : u ∉ x2 :: r := not_mem_of_count_le hnd (by count_tac)
    have hx1_r : x1 ∉ x2 :: r := not_mem_of_count_le hnd (by count_tac)
    have h_x1_v : x1 ≠ v := fun h => hx1_r (h ▸ hvr)
    have h_ux1L : s(u, x1) ∈ leave (completeEdges V) P := hpe _ (by simp)
    have h_x1x2L : s(x1, x2) ∈ leave (completeEdges V) P := hpe _ (by simp)
    have hrL : ∀ e ∈ pe (x2 :: r), e ∈ leave (completeEdges V) P :=
      fun e he => hpe e (by simp [he])
    by_cases hsc : s(u, x2) ∈ leave (completeEdges V) P
    · refine ih P hP hU hc h02 hnd' ?_
      rw [hpe']
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hsc
      · exact hrL e he
    -- the (x1, u)-switch with origin x2
    have hZ : InZ (leave (completeEdges V) P) x1 u x2 :=
      ⟨h_x1_x2.symm, h_u_x2.symm, Or.inl ⟨h_x1x2L, hsc⟩⟩
    obtain ⟨P', hP', hlen, heq, hZt, htne, hL', hdeg⟩ := switch_spec h_u_x1.symm hP hZ
    generalize htd : pairZ x1 u P x2 = t at hZt htne hL'
    obtain ⟨htx1, htu, hxor⟩ := hZt
    have hd2 : deg (leave (completeEdges V) P) x1 = 2 := by
      rcases h02 x1 h_u_x1.symm h_x1_v with h | h
      · have := deg_pos_iff.2 ⟨_, h_ux1L, Sym2.mem_mk_right u x1⟩
        omega
      · exact h
    have hnb := edges_of_deg_two hd2 h_ux1L h_x1x2L (s_ne_left h_u_x1 h_u_x2)
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have h_x1tL : s(x1, t) ∉ leave (completeEdges V) P := by
      intro h
      rcases hnb _ h (Sym2.mem_mk_left _ _) with h' | h'
      · rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact h_u_x1 h1.symm
        · exact htu h2
      · exact htne (Sym2.congr_right.1 h')
    have h_utL : s(u, t) ∈ leave (completeEdges V) P := by
      rcases hxor with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h h_x1tL
      · exact h
    have hiff : ∀ e, e ∈ leave (completeEdges V) P' ↔
        (e ∈ leave (completeEdges V) P ∧ e ≠ s(x1, x2) ∧ e ≠ s(u, t)) ∨
          e = s(u, x2) ∨ e = s(x1, t) := by
      intro e
      rw [hL', mem_symmDiff4]
      constructor
      · rintro (⟨h, n1, -, -, n4⟩ | ⟨hn, h | h | h | h⟩)
        · exact Or.inl ⟨h, n1, n4⟩
        · exact absurd (by rw [h]; exact h_x1x2L) hn
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (by rw [h]; exact h_utL) hn
      · rintro (⟨h, n1, n4⟩ | h | h)
        · exact Or.inl ⟨h, n1, fun h' => hsc (by rw [← h']; exact h),
            fun h' => h_x1tL (by rw [← h']; exact h), n4⟩
        · exact Or.inr ⟨by rw [h]; exact hsc, Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨by rw [h]; exact h_x1tL, Or.inr (Or.inr (Or.inl h))⟩
    have hdegall : ∀ w, deg (leave (completeEdges V) P') w = deg (leave (completeEdges V) P) w := by
      intro w
      by_cases hw1 : w = x1
      · rw [hw1, hL']
        refine deg_symmDiff_swap (a := s(x1, x2)) (b := s(x1, t)) (by simp) (by simp) h_x1x2L
          h_x1tL (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) ?_
        intro e he hwe
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases Sym2.mem_iff.1 hwe with h | h
          · exact absurd h h_u_x1.symm
          · exact absurd h h_x1_x2
        · exact Or.inr rfl
        · rcases Sym2.mem_iff.1 hwe with h | h
          · exact absurd h h_u_x1.symm
          · exact absurd h htx1.symm
      by_cases hwu : w = u
      · rw [hwu, hL']
        refine deg_symmDiff_swap (a := s(u, t)) (b := s(u, x2)) (by simp) (by simp) h_utL hsc
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) ?_
        intro e he hwe
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · rcases Sym2.mem_iff.1 hwe with h | h
          · exact absurd h h_u_x1
          · exact absurd h h_u_x2
        · exact Or.inr rfl
        · rcases Sym2.mem_iff.1 hwe with h | h
          · exact absurd h h_u_x1
          · exact absurd h htu.symm
        · exact Or.inl rfl
      exact hdeg w hw1 hwu
    have hc' : OneComp (leave (completeEdges V) P') := by
      refine oneComp_reroute hc hiff
        ((hiff _).2 (Or.inl ⟨h_ux1L, s_ne_left h_u_x1 h_u_x2, s_ne_right h_u_x1.symm htx1.symm⟩))
        h_x1x2L h_utL ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        ⟨x1, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩ ?_ ?_
      · intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact Or.inl (Sym2.mem_mk_right _ _)
        · exact Or.inr (Or.inl (Sym2.mem_mk_right _ _))
      · intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact Or.inl (Sym2.mem_mk_left _ _)
        · exact Or.inr (Or.inr (Sym2.mem_mk_right _ _))
    have hx1U : x1 ∈ U := hU _ h_ux1L x1 (Sym2.mem_mk_right _ _)
    have huU : u ∈ U := hU _ h_ux1L u (Sym2.mem_mk_left _ _)
    have hx2U : x2 ∈ U := hU _ h_x1x2L x2 (Sym2.mem_mk_right _ _)
    have htU : t ∈ U := hU _ h_utL t (Sym2.mem_mk_right _ _)
    have hU' : LeaveIn U P' := fun e he => by
      rw [hL'] at he
      exact Loc.leaveIn_symmDiff hU (Loc.four_in hx1U huU hx2U htU) e he
    have hE' : EquivOff U P P' := Loc.equivOff_of_switch hx1U huU heq
    have hpath' : ∀ e ∈ pe (u :: (m' ++ [v])), e ∈ leave (completeEdges V) P' := by
      rw [hpe']
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact (hiff _).2 (Or.inr (Or.inl rfl))
      · refine (hiff _).2 (Or.inl ⟨hrL e he, fun h => ?_, fun h => ?_⟩)
        · exact not_mem_pe_left (b := x2) hx1_r (by rw [← h]; exact he)
        · exact not_mem_pe_left (b := t) hu_r (by rw [← h]; exact he)
    obtain ⟨P'', hP'', hl'', hE'', hU'', hc'', hdeg'', huv''⟩ := ih P' hP' hU' hc'
      (fun w h1 h2 => by rw [hdegall w]; exact h02 w h1 h2) hnd' hpath'
    exact ⟨P'', hP'', hl''.trans hlen, hE'.trans hE'', hU'', hc'',
      fun w => (hdeg'' w).trans (hdegall w), huv''⟩

/-! ## Asym Lemma 2.11 -/

/-- **Asym Lemma 2.11, V's `U`-local form (V Lemma 27)**, `n` odd. `P` is an `(M)*`-packing of
`K_V` whose leave `L` lies in `U` (`deg_L(x) = 0` for `x ∉ U`), has size `m₁ + m₂`
(`m₁, m₂ ≥ 3`), exactly one non-trivial component, exactly two vertices `u`, `v` of degree 4 and
every other vertex of degree 0 or 2; if `3 ∈ {m₁, m₂}`, some vertex of `U` has degree 0. Then
there is an `(M, m₁, m₂)*`-decomposition `Q ++ [D₁, D₂]` of `K_V` equivalent to `P` off `U`
(and `D₁`, `D₂` lie in `U`). -/
theorem asym_2_11_local (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂)
    (hc : OneComp (leave (completeEdges V) P)) {u v : V} (huv : u ≠ v)
    (hu : deg (leave (completeEdges V) P) u = 4) (hv : deg (leave (completeEdges V) P) v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v →
      deg (leave (completeEdges V) P) w = 0 ∨ deg (leave (completeEdges V) P) w = 2)
    (hy : m₁ = 3 ∨ m₂ = 3 → ∃ y ∈ U, deg (leave (completeEdges V) P) y = 0) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ ∧
      (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U P Q := by
  obtain ⟨m, hnd, hpe⟩ := exists_path (noLoop_leave P) hc huv
    (deg_pos_iff.1 (by omega)) (deg_pos_iff.1 (by omega))
  obtain ⟨P', hP', hl, hE', hU', hc', hdeg, huv'⟩ := reduce_adj U m P hP hU hc h02 hnd hpe
  have hcard' : (leave (completeEdges V) P').card = m₁ + m₂ := by
    have h1 := sum_deg _ (noLoop_leave P')
    have h2 := sum_deg _ (noLoop_leave P)
    simp only [hdeg] at h1
    omega
  exact decLoc_step hl hE' (case1 U hP' hU' hm₁ hm₂ hcard' hc' huv'
    (by rw [hdeg]; exact hu) (by rw [hdeg]; exact hv)
    (fun w h1 h2 => by rw [hdeg]; exact h02 w h1 h2)
    (fun h => by
      obtain ⟨y, hyU, hy0⟩ := hy h
      exact ⟨y, hyU, by rw [hdeg]; exact hy0⟩))

/-- **Asym Lemma 2.11** (p. 1264), `n` odd. `e = m₁ + m₂ ≤ n + 1`, `m₁, m₂ ≥ 3`; the leave of the
`(M)*`-packing `P` of `K_n` has size `e`, exactly one non-trivial component, exactly two vertices
of degree 4, and every other vertex of degree 2 or 0. Then there is an
`(M, m₁, m₂)*`-decomposition of `K_n`. -/
theorem asym_2_11 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {m₁ m₂ : ℕ}
    (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) (he : m₁ + m₂ ≤ Fintype.card V + 1)
    (hcard : (leave (completeEdges V) P).card = m₁ + m₂)
    (hc : OneComp (leave (completeEdges V) P)) {u v : V} (huv : u ≠ v)
    (hu : deg (leave (completeEdges V) P) u = 4) (hv : deg (leave (completeEdges V) P) v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v →
      deg (leave (completeEdges V) P) w = 0 ∨ deg (leave (completeEdges V) P) w = 2) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ := by
  obtain ⟨Q, D₁, D₂, h1, h2, h3, h4, -⟩ := asym_2_11_local Set.univ hP
    (fun _ _ _ _ => Set.mem_univ _) hm₁ hm₂ hcard hc huv hu hv h02 (fun _ => by
      obtain ⟨y, hy⟩ := exists_isolated (noLoop_leave P) huv hu hv h02 (by omega)
      exact ⟨y, Set.mem_univ _, hy⟩)
  exact ⟨Q, D₁, D₂, h1, h2, h3, h4⟩

end A211

end Alspach
