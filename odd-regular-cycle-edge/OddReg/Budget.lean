module

public import Mathlib
public import OddReg.Seed

@[expose] public section

/-!
# Odd regular graphs: a global all-odd selection with budget `|V| - k - 1`

No connectivity, no even-order and no perfect-matching hypothesis: even order comes from
handshaking, and the connected case is applied on each connected component's vertex subtype.

Main result: `OddReg.global_budget`. Intermediate results: `OddReg.connected_budget`,
`OddReg.component_witness`.
-/

namespace OddReg

/-! ## Handshaking and the connected case -/

/-- Handshaking: an odd regular graph has even order. -/
theorem even_card_of_odd_regular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hdeg : ∀ x, G.degree x = 2 * k + 1) :
    Even (Fintype.card V) := by
  have h := G.even_card_odd_degree_vertices
  rwa [Finset.filter_true_of_mem (fun v _ => by rw [hdeg v]; exact odd_two_mul_add_one k),
    Finset.card_univ] at h

/-- Connected case (`long_seed` and `cheap_of_seed`, with handshaking in place of the even-order premise). -/
theorem connected_budget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k) (hG : G.Connected)
    (hdeg : ∀ x, G.degree x = 2 * k + 1) :
    ∃ J : Finset (Sym2 V), (↑J : Set (Sym2 V)) ⊆ G.edgeSet ∧ boundary J = Finset.univ ∧
      J.card + k + 1 ≤ Fintype.card V := by
  have : Nonempty V := hG.nonempty
  obtain ⟨S, C, hS, hseed, hC⟩ := long_seed G (2 * k + 1) (by omega) fun x => (hdeg x).ge
  obtain ⟨J, h1, h2, h3⟩ := cheap_of_seed (T := Finset.univ) hG hS hseed
    (by rw [Finset.card_univ]; exact even_card_of_odd_regular G k hdeg)
  exact ⟨J, h1, h2, by omega⟩

/-! ## A connected component as a graph on its vertex subtype -/

/-- Vertices of the component `c`. -/
abbrev CompV {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :=
  {v : V // G.connectedComponentMk v = c}

/-- `G` restricted to the component `c`, on its vertex subtype. -/
def compG {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    SimpleGraph (CompV G c) where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.irrefl h⟩

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) :
    DecidableRel (compG G c).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))

/-- Degree is preserved: every `G`-neighbour of a vertex of `c` lies in `c`. -/
theorem compG_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent)
    (a : CompV G c) : (compG G c).degree a = G.degree a.1 := by
  unfold SimpleGraph.degree
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro hw
    exact ⟨⟨w, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans a.2⟩,
      hw, rfl⟩

theorem compG_reach {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) {u w : V}
    (p : G.Walk u w) : ∀ (hu : G.connectedComponentMk u = c) (hw : G.connectedComponentMk w = c),
      (compG G c).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  induction p with
  | nil => intro _ _; exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p ih =>
    intro hx hz
    have hy : G.connectedComponentMk y = c :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm.trans hx
    have hadj : (compG G c).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact hadj.reachable.trans (ih hy hz)

/-- The component graph is connected. -/
theorem compG_connected {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (compG G c).Connected := by
  obtain ⟨v, hv⟩ : ∃ v, G.connectedComponentMk v = c := Quot.exists_rep c
  have : Nonempty (CompV G c) := ⟨⟨v, hv⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (a.2.trans b.2.symm)
  exact compG_reach G c p a.2 b.2

/-! ## Lifting selected edges along subtype inclusion -/

/-- Map component edges to `V` by `Sym2.map Subtype.val`. -/
def lift {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (J : Finset (Sym2 (CompV G c))) : Finset (Sym2 V) :=
  J.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

theorem lift_card {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (J : Finset (Sym2 (CompV G c))) : (lift G c J).card = J.card :=
  Finset.card_map _

theorem lift_edges {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (J : Finset (Sym2 (CompV G c))) (hJ : (↑J : Set (Sym2 (CompV G c))) ⊆ (compG G c).edgeSet) :
    (↑(lift G c J) : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hf
  have key : ∀ e : Sym2 (CompV G c), e ∈ (compG G c).edgeSet →
      Sym2.map Subtype.val e ∈ G.edgeSet := by
    refine Sym2.ind (fun a b h => ?_)
    exact h
  exact key e (hJ he)

theorem mem_map_val {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (e : Sym2 (CompV G c)) (x : V) (hx : G.connectedComponentMk x = c) :
    x ∈ Sym2.map Subtype.val e ↔ (⟨x, hx⟩ : CompV G c) ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨_, h, rfl⟩

/-- Support: a lifted edge has both ends in `c`. -/
theorem comp_of_mem_lift {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (J : Finset (Sym2 (CompV G c))) {f : Sym2 V} (hf : f ∈ lift G c J) {x : V} (hx : x ∈ f) :
    G.connectedComponentMk x = c := by
  obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hf
  simp only [Function.Embedding.coeFn_mk] at hx
  obtain ⟨a, -, rfl⟩ := Sym2.mem_map.mp hx
  exact a.2

/-- Incidence at an inside vertex is preserved. -/
theorem inc_lift_in {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent)
    (J : Finset (Sym2 (CompV G c))) (x : V) (hx : G.connectedComponentMk x = c) :
    inc (lift G c J) x = inc J ⟨x, hx⟩ := by
  unfold inc lift
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext e
  simp only [Finset.mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk]
  rw [mem_map_val G c e x hx]

/-- Incidence at an outside vertex vanishes. -/
theorem inc_lift_out {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) (J : Finset (Sym2 (CompV G c))) (x : V)
    (hx : G.connectedComponentMk x ≠ c) : inc (lift G c J) x = 0 := by
  unfold inc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hxf
  exact hx (comp_of_mem_lift G c J hf hxf)

/-- The lifted single-component witness: supported on `G`'s edges and on
`c`, odd incidence at every vertex of `c`, zero incidence elsewhere, and `|L| + k + 1 ≤ |c|`. -/
theorem component_witness {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ x, G.degree x = 2 * k + 1) (c : G.ConnectedComponent) :
    ∃ L : Finset (Sym2 V), (↑L : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (∀ x, G.connectedComponentMk x = c → Odd (inc L x)) ∧
      (∀ x, G.connectedComponentMk x ≠ c → inc L x = 0) ∧
      (∀ f ∈ L, ∀ x ∈ f, G.connectedComponentMk x = c) ∧
      L.card + k + 1 ≤ Fintype.card (CompV G c) := by
  obtain ⟨J, hJE, hJb, hJc⟩ := connected_budget (compG G c) k hk (compG_connected G c)
    fun a => (compG_degree G c a).trans (hdeg a.1)
  refine ⟨lift G c J, lift_edges G c J hJE, fun x hx => ?_, fun x hx => inc_lift_out G c J x hx,
    fun f hf x hxf => comp_of_mem_lift G c J hf hxf, by rw [lift_card]; exact hJc⟩
  rw [inc_lift_in G c J x hx]
  have hm : (⟨x, hx⟩ : CompV G c) ∈ boundary J := by rw [hJb]; exact Finset.mem_univ _
  exact mem_boundary.mp hm

/-! ## Summation over components -/

/-- A `(2k+1)`-regular graph on a nonempty finite vertex set, `k ≥ 1`, has an
all-odd edge selection with at most `|V| - k - 1` edges. No connectivity assumption. -/
theorem global_budget {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ x, G.degree x = 2 * k + 1) :
    ∃ J : Finset (Sym2 V), (↑J : Set (Sym2 V)) ⊆ G.edgeSet ∧
      boundary J = Finset.univ ∧ J.card + k + 1 ≤ Fintype.card V := by
  classical
  choose L hLE hLodd _ hLc hLcard using component_witness G k hk hdeg
  let Cs : Finset G.ConnectedComponent := Finset.univ.image G.connectedComponentMk
  refine ⟨Cs.biUnion L, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨c, -, hf⟩ := Finset.mem_biUnion.mp hf
    exact hLE c hf
  · -- at `x` only its own component contributes
    refine Finset.eq_univ_of_forall fun x => mem_boundary.mpr ?_
    have hfil : (Cs.biUnion L).filter (fun f => x ∈ f) =
        (L (G.connectedComponentMk x)).filter (fun f => x ∈ f) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨c, -, hf⟩, hxf⟩
        have := hLc c f hf x hxf
        subst this
        exact ⟨hf, hxf⟩
      · rintro ⟨hf, hxf⟩
        exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), hf⟩, hxf⟩
    have h := hLodd (G.connectedComponentMk x) x rfl
    unfold inc at h ⊢
    rwa [hfil]
  · have h1 : (Cs.biUnion L).card ≤ ∑ c ∈ Cs, (L c).card := Finset.card_biUnion_le
    have h3 : ∑ c ∈ Cs, Fintype.card (CompV G c) = Fintype.card V := by
      rw [← Finset.card_univ (α := V),
        Finset.card_eq_sum_card_image G.connectedComponentMk Finset.univ]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.card_subtype]
    have h4 : ∑ c ∈ Cs, ((L c).card + (k + 1)) ≤ ∑ c ∈ Cs, Fintype.card (CompV G c) :=
      Finset.sum_le_sum fun c _ => by have := hLcard c; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h3] at h4
    have h5 : 1 ≤ Cs.card := Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    have h6 := Nat.mul_le_mul_right (k + 1) h5
    rw [one_mul] at h6
    generalize Cs.card * (k + 1) = m at h4 h6
    omega

end OddReg
