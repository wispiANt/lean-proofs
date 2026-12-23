module

public import InducedPlanar.Separator
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829

namespace PlanarTuran
variable {V : Type} [Finite V] {G : SimpleGraph V}

private def Side (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : Set V :=
  {v | ∃ h : v ∉ X, (G.induce Xᶜ).connectedComponentMk ⟨v,h⟩ = H}

omit [Finite V] in
private theorem stays {X Y : Set V} {H : (G.induce Xᶜ).ConnectedComponent}
    {D : (G.induce Yᶜ).ConnectedComponent} (avoid : ∀ a ∈ Side G Y D, a ∉ X)
    (w : ↥Yᶜ) (hw : (G.induce Yᶜ).connectedComponentMk w = D)
    (hm : w.val ∈ Side G X H) : Side G Y D ⊆ Side G X H := by
  rintro a ⟨h,he⟩
  have go {u v : ↥Yᶜ} (p : (G.induce Yᶜ).Walk u v)
      (hu : (G.induce Yᶜ).connectedComponentMk u = D)
      (hv : v.val ∈ Side G X H) : u.val ∈ Side G X H := by
    induction p with
    | nil => exact hv
    | @cons a b c e _ ih =>
      obtain ⟨hb,he'⟩ := ih ((ConnectedComponent.sound e.reachable.symm).trans hu) hv
      have ha := avoid _ ⟨a.property,hu⟩
      have adj : (G.induce Xᶜ).Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩ := e
      exact ⟨ha,(ConnectedComponent.sound adj.reachable).trans he'⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (he.trans hw.symm)
  exact go p he hm

def Safe (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ X : Set V, X.ncard = 3 → x ∈ X → y ∈ X → (G.induce Xᶜ).Preconnected

/-- A separating triple through every edge would admit a strictly
descending sequence of component sizes. -/
theorem safe_edge (hc : G.IsVertexConnected 3) : ∃ x y, G.Adj x y ∧ Safe G x y := by
  classical
  by_contra! bad
  unfold Safe at bad
  push Not at bad
  have edge : ∃ x y, G.Adj x y := by
    have ht : 3+1 ≤ Nat.card V := hc.add_one_le_natCard
    have nt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,y,hxy⟩ := exists_pair_ne V
    obtain ⟨p⟩ := (hc.connected (by decide)).preconnected x y
    cases p with
    | nil => contradiction
    | cons e _ => exact ⟨_,_,e⟩
  let P (n : ℕ) := ∃ (x y : V) (X : Set V) (H : (G.induce Xᶜ).ConnectedComponent),
    G.Adj x y ∧ X.ncard = 3 ∧ x ∈ X ∧ y ∈ X ∧
    ¬ (G.induce Xᶜ).Preconnected ∧ (Side G X H).ncard = n
  have ex : ∃ n, P n := by
    obtain ⟨x,y,e⟩ := edge
    obtain ⟨X,hX,hx,hy,hp⟩ := bad x y e
    have h := hp
    simp only [Preconnected,not_forall] at h
    obtain ⟨a,b,_⟩ := h
    exact ⟨_,x,y,X,(G.induce Xᶜ).connectedComponentMk a,e,hX,hx,hy,hp,rfl⟩
  obtain ⟨x,y,X,H,e,hX,hx,hy,hp,he⟩ := Nat.find_spec ex
  have third : ∃ z ∈ X, z ≠ x ∧ z ≠ y := by
    by_contra! h
    have sub : X ⊆ {x,y} := fun a ha => or_iff_not_imp_left.mpr (h a ha)
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_pair e.ne] at this
    omega
  obtain ⟨z,hz,hzx,hzy⟩ := third
  have eq : X = {x,y,z} := by
    have sub : ({x,y,z} : Set V) ⊆ X := by
      intro a h
      rcases h with rfl|rfl|rfl <;> assumption
    have h3 := Set.ncard_eq_three.mpr ⟨x,y,z,e.ne,hzx.symm,hzy.symm,rfl⟩
    exact (Set.eq_of_subset_of_ncard_le sub (by omega)).symm
  obtain ⟨v,hv,ev⟩ := obs1_cut_mem_exists_adj_component hc (k := 3) (by decide)
    hX (fun h => hp h.preconnected) H hz
  obtain ⟨Y,hY,hzy',hvy,hp'⟩ := bad z v.val ev
  have survivor : ∃ a : ↥Yᶜ, a.val ∈ X := by
    by_contra h
    have sub : X ⊆ Y := fun a ha => by_contradiction fun ha' => h ⟨⟨a,ha'⟩,ha⟩
    have := Set.eq_of_subset_of_ncard_le sub (by omega)
    exact v.property (this.symm ▸ hvy)
  obtain ⟨a,ha⟩ := survivor
  let J := G.induce Yᶜ
  have other : ∃ b, J.connectedComponentMk b ≠ J.connectedComponentMk a := by
    by_contra! h
    exact hp' (fun i j => ConnectedComponent.exact ((h i).trans (h j).symm))
  obtain ⟨b,hb⟩ := other
  let D := J.connectedComponentMk b
  have old (c : ↥Yᶜ) (h : c.val ∈ X) : c.val = x ∨ c.val = y := by
    rw [eq] at h
    exact h.imp_right fun h' => h'.resolve_right (fun hc => c.property (hc.symm ▸ hzy'))
  have avoid : ∀ c ∈ Side G Y D, c ∉ X := by
    rintro c ⟨h,hc⟩ hcx
    let d : ↥Yᶜ := ⟨c,h⟩
    apply hb
    apply hc.symm.trans
    apply ConnectedComponent.sound
    by_cases hda : d = a
    · exact hda ▸ Reachable.refl _
    have hn := Subtype.coe_ne_coe.mpr hda
    apply Adj.reachable
    change G.Adj d.val a.val
    rcases old d hcx with h1|h1 <;> rcases old a ha with h2|h2 <;>
      rw [h1,h2] at hn ⊢ <;> first | contradiction | exact e | exact e.symm
  obtain ⟨w,hw,ew⟩ := obs1_cut_mem_exists_adj_component hc (k := 3) (by decide)
    hY (fun h => hp' h.preconnected) D hvy
  have hw' := avoid _ ⟨w.property,hw⟩
  have adj : (G.induce Xᶜ).Adj ⟨w.val,hw'⟩ v := ew.symm
  have sub := stays (H := H) avoid w hw ⟨hw',(ConnectedComponent.sound adj.reachable).trans hv⟩
  have lt := Set.ncard_lt_ncard (show Side G Y D ⊂ Side G X H from
    ⟨sub,fun inc => (inc (show v.val ∈ Side G X H from ⟨v.property,hv⟩)).choose hvy⟩)
  rw [he] at lt
  exact Nat.find_min ex lt ⟨z,v.val,Y,D,ev,hY,hzy',hvy,hp',rfl⟩

open scoped Classical in
noncomputable def merge {x y : V} (e : G.Adj x y) (a : V) : {a : V // a ≠ y} :=
  if h : a = y then ⟨x,e.ne⟩ else ⟨a,h⟩

variable {x y : V}

omit [Finite V] in
@[simp] theorem merge_val (e : G.Adj x y) (u : {a : V // a ≠ y}) : merge e u.val = u := by
  simp [merge,u.property]

omit [Finite V] in
theorem merge_model (e : G.Adj x y) :
    Model G (G.map (merge e)) (fun w => {a | merge e a = w}) := by
  classical
  have same (a b : V) (h : merge e a = merge e b) : a = b ∨ G.Adj a b := by
    unfold merge at h
    split_ifs at h <;> simp only [Subtype.mk.injEq] at h <;> grind [Adj.symm]
  constructor
  · exact fun u => ⟨u.val,merge_val e u⟩
  · intro u
    rw [connected_iff]
    refine ⟨?_,⟨⟨u.val,merge_val e u⟩⟩⟩
    intro a b
    have ha : merge e a.val = u := a.property
    have hb : merge e b.val = u := b.property
    rcases same _ _ (ha.trans hb.symm) with h|h
    · rw [Subtype.ext h]
    · exact (induce_adj.mpr h).reachable
  · intro a b hn
    exact Set.disjoint_left.mpr (fun _ ha hb => hn (Eq.trans (Eq.symm ha) hb))
  · rintro a b ⟨_,u,v,h,hu,hv⟩
    exact ⟨u,hu,v,hv,h⟩
  · exact fun hn a ha b hb h => ⟨hn,a,b,h,ha,hb⟩

theorem merge_three (e : G.Adj x y) (h : Safe G x y) (hc : G.IsVertexConnected 3)
    (hn : 5 ≤ Nat.card V) : (G.map (merge e)).IsVertexConnected 3 := by
  classical
  let W := {a : V // a ≠ y}
  have card : Nat.card W = Nat.card V - 1 := by
    change Nat.card ↥({y}ᶜ : Set V) = _
    rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton]
  apply isVertexConnected_iff.mpr
  constructor
  · rw [ENat.card_eq_coe_natCard,card]
    exact_mod_cast (by omega : 3+1 ≤ Nat.card V - 1)
  intro s hs
  rw [← (Set.toFinite s).cast_ncard_eq] at hs
  have hs' : s.ncard < 3 := by exact_mod_cast hs
  let X := merge e ⁻¹' s
  have pre : (G.induce Xᶜ).Preconnected := by
    by_cases lt : X.ncard < 3
    · apply (isVertexConnected_iff.mp hc).2
      rw [← (Set.toFinite X).cast_ncard_eq]
      exact_mod_cast lt
    have eq : X ⊆ insert y (Subtype.val '' s) := by
      intro a ha
      by_cases hy : a = y
      · exact Or.inl hy
      exact Or.inr ⟨merge e a,ha,by simp [merge,hy]⟩
    have hle := Set.ncard_le_ncard eq
    have hins := Set.ncard_insert_le y (Subtype.val '' s)
    have him : (Subtype.val '' s).ncard ≤ s.ncard := Set.ncard_image_le
    have hy : y ∈ X := by
      by_contra hny
      have sub : X ⊆ Subtype.val '' s := fun a ha =>
        (eq ha).resolve_left (fun he => hny (he ▸ ha))
      have := Set.ncard_le_ncard sub
      omega
    have hx : x ∈ X := by
      change merge e y ∈ s at hy
      change merge e x ∈ s
      simpa [merge,e.ne] using hy
    exact h X (by omega) hx hy
  let f : ↥Xᶜ → ↥sᶜ := fun a => ⟨merge e a.val,a.property⟩
  let J := (G.map (merge e)).induce sᶜ
  have go {a b : ↥Xᶜ} (p : (G.induce Xᶜ).Walk a b) : J.Reachable (f a) (f b) := by
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c h _ ih =>
      by_cases he : f a = f b
      · exact he.symm ▸ ih
      have hadj : J.Adj (f a) (f b) :=
        ⟨Subtype.coe_ne_coe.mpr he,a.val,b.val,h,rfl,rfl⟩
      exact hadj.reachable.trans ih
  have onto (a : ↥sᶜ) : ∃ b, f b = a := by
    have ha : a.val.val ∈ Xᶜ := by
      change merge e a.val.val ∉ s
      rw [merge_val]
      exact a.property
    exact ⟨⟨_,ha⟩,Subtype.ext (merge_val e a.val)⟩
  intro a b
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  exact go (pre a b).some


theorem merge_planar (hp : G.IsTopologicallyPlanar) (e : G.Adj x y) :
    (G.map (merge e)).IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isWagnerPlanar] at hp ⊢
  have m := merge_model e
  exact hp.of_isMinor ⟨_,m.nonempty,m.conn,m.disj,fun {_ _} h => m.lifts h⟩

/-- A single order suffices because all three invariants survive a safe contraction. -/
def Empty20 : Prop := ∀ {W : Type} [Finite W] {H : SimpleGraph W}, Nat.card W = 20 →
  H.IsTopologicallyPlanar → H.IsVertexConnected 3 → H.IsInducedSubgraphFree (pathGraph 6) → False

theorem orderBound_of_empty20 (hempty : Empty20) : OrderBound := by
  suffices ∀ n : ℕ, ∀ {W : Type} [Finite W] {H : SimpleGraph W}, Nat.card W = n →
      H.IsTopologicallyPlanar → H.IsVertexConnected 3 →
      H.IsInducedSubgraphFree (pathGraph 6) → n ≤ 19 from
    fun {_} [_] {_} hp hc hf => this _ rfl hp hc hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hn hp hc hf
    by_contra h
    by_cases he : n = 20
    · exact hempty (hn.trans he) hp hc hf
    obtain ⟨x,y,e,hs⟩ := safe_edge hc
    have card : Nat.card {a : W // a ≠ y} = n-1 := by
      change Nat.card ↥({y}ᶜ : Set W) = _
      rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,hn]
    have hh := ih (n-1) (by omega) card (merge_planar hp e)
      (merge_three e hs hc (by omega)) (fun p => hf ((merge_model e).lift_path (k := 5) p))
    omega

theorem exact_of_empty20 (h : Empty20) : InducedPathSixPlanarTuranConjecture :=
  exact_of_orderBound (orderBound_of_empty20 h)

end PlanarTuran
