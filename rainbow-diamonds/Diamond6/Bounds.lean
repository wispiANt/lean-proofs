module

public import Diamond6.Extension
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Diamond6

open SimpleGraph Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Common neighbours of the endpoints. -/
def common (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- Neighbours of at least one endpoint, other than the endpoints. -/
def nearby (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  ((G.neighborFinset u ∪ G.neighborFinset v).erase u).erase v

/-- Charges to adjacent ordered pairs whose first and second vertices are in the specified sets. -/
def arcSet (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter fun xy => G.Adj xy.1 xy.2

@[simp] theorem mem_arcSet {X Y : Finset V} {xy : V × V} :
    xy ∈ arcSet G X Y ↔ xy.1 ∈ X ∧ xy.2 ∈ Y ∧ G.Adj xy.1 xy.2 := by
  simp only [arcSet, mem_filter, mem_product]
  tauto

/-- Forget the directions of a family of ordered pairs. -/
def forget (P : Finset (V × V)) : Finset (Sym2 V) := P.image fun xy => s(xy.1, xy.2)

/-- Every disjoint conflict has an endpoint in the common neighbourhood and the
other endpoint adjacent to at least one of the two root vertices. -/
def disjointConflicts (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset (Sym2 V) :=
  forget (arcSet G (common G u v) (nearby G u v))

def q (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (disjointConflicts G u v).card

@[simp] theorem mem_common {u v x : V} : x ∈ common G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [common, SimpleGraph.mem_neighborFinset]

@[simp] theorem mem_nearby {u v x : V} : x ∈ nearby G u v ↔
    x ≠ u ∧ x ≠ v ∧ (G.Adj u x ∨ G.Adj v x) := by
  simp only [nearby, mem_erase, mem_union, SimpleGraph.mem_neighborFinset]
  tauto

theorem common_subset_nearby (u v : V) : common G u v ⊆ nearby G u v := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_common.mp hx
  exact mem_nearby.mpr ⟨hu.ne.symm,hv.ne.symm,Or.inl hu⟩

theorem mem_disjointConflicts {u v x y : V} : s(x,y) ∈ disjointConflicts G u v ↔
    G.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ Cross G u v x y := by
  unfold disjointConflicts forget
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hp, he⟩ := mem_image.mp h
    obtain ⟨hi,hj,ha⟩ := mem_arcSet.mp hp
    have hi' := mem_common.mp hi
    have hj' := mem_nearby.mp hj
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha,hi'.1.ne.symm,hi'.2.ne.symm,hj'.1,hj'.2.1,Or.inl ⟨hi',hj'.2.2⟩⟩
    · exact ⟨ha.symm,hj'.1,hj'.2.1,hi'.1.ne.symm,hi'.2.ne.symm,Or.inr ⟨hi',hj'.2.2⟩⟩
  · rintro ⟨hxy,hxu,hxv,hyu,hyv,hc | hc⟩
    · exact mem_image.mpr ⟨(x,y), mem_arcSet.mpr ⟨mem_common.mpr hc.1,
        mem_nearby.mpr ⟨hyu,hyv,hc.2⟩, hxy⟩, rfl⟩
    · exact mem_image.mpr ⟨(y,x), mem_arcSet.mpr ⟨mem_common.mpr hc.1,
        mem_nearby.mpr ⟨hxu,hxv,hc.2⟩, hxy.symm⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩

theorem card_star (u : V) : (star G u).card = G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  refine (card_bij (fun x hx => edge ((G.mem_neighborFinset u x).mp hx)) ?_ ?_ ?_).symm
  · intro x hx
    exact mem_star.mpr (Sym2.mem_iff.mpr (Or.inl rfl))
  · intro x hx y hy he
    have := Sym2.eq_iff.mp (congrArg Subtype.val he)
    rcases this with h | ⟨h₁,h₂⟩
    · exact h.2
    · exact h₂.trans h₁
  · intro e he
    obtain ⟨a,b,hab,rfl⟩ := edge_surj e
    rcases Sym2.mem_iff.mp (mem_star.mp he) with rfl | rfl
    · exact ⟨b, (G.mem_neighborFinset _ _).mpr hab, rfl⟩
    · exact ⟨a, (G.mem_neighborFinset _ _).mpr hab.symm, edge_swap hab⟩

theorem star_repr {u : V} {e : G.edgeSet} (he : e ∈ star G u) :
    ∃ v, ∃ h : G.Adj u v, e = edge h := by
  obtain ⟨a,b,hab,rfl⟩ := edge_surj e
  rcases Sym2.mem_iff.mp (mem_star.mp he) with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,(edge_swap hab).symm⟩

theorem blocked_bound {u v : V} (h : G.Adj u v) :
    (blocked G u (edge h)).card ≤ G.degree v - 1 + q G u v := by
  let J := ((G.neighborFinset v).erase u).image fun x => s(v,x)
  have hJ : J.card ≤ G.degree v - 1 := by
    refine card_image_le.trans ?_
    rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr h.symm), card_neighborFinset_eq_degree]
  have hinj : Set.InjOn (fun e : G.edgeSet => (e : Sym2 V)) (↑(blocked G u (edge h))) :=
    fun _ _ _ _ he => Subtype.ext he
  refine (card_le_card_of_injOn _ ?_ hinj : (blocked G u (edge h)).card ≤
    (J ∪ disjointConflicts G u v).card).trans ((card_union_le _ _).trans (by unfold q; omega))
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := edge_surj e
  obtain ⟨hn, hs⟩ := mem_blocked.mp he
  simp only [mem_star, coe_edge, Sym2.mem_iff, not_or] at hn
  have ⟨_, hp⟩ := (sees_edge h hxy).mp hs
  have hxu : x ≠ u := Ne.symm hn.1
  have hyu : y ≠ u := Ne.symm hn.2
  change s(x,y) ∈ J ∪ disjointConflicts G u v
  by_cases hvx : v = x
  · subst x
    exact mem_union_left _ (mem_image.mpr ⟨y, mem_erase.mpr ⟨hyu,(G.mem_neighborFinset _ _).mpr hxy⟩,rfl⟩)
  by_cases hvy : v = y
  · subst y
    exact mem_union_left _ (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxu,(G.mem_neighborFinset _ _).mpr hxy.symm⟩,
      Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩)
  have hx : Cross G u v x y := ((hp.resolve_left hn.1).resolve_left hn.2).resolve_left hvx |>.resolve_left hvy
  exact mem_union_right _ (mem_disjointConflicts.mpr ⟨hxy,hxu,Ne.symm hvx,hyu,Ne.symm hvy,hx⟩)

/-- The two counts from the common-neighbour charge: every internal edge is charged
at both endpoints; an edge from the common to the private neighbourhood is charged once. -/
theorem charges {u v : V} (h : G.Adj u v) (hdeg : DegreeLE G 6) :
    let Z := common G u v
    let P := nearby G u v \ Z
    ∃ m n : ℕ, q G u v = m + n ∧ 2 * m + n ≤ 4 * Z.card ∧ n ≤ Z.card * P.card := by
  classical
  dsimp only
  let Z := common G u v
  let R := nearby G u v
  let P := R \ Z
  let k := Fintype.equivFin V
  let A := (arcSet G Z Z).filter fun xy => k xy.1 < k xy.2
  let B := arcSet G Z P
  let C := (arcSet G Z Z).filter fun xy => ¬ k xy.1 < k xy.2
  have hZ : Z ⊆ R := common_subset_nearby u v
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hp hpb
    exact (mem_sdiff.mp (mem_arcSet.mp hpb).2.1).2 (mem_arcSet.mp (mem_filter.mp hp).1).2.1
  have hcard : C.card = A.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
    · intro p hp
      obtain ⟨hm, hn⟩ := mem_filter.mp hp
      obtain ⟨hx,hy,hxy⟩ := mem_arcSet.mp hm
      have hne := fun he => hxy.ne (k.injective he)
      exact mem_filter.mpr ⟨mem_arcSet.mpr ⟨hy,hx,hxy.symm⟩, lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne)⟩
    · intro p hp
      obtain ⟨hm, hn⟩ := mem_filter.mp hp
      obtain ⟨hx,hy,hxy⟩ := mem_arcSet.mp hm
      exact mem_filter.mpr ⟨mem_arcSet.mpr ⟨hy,hx,hxy.symm⟩, not_lt_of_ge hn.le⟩
  have hparts : A.card + C.card = (arcSet G Z Z).card := card_filter_add_card_filter_not _
  have hparts' : Disjoint (arcSet G Z Z) B := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (mem_sdiff.mp (mem_arcSet.mp hp').2.1).2 (mem_arcSet.mp hp).2.1
  have hsplit : arcSet G Z R = arcSet G Z Z ∪ B := by
    ext p
    simp only [mem_arcSet, mem_union, B, P, mem_sdiff]
    specialize @hZ p.2
    tauto
  have hinj : Set.InjOn (fun p : V × V => s(p.1,p.2)) ↑(A ∪ B) := by
    intro p hp p' hp' hpp
    have hp₁ (p : V × V) (hp : p ∈ A ∪ B) : p.1 ∈ Z := by
      rcases mem_union.mp hp with ha | hb
      · exact (mem_arcSet.mp (mem_filter.mp ha).1).1
      · exact (mem_arcSet.mp hb).1
    rcases Sym2.eq_iff.mp hpp with ⟨he₁,he₂⟩ | ⟨he₁,he₂⟩
    · exact Prod.ext he₁ he₂
    · have hpA : p ∈ A := (mem_union.mp hp).resolve_right (fun hpb =>
        (mem_sdiff.mp (mem_arcSet.mp hpb).2.1).2 (he₂ ▸ hp₁ p' hp'))
      have hp'A : p' ∈ A := (mem_union.mp hp').resolve_right (fun hpb =>
        (mem_sdiff.mp (mem_arcSet.mp hpb).2.1).2 (he₁ ▸ hp₁ p hp))
      have h₁ := (mem_filter.mp hpA).2
      have h₂ := (mem_filter.mp hp'A).2
      change k p.1 < k p.2 at h₁
      change k p'.1 < k p'.2 at h₂
      rw [he₁,he₂] at h₁
      exact (lt_asymm h₁ h₂).elim
  have hq : disjointConflicts G u v = forget (A ∪ B) := by
    change forget (arcSet G Z R) = _
    ext e
    simp only [forget, mem_image, hsplit, mem_union]
    constructor
    · rintro ⟨p, hp | hp, rfl⟩
      · obtain ⟨hx,hy,hxy⟩ := mem_arcSet.mp hp
        by_cases hh : k p.1 < k p.2
        · exact ⟨p, Or.inl (mem_filter.mpr ⟨hp,hh⟩), rfl⟩
        · have hne := fun he => hxy.ne (k.injective he)
          have hh' := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hne)
          exact ⟨p.swap, Or.inl (mem_filter.mpr ⟨mem_arcSet.mpr ⟨hy,hx,hxy.symm⟩,hh'⟩),
            Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · exact ⟨p, Or.inl (mem_filter.mp hp).1, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
  refine ⟨A.card,B.card,?_,?_,?_⟩
  · rw [q, hq, forget, card_image_of_injOn hinj, card_union_of_disjoint hAB]
  · have hK : (arcSet G Z R).card ≤ 4 * Z.card := by
      let W : V → Finset (V × V) := fun x => {x} ×ˢ (((G.neighborFinset x).erase u).erase v)
      have hW : arcSet G Z R ⊆ Z.biUnion W := by
        intro p hp
        obtain ⟨hx,hy,hxy⟩ := mem_arcSet.mp hp
        obtain ⟨hyu,hyv,_⟩ := mem_nearby.mp hy
        exact mem_biUnion.mpr ⟨p.1,hx,mem_product.mpr ⟨mem_singleton_self _,
          mem_erase.mpr ⟨hyv,mem_erase.mpr ⟨hyu,(G.mem_neighborFinset _ _).mpr hxy⟩⟩⟩⟩
      refine (card_le_card hW).trans (card_biUnion_le.trans ?_)
      have hb : ∀ x ∈ Z, (W x).card ≤ 4 := by
        intro x hx
        obtain ⟨hux,hvx⟩ := mem_common.mp hx
        have hv : v ∈ ((G.neighborFinset x).erase u) :=
          mem_erase.mpr ⟨h.ne.symm,(G.mem_neighborFinset x v).mpr hvx.symm⟩
        dsimp only [W]
        rw [card_product, card_singleton, one_mul, card_erase_of_mem hv,
          card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux.symm), card_neighborFinset_eq_degree]
        have := hdeg x
        omega
      exact (sum_le_sum hb).trans (by simp [Nat.mul_comm])
    rw [hsplit, card_union_of_disjoint hparts'] at hK
    change 2 * A.card + B.card ≤ 4 * Z.card
    omega
  · exact (card_filter_le _ _).trans_eq (card_product _ _)

theorem common_nearby_cards {u v : V} (h : G.Adj u v) :
    (nearby G u v \ common G u v).card + 2 * (common G u v).card + 2 =
      G.degree u + G.degree v := by
  have hu : u ∈ G.neighborFinset u ∪ G.neighborFinset v :=
    mem_union_right _ ((G.mem_neighborFinset v u).mpr h.symm)
  have hv : v ∈ (G.neighborFinset u ∪ G.neighborFinset v).erase u :=
    mem_erase.mpr ⟨h.ne.symm, mem_union_left _ ((G.mem_neighborFinset u v).mpr h)⟩
  have hR : (nearby G u v).card + 2 = (G.neighborFinset u ∪ G.neighborFinset v).card := by
    have h₁ := card_erase_add_one hu
    have h₂ := card_erase_add_one hv
    unfold nearby
    omega
  have hZ := card_sdiff_add_card_eq_card (common_subset_nearby (G := G) u v)
  have hi := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hi
  change _ + (common G u v).card = _ at hi
  omega

theorem common_card_le {u v : V} (h : G.Adj u v) :
    (common G u v).card + 1 ≤ min (G.degree u) (G.degree v) := by
  have hu : common G u v ⊆ (G.neighborFinset u).erase v := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_common.mp hx
    exact mem_erase.mpr ⟨h₂.ne.symm,(G.mem_neighborFinset u x).mpr h₁⟩
  have hv : common G u v ⊆ (G.neighborFinset v).erase u := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_common.mp hx
    exact mem_erase.mpr ⟨h₁.ne.symm,(G.mem_neighborFinset v x).mpr h₂⟩
  have h₁ := card_le_card hu
  have h₂ := card_le_card hv
  have h₃ := card_erase_add_one ((G.mem_neighborFinset u v).mpr h)
  have h₄ := card_erase_add_one ((G.mem_neighborFinset v u).mpr h.symm)
  rw [card_neighborFinset_eq_degree] at h₃ h₄
  omega

/-- Edge bounds according to the number of triangles on the edge. See 'Extending a colouring across one vertex' in `informal-proof.md`. -/
theorem edge_bound {u v : V} (h : G.Adj u v) (hdeg : DegreeLE G 6) :
    let a := (common G u v).card
    q G u v ≤ (if a ≤ 3 then 4 * a else if a = 4 then 12 else 10) ∧
      ((G.degree u ≤ 5 ∨ G.degree v ≤ 5) → q G u v ≤ 10) := by
  dsimp only
  let a := (common G u v).card
  let p := (nearby G u v \ common G u v).card
  obtain ⟨m,n,hq,hm,hn⟩ := charges h hdeg
  have hp : p + 2*a + 2 = G.degree u + G.degree v := common_nearby_cards h
  have ha : a + 1 ≤ min (G.degree u) (G.degree v) := common_card_le h
  change q G u v = m+n at hq
  change 2*m+n ≤ 4*a at hm
  change n ≤ a*p at hn
  have hu := hdeg u
  have hv := hdeg v
  have ha' : a ≤ 5 := by omega
  change q G u v ≤ (if a ≤ 3 then 4*a else if a = 4 then 12 else 10) ∧ _
  constructor
  · split_ifs with h₁ h₂
    · omega
    · simp [h₂] at hn
      omega
    · have he : a = 5 := by omega
      simp [he] at hn
      omega
  · intro hh
    have hh' : a ≤ 4 := by omega
    have hh'' : G.degree u + G.degree v ≤ 11 := by omega
    by_cases h₂ : a ≤ 2
    · omega
    · by_cases h₃ : a = 3
      · simp [h₃] at hn
        omega
      · have h₄ : a = 4 := by omega
        simp [h₄] at hn
        omega

theorem q_le_twelve {u v : V} (h : G.Adj u v) (hdeg : DegreeLE G 6) : q G u v ≤ 12 := by
  have hq := (edge_bound h hdeg).1
  split_ifs at hq <;> omega

/-- A vertex of degree at most five is good. See 'The possible neighbourhoods of a bad vertex' in `informal-proof.md`. -/
theorem good_of_degree_le_five {u : V} (hdeg : DegreeLE G 6) (hu : G.degree u ≤ 5) : Good G u := by
  intro S hS hSn
  obtain ⟨e,he⟩ := hSn
  obtain ⟨v,huv,rfl⟩ := star_repr (hS he)
  refine ⟨edge huv,he,?_⟩
  have h₁ := blocked_bound huv
  have h₂ := (edge_bound huv hdeg).2 (Or.inl hu)
  have h₃ := hdeg v
  have h₄ := card_le_card hS
  rw [card_star] at h₄
  omega

/-- The two possible failures of the greedy test at a degree-six vertex. -/
theorem bad_subset {u : V} (hdeg : DegreeLE G 6) (hbad : ¬Good G u) :
    G.degree u = 6 ∧ ∃ S : Finset G.edgeSet, S ⊆ star G u ∧
      (S.card = 5 ∨ S.card = 6) ∧
      ∀ v (h : G.Adj u v), edge h ∈ S → 17 - S.card ≤ q G u v := by
  classical
  have hu : G.degree u = 6 := by
    have := hdeg u
    by_contra hh
    exact hbad (good_of_degree_le_five hdeg (by omega))
  unfold Good at hbad
  push_neg at hbad
  obtain ⟨S,hS,hSn,h⟩ := hbad
  have hcard := card_le_card hS
  rw [card_star, hu] at hcard
  have hq (v : V) (huv : G.Adj u v) (he : edge huv ∈ S) : 17 - S.card ≤ q G u v := by
    have hm := h (edge huv) he
    have hb := blocked_bound huv
    have hd := hdeg v
    omega
  obtain ⟨e,he⟩ := hSn
  obtain ⟨v,huv,rfl⟩ := star_repr (hS he)
  have h₁ := hq v huv he
  have h₂ := q_le_twelve huv hdeg
  exact ⟨hu,S,hS,by omega,hq⟩

end Diamond6
