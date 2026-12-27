module

public import ShanLinear.Plane

@[expose] public section
namespace ShanLinear
open Finset

abbrev Name := Host × F
abbrev Placement := Host → Equiv.Perm F

def carrier (i : Host) : Finset Point := univ.map (chart i)

def block (w : Placement) (v : Name) : Finset Point :=
  ((line v.2).map (w v.1).toEmbedding).map (chart v.1)

private theorem square_count (A : Type) [Fintype A] (h : Fintype.card A = 307) :
    Fintype.card (A × A) = 94249 := by
  rw [Fintype.card_prod, h]

private theorem name_count (A : Type) [Fintype A] (h : Fintype.card A = 307) :
    Fintype.card ((Option A × A) × A) = 29028692 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, h]

theorem points : Fintype.card Point = 94249 := square_count F (ZMod.card 307)
theorem names : Fintype.card Name = 29028692 := name_count F (ZMod.card 307)

theorem carrier_size (i : Host) : (carrier i).card = 307 := by
  rw [carrier, card_map, card_univ, ZMod.card]

theorem block_size (w : Placement) (v : Name) : (block w v).card = 18 := by
  rw [block, card_map, card_map, line_size]

theorem inside (w : Placement) (v : Name) : block w v ⊆ carrier v.1 :=
  map_subset_map.mpr (subset_univ _)

theorem block_meet (w : Placement) (v u : Name) (e : v.1 = u.1) :
    ∃ x, x ∈ block w v ∧ x ∈ block w u := by
  obtain ⟨i,r⟩ := v
  obtain ⟨j,t⟩ := u
  change i = j at e
  subst j
  obtain ⟨a,ha,hb⟩ := line_meet r t
  exact ⟨chart i (w i a), mem_map.mpr ⟨_,mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩,
    mem_map.mpr ⟨_,mem_map.mpr ⟨a,hb,rfl⟩,rfl⟩⟩

theorem block_pair (w : Placement) (x y : Point) (ne : x ≠ y) :
    ∃! v : Name, x ∈ block w v ∧ y ∈ block w v := by
  obtain ⟨i,⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,hi⟩ := host_pair x y ne
  have ne' : (w i).symm a ≠ (w i).symm b :=
    fun e => ne (congrArg (chart i) ((w i).symm.injective e))
  have iff (z t : F) : chart i z ∈ block w (i,t) ↔ (w i).symm z ∈ line t := by
    simp only [block, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,e⟩
      rw [← (chart i).injective e, Equiv.symm_apply_apply]
      exact hc
    · exact fun h => ⟨z,⟨_,h,Equiv.apply_symm_apply _ _⟩,rfl⟩
  obtain ⟨t,⟨ha,hb⟩,ht⟩ := line_pair _ _ ne'
  refine ⟨(i,t), ⟨(iff a t).mpr ha,(iff b t).mpr hb⟩, ?_⟩
  rintro ⟨j,u⟩ ⟨h₁,h₂⟩
  have ji : j = i := by
    obtain ⟨p,_,hp⟩ := mem_map.mp h₁
    obtain ⟨q,_,hq⟩ := mem_map.mp h₂
    exact hi j ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  subst j
  exact Prod.ext rfl (ht u ⟨(iff a u).mp h₁,(iff b u).mp h₂⟩)

/-- The punctured blocks through one point partition all other points. -/
theorem replication {P V : Type} [Fintype P] [Fintype V] [DecidableEq P]
    (B : V → Finset P) (size : ∀ v, (B v).card = 18)
    (pair : ∀ x y : P, x ≠ y → ∃! v, x ∈ B v ∧ y ∈ B v)
    (np : Fintype.card P = 94249) (x : P) : (dualEdge B x).card = 5544 := by
  let S := dualEdge B x
  let g := fun v => (B v).erase x
  have through (v) (h : v ∈ S) : x ∈ B v := (mem_filter.mp h).2
  have disj : (S : Set V).PairwiseDisjoint g := by
    intro v hv u hu h
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    exact h ((pair y x ne).unique ⟨hy', through v hv⟩
      ⟨(mem_erase.mp hz).2,through u hu⟩)
  have full : S.biUnion g = univ.erase x := by
    ext y
    constructor
    · intro h
      obtain ⟨_,_,h'⟩ := mem_biUnion.mp h
      exact mem_erase.mpr ⟨(mem_erase.mp h').1,mem_univ _⟩
    · intro h
      have ne := (mem_erase.mp h).1
      obtain ⟨v,⟨hy,hx⟩,_⟩ := pair y x ne
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_erase.mpr ⟨ne,hy⟩⟩
  have eq := congrArg Finset.card full
  have sz (v) (hv : v ∈ S) : (g v).card = 17 := by
    unfold g
    rw [ card_erase_of_mem (through v hv), size]
  rw [card_biUnion disj, sum_congr rfl sz, sum_const, nsmul_eq_mul, Nat.cast_id,
    card_erase_of_mem (mem_univ _), card_univ, np] at eq
  change S.card = 5544
  omega

end ShanLinear
