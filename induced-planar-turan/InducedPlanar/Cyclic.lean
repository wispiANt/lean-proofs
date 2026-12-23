module

public import InducedPlanar.Labels
public import InducedPlanar.Rim

@[expose] public section

open Replay SimpleGraph List Papers.arxiv_2604_25829
namespace PlanarTuran

variable {V : Type} {G : SimpleGraph V} {x y : V} {n g v : ℕ} {p : ℕ → V}
    {l r : List ℕ}

private theorem rim_cycle (h : Labels G x y n g v p) (d : Decoded n g v r) :
    Closed G (r.map p) ∧ (x::y::r.map p).Nodup := by
  have off (i) (hi : i ∈ r) : i ≠ v := fun e => d.avoid (e ▸ hi)
  have inj (i) (hi : i ∈ r) (j) (hj : j ∈ r) : p i = p j → i = j :=
    h.inj _ (d.range _ hi).le _ (d.range _ hj).le
  constructor
  · rw [Closed,← map_drop,← map_take,← map_append,forall₂_map_left_iff,
      forall₂_map_right_iff,forall₂_iff_zip]
    obtain ⟨len,edges⟩ := forall₂_iff_zip.mp d.cycle
    refine ⟨len,?_⟩
    intro i j hij
    obtain ⟨hi,hj⟩ := of_mem_zip hij
    have hj' : j ∈ r := (mem_append.mp hj).elim (fun e => mem_of_mem_drop e)
      (fun e => mem_of_mem_take e)
    exact (h.other _ (d.range _ hi) (off _ hi) _ (d.range _ hj') (off _ hj')).mpr (edges hij)
  · have avoid (j) (hj : j ≤ n) (hj' : j ∉ r) : p j ∉ r.map p := by
      intro he
      obtain ⟨i,hi,e⟩ := mem_map.mp he
      exact hj' ((h.inj _ (d.range _ hi).le _ hj e) ▸ hi)
    rw [nodup_cons,nodup_cons,mem_cons]
    have hv := avoid v h.lt.le d.avoid
    have hn := avoid n le_rfl (fun e => (d.range _ e).false)
    have ne : p v ≠ p n := fun e => h.lt.ne (h.inj _ h.lt.le _ le_rfl e)
    rw [h.at_v,h.at_n] at ne
    rw [h.at_v] at hv
    rw [h.at_n] at hn
    exact ⟨not_or.mpr ⟨ne,hv⟩,hn,d.nodup.map_on inj⟩

variable [Finite V]

private theorem neighbor_outside (hc : G.IsVertexConnected 3) (hn : 5 ≤ Nat.card V)
    (s : Set V) (hs : s.ncard ≤ 2) (hx : x ∉ s) : ∃ z ∉ s, G.Adj x z := by
  have conn : (G.induce sᶜ).Preconnected := by
    apply (isVertexConnected_iff.mp hc).2
    rw [← (Set.toFinite s).cast_ncard_eq]
    exact_mod_cast (by omega : s.ncard < 3)
  have card : 1 < Nat.card ↥sᶜ := by
    rw [Nat.card_coe_set_eq,Set.ncard_compl]
    omega
  let a : ↥sᶜ := ⟨x,hx⟩
  have nt := Finite.one_lt_card_iff_nontrivial.mp card
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨z,hz⟩ := (conn a b).nonempty_neighborSet_left hb.symm
  exact ⟨z,z.property,hz⟩

private theorem two_spokes (h : Labels G x y n g v p) (e : G.Adj x y)
    (hc : G.IsVertexConnected 3) (hn : Nat.card V = n+1) (hl : 4 ≤ n)
    (mem : ∀ i, i ∈ l ↔ i < n ∧ i ≠ v ∧ (G.Adj x (p i) ∨ G.Adj y (p i)))
    {X : ℕ → Bool} (hx : ∀ i ∈ l, X i = true ↔ G.Adj x (p i)) :
    2 ≤ (l.filter X).length := by
  classical
  have index (a : V) (ha : a ≠ y) (ea : G.Adj x a) :
      ∃ i ∈ l.filter X, p i = a := by
    obtain ⟨⟨i,hi⟩,ei⟩ := (h.bij hn).2 a
    change p i = a at ei
    have lt : i < n := by
      have ne : i ≠ n := fun eq => ha (ei.symm.trans ((congrArg p eq).trans h.at_n))
      omega
    have ne : i ≠ v := fun eq => ea.ne (((congrArg p eq).trans h.at_v).symm.trans ei)
    have adj : G.Adj x (p i) := ei.symm ▸ ea
    have hi' := (mem i).mpr ⟨lt,ne,.inl adj⟩
    exact ⟨i,mem_filter.mpr ⟨hi',(hx _ hi').mpr adj⟩,ei⟩
  obtain ⟨a,ha,ea⟩ := neighbor_outside hc (by omega) {y} (by simp) e.ne
  obtain ⟨b,hb,eb⟩ := neighbor_outside hc (x := x) (by omega) {y,a}
    (by rw [Set.ncard_pair (Ne.symm ha)]) (by simp [e.ne,ea.ne])
  obtain ⟨i,hi,ei⟩ := index _ ha ea
  obtain ⟨j,hj,ej⟩ := index _ (fun he => hb (.inl he)) eb
  have ne : j ≠ i := fun he => hb (.inr (ej.symm.trans ((congrArg p he).trans ei)))
  obtain ⟨s,t,eq,_⟩ := eq_append_cons_of_mem hi
  rw [eq] at hj ⊢
  have : j ∈ s ∨ j ∈ t := by simpa [ne] using hj
  simp only [length_append,length_cons]
  rcases this with h|h <;> have := length_pos_of_mem h <;> omega

private theorem short_side (h : Labels G x y n g v p) (e : G.Adj x y)
    (hc : G.IsVertexConnected 3) (hp : G.IsTopologicallyPlanar)
    (hn : Nat.card V = n+1) (hl : 4 ≤ n) (ok : Valid n g)
    (d : Decoded n g v r) (sub : l <+ r) (len : 3 ≤ l.length)
    (mem : ∀ i, i ∈ l ↔ i < n ∧ i ≠ v ∧ (G.Adj x (p i) ∨ G.Adj y (p i)))
    (rot : Rotations (fun t => ¬ Represents G (n+1) t) n (eraseAt g v) v (mask l)
      l.length l l.length)
    {X Y : ℕ → Bool} (hx : ∀ i ∈ l, X i = true ↔ G.Adj x (p i))
    (hy : ∀ i ∈ l, Y i = true ↔ G.Adj y (p i))
    (le : (l.filter X).length ≤ (l.filter Y).length) : False := by
  obtain ⟨cycle,nd⟩ := rim_cycle h d
  rw [isTopologicallyPlanar_iff_isWagnerPlanar] at hp
  have cov (i) (hi : i ∈ l) : X i ∨ Y i := by
    rw [hx i hi,hy i hi]
    exact ((mem i).mp hi).2.2
  have k := two_spokes h e hc hn hl mem hx
  refine selectSpokes rot len k le cov ?_ ?_ (h.realize hn e ok l (sub.nodup d.nodup) mem hx hy)
  · intro a b c hs xa xb xc ya yb yc
    have ma := hs.subset (show a ∈ [a,b,c] by simp)
    have mb := hs.subset (show b ∈ [a,b,c] by simp)
    have mc := hs.subset (show c ∈ [a,b,c] by simp)
    exact noTriple hp e nd cycle ((hs.trans sub).map p)
      ((hx a ma).mp xa) ((hx b mb).mp xb) ((hx c mc).mp xc)
      ((hy a ma).mp ya) ((hy b mb).mp yb) ((hy c mc).mp yc)
  · intro s hr a b c z hs xa yb xc yz
    have transfer : Relation.Comp Sublist IsRotated s r := by
      rw [← comp_isRotated_sublist]
      exact ⟨l,hr.symm,sub⟩
    obtain ⟨t,st,ht⟩ := transfer
    obtain ⟨i,hi⟩ := ht.symm.map p
    have cycle' : Closed G (t.map p) := hi ▸ cycle.rot i
    have nd' : (x::y::t.map p).Nodup :=
      ((((ht.symm.map p).perm.cons y).cons x).nodup_iff.mp nd)
    have inside (u) (hu : u ∈ [a,b,c,z]) := hr.mem_iff.mpr (hs.subset hu)
    exact noAlt hp e nd' cycle' ((hs.trans st).map p)
      ((hx a (inside a (by simp))).mp xa) ((hy b (inside b (by simp))).mp yb)
      ((hx c (inside c (by simp))).mp xc) ((hy z (inside z (by simp))).mp yz)

/-- A planar child appears among the cyclic cuts, with the shorter side
retaining the parent's label. No uniqueness of embeddings is needed. -/
theorem cyclicCoverage : CyclicCoverage := by
  classical
  intro V inst G x y e n g rims hl hn hcard hp hc _ _ hb hr hall
  have ok := valid_of_table hn hb hall hr
  obtain ⟨v,p,h⟩ := labels_exist e hr
  obtain ⟨r,l,d,eq,len,rot⟩ := all_rims hall v h.lt
  have sub : l <+ r := eq.symm ▸ filter_sublist
  have bits (i : ℕ) : i ∈ l ↔ (row g v).testBit i = true := by
    rw [eq,mem_filter,hasBit]
    exact ⟨And.right,fun hi => ⟨d.contains i hi,hi⟩⟩
  have em : row g v = mask l := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ((bits i).symm.trans (mask_mem (sub.nodup d.nodup) i).symm)
  rw [em] at rot
  have off (i) (hi : i ∈ l) : i < n ∧ i ≠ v :=
    ⟨d.range _ (sub.subset hi),fun he => d.avoid (he ▸ sub.subset hi)⟩
  have mem (i) : i ∈ l ↔ i < n ∧ i ≠ v ∧ (G.Adj x (p i) ∨ G.Adj y (p i)) := by
    constructor
    · intro hi
      obtain ⟨a,b⟩ := off _ hi
      exact ⟨a,b,(h.merged _ a b).mp ((bits i).mp hi)⟩
    · rintro ⟨a,b,c⟩
      exact (bits i).mpr ((h.merged _ a b).mpr c)
  let X (i : ℕ) := decide (G.Adj x (p i))
  let Y (i : ℕ) := decide (G.Adj y (p i))
  rcases le_total (l.filter X).length (l.filter Y).length with le|le
  · exact short_side h e hc hp hcard hl ok d sub len mem rot
      (X := X) (Y := Y) (fun _ _ => decide_eq_true_eq.to_iff)
      (fun _ _ => decide_eq_true_eq.to_iff) le
  · have same (i) (a : i < n) (b : i ≠ v) : Equiv.swap x y (p i) = p i := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact fun eq => b (h.inj _ a.le _ h.lt.le (eq.trans h.at_v.symm))
      · exact fun eq => a.ne (h.inj _ a.le _ le_rfl (eq.trans h.at_n.symm))
    refine short_side h.flip e.symm hc hp hcard hl ok d sub len ?_ rot
      (X := Y) (Y := X) ?_ ?_ le
    · intro i
      rw [mem i]
      refine and_congr_right fun a => and_congr_right fun b => ?_
      rw [same i a b,or_comm]
    · intro i hi
      rw [same i (off i hi).1 (off i hi).2]
      simp [Y]
    · intro i hi
      rw [same i (off i hi).1 (off i hi).2]
      simp [X]

end PlanarTuran
