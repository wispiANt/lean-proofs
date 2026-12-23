module

public import InducedPlanar.Balls

@[expose] public section

open SimpleGraph List
namespace PlanarTuran

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {x y : V}

def LinkFree (G : SimpleGraph V) (k : ℕ) :=
  ∀ (x : V) (S : Set V), S ⊆ G.neighborSet x → (G.induce S).IsInducedSubgraphFree (pathGraph k)

private theorem crossStep {A B : List V} {z : V} {a b : blk (A++z::B)}
    (p : (G.induce (blk (A++z::B))).Walk a b)
    (ha : a.val ∈ A) (hb : b.val ∈ B) (h : z ∉ p.support.map Subtype.val)
    (hd : Disjoint (blk A) (blk B)) : Touch G A B := by
  induction p with
  | nil => exact (Set.disjoint_left.mp hd ha hb).elim
  | @cons a c b e p ih =>
    have hm : c.val ∈ A++z::B := c.property
    rw [Walk.support_cons,map_cons,mem_cons,not_or] at h
    rcases mem_append.mp hm with hc|hc
    · exact ih hc hb h.2
    rcases mem_cons.mp hc with hc|hc
    · exact (h.2 (mem_map.mpr ⟨c,p.start_mem_support,hc⟩)).elim
    exact ⟨_,ha,_,hc,e⟩

private theorem forced (hp : G.IsWagnerPlanar) (e : G.Adj x y)
    {l : List V} (hn : (x::y::l).Nodup) (hc : l.IsChain G.Adj)
    (hx : ∀ v ∈ l, G.Adj x v) (h : l ≠ [])
    (ha : G.Adj y (l.head h)) (hb : G.Adj y (l.getLast h))
    (p : (G.induce (blk l)).Walk ⟨_,head_mem h⟩ ⟨_,getLast_mem h⟩)
    (z : V) (hz : z ∈ l) (ez : G.Adj y z) : z ∈ p.support.map Subtype.val := by
  obtain ⟨A,B,rfl⟩ := append_of_mem hz
  by_contra hm
  have hnz : (A++z::B).head h ≠ z := fun he =>
    hm (mem_map.mpr ⟨_,p.start_mem_support,he⟩)
  have hlz : (A++z::B).getLast h ≠ z := fun he =>
    hm (mem_map.mpr ⟨_,p.end_mem_support,he⟩)
  have na : A ≠ [] := by rintro rfl; exact hnz rfl
  have nb : B ≠ [] := by rintro rfl; exact hlz (getLast_append_singleton _)
  have ma : (A++z::B).head h ∈ A := by rw [head_append_of_ne_nil na]; exact head_mem _
  have mb : (A++z::B).getLast h ∈ B := by
    obtain ⟨a,t,rfl⟩ := exists_cons_of_ne_nil nb
    rw [getLast_append_of_ne_nil h (by simp)]
    exact getLast_mem (l := a::t) (by simp)
  have hd : Disjoint (blk A) (blk B) := by
    have d := (nodup_append.mp hn.of_cons.of_cons).2.2
    exact Set.disjoint_left.mpr fun v hv hw => d v hv v (mem_cons_of_mem z hw) rfl
  exact noFive (A := A) (B := [z]) (C := B) hp e hn hc
    (spoke (hx _ (head_mem h)) ma) (spoke (hx _ hz) (mem_singleton_self _))
    (spoke (hx _ (getLast_mem h)) mb) (spoke ha ma) (spoke ez (mem_singleton_self _))
    (spoke hb mb) (crossStep p ma mb hm hd).flip

private theorem side [DecidableRel G.Adj] (hp : G.IsWagnerPlanar) (hf : LinkFree G k)
    (e : G.Adj x y) (l : List V) (hn : (x::y::l).Nodup) (hc : l.IsChain G.Adj)
    (hx : ∀ v ∈ l, G.Adj x v) : (l.filter (G.Adj y ·)).length ≤ k := by
  classical
  induction l using WellFounded.induction (measure (List.length (α := V))).wf with
  | h l ih =>
    simp only [InvImage, WellFoundedRelation.rel] at ih
    by_cases h : l = []
    · simp [h]
    by_cases ha : G.Adj y (l.head h)
    · by_cases hb : G.Adj y (l.getLast h)
      · have hr := (connected_blk hc h).preconnected
          ⟨_,head_mem h⟩ ⟨_,getLast_mem h⟩
        obtain ⟨p,hl⟩ := shortWalk (hf x (blk l) (fun v hv => hx v hv)) hr
        have sub : (l.filter (G.Adj y ·)).toFinset ⊆ (p.support.map Subtype.val).toFinset := by
          intro z hz
          simp only [mem_toFinset,mem_filter,decide_eq_true_eq] at hz
          exact mem_toFinset.mpr (forced hp e hn hc hx h ha hb p z hz.1 hz.2)
        have hh := (Finset.card_le_card sub).trans (toFinset_card_le _)
        rw [toFinset_card_of_nodup (hn.of_cons.of_cons.filter _),length_map,Walk.length_support] at hh
        exact hh.trans hl
      have eq := dropLast_append_getLast h
      have hsub : l.dropLast <+ l := by simpa only [eq] using (sublist_append_left l.dropLast [l.getLast h])
      have ch : (l.dropLast ++ [l.getLast h]).IsChain G.Adj := by rw [eq]; exact hc
      have hi := ih l.dropLast (by simp; have := length_pos_iff.mpr h; omega)
        (hn.sublist ((hsub.cons_cons y).cons_cons x)) ch.left_of_append (fun v hv => hx v (hsub.subset hv))
      conv_lhs => rw [← eq, filter_append]
      simpa [hb] using hi
    obtain ⟨a,t,rfl⟩ := exists_cons_of_ne_nil h
    change ¬ G.Adj y a at ha
    have hi := ih t (by simp) (hn.sublist (((Sublist.refl t).cons a |>.cons_cons y).cons_cons x))
      hc.tail (fun v hv => hx v (mem_cons_of_mem _ hv))
    simpa [ha] using hi


def runBound (k : ℕ) := (2*k+2)^k

theorem run_length (hp : G.IsWagnerPlanar) (hf : LinkFree G k)
    (l : List V) (hn : l.Nodup) (hc : l.IsChain G.Adj)
    (hx : ∀ v ∈ l, G.Adj x v) : l.length ≤ runBound k := by
  classical
  let _ : Fintype (blk l) := Fintype.ofFinset l.toFinset (by simp [blk])
  let H := G.induce (blk l)
  have hd (u : blk l) : H.degree u ≤ 2*k := by
    let y := u.val
    have hy : y ∈ l := u.property
    have sub : Set.MapsTo Subtype.val (↑(H.neighborFinset u) : Set (blk l))
        (↑(l.filter (G.Adj y ·)).toFinset : Set V) := by
      intro b hb
      have e : G.Adj y b.val := (H.mem_neighborFinset u b).mp hb
      exact mem_toFinset.mpr (mem_filter.mpr ⟨b.property,by simp [e]⟩)
    have hu := (Finset.card_le_card_of_injOn _ sub Subtype.val_injective.injOn).trans
      (toFinset_card_le _)
    rw [card_neighborFinset_eq_degree] at hu
    apply hu.trans
    have e := hx y hy
    suffices ∀ t : List V, t.Nodup → t.IsChain G.Adj → (∀ v ∈ t, G.Adj x v) →
        y ∈ t → (t.filter (G.Adj y ·)).length ≤ 2*k from this l hn hc hx hy
    intro t nt ct xt yt
    obtain ⟨A,B,rfl⟩ := append_of_mem yt
    have ny := nodup_append.mp nt
    have right := side hp hf e B (nodup_cons.mpr
      ⟨fun h => (xt x (mem_append_right A h)).ne rfl,ny.2.1⟩)
      ct.right_of_append.tail (fun v hv => xt v (by simp [hv]))
    have left := side hp hf e A.reverse (nodup_cons.mpr
      ⟨by simp only [mem_cons,mem_reverse,not_or]; exact ⟨e.ne,fun h =>
        (xt x (mem_append_left _ h)).ne rfl⟩,
       nodup_cons.mpr ⟨fun h => ny.2.2 y (mem_reverse.mp h) y mem_cons_self rfl,
        (by simpa using ny.1)⟩⟩)
      (isChain_reverse.mpr (ct.left_of_append.imp fun _ _ h => h.symm))
      (fun v hv => xt v (mem_append_left _ (mem_reverse.mp hv)))
    simp only [filter_reverse,length_reverse] at left
    simp [filter_append]
    omega
  by_cases h : l = []
  · simp [h]
  let a : blk l := ⟨_,head_mem h⟩
  have b := balls (G := H) (k := k) {a} (2*k) 0 (by
    intro T
    have := Finset.sum_le_sum (s := T) (fun v _ => hd v)
    simpa [Nat.mul_comm] using this) (by
      intro v
      obtain ⟨p,hl⟩ := shortWalk (hf x (blk l) (fun v hv => hx v hv))
        ((connected_blk hc h).preconnected v a)
      exact ⟨a,by simp,p,by omega⟩)
  have eq : blk l = (↑l.toFinset : Set V) := by ext; simp [blk]
  rw [Finset.card_singleton,Nat.card_coe_set_eq,eq,Set.ncard_coe_finset,toFinset_card_of_nodup hn] at b
  simpa [runBound] using b

end PlanarTuran
