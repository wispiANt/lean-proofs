module

public import HY.Exchange

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V T A B e f : Finset α}
  {E : Finset (Finset α)} {x y z u : α}

noncomputable def feeders (E : Finset (Finset α)) (T e : Finset α) : Finset α :=
  (e \ T).biUnion fun z => incoming E T z \ e

open Classical in
noncomputable def lightBit (E : Finset (Finset α)) (T e : Finset α) : ℕ :=
  if ∃ x, Light E T x e then 1 else 0

theorem mem_feeders : x ∈ feeders E T e ↔ x ∉ e ∧ ∃ A z, Light E T x A ∧ z ∈ A ∧
    z ∈ e ∧ z ∉ T := by
  constructor
  · intro hx
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hx
    obtain ⟨hin,ne⟩ := mem_sdiff.mp h
    obtain ⟨A,a,za⟩ := mem_incoming.mp hin
    exact ⟨ne,A,z,a,za,mem_sdiff.mp hz⟩
  · rintro ⟨ne,A,z,a,za,hz⟩
    exact mem_biUnion.mpr ⟨z,mem_sdiff.mpr hz,
      mem_sdiff.mpr ⟨mem_incoming.mpr ⟨A,a,za⟩,ne⟩⟩

theorem incoming_inter (l : Linear E) (he : e ∈ E) (ze : z ∈ e) (zt : z ∉ T) :
    (incoming E T z ∩ e).card = lightBit E T e := by
  classical
  have spec : ∀ x, x ∈ incoming E T z ∩ e ↔ Light E T x e := by
    intro v
    constructor
    · intro hv
      obtain ⟨hin,ve⟩ := mem_inter.mp hv
      obtain ⟨A,a,za⟩ := mem_incoming.mp hin
      have zv : z ≠ v := fun eq => zt (eq.symm ▸ a.1)
      rwa [common_edge_unique l he a.2.1 zv ze za ve a.2.2.1]
    exact fun a => mem_inter.mpr ⟨mem_incoming.mpr ⟨e,a,ze⟩,a.2.2.1⟩
  unfold lightBit
  split
  · rename_i ex
    obtain ⟨v,a⟩ := ex
    refine card_eq_one.mpr ⟨v,?_⟩
    ext w
    rw [spec,mem_singleton]
    exact ⟨fun b => a.2.2.2.1 w b.1 b.2.2.1, fun eq => eq.symm ▸ a⟩
  · rename_i no
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => no ⟨v,(spec v).mp hv⟩)

theorem feeders_card (l : Linear E) (he : e ∈ E) :
    (feeders E T e).card = ∑ z ∈ e \ T, ((incoming E T z).card - lightBit E T e) := by
  unfold feeders
  rw [card_biUnion]
  · refine sum_congr rfl fun v hv => ?_
    obtain ⟨ve,vt⟩ := mem_sdiff.mp hv
    rw [← incoming_inter l he ve vt]
    have := card_sdiff_add_card_inter (incoming E T v) e
    omega
  intro v hv w hw ne
  refine disjoint_left.mpr fun x xv xw => ?_
  obtain ⟨vin,xe⟩ := mem_sdiff.mp xv
  obtain ⟨A,a,va⟩ := mem_incoming.mp vin
  obtain ⟨B,b,wb⟩ := mem_incoming.mp (mem_sdiff.mp xw).1
  have wa := (b.unique a) ▸ wb
  have eq := common_edge_unique l a.2.1 he ne va (mem_sdiff.mp hv).1 wa (mem_sdiff.mp hw).1
  exact xe (eq ▸ a.2.2.1)

omit [DecidableEq α] in
theorem Double.symm (d : Double T e x y) : Double T e y x :=
  ⟨d.2.1,d.1,d.2.2.1.symm,d.2.2.2.2.1,d.2.2.2.1,
   fun v hv ve => (d.2.2.2.2.2 v hv ve).symm⟩

omit [DecidableEq α] in
theorem Double.other (d : Double T e x y) (d' : Double T e x u) : y = u :=
  (d'.2.2.2.2.2 y d.2.2.2.2.1 d.2.1).resolve_left d.2.2.1.symm

theorem marked_iff (d : Double T e x y) :
    Marked E T e ↔ ∃ A B z, Light E T x A ∧ Light E T y B ∧ z ∈ A ∧ z ∈ B := by
  constructor
  · rintro ⟨u,v,A,B,z,d',a,b,za,zb⟩
    rcases d.2.2.2.2.2 u a.1 d'.1 with rfl|rfl
    · have eq := d.other d'
      subst v
      exact ⟨A,B,z,a,b,za,zb⟩
    · have eq := d.symm.other d'
      subst v
      exact ⟨B,A,z,b,a,zb,za⟩
  · rintro ⟨A,B,z,a,b,za,zb⟩
    exact ⟨x,y,A,B,z,d,a,b,za,zb⟩

open Classical in
noncomputable def markedAt (E : Finset (Finset α)) (T : Finset α) (x : α) :=
  E.filter fun e => x ∈ e ∧ Marked E T e

theorem marked_card (h : Five V E) (l : Linear E) (t : Minimum V E T) (a : Light E T x A) :
    (feeders E T A).card = (markedAt E T x).card := by
  classical
  have toEdge : ∀ y ∈ feeders E T A, ∃ e ∈ markedAt E T x, Double T e x y := by
    intro y hy
    obtain ⟨ya,B,z,b,zb,za,_⟩ := mem_feeders.mp hy
    obtain ⟨e,⟨he,d⟩,_⟩ := forced_double h l t a b
      (fun eq => ya (eq ▸ a.2.2.1)) za zb
    exact ⟨e,mem_filter.mpr ⟨he,d.1,(marked_iff d).mpr ⟨A,B,z,a,b,za,zb⟩⟩,d⟩
  choose g hg dg using toEdge
  refine card_bij g hg (fun y hy u hu eq =>
    (dg y hy).other (eq.symm ▸ dg u hu)) ?_
  intro e he
  obtain ⟨ef,xe,m⟩ := mem_filter.mp he
  obtain ⟨u,v,C,D,w,d',c,d,_,_⟩ := m
  have ex : ∃ y, Double T e x y := by
    rcases d'.2.2.2.2.2 x a.1 xe with eq|eq
    · exact ⟨v,eq.symm ▸ d'⟩
    · exact ⟨u,eq.symm ▸ d'.symm⟩
  obtain ⟨y,dy⟩ := ex
  obtain ⟨A',B,z,a',b,za,zb⟩ := (marked_iff dy).mp (mem_filter.mp he).2.2
  have eq := a'.unique a
  subst A'
  have hy : y ∈ feeders E T A := by
    refine mem_feeders.mpr ⟨fun ya => dy.2.2.1.symm (a.2.2.2.1 y b.1 ya),B,z,b,zb,za,?_⟩
    intro zt
    exact dy.2.2.1 ((a.2.2.2.1 z zt za).symm.trans (b.2.2.2.1 z zt zb))
  exact ⟨y,hy,common_edge_unique l (mem_filter.mp (hg y hy)).1 ef dy.2.2.1
    (dg y hy).1 dy.1 (dg y hy).2.1 dy.2.1⟩

end HenningYeo
