module

public import HY.ExchangeMarked

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V T A B C e f : Finset α}
  {E : Finset (Finset α)} {x y z u v w : α}

/-- Replacing three selected vertices by two leaves some edge uncovered. -/
theorem lost_three (t : Minimum V E T)
    (xt : x ∈ T) (yt : y ∈ T) (vt : v ∈ T)
    (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v) (zV : z ∈ V) (wV : w ∈ V) :
    ∃ f ∈ E, z ∉ f ∧ w ∉ f ∧ ∀ u ∈ T, u ∈ f → u = x ∨ u = y ∨ u = v := by
  let R := ((T.erase x).erase y).erase v
  let U := insert z (insert w R)
  have sub : U ⊆ V := insert_subset zV (insert_subset wV (Subset.trans
    (erase_subset _ _) (Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) t.1))))
  have no : ¬ Hits E U := by
    intro hit
    have := tau_le sub hit
    have := card_erase_add_one xt
    have := card_erase_add_one (mem_erase.mpr ⟨xy.symm,yt⟩)
    have : R.card + 1 = ((T.erase x).erase y).card :=
      card_erase_add_one (mem_erase.mpr ⟨yv.symm,mem_erase.mpr ⟨xv.symm,vt⟩⟩)
    have : U.card ≤ (insert w R).card + 1 := card_insert_le _ _
    have := card_insert_le w R
    have := t.2.2
    omega
  unfold Hits at no
  push Not at no
  obtain ⟨f,hf,miss⟩ := no
  refine ⟨f,hf,miss z (mem_insert_self _ _),miss w (mem_insert_of_mem (mem_insert_self _ _)),
    fun u ut uf => ?_⟩
  by_contra! ne
  exact miss u (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne.2.2,
    mem_erase.mpr ⟨ne.2.1,mem_erase.mpr ⟨ne.1,ut⟩⟩⟩))) uf

theorem Light.other_hit (a : Light E T x A) (za : z ∈ A) (hf : f ∈ E)
    (zf : z ∉ f) : ∃ u ∈ T, u ∈ f ∧ u ≠ x := by
  have ne : f ≠ A := fun eq => zf (eq.symm ▸ za)
  obtain ⟨u,hu,uf⟩ := a.2.2.2.2 f (mem_erase.mpr ⟨ne,hf⟩)
  exact ⟨u,(mem_erase.mp hu).2,uf,(mem_erase.mp hu).1⟩

theorem third_forced (h : Five V E) (l : Linear E) (t : Minimum V E T)
    (he : e ∈ E) (d : Double T e x y) (m : Marked E T e) (hv : v ∈ feeders E T e) :
    ∃ f ∈ E, f ≠ e ∧ (Double T f x v ∨ Double T f y v) := by
  obtain ⟨A,B,z,a,b,za,zb⟩ := (marked_iff d).mp m
  obtain ⟨ve,C,w,c,wc,we,_⟩ := mem_feeders.mp hv
  have xv : x ≠ v := fun eq => ve (eq ▸ d.1)
  have yv : y ≠ v := fun eq => ve (eq ▸ d.2.1)
  obtain ⟨f,hf,zf,wf,only⟩ := lost_three t a.1 b.1 c.1 d.2.2.1 xv yv
    ((h A a.2.1).1 za) ((h C c.2.1).1 wc)
  have fe : f ≠ e := fun eq => wf (eq.symm ▸ we)
  have no : x ∈ f → y ∈ f → False := fun xf yf =>
    fe (common_edge_unique l hf he d.2.2.1 xf d.1 yf d.2.1)
  obtain ⟨u,ut,uf,uv⟩ := c.other_hit wc hf wf
  refine ⟨f,hf,fe,?_⟩
  rcases only u ut uf with ux|uy|eq
  · have xf := ux ▸ uf
    have yf := no xf
    obtain ⟨q,qt,qf,qx⟩ := a.other_hit za hf zf
    have qv := ((only q qt qf).resolve_left qx).resolve_left (fun eq => yf (eq ▸ qf))
    exact Or.inl ⟨xf,qv ▸ qf,xv,a.1,c.1,fun r rt rf =>
      (only r rt rf).imp_right (fun disj => disj.resolve_left (fun eq => yf (eq ▸ rf)))⟩
  · have yf := uy ▸ uf
    have xf : x ∉ f := fun hx => no hx yf
    obtain ⟨q,qt,qf,qy⟩ := b.other_hit zb hf zf
    have qv := ((only q qt qf).resolve_left (fun eq => xf (eq ▸ qf))).resolve_left qy
    exact Or.inr ⟨yf,qv ▸ qf,yv,b.1,c.1,fun r rt rf =>
      (only r rt rf).resolve_left (fun eq => xf (eq ▸ rf))⟩
  · exact (uv eq).elim

open Classical in
noncomputable def doublesAt (E : Finset (Finset α)) (T : Finset α) (x : α) :=
  E.filter fun e => ∃ y, Double T e x y

theorem third_bound (h : Five V E) (l : Linear E) (t : Minimum V E T)
    (he : e ∈ E) (d : Double T e x y) (m : Marked E T e) :
    (feeders E T e).card + 2 ≤ (doublesAt E T x).card + (doublesAt E T y).card := by
  classical
  choose g hg ng dg using fun v hv => third_forced h l t he d m (v := v) hv
  let X := (doublesAt E T x).erase e
  let Y := (doublesAt E T y).erase e
  have card : (feeders E T e).card ≤ (X ∪ Y).card := by
    refine card_le_card_of_injOn (fun v => if hv : v ∈ feeders E T e then g v hv else e) ?_ ?_
    · intro v hv
      change v ∈ feeders E T e at hv
      change (if h' : v ∈ feeders E T e then g v h' else e) ∈ X ∪ Y
      rw [dite_eq_left hv]
      rcases dg v hv with hx|hy
      · exact mem_union_left _ (mem_erase.mpr ⟨ng v hv,mem_filter.mpr ⟨hg v hv,v,hx⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨ng v hv,mem_filter.mpr ⟨hg v hv,v,hy⟩⟩)
    · intro v hv u hu eq
      change v ∈ feeders E T e at hv
      change u ∈ feeders E T e at hu
      simp only [dite_eq_left hv,dite_eq_left hu] at eq
      have ve := (mem_feeders.mp hv).1
      have du := dg u hu
      rw [← eq] at du
      rcases dg v hv with dx|dy <;> rcases du with dx'|dy'
      · exact dx.other dx'
      · exact (dy'.2.2.2.2.2 v dx.2.2.2.2.1 dx.2.1).resolve_left (fun ev => ve (ev.symm ▸ d.2.1))
      · exact (dx'.2.2.2.2.2 v dy.2.2.2.2.1 dy.2.1).resolve_left (fun ev => ve (ev.symm ▸ d.1))
      · exact dy.other dy'
  have := card_union_le X Y
  have : X.card + 1 = (doublesAt E T x).card := card_erase_add_one (mem_filter.mpr ⟨he,y,d⟩)
  have : Y.card + 1 = (doublesAt E T y).card := card_erase_add_one (mem_filter.mpr ⟨he,x,d.symm⟩)
  omega

end HenningYeo
