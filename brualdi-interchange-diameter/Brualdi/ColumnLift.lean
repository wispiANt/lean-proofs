module

public import Brualdi.Rectangles
public import Brualdi.EdgeColour

@[expose] public section
namespace BipartiteFeedback

open Finset

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The four corners of a single occurrence in a cover. -/
private structure Tile (A : R → C → ℤ) where
  i : R
  j : R
  x : C
  y : C
  ix : A i x = 1
  iy : A i y = -1
  jx : A j x = -1
  jy : A j y = 1

variable {A : R → C → ℤ}

private def Tile.mat (p : Tile A) := signRect p.i p.j p.x p.y

private abbrev Tile.hit (p : Tile A) (u : R) (z : C) :=
  (p.i = u ∨ p.j = u) ∧ (p.x = z ∨ p.y = z)

omit [Fintype R] [Fintype C] in
private lemma Tile.entry (p : Tile A) (u : R) (z : C) :
    p.mat u z = if p.hit u z then A u z else 0 := by
  rcases p with ⟨i,j,x,y,hix,hiy,hjx,hjy⟩
  have hij : i ≠ j := by rintro rfl; omega
  have hxy : x ≠ y := by rintro rfl; omega
  simp only [Tile.mat, Tile.hit, signRect, signCell, Pi.sub_apply]
  by_cases hi : i = u <;> by_cases hj : j = u <;>
    by_cases hx : x = z <;> by_cases hy : y = z <;>
    subst_vars <;> simp_all

omit [Fintype R] [Fintype C] in
private lemma tiles_of_mem (B : R → C → ℤ)
    (h : B ∈ AddSubmonoid.closure (alternatingRects A)) :
    ∃ (E : Type) (_ : Fintype E) (p : E → Tile A), (∑ e, (p e).mat) = B := by
  induction h using AddSubmonoid.closure_induction with
  | mem B h =>
    obtain ⟨i,j,x,y,hix,hiy,hjx,hjy,rfl⟩ := h
    refine ⟨Unit, inferInstance, fun _ => ⟨i,j,x,y,hix,hiy,hjx,hjy⟩, ?_⟩
    simp [Tile.mat]
  | zero => exact ⟨Empty, inferInstance, Empty.elim, by simp⟩
  | add B D _ _ hb hd =>
    obtain ⟨E,fE,p,rfl⟩ := hb
    obtain ⟨F,fF,q,rfl⟩ := hd
    exact ⟨E ⊕ F, inferInstance, Sum.elim p q, by simp [Fintype.sum_sum_type]⟩

omit [Fintype R] [Fintype C] in
private lemma tiles_count {E : Type} [Fintype E] (p : E → Tile A)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1) (t : ℕ) :
    (∑ e, (p e).mat) = t • A ↔
    ∀ i x, (univ.filter fun e => (p e).hit i x).card = t := by
  have h (i : R) (x : C) :
      (∑ e, (p e).mat) i x =
        ((univ.filter fun e => (p e).hit i x).card : ℤ) * A i x := by
    simp [Tile.entry, ← sum_filter]
  constructor
  · intro ht i x
    have hn : A i x ≠ 0 := by have := sign i x; omega
    specialize h i x
    rw [ht, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul] at h
    exact_mod_cast (mul_right_cancel₀ hn h.symm)
  · intro ht
    funext i x
    rw [h, ht]
    simp

private lemma grouped_count {E : Type} [Fintype E] {b d : ℕ} (P : E → Prop)
    [DecidablePred P] (f : E → Fin (b*d))
    (hf : ∀ v, ∃! e, P e ∧ f e = v) (u : Fin d) :
    (univ.filter fun e => P e ∧ (finProdFinEquiv.symm (f e)).2 = u).card = b := by
  let g := fun e => finProdFinEquiv.symm (f e)
  apply Eq.trans (b := (univ : Finset (Fin b)).card) _ (by simp)
  apply card_bij (fun e _ => (g e).1)
  · exact fun _ _ => mem_univ _
  · intro e he e' he' heq
    obtain ⟨pe,hu⟩ := (mem_filter.mp he).2
    obtain ⟨pe',hu'⟩ := (mem_filter.mp he').2
    have hh : f e = f e' := finProdFinEquiv.symm.injective (Prod.ext heq (hu.trans hu'.symm))
    exact (hf (f e')).unique ⟨pe, hh⟩ ⟨pe', rfl⟩
  · intro v _
    obtain ⟨e,⟨hp,he⟩,_⟩ := hf (finProdFinEquiv (v,u))
    refine ⟨e, mem_filter.mpr ⟨mem_univ _, hp, ?_⟩, ?_⟩
    · simp [he]
    · change (finProdFinEquiv.symm (f e)).1 = v
      rw [he, Equiv.symm_apply_apply]

private lemma active_count {E : Type} [Fintype E]
    (I P : E → Prop) [DecidablePred I] [DecidablePred P]
    (Q : {e // I e} → Prop) [DecidablePred Q]
    (active : ∀ e, P e → I e)
    (eqn : ∀ e, Q e ↔ P e.val) :
    (univ.filter Q).card = (univ.filter P).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, (eqn e).mp (mem_filter.mp he).2⟩
  · exact fun e _ e' _ h => Subtype.ext h
  · intro e he
    have hp := (mem_filter.mp he).2
    exact ⟨⟨e, active e hp⟩, mem_filter.mpr ⟨mem_univ _, (eqn _).mpr hp⟩, rfl⟩

omit [Fintype C] in
private lemma allocate_column {E : Type} [Fintype E] (p : E → Tile A)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1) (b d : ℕ) (hd : 0 < d)
    (z : C) (cnt : ∀ i, (univ.filter fun e => (p e).hit i z).card = b*d) :
    ∃ g : E → Fin d, ∀ i u,
      (univ.filter fun e => (p e).hit i z ∧ g e = u).card = b := by
  let I := fun e => (p e).x = z ∨ (p e).y = z
  let L := {i // A i z = 1}
  let N := {i // A i z = -1}
  have ends (e : {e // I e}) : ∃ a : L, ∃ n : N, ∀ i, (p e.val).hit i z ↔
      a.val = i ∨ n.val = i := by
    have he := e.property
    rcases he with hx|hy
    · exact ⟨⟨(p e.val).i, by rw [← hx]; exact (p e.val).ix⟩,
        ⟨(p e.val).j, by rw [← hx]; exact (p e.val).jx⟩, fun i => by simp [Tile.hit, hx]⟩
    · exact ⟨⟨(p e.val).j, by rw [← hy]; exact (p e.val).jy⟩,
        ⟨(p e.val).i, by rw [← hy]; exact (p e.val).iy⟩, fun i => by simp [Tile.hit, hy, or_comm]⟩
  choose a n ha using ends
  have dis (i : L) (j : N) : i.val ≠ j.val := by
    intro he
    have hi := i.property
    rw [he, j.property] at hi
    omega
  have left (i : L) (e : {e // I e}) : a e = i ↔ (p e.val).hit i.val z := by
    rw [ha, Subtype.ext_iff, or_iff_left (dis i (n e)).symm]
  have right (j : N) (e : {e // I e}) : n e = j ↔ (p e.val).hit j.val z := by
    rw [ha, Subtype.ext_iff, or_iff_right (dis (a e) j)]
  have hl (i : L) : (univ.filter fun e => a e = i).card = b*d :=
    (active_count I (fun e => (p e).hit i.val z) _ (fun _ h => h.2) (left i)).trans (cnt i.val)
  have hr (j : N) : (univ.filter fun e => n e = j).card = b*d :=
    (active_count I (fun e => (p e).hit j.val z) _ (fun _ h => h.2) (right j)).trans (cnt j.val)
  obtain ⟨f,hf,hg⟩ := regular_edge_colouring a n (b*d) hl hr
  let g := fun e => if h : I e then (finProdFinEquiv.symm (f ⟨e,h⟩)).2 else (⟨0,hd⟩ : Fin d)
  have eval (e : {e // I e}) : g e.val = (finProdFinEquiv.symm (f e)).2 := by
    simp [g, e.property]
  refine ⟨g, fun i u => ?_⟩
  have hcol : ∀ v, ∃! e : {e // I e}, (p e.val).hit i z ∧ f e = v := by
    intro v
    rcases sign i z with hi|hi
    · simpa only [left] using hf ⟨i,hi⟩ v
    · simpa only [right] using hg ⟨i,hi⟩ v
  apply Eq.trans _ (grouped_count (fun e : {e // I e} => (p e.val).hit i z) f hcol u)
  symm
  apply active_count I _ _ (fun _ h => h.1.2)
  intro e
  rw [eval]

/- Split column passages into groups of b perfect matchings, with one
group for each of d new column copies. -/
omit [Fintype C] in
theorem column_lift (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1) (b d : ℕ)
    (h : (b*d) • A ∈ AddSubmonoid.closure (alternatingRects A)) :
    b • (fun i (x : C × Fin d) => A i x.1) ∈ AddSubmonoid.closure
      (alternatingRects (fun i (x : C × Fin d) => A i x.1)) := by
  let B := fun i (x : C × Fin d) => A i x.1
  change b • B ∈ AddSubmonoid.closure (alternatingRects B)
  by_cases hd : 0 < d
  · obtain ⟨E,fE,p,hp⟩ := tiles_of_mem _ h
    have cnt := (tiles_count p sign (b*d)).mp hp
    choose g hg using fun z => allocate_column p sign b d hd z (fun i => cnt i z)
    let q : E → Tile B := fun e => ⟨(p e).i, (p e).j,
      ((p e).x,g (p e).x e), ((p e).y,g (p e).y e),
      (p e).ix, (p e).iy, (p e).jx, (p e).jy⟩
    have eq : (∑ e, (q e).mat) = b • B := by
      apply (tiles_count q (fun i z => sign i z.1) b).mpr
      rintro i ⟨z,u⟩
      rw [← hg z i u]
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and, q, Tile.hit, Prod.mk.injEq]
      by_cases hx : (p e).x = z <;> by_cases hy : (p e).y = z <;> simp [hx,hy]
    rw [← eq]
    apply AddSubmonoid.sum_mem
    intro e _
    exact AddSubmonoid.subset_closure ⟨(q e).i, (q e).j, (q e).x, (q e).y,
      (q e).ix, (q e).iy, (q e).jx, (q e).jy, rfl⟩
  · have e : b • B = 0 := by
      funext i z
      have := z.2.isLt
      omega
    rw [e]
    exact zero_mem _

end BipartiteFeedback
