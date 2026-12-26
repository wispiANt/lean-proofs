module
public import KSUrectAugment
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal U ULocal
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {E : V → V → Prop} {P W I : Finset V} {K u t R L : ℕ} {a : Clock E P}

theorem excuse (E : V → V → Prop) (P W : Finset V) (K u t : ℕ) (np : ∀ x ∈ W, x ∉ P) :
    ∃ D ⊆ W, D.card ≤ (errors E W K u t).card + P.card * volume K (radius t) ∧
      ∀ x ∈ W, x ∉ D → ∀ y, y ∉ W → E y x → Single E P W K u t y x := by
  classical
  let U := errors E W K u t
  let T := spoiled (ext E W) K (radius t) P
  let J := (firstSample E W W).filter fun z => z ∉ U ∧ z.1.val ∈ T
  have size : J.card ≤ T.card := by
    apply card_le_card_of_injOn (fun z : Slots W W => z.1.val)
    · exact fun _ h => (mem_filter.mp h).2.2
    intro x hx y hy eq
    by_contra ne
    obtain ⟨xs,xn,_⟩ := mem_filter.mp hx
    apply xn
    refine mem_filter.mpr ⟨xs,.inr ⟨y,(mem_filter.mp hy).1,Ne.symm ne,mem_prox.mpr ?_⟩⟩
    change x.1.val = y.1.val at eq
    rw [eq]
    exact near_refl _ _ _
  let D := (U ∪ J).image fun z => z.2.val
  refine ⟨D,?_,card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (size.trans (spoiled_le _ _ _ _)) _)),?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.2.property
  intro x xw xd y yw e
  let z : Slots W W := (⟨y,yw⟩,⟨x,xw⟩)
  have zs : z ∈ firstSample E W W := mem_filter.mpr ⟨mem_univ _,e⟩
  have no : z ∉ U ∪ J := fun h => xd (mem_image.mpr ⟨z,h,rfl⟩)
  have zu := (not_or.mp (mt mem_union.mpr no)).1
  exact single_from_slot z zs zu (np _ xw)
    (fun h => no (mem_union_right _ (mem_filter.mpr ⟨zs,zu,h⟩)))

open scoped Classical in
theorem roles (p : Packet a t R L I) (sym : rev E = E) (hr : 0 < R)
    (ut : u+R ≤ t) (w : W = span a I) {D : Finset V}
    (ok : ∀ x ∈ W, x ∉ D → ∀ y, y ∉ W → E y x → Single E P W K u t y x) :
    ∃ B C : Finset V, W = B ∪ C ∧ B.card = C.card ∧
      (B.filter (fun v => ¬highDeg C E v)).card * R ≤ W.card ∧
      (C.filter (fun v => ¬highDeg B E v)).card * R ≤ W.card + D.card * R ∧
      (∀ x ∈ B, x ∉ D → ∀ y ∈ active (root (2*u+1)) (ext E W) \ W, ¬ E y x) ∧
      (∀ x ∈ C, x ∉ D → ∀ y ∈ active (root (2*u+1+1)) (ext E W) \ W, ¬ E y x) := by
  classical
  subst W
  let W := span a I
  obtain ⟨j,uj,jt,bnd⟩ := boundary a u R hr W
  obtain ⟨B,bw,ib,rank,cl,prev⟩ := augment p.clos (show j ≤ t by omega)
  let C := B.image a.activator
  have pos (v) (h : v ∈ B) := Nat.zero_lt_of_lt (rank v h)
  have cw : C ⊆ W := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact span_active p.clos sym (bw hv) (pos _ hv)
  have eq : W = B ∪ C := by
    apply Subset.antisymm _ (union_subset bw cw)
    exact union_subset_union ib (image_mono _ ib)
  have to_row (v) (hv : v ∈ B) (d : a.activator v ∉ D)
      (y) (yw : y ∉ W) (e : E y (a.activator v)) :
      ¬ root (2*u+1+1) (ext E W) y ∧ a.rank y ≤ u+1 := by
    have g := ok _ (cw (mem_image_of_mem _ hv)) d y yw e
    have f : E (a.activator v) y := by rw (occs := .pos [1]) [← sym]; exact e
    have ne : y ≠ v := by rintro rfl; exact yw (bw hv)
    obtain ⟨lo,hi⟩ := (a.step v (pos _ hv)).2.2.2 y ne g.yp f
    have low : a.rank y ≤ t := by
      by_contra! n
      exact yw (bw (ib ((cl v hv y ⟨ne,g.yp,f⟩).1 n)))
    exact g.row sym (by omega) a lo (by omega) (fun h => ne (a.inj lo (pos _ hv) h))
  refine ⟨B,C,eq,(card_image_of_injOn (s := B) (f := a.activator)
    (fun _ hv _ hw g => a.inj (pos _ hv) (pos _ hw) g)).symm,?_,?_,?_,?_⟩
  · obtain ⟨T,sub,b,more⟩ := p.sinks
    refine (Nat.mul_le_mul_right _ (card_le_card (t := T) ?_)).trans
      (b.trans (card_le_card subset_union_left))
    intro v h
    obtain ⟨hv,not⟩ := mem_filter.mp h
    by_contra vt
    have dep : ∃ y ∈ B, a.dep y v := by
      by_cases vi : v ∈ I
      · obtain ⟨y,hy,d⟩ := more _ vi vt
        exact ⟨y,ib hy,d⟩
      exact prev _ hv vi
    obtain ⟨y,hy,d⟩ := dep
    exact not ⟨_,mem_image_of_mem _ hv,_,mem_image_of_mem _ hy,
      fun g => d.1 (a.inj (pos _ hv) (pos _ hy) g),by rw (occs := .pos [1]) [← sym]; exact (a.step v (pos _ hv)).1,
      by rw (occs := .pos [1]) [← sym]; exact d.2.2⟩
  · let X := W.filter fun v => a.rank v = j+1
    have bad : C.filter (fun v => ¬highDeg B E v) ⊆ X.image a.activator ∪ D := by
      intro x hx
      obtain ⟨xc,not⟩ := mem_filter.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp xc
      by_cases d : a.activator v ∈ D
      · exact mem_union_right _ d
      by_cases m : a.rank v = j+1
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨bw hv,m⟩))
      have lt := rank v hv
      obtain ⟨y,dy,ly⟩ := a.predecessor (v := v) (by omega)
      have yw : y ∈ W := by
        by_contra h
        have ly' := (to_row v hv d y h (by rw (occs := .pos [1]) [← sym]; exact dy.2.2)).2
        omega
      exact False.elim (not ⟨y,(cl v hv y dy).2 yw (by omega),v,hv,dy.1,dy.2.2,
        (a.step v (pos _ hv)).1⟩)
    refine (Nat.mul_le_mul_right R ((card_le_card bad).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)))).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_right bnd _
  · intro x hx xd y hy e
    obtain ⟨g,yw⟩ := mem_sdiff.mp hy
    have r := rank x hx
    exact (ok _ (bw hx) xd _ yw e).target sym (by omega) a (by omega) (mem_active.mp g)
  intro x hx xd y hy e
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact (to_row v hv xd y (mem_sdiff.mp hy).2 e).1 (mem_active.mp (mem_sdiff.mp hy).1)
end
end URect
