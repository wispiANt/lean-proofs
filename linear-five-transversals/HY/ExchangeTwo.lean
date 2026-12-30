module

public import HY.ExchangeThird
public import HY.Lift

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V T A B C e f : Finset α}
  {E : Finset (Finset α)} {x y z u v w : α}

def Sole (T A : Finset α) (w : α) := w ∈ T ∧ w ∈ A ∧ ∀ u ∈ T, u ∈ A → u = w

structure Twin (E : Finset (Finset α)) (T : Finset α) (w : α) (A B : Finset α) : Prop where
  ha : A ∈ E
  hb : B ∈ E
  ne : A ≠ B
  a : Sole T A w
  b : Sole T B w
  other : ∀ f ∈ E, f ≠ A → f ≠ B → ∃ u ∈ T, u ∈ f ∧ u ≠ w

omit [DecidableEq α] in
theorem Twin.symm (d : Twin E T w A B) : Twin E T w B A :=
  ⟨d.hb,d.ha,d.ne.symm,d.b,d.a,fun f hf fb fa => d.other f hf fa fb⟩

theorem Twin.only (d : Twin E T w A B) (hf : f ∈ E) (p : Sole T f w) : f = A ∨ f = B := by
  by_contra! ne
  obtain ⟨q,qt,qf,n⟩ := d.other f hf ne.1 ne.2
  exact n (p.2.2 q qt qf)

open Classical in
noncomputable def neighbors (E : Finset (Finset α)) (T : Finset α) (w : α) :=
  T.filter fun x => (∃ A, Light E T x A) ∧ ∃ e ∈ E, Double T e w x

noncomputable def freeFeeders (E : Finset (Finset α)) (T : Finset α) (w : α) (A : Finset α) :=
  feeders E T A \ neighbors E T w

theorem mem_freeFeeders : x ∈ freeFeeders E T w A ↔
    x ∈ feeders E T A ∧ ∀ e ∈ E, ¬ Double T e w x := by
  classical
  unfold freeFeeders neighbors
  rw [mem_sdiff]
  refine and_congr_right fun hx => ?_
  obtain ⟨_,B,z,b,_⟩ := mem_feeders.mp hx
  have hl : ∃ A, Light E T x A := ⟨B,b⟩
  simp [b.1,hl]

theorem Twin.force (h : Five V E) (t : Minimum V E T) (d : Twin E T w A B)
    (px : x ∈ freeFeeders E T w A) (qy : y ∈ freeFeeders E T w B) (ne : y ≠ x) :
    ∃ f ∈ E, x ∈ f ∧ y ∈ f ∧ ∀ u ∈ T, u ∈ f → u = w ∨ u = x ∨ u = y := by
  obtain ⟨hx,nx⟩ := mem_freeFeeders.mp px
  obtain ⟨hy,ny⟩ := mem_freeFeeders.mp qy
  obtain ⟨xa,C,z,c,zc,za,_⟩ := mem_feeders.mp hx
  obtain ⟨yb,D,v,k,vd,vb,_⟩ := mem_feeders.mp hy
  have wx : w ≠ x := fun eq => xa (eq ▸ d.a.2.1)
  have wy : w ≠ y := fun eq => yb (eq ▸ d.b.2.1)
  obtain ⟨f,hf,zf,vf,only⟩ := lost_three t d.a.1 c.1 k.1 wx wy ne.symm
    ((h A d.ha).1 za) ((h B d.hb).1 vb)
  obtain ⟨q,qt,qf,qw⟩ := d.other f hf (fun eq => zf (eq.symm ▸ za)) (fun eq => vf (eq.symm ▸ vb))
  have either := (only q qt qf).resolve_left qw
  have xf : x ∈ f := by
    by_contra no
    have yf := (either.resolve_left (fun eq => no (eq ▸ qf))) ▸ qf
    obtain ⟨r,rt,rf,ry⟩ := k.other_hit vd hf vf
    have rw' := (only r rt rf).resolve_right (fun disj => ry (disj.resolve_left (fun eq => no (eq ▸ rf))))
    exact ny f hf ⟨rw' ▸ rf,yf,wy,d.a.1,k.1,fun u ut uf =>
      (only u ut uf).imp_right (fun disj => disj.resolve_left (fun eq => no (eq ▸ uf)))⟩
  have yf : y ∈ f := by
    by_contra no
    obtain ⟨r,rt,rf,rx⟩ := c.other_hit zc hf zf
    have rw' := (only r rt rf).resolve_right (fun disj => no (disj.resolve_left rx ▸ rf))
    exact nx f hf ⟨rw' ▸ rf,xf,wx,d.a.1,c.1,fun u ut uf =>
      (only u ut uf).imp_right (fun disj => disj.resolve_right (fun eq => no (eq ▸ uf)))⟩
  exact ⟨f,hf,xf,yf,only⟩

theorem Twin.others_le_two (h : Five V E) (t : Minimum V E T) (bd : Bounded V E 3)
    (d : Twin E T w A B) (px : x ∈ freeFeeders E T w A) :
    ((freeFeeders E T w B).erase x).card ≤ 2 := by
  obtain ⟨_,C,z,c,_⟩ := mem_feeders.mp (mem_freeFeeders.mp px).1
  have hforce : ∀ y ∈ (freeFeeders E T w B).erase x,
      ∃ f ∈ E, x ∈ f ∧ y ∈ f ∧ ∀ u ∈ T, u ∈ f → u = w ∨ u = x ∨ u = y :=
    fun y hy => d.force h t px (mem_erase.mp hy).2 (mem_erase.mp hy).1
  choose g hg gx gy only using hforce
  let S := E.filter fun e => x ∈ e
  have sz : S.card ≤ 3 := bd x (t.1 c.1)
  have := card_erase_add_one (show C ∈ S from mem_filter.mpr ⟨c.2.1,c.2.2.1⟩)
  suffices le : ((freeFeeders E T w B).erase x).card ≤ (S.erase C).card by omega
  let Q := (freeFeeders E T w B).erase x
  refine card_le_card_of_injOn (fun v => if hv : v ∈ Q then g v hv else C) ?_ ?_
  · intro y hy
    change y ∈ Q at hy
    obtain ⟨yb,D,v,k,_⟩ := mem_feeders.mp (mem_freeFeeders.mp (mem_erase.mp hy).2).1
    change (if hv : y ∈ Q then g y hv else C) ∈ S.erase C
    rw [dite_eq_left hy]
    exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hy).1
      (c.2.2.2.1 _ k.1 (eq ▸ gy y hy)),mem_filter.mpr ⟨hg y hy,gx y hy⟩⟩
  · intro y hy u hu eq
    change y ∈ Q at hy
    change u ∈ Q at hu
    simp only [dite_eq_left hy,dite_eq_left hu] at eq
    obtain ⟨yb,D,v,k,_⟩ := mem_feeders.mp (mem_freeFeeders.mp (mem_erase.mp hy).2).1
    exact ((only u hu y k.1 (eq ▸ gy y hy)).resolve_left
      (fun ew => yb (ew.symm ▸ d.b.2.1))).resolve_left (mem_erase.mp hy).1

theorem twin_bounds (h : Five V E) (t : Minimum V E T) (bd : Bounded V E 3)
    (d : Twin E T w A B) :
    let a := (feeders E T A).card
    let b := (feeders E T B).card
    let r := (neighbors E T w).card
    let c := (freeFeeders E T w A ∩ freeFeeders E T w B).card
    c ≤ min 3 a ∧ (a > r → b ≤ 3 + r ∧ (b = 3 + r → a - r ≤ c)) := by
  let P := freeFeeders E T w A
  let Q := freeFeeders E T w B
  let R := neighbors E T w
  have ap : (feeders E T A).card ≤ P.card + R.card := by
    have := card_sdiff_add_card_inter (feeders E T A) R
    have := card_le_card (inter_subset_right (s₁ := feeders E T A) (s₂ := R))
    unfold P freeFeeders
    unfold R at *
    omega
  have bq : (feeders E T B).card ≤ Q.card + R.card := by
    have := card_sdiff_add_card_inter (feeders E T B) R
    have := card_le_card (inter_subset_right (s₁ := feeders E T B) (s₂ := R))
    unfold Q freeFeeders
    unfold R at *
    omega
  have ca : (P ∩ Q).card ≤ (feeders E T A).card :=
    card_le_card (Subset.trans inter_subset_left sdiff_subset)
  have ub : ∀ y ∈ P, Q.card ≤ 3 := by
    intro y hy
    have le : (Q.erase y).card ≤ 2 := d.others_le_two h t bd hy
    by_cases yy : y ∈ Q
    · rw [card_erase_of_mem yy] at le; omega
    rw [erase_eq_of_notMem yy] at le; omega
  have cq := card_le_card (inter_subset_right (s₁ := P) (s₂ := Q))
  have cp := card_le_card (inter_subset_left (s₁ := P) (s₂ := Q))
  change (P ∩ Q).card ≤ min 3 (feeders E T A).card ∧
    ((feeders E T A).card > R.card → (feeders E T B).card ≤ 3 + R.card ∧
      ((feeders E T B).card = 3 + R.card → (feeders E T A).card - R.card ≤ (P ∩ Q).card))
  by_cases hp : P.Nonempty
  · obtain ⟨y,hy⟩ := hp
    have := ub y hy
    refine ⟨by omega,fun _ => ⟨by omega,fun eq => ?_⟩⟩
    have sub : P ⊆ Q := by
      intro u hu
      by_contra no
      have le : (Q.erase u).card ≤ 2 := d.others_le_two h t bd hu
      rw [erase_eq_of_notMem no] at le
      omega
    rw [inter_eq_left.mpr sub]
    omega
  rw [← card_pos] at hp
  omega

end HenningYeo
