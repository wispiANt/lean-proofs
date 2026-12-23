module
public import FourHoles.Sharp.Outlook
import Mathlib.Tactic.Tauto
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B R S : Finset Point} {z v a b c : Point} {t : Prop}

def Available (A R : Finset Point) (z : Point) (t : Prop) :=
  ∃ a ∈ A, ∃ b ∈ A, precedes a b z ∧ Clear A z a b ∧ (a ∈ R ↔ t) ∧ (b ∈ R ↔ t)

theorem Available.change (u : Available A R z t) (m : Misses A B) (hz : z ∈ B) (hv : v ∈ B) :
    Available A R v t := by
  obtain ⟨a,ha,b,hb,p,q,ca,cb⟩ := u
  exact ⟨a,ha,b,hb,p.change m ha hb hz hv,q.change m ha hb hz hv,ca,cb⟩

theorem Outlook.available (o : Outlook A R z) (size : 7 ≤ A.card) :
    ∃ t, Available A R z t := by
  obtain ⟨i,j,a,b,e,h⟩ := hasPair o.d size
  have u := a.trans b
  exact ⟨o.d.red i,o.p i,o.mem u,o.p j,o.mem b,(o.order _ _ u b).mp a,o.clear u b h,
    (o.color i u).symm,(o.color j b).symm.trans e.symm⟩

theorem monoFour (eq : R ∪ S = A ∪ B) {p q r s : Point}
    (hp : p ∈ A ∪ B) (hq : q ∈ A ∪ B) (hr : r ∈ A ∪ B) (hs : s ∈ A ∪ B)
    (a : p ∈ R ↔ t) (b : q ∈ R ↔ t) (c : r ∈ R ↔ t) (d : s ∈ R ↔ t) :
    ({p,q,r,s} : Finset Point) ⊆ R ∨ ({p,q,r,s} : Finset Point) ⊆ S := by
  rw [←eq,Finset.mem_union] at hp hq hr hs
  by_cases ht : t
  · left
    simp [Finset.insert_subset_iff,a.mpr ht,b.mpr ht,c.mpr ht,d.mpr ht]
  right
  have x := hp.resolve_left (mt a.mp ht)
  have y := hq.resolve_left (mt b.mp ht)
  have z := hr.resolve_left (mt c.mp ht)
  have w := hs.resolve_left (mt d.mp ht)
  simp [Finset.insert_subset_iff,x,y,z,w]

theorem oppositePairs (s : Siblings A B) (eq : R ∪ S = A ∪ B) (no : ¬ HasHole R S)
    (hz : z ∈ B) (hv : v ∈ A) (l : Available A R z t) (r : Available B R v t) : False := by
  obtain ⟨x,hx,y,hy,p,q,cx,cy⟩ := r
  obtain ⟨a,ha,b,hb,u,w,ca,cb⟩ := l.change s.ab hz hx
  exact no (pairHole s eq ha hb hx hy u (p.change s.ba hx hy hv ha) w (q.change s.ba hx hy hv ha)
    (monoFour eq (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hy)
      (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hb) ca cy cx cb))

def NoTriple (A R : Finset Point) (z : Point) (t : Prop) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, precedes a b z → precedes b c z → precedes a c z →
  area a b c < 0 → Clear A z a b → Clear A z b c →
  (a ∈ R ↔ t) → (b ∈ R ↔ t) → (c ∈ R ↔ t) → False

theorem noTriple (s : Siblings A B) (eq : R ∪ S = A ∪ B) (no : ¬HasHole R S)
    (hz : z ∈ B) (o : Outlook B R v) (size : 5 ≤ B.card) (t : Prop) : NoTriple A R z t := by
  intro a ha b hb c hc ab bc ac cap u w ca cb cc
  obtain ⟨x,hx,cx⟩ := o.both size t
  exact no (tripleHole s eq ha hb hc hx (ab.change s.ab ha hb hz hx) (bc.change s.ab hb hc hz hx)
    (ac.change s.ab ha hc hz hx) cap (u.change s.ab ha hb hz hx) (w.change s.ab hb hc hz hx)
    (monoFour eq (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hc)
      (Finset.mem_union_left _ hb) (Finset.mem_union_left _ ha) cx cc cb ca))

structure Profile (A R : Finset Point) (z : Point) (t : Prop) : Prop where
  pair : ¬Available A R z t
  triple : ∀ color, NoTriple A R z color

theorem profiles (s : Siblings A B) (eq : R ∪ S = A ∪ B) (dis : Disjoint R S)
    (no : ¬HasHole R S) (sa : 7 ≤ A.card) (sb : 7 ≤ B.card) :
    ∃ t : Prop, (∀ z ∈ B, Profile A R z t) ∧ (∀ v ∈ A, Profile B R v (¬t)) := by
  obtain ⟨z,hz,⟨p⟩⟩ := Outlook.existsView s eq dis no (by omega) (Finset.card_pos.mp (by omega))
  have rev := eq.trans (Finset.union_comm _ _)
  obtain ⟨v,hv,⟨q⟩⟩ := Outlook.existsView s.symm rev dis no (by omega) (Finset.card_pos.mp (by omega))
  obtain ⟨u,g⟩ := p.available sa
  obtain ⟨t,h⟩ := q.available sb
  have opp : u = ¬t := by
    have ne : u ≠ t := by
      intro e
      subst u
      exact oppositePairs s eq no hz hv g h
    apply propext
    grind only
  rw [opp] at g
  exact ⟨t,fun x hx => ⟨fun r => oppositePairs s eq no hx hv r h,noTriple s eq no hx q (by omega)⟩,
    fun y hy => ⟨fun r => oppositePairs s eq no hz hy g r,noTriple s.symm rev no hy p (by omega)⟩⟩
end FourHoles.CornerGeometry
