module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

open Finset
open scoped Pointwise
namespace Bajnok
variable {n : ℕ} [NeZero n]
local notation "G" => ZMod n

def wedge (X Y : Finset G) : Finset G :=
  ((X ×ˢ Y).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2

omit [NeZero n] in
lemma mem_wedge {X Y : Finset G} {z : G} :
    z ∈ wedge X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ x + y = z := by
  simp [wedge, and_assoc, exists_and_left]

def dbl (x : G) := x + x

omit [NeZero n] in
lemma dbl_add (x y : G) : dbl (x+y) = dbl x + dbl y := by unfold dbl; abel

lemma two_roots {x y z : G} (h : dbl x = dbl y) (k : dbl x = dbl z)
    (ne : x ≠ y) : z = x ∨ z = y := by
  have aux (a : G) : a.val + a.val = (dbl a).val ∨ a.val + a.val = (dbl a).val + n := by
    rcases lt_or_ge (a.val + a.val) n with l | l
    · exact Or.inl (ZMod.val_add_of_lt l).symm
    · exact Or.inr (ZMod.val_add_val_of_le l)
  have X := aux x
  have Y := aux y
  have Z := aux z
  rw [← h] at Y
  rw [← k] at Z
  have inj := ZMod.val_injective n
  have := mt (@inj x y) ne
  exact (show z.val = x.val ∨ z.val = y.val by omega).imp (@inj z x) (@inj z y)

def full (A : Finset G) :=
  (A.image dbl).filter fun z => 1 < (A.filter fun x => dbl x = z).card

omit [NeZero n] in
lemma mem_full {A : Finset G} {z : G} :
    z ∈ full A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dbl x = z ∧ dbl y = z := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (mem_filter.mp h).2
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp hy
    exact ⟨x,ha,y,hc,hne,hb,hd⟩
  · rintro ⟨x,hx,y,hy,ne,h,k⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,h⟩, one_lt_card.mpr
      ⟨x,mem_filter.mpr ⟨hx,h⟩,y,mem_filter.mpr ⟨hy,k⟩,ne⟩⟩

lemma saturated {A : Finset G} {x : G} (h : dbl x ∈ full A) : x ∈ A := by
  obtain ⟨a,ha,b,hb,ne,e,f⟩ := mem_full.mp h
  rcases two_roots (e.trans f.symm) e ne with rfl | rfl <;> assumption

lemma layers (A : Finset G) : (A.image dbl).card + (full A).card = A.card := by
  unfold full
  have e := sum_card_fiberwise_eq_card_filter A (A.image dbl) dbl
  rw [filter_true_of_mem (fun x hx => mem_image_of_mem dbl hx)] at e
  rw [← e, card_eq_sum_ones, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  let F := A.filter fun y => dbl y = dbl x
  have h : x ∈ F := mem_filter.mpr ⟨hx,rfl⟩
  have pos := card_pos.mpr (show F.Nonempty from ⟨x,h⟩)
  split
  · rename_i ht
    change 1 < F.card at ht
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp ht
    have sub : F ⊆ {a,b} := by
      intro y hy
      have ea := (mem_filter.mp ha).2
      have eb := (mem_filter.mp hb).2
      simpa using two_roots (ea.trans eb.symm) (ea.trans (mem_filter.mp hy).2.symm) ne
    have le := card_le_card sub
    rw [card_pair ne] at le
    change 1 + 1 = F.card
    omega
  · rename_i ht
    change ¬ 1 < F.card at ht
    change 1 + 0 = F.card
    omega

omit [NeZero n] in
lemma first_layer (A : Finset G) :
    full A + A.image dbl ⊆ (wedge A A).image dbl := by
  intro z hz
  obtain ⟨b,hb,t,ht,rfl⟩ := mem_add.mp hz
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := mem_full.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have aux (a : G) (ha : a ∈ A) (e : dbl a = b) (d : a ≠ u) :
      b + dbl u ∈ (wedge A A).image dbl :=
    mem_image.mpr ⟨a+u,mem_wedge.mpr ⟨a,ha,u,hu,d,rfl⟩, by rw [dbl_add,e]⟩
  by_cases h : x = u
  · exact aux y hy ey (by subst u; exact ne.symm)
  exact aux x hx ex h

omit [NeZero n] in
lemma second_layer (A : Finset G) :
    wedge (full A) (A.image dbl) ⊆ full (wedge A A) := by
  intro z hz
  obtain ⟨b,hb,t,ht,d,rfl⟩ := mem_wedge.mp hz
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := mem_full.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have aux (a : G) (ha : a ∈ A) (e : dbl a = b) : a+u ∈ wedge A A :=
    mem_wedge.mpr ⟨a,ha,u,hu,fun h => d (e.symm.trans (congrArg dbl h)),rfl⟩
  exact mem_full.mpr ⟨_,aux x hx ex,_,aux y hy ey,
    fun h => ne (add_right_cancel h), by rw [dbl_add,ex], by rw [dbl_add,ey]⟩

def UniqueAt (X Y : Finset G) (a : G) : Prop :=
  a ∈ X ∧ a ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, x + y = dbl a → x = a ∧ y = a

lemma projected {A : Finset G} {z : G} (hz : z ∈ full A) (miss : z ∉ wedge A A) :
    UniqueAt (full A) (A.image dbl) z := by
  refine ⟨hz,(mem_filter.mp hz).1,?_⟩
  intro b hb t ht e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have k : dbl (z-u) = b := by
    apply add_right_cancel (b := dbl u)
    rw [← dbl_add,sub_add_cancel,e]
  have h : z-u ∈ A := saturated (k.symm ▸ hb : dbl (z-u) ∈ full A)
  have l : z-u = u := by
    by_contra ne
    exact miss (mem_wedge.mpr ⟨_,h,_,hu,ne,sub_add_cancel _ _⟩)
  have p : dbl u = z := by unfold dbl; exact (sub_eq_iff_eq_add.mp l).symm
  rw [l,p] at k
  exact ⟨k.symm,p⟩

lemma missing_bound (A : Finset G) (h : (A+A) \ wedge A A ⊆ full A) :
    ((A+A) \ wedge A A).card + (wedge (full A) (A.image dbl)).card ≤
      (full A + A.image dbl).card := by
  let D := (A+A) \ wedge A A
  have sub : D.image dbl ⊆ (full A + A.image dbl) \ wedge (full A) (A.image dbl) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have u := projected (h hz) (mem_sdiff.mp hz).2
    refine mem_sdiff.mpr ⟨mem_add.mpr ⟨_,u.1,_,u.2.1,rfl⟩,?_⟩
    intro hw
    obtain ⟨x,hx,y,hy,ne,e⟩ := mem_wedge.mp hw
    obtain ⟨rfl,rfl⟩ := u.2.2 x hx y hy e
    exact ne rfl
  have inj : Set.InjOn dbl (D : Set G) := by
    intro x hx y hy e
    by_contra ne
    have u := projected (h hx) (mem_sdiff.mp hx).2
    obtain ⟨s,hs,es⟩ := mem_image.mp (first_layer A
      (mem_add.mpr ⟨_,u.1,_,u.2.1,rfl⟩) : dbl x ∈ (wedge A A).image dbl)
    rcases two_roots e es.symm ne with rfl | rfl
    · exact (mem_sdiff.mp hx).2 hs
    · exact (mem_sdiff.mp hy).2 hs
  have incl : wedge (full A) (A.image dbl) ⊆ full A + A.image dbl := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,e⟩ := mem_wedge.mp hz
    exact mem_add.mpr ⟨_,hx,_,hy,e⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj, card_sdiff_of_subset incl] at bound
  exact Nat.add_le_of_le_sub (card_le_card incl) bound

/- Scherk–Kemperman in the diagonal case, by transferring points from Y to X. -/
omit [NeZero n] in
theorem ordinary (X Y : Finset G) (a : G) (h : UniqueAt X Y a) :
    X.card + Y.card ≤ (X+Y).card + 1 := by
  induction Y using Finset.strongInductionOn generalizing X with
  | _ Y ih =>
    obtain ⟨ha,hb,uniq⟩ := h
    by_cases small : Y.card ≤ 1
    · have le : X.card ≤ (X+Y).card := by
        apply card_le_card_of_injOn (fun x => x+a)
        · exact fun x hx => mem_add.mpr ⟨_,hx,_,hb,rfl⟩
        · exact fun _ _ _ _ e => add_right_cancel e
      omega
    obtain ⟨y,hy,ne⟩ : ∃ y ∈ Y, y ≠ a := by
      by_contra! hn
      exact small (le_trans (card_le_card (show Y ⊆ {a} from
        fun z hz => mem_singleton.mpr (hn z hz))) (by simp))
    obtain ⟨x,hx,out⟩ : ∃ x ∈ X, x + y - a ∉ X := by
      by_contra! hn
      let f := fun x : G => x + y - a
      have eq : X.image f = X := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr hn)
        rw [card_image_of_injective _ (show Function.Injective f from
          fun _ _ e => add_right_cancel (sub_left_inj.mp e))]
      obtain ⟨z,hz,e⟩ := mem_image.mp (eq.symm ▸ ha : a ∈ X.image f)
      exact ne (uniq z hz y hy (sub_eq_iff_eq_add.mp e)).2
    let f := fun t : G => x + t - a
    let T := Y.filter fun t => f t ∈ X
    let E := Y.filter fun t => f t ∉ X
    let U := X ∪ E.image f
    have haT : a ∈ T := mem_filter.mpr ⟨hb,by simpa [f] using hx⟩
    have ss : T ⊂ Y := ⟨filter_subset _ _,fun sub => out (mem_filter.mp (sub hy)).2⟩
    have swap (t u : G) : f t + u = f u + t := by unfold f; abel
    have hu : UniqueAt U T a := by
      refine ⟨mem_union_left _ ha,haT,?_⟩
      intro z hz u htu e
      obtain ⟨hu,hfu⟩ := mem_filter.mp htu
      rcases mem_union.mp hz with hz | hz
      · exact uniq _ hz _ hu e
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      have et := (uniq _ hfu _ ht ((swap u t).trans e)).2
      subst t
      exact (hn (mem_filter.mp haT).2).elim
    have sub : U+T ⊆ X+Y := by
      intro w hw
      obtain ⟨z,hz,u,htu,rfl⟩ := mem_add.mp hw
      obtain ⟨hu,hfu⟩ := mem_filter.mp htu
      rcases mem_union.mp hz with hz | hz
      · exact mem_add.mpr ⟨_,hz,_,hu,rfl⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_add.mpr ⟨_,hfu,_,(mem_filter.mp ht).1,swap u t⟩
    have dis : Disjoint X (E.image f) := by
      apply disjoint_left.mpr
      intro z hz he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ht).2 hz
    have count : U.card = X.card + E.card := by
      unfold U
      rw [card_union_of_disjoint dis,
        card_image_of_injective _ (show Function.Injective f from
          fun _ _ e => add_left_cancel (sub_left_inj.mp e))]
    have part : T.card + E.card = Y.card := card_filter_add_card_filter_not _
    have := ih T ss U hu
    have := card_le_card sub
    omega

/-- Only the diagonal, nested case of Wang's Proposition 2.1 is needed. -/
def NestedBound (n : ℕ) : Prop :=
  ∀ X Y : Finset (ZMod n), X ⊆ Y → ∀ a, UniqueAt X Y a →
    X.card + Y.card ≤ (wedge X Y).card + 3

theorem two_lifts (wang : NestedBound n) (A : Finset G)
    (loss : (wedge A A).card < (A+A).card)
    (small : (wedge A A).card + 4 ≤ 2*A.card) :
    (wedge A A).card + 4 = 2*A.card ∧ (A+A).card + 2 ≤ 2*A.card := by
  have all : (A+A) \ wedge A A ⊆ full A := by
    intro z hz
    obtain ⟨hs,miss⟩ := mem_sdiff.mp hz
    have diag (x) (hx : x ∈ A) (y) (hy : y ∈ A) (e : x+y=z) : x=y := by
      by_contra ne
      exact miss (mem_wedge.mpr ⟨_,hx,_,hy,ne,e⟩)
    obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp hs
    obtain rfl := diag _ hx _ hy e
    by_contra hn
    have hu : UniqueAt A A x := by
      refine ⟨hx,hx,?_⟩
      intro u h v k l
      obtain rfl := diag _ h _ k (l.trans e)
      have eq : u = x := by
        by_contra ne
        exact hn (mem_full.mpr ⟨_,h,_,hx,ne,l.trans e,e⟩)
      exact ⟨eq,eq⟩
    have := wang A A (Subset.rfl) x hu
    omega
  have sub : wedge A A ⊆ A+A := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,e⟩ := mem_wedge.mp hz
    exact mem_add.mpr ⟨_,hx,_,hy,e⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((A+A) \ wedge A A).card by
    rw [card_sdiff_of_subset sub]; omega)
  have hu := projected (all hz) (mem_sdiff.mp hz).2
  have h₁ := ordinary _ _ _ hu
  have h₂ := wang (full A) (A.image dbl) (filter_subset _ _) z hu
  have h₃ := card_le_card (first_layer A)
  have h₄ := card_le_card (second_layer A)
  have h₅ := layers A
  have h₆ := layers (wedge A A)
  have h₇ := missing_bound A all
  rw [card_sdiff_of_subset sub] at h₇
  omega

end Bajnok
#print axioms Bajnok.ordinary
#print axioms Bajnok.two_lifts
