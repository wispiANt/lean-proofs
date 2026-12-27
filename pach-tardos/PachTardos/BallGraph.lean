module

public import PachTardos.Fibres

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}

def Pattern (I : Finset (Fin n)) (x y : Word b) :=
  ∀ j ∉ I, b j = 2 → x j = y j

lemma Pattern.refl : Pattern I x x := fun _ _ _ => rfl

lemma outside (hb : ∀ j, 2 ≤ b j) (hp : Pattern I x y) :
    ∃ d : Word b, ∀ j ∉ I, d j ≠ x j ∧ d j ≠ y j := by
  have h (j) : ∃ v : Fin (b j), j ∉ I → v ≠ x j ∧ v ≠ y j := by
    by_cases hj : j ∈ I
    · exact ⟨x j,fun h => (h hj).elim⟩
    obtain ⟨v,hv⟩ := third (hb j) (x j) (y j) (hp j hj)
    exact ⟨v,fun _ => hv⟩
  exact Classical.skolem.mp h

lemma room (h : r+s ≤ J.card) (he : LST.Seed J r E) :
    ∃ F, LST.Seed J s F ∧ Disjoint E F := by
  have hh : s ≤ (J \ E).card := by rw [card_sdiff_of_subset he.1,he.2]; omega
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hh
  exact ⟨F,⟨hF.trans sdiff_subset,hc⟩,disjoint_left.mpr fun _ e f => (mem_sdiff.mp (hF f)).2 e⟩

lemma room_two (h : r+s+1 ≤ J.card ∨ r = 0) (hle : r+s ≤ J.card)
    (he : LST.Seed J r E) (hf : LST.Seed J r F) (hd : (E \ F).card ≤ 1) :
    ∃ D, LST.Seed J s D ∧ Disjoint E D ∧ Disjoint F D := by
  have hh : (E ∪ F).card + s ≤ J.card := by
    have h1 := card_union_add_card_inter E F
    have h2 := card_sdiff_add_card_inter E F
    have h3 := he.2
    have h4 := hf.2
    omega
  obtain ⟨D,hD,hd'⟩ := room hh (show LST.Seed J (E ∪ F).card (E ∪ F) from
    ⟨union_subset he.1 hf.1,rfl⟩)
  exact ⟨D,hD,disjoint_union_left.mp hd'⟩

structure Pair (t : ℕ) (A B : Row b) (u : Word b) (i : Fin n) (a : Fin (b i))
    (J : Finset (Fin n)) (z : Word b) (r s : ℕ) : Prop where
  valid : ∀ j, 2 ≤ b j
  pos : 1 ≤ t
  free : i ∉ J
  size : J.card + 1 = t+r+s
  cross : agree t A B
  left : compress u i a A = ball (insert i J) z r
  right : compress u i a B = ball (insert i J) z s

namespace Pair
variable (p : Pair t A B u i a J z r s)
include p

lemma flip : Pair t B A u i a J z s r :=
  ⟨p.valid,p.pos,p.free,by rw [p.size];omega,symm p.cross,p.right,p.left⟩

lemma neighbor (hx : x ∈ A) (he : dist J x z = r)
    (hp : Pattern (insert i J) x w) :
    ∃ y ∈ B, dist J y z = s ∧ x i = y i ∧ ∀ j ∉ insert i J, y j ≠ w j := by
  have h := p.size
  have ht := p.pos
  obtain ⟨F,hf,hd⟩ := room (s := s) (by omega)
    (show LST.Seed J r (err J x z) from ⟨err_sub,he⟩)
  obtain ⟨d,hd'⟩ := outside p.valid hp
  obtain ⟨y,hy,hy',ho⟩ := boundary p.valid p.free p.right hf d
  refine ⟨y,hy,(congrArg card hy').trans hf.2,?_,fun j hj => by rw [ho j hj]; exact (hd' j hj).2⟩
  apply force (J := J) (z := z) p.cross hx hy
  · change (err J x z).card = r at he
    rw [he,hy',hf.2]; omega
  · rwa [hy']
  · intro j hj; rw [ho j hj]; exact (hd' j hj).1.symm

lemma local_eq (ht : 2 ≤ t ∨ r = 0)
    (hx : x ∈ A) (he : dist J x z = r) (hw : w ∈ A) (hf : dist J w z = r)
    (hp : Pattern (insert i J) x w) (hd : (err J x z \ err J w z).card ≤ 1) :
    x i = w i := by
  have h := p.size
  have h1 := p.pos
  obtain ⟨D,hD,hxD,hwD⟩ := room_two (r := r) (s := s) (by omega) (by omega)
    ⟨err_sub,he⟩ ⟨err_sub,hf⟩ hd
  obtain ⟨d,hd'⟩ := outside p.valid hp
  obtain ⟨y,hy,hy',ho⟩ := boundary p.valid p.free p.right hD d
  change (err J x z).card = r at he
  change (err J w z).card = r at hf
  apply Eq.trans (b := y i)
  · apply force (J := J) (z := z) p.cross hx hy
    · rw [he,hy',hD.2]; omega
    · rwa [hy']
    · intro j hj; rw [ho j hj]; exact (hd' j hj).1.symm
  · symm
    apply force (J := J) (z := z) p.cross hw hy
    · rw [hf,hy',hD.2]; omega
    · rwa [hy']
    · intro j hj; rw [ho j hj]; exact (hd' j hj).2.symm

lemma connected (ht : 2 ≤ t ∨ r = 0)
    (hx : x ∈ A) (he : dist J x z = r) (hw : w ∈ A) (hf : dist J w z = r)
    (hp : Pattern (insert i J) x w) : x i = w i := by
  let R := fun E => ∀ v ∈ A, err J v z = E → Pattern (insert i J) x v → x i = v i
  have hh : R (err J w z) := by
    refine LST.seed_connected R ?_ (show LST.Seed J r (err J x z) from ⟨err_sub,he⟩)
      ⟨err_sub,hf⟩ ?_
    · intro E F hE hF hd ih v hv hev hpv
      obtain ⟨d,hd',hdE,ho⟩ := boundary p.valid p.free p.left hE x
      refine (ih d hd' hdE (fun j hj _ => (ho j hj).symm)).trans ?_
      exact p.local_eq ht hd' ((congrArg card hdE).trans hE.2) hv
        ((congrArg card hev).trans hF.2) (fun j hj hb => (ho j hj).trans (hpv j hj hb))
        (by rwa [hdE,hev])
    · intro v hv hev hpv
      exact p.local_eq ht hx he hv ((congrArg card hev).trans he) hpv (by simp [hev])
  exact hh w hw rfl hp
end Pair
end PT.W
