module
public import Biclique.Board
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
noncomputable section
variable {B I C : Type} [Fintype B] [Fintype I] [Fintype C]
  {X Y : Family B} {r s n d D k : ℕ}

def number (site : I → B) (J : Finset I) (v : B) := (J.filter fun i => site i = v).card

omit [Fintype I] in
theorem num_sum (site : I → B) (J : Finset I) :
    ∑ v, number site J v = J.card := by
  simpa [number] using sum_fiberwise J site (fun _ => (1 : ℕ))

omit [Fintype B] [Fintype I] in
theorem num_one {site : I → B} {J : Finset I}
    (eq : (J.image site).card = J.card) (v : B) :
    number site J v = if v ∈ J.image site then 1 else 0 := by
  unfold number
  split
  next hv =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [show (J.filter fun j => site j = site i) = {i} from by
      ext j
      simp only [mem_filter,mem_singleton]
      exact ⟨fun m => card_image_iff.mp eq m.1 hi m.2,by rintro rfl; exact ⟨hi,rfl⟩⟩]
    simp
  next hv =>
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
      hv (mem_image.mpr ⟨i,mem_filter.mp hi⟩))

def mass (site : I → B) (J : Finset I) (S : Finset (I × C)) (v : B) :=
  ∑ i ∈ J with site i = v, (fiber S i).card

def touches (S : Finset (I × C)) := univ.filter fun i => 0 < (fiber S i).card

def thick (menu : I → Finset C) (S : Finset (I × C)) (r : ℕ) :=
  univ.filter fun i => (menu i \ fiber S i).card ≤ 4*r

theorem payment (site : I → B) (J : Finset I) (S : Finset (I × C)) :
    (∑ v, number site (touches S \ J) v) + (∑ v, mass site J S v) ≤ S.card := by
  rw [num_sum,show (∑ v, mass site J S v) = ∑ i ∈ J, (fiber S i).card from
    sum_fiberwise J site _,← fiber_card S]
  have b : (touches S \ J).card ≤ ∑ i ∈ touches S \ J, (fiber S i).card := by
    simpa using sum_le_sum (s := touches S \ J) (f := fun _ => 1)
      (g := fun i => (fiber S i).card) fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2
  apply (Nat.add_le_add_right b _).trans
  rw [← sum_union sdiff_disjoint]
  exact sum_le_sum_of_subset (subset_univ _)

omit [Fintype B] in
theorem dense_pay (site : I → B) (menu : I → Finset C) (S : Finset (I × C))
    (width : ∀ i, k ≤ r*(menu i).card+r^2) (v : B) :
    number site (thick menu S r) v*k ≤
      r*mass site (thick menu S r) S v + 5*r^2*number site (thick menu S r) v := by
  have b (i : I) (hi : i ∈ (thick menu S r).filter fun j => site j = v) :
      k ≤ r*(fiber S i).card + 5*r^2 := by
    have m := (mem_filter.mp (mem_filter.mp hi).1).2
    have z : (menu i).card ≤ 4*r+(fiber S i).card := card_le_card_sdiff_add_card.trans (Nat.add_le_add_right m _)
    linarith only [width i,Nat.mul_le_mul_left r z]
  simpa only [number,mass,sum_const,smul_eq_mul,sum_add_distrib,← mul_sum, mul_comm]
    using sum_le_sum b

theorem dense_cap (site : I → B) (menu : I → Finset C) (S : Finset (I × C))
    (width : ∀ i, k ≤ r*(menu i).card+r^2) (b : S.card ≤ 2*k)
    (big : 15*r^2 < k) : (∑ v, number site (thick menu S r) v) ≤ 3*r := by
  have a := sum_le_sum (s := univ) (fun v _ => dense_pay site menu S width v)
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at a
  have p := payment site (thick menu S r) S
  let t := ∑ v, number site (thick menu S r) v
  have q : (∑ v, mass site (thick menu S r) S v) ≤ 2*k := by omega
  change t ≤ _
  by_contra! bad
  have m := Nat.mul_lt_mul_of_pos_left bad (show 0 < k-5*r^2 by omega)
  have e : k-5*r^2+5*r^2 = k := by omega
  change t*k ≤ _ + 5*r^2*t at a
  linarith only [a,Nat.mul_le_mul_left r q,m,congrArg (fun j => j*t) e,
    congrArg (fun j => j*r) e,Nat.mul_le_mul_left r big.le]

omit [Fintype B] [Fintype I] in
theorem touch_loss (site : I → B) (J A : Finset I) (v : B) :
    number site A v ≤ number site (A \ J) v + number site J v := by
  unfold number
  apply card_le_card_sdiff_add_card.trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro i hi
  simp only [mem_sdiff,mem_filter] at *
  exact ⟨⟨hi.1.1,fun j => hi.2 ⟨j,hi.1.2⟩⟩,hi.1.2⟩

omit [Fintype I] in
theorem mass_exact (site : I → B) (J : Finset I) (menu : I → Finset C)
    (S : Finset (I × C)) (full : ∀ i ∈ J, menu i ⊆ fiber S i)
    (eq : (J.image site).card = J.card)
    (width : B → ℕ) (hw : ∀ i, (menu i).card = width (site i))
    (total : ∑ v ∈ J.image site, width v = k) :
    k ≤ ∑ v, mass site J S v := by
  rw [show (∑ v, mass site J S v) = ∑ i ∈ J, (fiber S i).card from sum_fiberwise J site _,
    ← total,sum_image (card_image_iff.mp eq)]
  exact sum_le_sum fun i hi => by rw [← hw]; exact card_le_card (full i hi)
end
end Biclique
