module

public import Bajnok.Period
public import Bajnok.Partial
public import Mathlib.NumberTheory.Divisors

@[expose] public section

open Finset
open scoped Pointwise Classical
namespace Bajnok
variable {n m : ℕ} [NeZero n]
local notation "G" => ZMod n

def cost (m d : ℕ) := (2*((m-1)/d)+1)*d

def ordinaryMin (n m : ℕ) [NeZero n] :=
  (n.divisors.image (cost m)).min' ⟨_,mem_image_of_mem _ (Nat.one_mem_divisors.mpr (NeZero.ne n))⟩

noncomputable def answer (n m : ℕ) [NeZero n] :=
  min (ordinaryMin n m) (if Eligible n m then 2*m-4 else 2*m-3)

lemma ordinary_lower (A : Finset G) (ha : A.Nonempty) :
    ordinaryMin n A.card ≤ (A+A).card := by
  obtain ⟨H,T,k,sub,_,sz,kn⟩ := period A ha
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_zmod] at dvd
  have le : ordinaryMin n A.card ≤ cost A.card (Nat.card H) :=
    min'_le _ _ (mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd,NeZero.ne n⟩))
  have bound : (A.card-1)/Nat.card H < k+1 := by
    rw [Nat.div_lt_iff_lt_mul Nat.card_pos,← sz]
    have := card_le_card sub
    have := card_pos.mpr ha
    omega
  apply le.trans
  unfold cost
  apply le_trans (Nat.mul_le_mul_right _ (show 2*((A.card-1)/Nat.card H)+1 ≤ 2*k+1 by omega))
  rw [sz] at kn
  nlinarith

theorem ordinary_minimum (lo : 3 ≤ m) (hi : m ≤ n) :
    IsLeast {r | ∃ A : Finset G, A.card = m ∧ (A+A).card = r} (ordinaryMin n m) := by
  have lower (A : Finset G) (e : A.card = m) : ordinaryMin n m ≤ (A+A).card := by
    rw [← e]
    exact ordinary_lower A (card_pos.mp (by omega))
  refine ⟨?_,?_⟩
  · have mem : ordinaryMin n m ∈ n.divisors.image (cost m) := min'_mem _ _
    obtain ⟨d,hd,eq⟩ := mem_image.mp mem
    have dvd := Nat.dvd_of_mem_divisors hd
    have pos := Nat.pos_of_dvd_of_pos dvd (NeZero.pos n)
    obtain ⟨N,e⟩ := dvd
    rw [mul_comm] at e
    have lt : m-1 < ((m-1)/d+1)*d := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    obtain ⟨A,ha,b⟩ := divisor_upper e pos hi (k := (m-1)/d) (by omega)
    exact ⟨A,ha,le_antisymm (b.trans eq.le) (lower A ha)⟩
  · rintro r ⟨A,ha,rfl⟩
    exact lower A ha

omit [NeZero n] in
lemma eligible_upper (lo : 3 ≤ m) (hi : m ≤ n) (el : Eligible n m) :
    Upper n m (2*m-4) := by
  obtain ⟨h,k,⟨N,e⟩,ev,hm,case⟩ := el
  rw [mul_comm] at e
  rcases case with rfl | ⟨v,hv,dvd⟩
  · exact two_upper e hi lo (k := k) (by omega)
  obtain ⟨t,ht⟩ := ev
  have dh : 2*v+1 ∣ t :=
    (Nat.coprime_two_left.mpr (show Odd (2*v+1) from ⟨v,rfl⟩)).symm.dvd_of_dvd_mul_left
      (by rwa [two_mul t,← ht])
  obtain ⟨r,hr⟩ := dh
  have he : h = 2*r*(2*v+1) := by rw [ht,hr]; ring
  rw [he] at e hm
  have rp : 0 < r := by
    by_contra! z
    rw [show r = 0 by omega] at e
    simp at e
    omega
  apply odd_upper rp hv e hi (k := k)
  nlinarith

/-- All three constructions, independent of Wang. -/
theorem upper (lo : 3 ≤ m) (hi : m ≤ n) : Upper n m (answer n m) := by
  unfold answer
  rcases min_choice (ordinaryMin n m) (if Eligible n m then 2*m-4 else 2*m-3) with h|h <;> rw [h]
  · obtain ⟨A,ha,e⟩ := (ordinary_minimum lo hi).1
    refine ⟨A,ha,le_trans (card_le_card ?_) e.le⟩
    intro z hz
    obtain ⟨x,hx,y,hy,_,s⟩ := mem_wedge.mp hz
    exact mem_add.mpr ⟨_,hx,_,hy,s⟩
  · split
    · exact eligible_upper lo hi (by assumption)
    · exact interval_upper lo hi

theorem lower (wang : NestedBound n) (A : Finset G) (lo : 3 ≤ A.card) :
    answer n A.card ≤ (wedge A A).card := by
  unfold answer
  by_cases h : (wedge A A).card < (A+A).card
  · apply min_le_of_right_le
    by_cases sm : (wedge A A).card + 4 ≤ 2*A.card
    · obtain ⟨el,eq⟩ := exceptional wang A (card_pos.mp (by omega)) h sm
      rw [ite_eq_left el]
      omega
    split <;> omega
  exact min_le_of_left_le ((ordinary_lower A (card_pos.mp (by omega))).trans (le_of_not_gt h))

theorem restricted_minimum_of_nested (wang : NestedBound n) (lo : 3 ≤ m) (hi : m ≤ n) :
    IsLeast {r | ∃ A : Finset G, A.card = m ∧ (wedge A A).card = r} (answer n m) := by
  have bound (A : Finset G) (e : A.card = m) : answer n m ≤ (wedge A A).card := by
    rw [← e]
    exact lower wang A (by omega)
  constructor
  · obtain ⟨A,e,h⟩ := upper lo hi
    exact ⟨A,e,le_antisymm h (bound A e)⟩
  · rintro r ⟨A,e,rfl⟩
    exact bound A e

end Bajnok
#print axioms Bajnok.ordinary_minimum
#print axioms Bajnok.upper
#print axioms Bajnok.restricted_minimum_of_nested
