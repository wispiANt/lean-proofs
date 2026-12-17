module

public import Bajnok.Kneser
public import Bajnok.Reflection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Bajnok
open Finset
open scoped Pointwise
variable {n m : ℕ} [NeZero n]
local notation "G" => ZMod n

/-- An even divisor h of n with 2m-2 an odd multiple of h. For h > 2
require an odd divisor greater than one (equivalently an odd prime factor). -/
def Eligible (n m : ℕ) : Prop :=
  ∃ h k : ℕ, h ∣ n ∧ Even h ∧ 2*m = (2*k+1)*h+2 ∧
    (h = 2 ∨ ∃ v : ℕ, 0 < v ∧ 2*v+1 ∣ h)

lemma period (A : Finset G) (ha : A.Nonempty) :
    ∃ (H : AddSubgroup G) (T : Finset G) (k : ℕ),
      A ⊆ T ∧ (∀ a ∈ A, cos H a ⊆ T) ∧
      T.card = (k+1)*Nat.card H ∧
      2*T.card ≤ (A+A).card + Nat.card H := by
  classical
  let H := AddAction.stabilizer G (A+A)
  let S := (A+A).addStabilizer
  have ne := add_nonempty.mpr ⟨ha,ha⟩
  have mem (g : G) : g ∈ S ↔ g ∈ H := mem_addStabilizer_iff_mem_stabilizer ne
  have sz : S.card = Nat.card H := card_addStabilizer_eq_natCard ne
  have sub : A ⊆ A+S := fun x hx => mem_add.mpr ⟨_,hx,0,(mem _).mpr H.zero_mem,add_zero x⟩
  have eq := card_add_addSubgroup_eq_card_image_add_card H mem A
  rw [sz] at eq
  generalize (A.image (QuotientAddGroup.mk' H)).card = q at eq
  cases q with
  | zero =>
    have pos := card_pos.mpr (ha.mono sub)
    rw [zero_mul] at eq; omega
  | succ k =>
    refine ⟨H,A+S,k,sub,?_,eq,?_⟩
    · intro a h x hx
      exact mem_add.mpr ⟨_,h,_,(mem _).mpr (mem_cos.mp hx),add_sub_cancel _ _⟩
    · have kn : (A+S).card + (A+S).card - S.card ≤ (A+A).card := kneser_add ha ha
      omega

lemma exceptional (wang : NestedBound n) (A : Finset G) (ha : A.Nonempty)
    (loss : (wedge A A).card < (A+A).card)
    (small : (wedge A A).card + 4 ≤ 2*A.card) :
    Eligible n A.card ∧ (wedge A A).card + 4 = 2*A.card := by
  obtain ⟨s,t⟩ := two_lifts wang A loss small
  obtain ⟨H,T,k,sub,incl,sz,kn⟩ := period A ha
  have bd : 2*T.card+2 ≤ 2*A.card+Nat.card H := by omega
  let D := (A+A) \ wedge A A
  have diag (z) (hz : z ∈ D) : ∃ a ∈ A, dbl a = z := by
    obtain ⟨hs,miss⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    by_cases e : x=y
    · exact ⟨x,hx,by rw [e]; rfl⟩
    exact (miss (mem_wedge.mpr ⟨_,hx,_,hy,e,rfl⟩)).elim
  have cd : D.card = (A+A).card - (wedge A A).card := by
    apply card_sdiff_of_subset
    intro z hz
    obtain ⟨x,hx,y,hy,_,e⟩ := mem_wedge.mp hz
    exact mem_add.mpr ⟨_,hx,_,hy,e⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨a,ha',rfl⟩ := diag _ hz
  obtain ⟨eq,holes,cover⟩ := force_coset (mem_sdiff.mp hz).2 sub (incl a ha') bd
  have le := card_le_card sub
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_zmod] at dvd
  refine ⟨⟨Nat.card H,k,dvd,⟨T.card+1-A.card,by omega⟩,?_,?_⟩,s⟩
  · rw [sz] at eq
    nlinarith
  by_cases two : Nat.card H = 2
  · exact Or.inl two
  right
  obtain ⟨w,hw,ne⟩ : ∃ w ∈ D, dbl a ≠ w := by
    by_contra! h
    have ub := card_le_card (show D ⊆ {dbl a} from fun x hx => mem_singleton.mpr (h x hx).symm)
    rw [card_singleton] at ub
    omega
  obtain ⟨b,hb,rfl⟩ := diag _ hw
  obtain ⟨_,holes',_⟩ := force_coset (mem_sdiff.mp hw).2 sub (incl b hb) bd
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ A).card by
    rw [card_sdiff_of_subset sub]; omega)
  exact compare_reflections ha' ne (mem_sdiff.mp hw).2 (cos_eq (holes hx) (holes' hx)) cover

end Bajnok
#print axioms Finset.kneser_add
#print axioms Bajnok.exceptional
