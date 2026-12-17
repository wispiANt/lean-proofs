module

public import Bajnok.Lifts
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace Bajnok
open Finset
open scoped Pointwise
variable {n : ℕ} [NeZero n]
local notation "G" => ZMod n

def reflect (A : Finset G) (z : G) := A.image (fun x => z-x)

omit [NeZero n] in
lemma mem_reflect {A : Finset G} {z x : G} : x ∈ reflect A z ↔ z-x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,sub_sub_cancel _ _⟩

omit [NeZero n] in
lemma reflection_count (P : Finset G) (z : G) :
    (P ∪ reflect P z).card + (P ∩ reflect P z).card = 2*P.card := by
  rw [card_union_add_card_inter,reflect,card_image_of_injective _ sub_right_injective,two_mul]

omit [NeZero n] in
lemma fixed {A : Finset G} {z : G} (miss : z ∉ wedge A A) {P : Finset G}
    (sub : P ⊆ A) {x : G} (hx : x ∈ P ∩ reflect P z) : dbl x = z := by
  obtain ⟨a,b⟩ := mem_inter.mp hx
  have eq : z-x = x := by
    by_contra ne
    exact miss (mem_wedge.mpr ⟨_,sub (mem_reflect.mp b),_,sub a,ne,sub_add_cancel _ _⟩)
  exact (sub_eq_iff_eq_add.mp eq).symm

lemma root_bound {A : Finset G} {z : G} (miss : z ∉ wedge A A) {P : Finset G}
    (sub : P ⊆ A) : (P ∩ reflect P z).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,u,hu,a,b,c⟩ := two_lt_card.mp h
  have f := fixed miss sub hx
  exact (two_roots (f.trans (fixed miss sub hy).symm)
    (f.trans (fixed miss sub hu).symm) a).elim b.symm c.symm

open scoped Classical
noncomputable section
def cos (H : AddSubgroup G) (a : G) := univ.filter fun x : G => x-a ∈ H

@[simp] lemma mem_cos {H : AddSubgroup G} {a x : G} : x ∈ cos H a ↔ x-a ∈ H := by
  simp [cos]

lemma cos_card (H : AddSubgroup G) (a : G) : (cos H a).card = Nat.card H := by
  classical
  have e : cos H a = univ.image (fun x : H => (x : G) + a) := by
    ext x
    rw [mem_cos,mem_image]
    constructor
    · exact fun h => ⟨⟨x-a,h⟩,mem_univ _,sub_add_cancel _ _⟩
    · rintro ⟨y,_,rfl⟩
      simp
  rw [e,card_image_of_injective _ (fun _ _ h => Subtype.ext (add_right_cancel h)),
    card_univ,Nat.card_eq_fintype_card]

lemma cos_eq {H : AddSubgroup G} {a b x : G} (ha : x ∈ cos H a)
    (hb : x ∈ cos H b) : cos H a = cos H b := by
  have d : b-a ∈ H := by
    simpa using H.sub_mem (mem_cos.mp ha) (mem_cos.mp hb)
  ext y
  rw [mem_cos,mem_cos]
  constructor
  · intro h
    simpa using H.sub_mem h d
  · intro h
    simpa using H.add_mem h d

lemma cos_closed {H : AddSubgroup G} {a x : G} (hx : x ∈ cos H a) :
    dbl a - x ∈ cos H a := by
  rw [mem_cos,show dbl a - x - a = -(x-a) by unfold dbl; abel]
  exact H.neg_mem (mem_cos.mp hx)

lemma force_coset {H : AddSubgroup G} {A T : Finset G} {a : G}
    (miss : dbl a ∉ wedge A A) (sub : A ⊆ T) (incl : cos H a ⊆ T)
    (bound : 2*T.card + 2 ≤ 2*A.card + Nat.card H) :
    2*T.card + 2 = 2*A.card + Nat.card H ∧ T \ A ⊆ cos H a ∧
      ∀ x ∈ cos H a, x ∈ A ∨ dbl a - x ∈ A := by
  let C := cos H a
  let P := A ∩ C
  have ss : P ∪ reflect P (dbl a) ⊆ C := by
    intro x hx
    rcases mem_union.mp hx with l | l
    · exact (mem_inter.mp l).2
    have := cos_closed (mem_inter.mp (mem_reflect.mp l)).2
    rwa [sub_sub_cancel] at this
  have u := card_le_card ss
  have r := root_bound miss (show P ⊆ A from inter_subset_left)
  have c := reflection_count P (dbl a)
  have sz : C.card = Nat.card H := cos_card H a
  have holes : C \ A ⊆ T \ A := sdiff_subset_sdiff incl Subset.rfl
  have cnt : (C \ A).card + P.card = C.card := by
    unfold P; rw [inter_comm,card_sdiff_add_card_inter]
  have tot : (T \ A).card = T.card - A.card := card_sdiff_of_subset sub
  have := card_le_card holes
  have le := card_le_card sub
  refine ⟨by omega,?_,?_⟩
  · rw [← eq_of_subset_of_card_le holes (by omega)]
    exact sdiff_subset
  · intro x hx
    have eq := eq_of_subset_of_card_le ss (by omega)
    have hx' : x ∈ P ∪ reflect P (dbl a) := eq.symm ▸ (show x ∈ C from hx)
    rcases mem_union.mp hx' with l|l
    · exact Or.inl (mem_inter.mp l).1
    · exact Or.inr (mem_inter.mp (mem_reflect.mp l)).1

omit [NeZero n] in
lemma odd_factor {H : AddSubgroup G} {c : G} (hc : c ∈ H) (nz : c ≠ 0)
    (half : ∃ k : ℤ, k • c + k • c = c) :
    ∃ v : ℕ, 0 < v ∧ 2*v+1 ∣ Nat.card H := by
  obtain ⟨k,hk⟩ := half
  let t : H := ⟨c,hc⟩
  have rel : (k+k-1) • t = 0 := by
    rw [sub_smul,add_smul,one_smul,sub_eq_zero]
    exact Subtype.ext hk
  have dvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr rel
  have odd : Odd (addOrderOf t) := by
    rw [← Nat.not_even_iff_odd,← Int.even_natCast,even_iff_two_dvd]
    intro even
    have := dvd_trans even dvd
    omega
  obtain ⟨v,hv⟩ := odd
  refine ⟨v,?_,hv ▸ addOrderOf_dvd_natCard t⟩
  by_contra! l
  have one : addOrderOf t = 1 := by omega
  have z := addOrderOf_nsmul_eq_zero t
  rw [one,one_smul] at z
  exact nz (congrArg Subtype.val z)

lemma compare_reflections {A : Finset G} {H : AddSubgroup G} {a b : G}
    (ha : a ∈ A) (ne : dbl a ≠ dbl b) (miss : dbl b ∉ wedge A A)
    (same : cos H a = cos H b)
    (cover : ∀ x ∈ cos H a, x ∈ A ∨ dbl a - x ∈ A) :
    ∃ v : ℕ, 0 < v ∧ 2*v+1 ∣ Nat.card H := by
  let c := dbl b - dbl a
  have hc : c ∈ H := by
    have h : b ∈ cos H a := by rw [same]; simp
    have d := mem_cos.mp h
    rw [show c = (b-a)+(b-a) by unfold c dbl; abel]
    exact H.add_mem d d
  apply odd_factor hc (sub_ne_zero.mpr ne.symm)
  let K := AddSubgroup.zmultiples c
  let Q := cos K a
  let P := A ∩ Q
  have sub : Q ⊆ cos H a := by
    intro x hx
    exact mem_cos.mpr (AddSubgroup.zmultiples_le.mpr hc (mem_cos.mp hx))
  have u : Q ⊆ P ∪ reflect P (dbl a) := by
    intro x hx
    rcases cover x (sub hx) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
    exact mem_union_right _ (mem_reflect.mpr (mem_inter.mpr ⟨h,cos_closed hx⟩))
  have v : P ∪ reflect P (dbl b) ⊆ Q := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_inter.mp h).2
    have d := mem_cos.mp (mem_inter.mp (mem_reflect.mp h)).2
    have cc : c ∈ K := AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul _ _⟩
    apply mem_cos.mpr
    rw [show x-a = c-(dbl b-x-a) by unfold c dbl; abel]
    exact K.sub_mem cc d
  have pos : 0 < (P ∩ reflect P (dbl a)).card := by
    have pa : a ∈ P := mem_inter.mpr ⟨ha,by simp [Q]⟩
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨pa,mem_reflect.mpr (by simpa [dbl])⟩⟩
  have lt := card_le_card (v.trans u)
  have e := reflection_count P (dbl a)
  have f := reflection_count P (dbl b)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ reflect P (dbl b)).card by omega)
  have fx := fixed miss (show P ⊆ A from inter_subset_left) hx
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (mem_cos.mp (mem_inter.mp (mem_inter.mp hx).1).2)
  refine ⟨k,?_⟩
  rw [hk]
  unfold c
  rw [← fx]
  unfold dbl
  abel

end
end Bajnok
