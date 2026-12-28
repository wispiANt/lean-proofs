module

public import Joined.Tree.DeletionLinks
public import Joined.Tree.PrivateExtensionAvoidance
public import Joined.Tree.UniformIncidence
public import Joined.Window.Defs

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 700000 in
/-- Normalize the outside-link counting comparison at the adjacent
rank. The loss is exactly the ratio of the two outside slice sizes. -/
theorem outside_rejection_link_probability {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (y : β) (s t : ℕ)
    (hs : s < A.card) (ht : 0 < t) (htB : t ≤ B.card)
    (reject : Finset α × Finset β → Prop) [DecidablePred reject]
    (hshift : ∀ X Y, y ∈ Y → ∀ x ∈ A, x ∉ X →
      reject (X,Y) → reject (insert x X,Y.erase y)) :
    (𝔼 XY ∈ A.powersetCard s ×ˢ B.powersetCard t,
      if y ∈ XY.2 ∧ reject XY then (1 : ℝ) else 0) ≤
      ((t : ℝ)/(B.card-(t-1) : ℕ))*
        (𝔼 XY ∈ A.powersetCard (s+1) ×ˢ B.powersetCard (t-1), if reject XY then (1 : ℝ) else 0) := by
  rw [expect_indicator_eq,expect_indicator_eq]
  let x := ((A.powersetCard s ×ˢ B.powersetCard t).filter (fun XY => y ∈ XY.2 ∧ reject XY)).card
  let z := ((A.powersetCard (s+1) ×ˢ B.powersetCard (t-1)).filter reject).card
  let a := A.card.choose s
  let a' := A.card.choose (s+1)
  let b := B.card.choose t
  let b' := B.card.choose (t-1)
  have ha : 0 < (a : ℝ) := by exact_mod_cast Nat.choose_pos hs.le
  have ha' : 0 < (a' : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hs)
  have hb : 0 < (b : ℝ) := by exact_mod_cast Nat.choose_pos htB
  have hb' : 0 < (b' : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t-1 ≤ B.card)
  have hB : 0 < ((B.card-(t-1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B.card-(t-1))
  have hA : 0 < (s : ℝ)+1 := by positivity
  have he : (a' : ℝ)*((s : ℝ)+1) = (a : ℝ)*(A.card-s : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq A.card s
  have he' : (b : ℝ)*t = (b' : ℝ)*(B.card-(t-1) : ℕ) := by
    have h := Nat.choose_succ_right_eq B.card (t-1)
    rw [show t-1+1 = t by omega] at h
    exact_mod_cast h
  have hcount : (x : ℝ)*(A.card-s : ℕ) ≤ (z : ℝ)*((s : ℝ)+1) := by
    exact_mod_cast outside_rejection_link_count A B y s t reject hshift
  have hratio : (x : ℝ)/a ≤ (z : ℝ)/a' := by
    apply (div_le_div_iff₀ ha ha').mpr
    apply le_of_mul_le_mul_right _ hA
    calc
      _ = (a : ℝ)*((x : ℝ)*(A.card-s : ℕ)) := by rw [mul_assoc,he]; ring
      _ ≤ (a : ℝ)*((z : ℝ)*((s : ℝ)+1)) := mul_le_mul_of_nonneg_left hcount ha.le
      _ = _ := by ring
  simp only [card_product,card_powersetCard,Nat.cast_mul]
  change (x : ℝ)/((a : ℝ)*b) ≤ ((t : ℝ)/(B.card-(t-1) : ℕ))*((z : ℝ)/((a' : ℝ)*b'))
  rw [← div_div]
  refine (div_le_div_of_nonneg_right hratio hb.le).trans_eq ?_
  have hrel : (1 : ℝ)/b = ((t : ℝ)/(B.card-(t-1) : ℕ))/b' := by
    field_simp [hb.ne',hb'.ne',hB.ne']
    nlinarith only [he']
  calc
    _ = ((z : ℝ)/a')*(1/(b : ℝ)) := by ring
    _ = _ := by rw [hrel]; ring

set_option maxHeartbeats 700000 in
/-- Normalize the inside link after deleting initial labels. A bounded
expected intersection with the deleted block keeps the original slice
size within a factor of two of the surviving slice size. -/
theorem deleted_inside_link_probability {α : Type*} [DecidableEq α] [LT α]
    (A D : Finset α) (hAD : Disjoint A D) (hD : D.Nonempty) (x : α) (hx : x ∈ A)
    (hmin : ∀ z ∈ D, z < x) (k : ℕ) (hk : k ≤ A.card)
    (hsmall : 2*k*D.card ≤ (A∪D).card)
    (reject : Finset α → Prop) [DecidablePred reject]
    (hshift : ∀ X, x ∈ X → ∀ z ∈ D, z ∉ X → z < x → reject X → reject (insert z (X.erase x))) :
    (𝔼 X ∈ A.powersetCard k, if x ∈ X ∧ reject X then (1 : ℝ) else 0) ≤
      (2/(D.card : ℝ))*(𝔼 X ∈ (A∪D).powersetCard k, if reject X then (1 : ℝ) else 0) := by
  classical
  let M := A∪D
  let S := M.powersetCard k
  let T := A.powersetCard k
  have hMD : M \ D = A := union_sdiff_cancel_right hAD
  have hT : T.Nonempty := powersetCard_nonempty.mpr hk
  have hM₀ : (0 : ℝ) < M.card := by exact_mod_cast card_pos.mpr (hD.mono subset_union_right)
  have hT₀ : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
  have hm : k ≤ (M \ D).card := hMD.symm ▸ hk
  have hp := private_extension_avoidance M D subset_union_right k hm
    (fun X => if X ∈ T then (1 : ℝ) else 0) (fun X _ => by split <;> norm_num)
  have hE : smean (M \ D) k (fun X => if X ∈ T then (1 : ℝ) else 0) = 1 := by
    rw [hMD]
    change (𝔼 X ∈ T, if X ∈ T then (1 : ℝ) else 0) = _
    exact (expect_congr rfl (fun X hX => by simp [hX])).trans (expect_const hT _)
  have hE₀ : smean M k (fun X => if X ∈ T then (1 : ℝ) else 0) = (T.card : ℝ)/S.card := by
    change (𝔼 X ∈ S, if X ∈ T then (1 : ℝ) else 0) = _
    rw [expect_indicator_eq]
    have hTS : T ⊆ S := powersetCard_mono subset_union_left
    rw [filter_mem_eq_inter,inter_comm,inter_eq_left.mpr hTS]
  rw [hE,hE₀] at hp
  have hsmall' : (k : ℝ)*D.card/M.card ≤ 1/2 := by
    apply (div_le_iff₀ hM₀).mpr
    have hh : (2 : ℝ)*k*D.card ≤ M.card := by exact_mod_cast hsmall
    linarith only [hh]
  have hcard : (S.card : ℝ) ≤ 2*T.card := by
    have hTS : T ⊆ S := powersetCard_mono subset_union_left
    have hS₀ : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (hT.mono hTS)
    have hfrac : (1/2 : ℝ) ≤ (T.card : ℝ)/S.card := by
      have hh := (abs_le.mp (hp.trans hsmall')).1
      linarith only [hh]
    have hh := (le_div_iff₀ hS₀).mp hfrac
    linarith only [hh]
  have hcount := deleted_prefix_rejection_link_count A D hAD x hx hmin k reject hshift
  simp only [expect_indicator_eq]
  let xCount := (T.filter (fun X => x ∈ X ∧ reject X)).card
  let zCount := (S.filter reject).card
  change (xCount : ℝ)/T.card ≤ (2/(D.card : ℝ))*((zCount : ℝ)/S.card)
  have hD₀ : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
  have hCount : (D.card : ℝ)*xCount ≤ zCount := by exact_mod_cast hcount
  have hratio : (xCount : ℝ) ≤ (zCount : ℝ)/D.card := by
    rw [le_div_iff₀ hD₀,mul_comm]
    exact hCount
  have hS₀ : (0 : ℝ) < S.card := by
    have hTS : T ⊆ S := powersetCard_mono subset_union_left
    exact_mod_cast card_pos.mpr (hT.mono hTS)
  calc
    _ ≤ ((zCount : ℝ)/D.card)/T.card := div_le_div_of_nonneg_right hratio hT₀.le
    _ = ((zCount : ℝ)/D.card)*(1/(T.card : ℝ)) := by ring
    _ ≤ ((zCount : ℝ)/D.card)*(2/(S.card : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hT₀ hS₀).mpr ?_) (by positivity)
      simpa only [one_mul] using hcard
    _ = _ := by ring

set_option maxHeartbeats 700000 in
/-- In a shifted family, the outside rejection link of the actual
embedded row is controlled by the next rank. The two ordered label
parts may already have had the initial inside segment removed. -/
theorem shifted_outside_rejection_link_probability {n : ℕ}
    (A B : Row n) (D : Family n) (hD : Shifted D)
    (hAB : Disjoint A B) (horder : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (y : Fin n) (s t : ℕ) (hs : s < A.card) (ht : 0 < t) (htB : t ≤ B.card) :
    (𝔼 XY ∈ A.powersetCard s ×ˢ B.powersetCard t,
      if y ∈ XY.2 ∧ XY.1∪XY.2 ∉ D then (1 : ℝ) else 0) ≤
      ((t : ℝ)/(B.card-(t-1) : ℕ))*
        (𝔼 XY ∈ A.powersetCard (s+1) ×ˢ B.powersetCard (t-1),
          if XY.1∪XY.2 ∉ D then (1 : ℝ) else 0) := by
  classical
  let R (XY : Row n × Row n) := XY.1 ⊆ A ∧ XY.2 ⊆ B ∧ XY.1∪XY.2 ∉ D
  have hshift (X Y : Row n) (hy : y ∈ Y) (x : Fin n) (hx : x ∈ A) (hx' : x ∉ X)
      (hR : R (X,Y)) : R (insert x X,Y.erase y) := by
    obtain ⟨hX,hY,hbad⟩ := hR
    refine ⟨insert_subset hx hX,(erase_subset _ _).trans hY,?_⟩
    have hxY : x ∉ Y := fun h => disjoint_left.mp hAB hx (hY h)
    have hyX : y ∉ X := fun h => disjoint_left.mp hAB (hX h) (hY hy)
    have hxy : x ≠ y := ne_of_lt (horder x hx y (hY hy))
    intro hgood
    have hxNew : x ∈ (insert x X)∪Y.erase y := mem_union_left _ (mem_insert_self _ _)
    have hyNew : y ∉ (insert x X)∪Y.erase y := by
      simp only [mem_union,mem_insert,mem_erase,ne_eq,not_true_eq_false,false_and,or_false]
      exact fun h => h.elim (fun he => hxy he.symm) hyX
    have he : rightShift ((insert x X)∪Y.erase y) x y = X∪Y := by
      ext u
      simp only [rightShift,mem_insert,mem_erase,mem_union]
      by_cases hu : u = y
      · subst u
        simp [hy]
      · by_cases hux : u = x
        · subst u
          simp [hxy,hx',hxY]
        · simp [hu,hux]
    exact hbad (he ▸ hD _ x y hgood hxNew hyNew (horder x hx y (hY hy)))
  have h := outside_rejection_link_probability A B y s t hs ht htB R hshift
  have hR (i j : ℕ) (XY : Row n × Row n) (hXY : XY ∈ A.powersetCard i ×ˢ B.powersetCard j) :
      R XY ↔ XY.1∪XY.2 ∉ D := by
    obtain ⟨hX,hY⟩ := mem_product.mp hXY
    simp only [R,(mem_powersetCard.mp hX).1,(mem_powersetCard.mp hY).1,true_and]
  have hleft :
      (𝔼 XY ∈ A.powersetCard s ×ˢ B.powersetCard t,
        if y ∈ XY.2 ∧ R XY then (1 : ℝ) else 0) =
      𝔼 XY ∈ A.powersetCard s ×ˢ B.powersetCard t,
        if y ∈ XY.2 ∧ XY.1∪XY.2 ∉ D then (1 : ℝ) else 0 :=
    expect_congr rfl fun XY hXY => by simp only [hR s t XY hXY]
  have hright :
      (𝔼 XY ∈ A.powersetCard (s+1) ×ˢ B.powersetCard (t-1), if R XY then (1 : ℝ) else 0) =
      𝔼 XY ∈ A.powersetCard (s+1) ×ˢ B.powersetCard (t-1), if XY.1∪XY.2 ∉ D then (1 : ℝ) else 0 :=
    expect_congr rfl fun XY hXY => by simp only [hR _ _ XY hXY]
  rwa [hleft,hright] at h

set_option maxHeartbeats 850000 in
/-- After initial deletion the inside link in the actual two-part
family is controlled by the original rejection density at the same
rank. The outside part keeps exactly the same law. -/
theorem shifted_deleted_inside_link_probability {n : ℕ}
    (A D B : Row n) (F : Family n) (hF : Shifted F)
    (hAD : Disjoint A D) (hB : Disjoint (A∪D) B) (hD : D.Nonempty)
    (x : Fin n) (hx : x ∈ A) (hmin : ∀ z ∈ D,z < x)
    (k l : ℕ) (hk : k ≤ A.card) (hsmall : 2*k*D.card ≤ (A∪D).card) :
    (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l,
      if x ∈ XY.1 ∧ XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤
      (2/(D.card : ℝ))*(𝔼 XY ∈ (A∪D).powersetCard k ×ˢ B.powersetCard l,
          if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) := by
  classical
  let R (Y X : Row n) := X ⊆ A∪D ∧ Y ⊆ B ∧ X∪Y ∉ F
  have hshift (Y X : Row n) (hxX : x ∈ X) (z : Fin n) (hz : z ∈ D)
      (hzX : z ∉ X) (hzx : z < x) (hR : R Y X) : R Y (insert z (X.erase x)) := by
    obtain ⟨hX,hY,hbad⟩ := hR
    refine ⟨insert_subset (mem_union_right _ hz) ((erase_subset _ _).trans hX),hY,?_⟩
    have hzY : z ∉ Y := fun h => disjoint_left.mp hB (mem_union_right A hz) (hY h)
    have hxY : x ∉ Y := fun h => disjoint_left.mp hB (mem_union_left D hx) (hY h)
    intro hgood
    have hzNew : z ∈ insert z (X.erase x)∪Y := mem_union_left _ (mem_insert_self _ _)
    have hxNew : x ∉ insert z (X.erase x)∪Y := by
      simp only [mem_union,mem_insert,mem_erase,ne_eq,not_true_eq_false,false_and,or_false]
      exact fun h => h.elim (fun he => (ne_of_lt hzx) he.symm) hxY
    have he : rightShift (insert z (X.erase x)∪Y) z x = X∪Y := by
      ext u
      simp only [rightShift,mem_insert,mem_erase,mem_union]
      by_cases hu : u = x
      · subst u
        simp [hxX]
      · by_cases huz : u = z
        · subst u
          simp [hu,hzX,hzY]
        · simp [hu,huz]
    exact hbad (he ▸ hF _ z x hgood hzNew hxNew hzx)
  simp only [expect_product,expect_comm (s := A.powersetCard k) (t := B.powersetCard l),
    expect_comm (s := (A∪D).powersetCard k) (t := B.powersetCard l),mul_expect]
  refine expect_le_expect fun Y hY => ?_
  have h := deleted_inside_link_probability A D hAD hD x hx hmin k hk hsmall (R Y)
    (fun X hxX z hz hzX hzx => hshift Y X hxX z hz hzX hzx)
  have hleft :
      (𝔼 X ∈ A.powersetCard k, if x ∈ X ∧ R Y X then (1 : ℝ) else 0) =
      𝔼 X ∈ A.powersetCard k, if x ∈ X ∧ X∪Y ∉ F then (1 : ℝ) else 0 := by
    refine expect_congr rfl fun X hX => ?_
    have hs : X ⊆ A∪D := (mem_powersetCard.mp hX).1.trans subset_union_left
    simp only [R,hs,(mem_powersetCard.mp hY).1,true_and]
  have hright :
      (𝔼 X ∈ (A∪D).powersetCard k, if R Y X then (1 : ℝ) else 0) =
      𝔼 X ∈ (A∪D).powersetCard k, if X∪Y ∉ F then (1 : ℝ) else 0 := by
    exact expect_congr rfl fun X hX => by simp only [R,(mem_powersetCard.mp hX).1,(mem_powersetCard.mp hY).1,true_and]
  rw [← mul_expect]
  rwa [hleft,hright] at h

end WindowTree
