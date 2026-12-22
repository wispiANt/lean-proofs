module

-- Adapted from EF.Reflection and ThreeWise.{Gap,Rank,Charge} (Apache-2.0).
-- The sparse parameter is 2r throughout.
public import Many.WeightedShadow

@[expose] public section

open Finset
namespace ThreeWise
open EF (Sparse suffix mem_suffix)
variable {n a k : ℕ} {E : Family n}
structure Peak (E : Family n) (d a : ℕ) : Prop where
  cap : Cap E d a
  attained : ∃ X ∈ E, X.card = a ∧ Sparse d X

theorem peak_exists (he : ∅ ∈ E) (d : ℕ) : ∃ a, Peak E d a := by
  classical
  have h0 : Sparse d (∅ : Finset (Fin n)) := by
    intro h hp _
    simpa using hp
  obtain ⟨X,hx,hm⟩ := exists_max_image (E.filter (Sparse d)) Finset.card
    ⟨∅,mem_filter.mpr ⟨he,h0⟩⟩
  exact ⟨X.card,fun Y hy hs => hm Y (mem_filter.mpr ⟨hy,hs⟩),
    X,(mem_filter.mp hx).1,rfl,(mem_filter.mp hx).2⟩

theorem sparse_rank {X : Finset (Fin n)} (hn : 0 < n) (hx : Sparse k X) :
    k * X.card < n := by
  have hall : suffix n n = univ := by ext; simp
  simpa [hall] using hx n hn le_rfl

/-- Natural subtraction occurs only in the branch with a nonnegative reflected rank. -/
def Reflection (E : Family n) (k : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s →
    (s < k → count E (k+s) ≤ n.choose (k-s-1)) ∧
    (k ≤ s → count E (k+s) = 0)

end ThreeWise
open EF (suffix mem_suffix suffix_mono card_suffix)

/-! U §4. The first-hit injection is from ThreeWise.Reflection.
Only the estimate for the other r−1 witnesses changes. -/
open Finset EMC
namespace ThreeWise.General
variable {n r u k : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ}
private def flipAt (X : Finset (Fin n)) (h : ℕ) :=
  (X \ suffix n h) ∪ (suffix n h \ X)

private theorem flip_twice (X : Finset (Fin n)) (h : ℕ) : flipAt (flipAt X h) h = X := by
  ext
  simp only [flipAt,mem_union,mem_sdiff]
  tauto

private theorem flip_initial (X : Finset (Fin n)) {i h : ℕ} (le : i ≤ h) (hn : h ≤ n) :
    (flipAt X h ∩ suffix n i).card + (X ∩ suffix n i).card = i := by
  have eq : flipAt X h ∩ suffix n i = suffix n i \ X := by
    ext x
    have sub : x ∈ suffix n i → x ∈ suffix n h := fun hx => suffix_mono le hx
    simp only [flipAt,mem_inter,mem_union,mem_sdiff]
    tauto
  rw [eq,inter_comm X,card_sdiff_add_card_inter,card_suffix (by omega)]

private def Hit (X : Finset (Fin n)) (s h : ℕ) : Prop :=
  h ≤ n ∧ h + 2*s < 2*(X ∩ suffix n h).card

private theorem first_hit {X : Finset (Fin n)} {s : ℕ} (he : ∃ h, Hit X s h) :
    ∃ h, Hit X s h ∧ (∀ i < h, ¬Hit X s i) ∧
      (flipAt X h).card + 2*s+1 = X.card := by
  classical
  let h := Nat.find he
  have hh : Hit X s h := Nat.find_spec he
  have least : ∀ i < h, ¬Hit X s i := fun _ hi => Nat.find_min he hi
  refine ⟨h,hh,least,?_⟩
  obtain ⟨hn,ht⟩ := hh
  have hp : 0 < h := by
    have := card_le_card (show X ∩ suffix n h ⊆ suffix n h from inter_subset_right)
    rw [card_suffix hn] at this
    omega
  have prev := least (h-1) (by omega)
  unfold Hit at prev
  have inc : (X ∩ suffix n h).card ≤ (X ∩ suffix n (h-1)).card + 1 := by
    have sub : X ∩ suffix n h ⊆ (X ∩ suffix n (h-1)) ∪ (suffix n h \ suffix n (h-1)) := by
      intro x
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset (suffix_mono (by omega)),card_suffix hn,card_suffix (by omega)]
    omega
  unfold flipAt
  rw [card_union_of_disjoint (by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)]
  have h1 := card_sdiff_add_card_inter X (suffix n h)
  have h2 := card_sdiff_add_card_inter (suffix n h) X
  rw [inter_comm,card_suffix hn] at h2
  omega

private theorem hit_of_peaks (hr : 3 ≤ r) (hu : EF.UnionBound u G)
    (hs : ∀ i, EF.Right (G i)) (hk : ∀ i, Peak (G i) (2*r) (K i))
    (he : (∑ i, K i) = u) {i : Fin r} {X : Finset (Fin n)} {s : ℕ}
    (hx : X ∈ G i) (cx : X.card = K i+s) (hp : 0 < s) : ∃ h, Hit X s h := by
  choose W hw cw sw using fun i => (hk i).attained
  let Y := Function.update W i X
  have hy (j) : Y j ∈ G j := by
    by_cases h : j = i
    · subst j;simpa [Y] using hx
    simpa [Y,h] using hw j
  obtain ⟨h,hn,hh⟩ := EF.prefix_of_right hs hu Y hy
  let J := (univ : Finset (Fin r)).erase i
  have sum : (∑ j, (Y j).card) = u+s := by
    rw [← he, ← add_sum_erase _ (fun j => (Y j).card) (mem_univ i),
      ← add_sum_erase _ K (mem_univ i)]
    have hj : (∑ j ∈ J, (Y j).card) = ∑ j ∈ J, K j :=
      sum_congr rfl fun j hj => by simp [Y,(mem_erase.mp hj).1,cw]
    rw [hj,show Y i = X from Function.update_self ..,cx]
    exact add_right_comm _ _ _
  have eq : (∑ j, (Y j \ suffix n h).card) + ∑ j, (Y j ∩ suffix n h).card = u+s := by
    rw [← sum_add_distrib]
    simp_rw [card_sdiff_add_card_inter]
    exact sum
  change h + ∑ j, (Y j \ suffix n h).card ≤ u at hh
  have ht : 0 < h := by
    by_contra! h0
    have e := card_eq_zero.mp ((card_suffix hn).trans (by omega : h = 0))
    simp only [e,sdiff_empty] at hh
    omega
  have count : J.card = r-1 := by simp [J]
  have jpos : J.Nonempty := card_pos.mp (by omega)
  have strict : 2*(∑ j ∈ J, (Y j ∩ suffix n h).card) < h := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r-1))
    rw [← mul_assoc,mul_comm (r-1),mul_sum]
    conv_rhs => lhs; rw [← count]
    conv_rhs => rw [← smul_eq_mul,← sum_const]
    refine sum_lt_sum_of_nonempty jpos fun j hj => ?_
    simp only [Y,Function.update_of_ne (mem_erase.mp hj).1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2*(r-1) ≤ 2*r by omega)) (sw j h ht hn)
  rw [← add_sum_erase _ (fun j => (Y j ∩ suffix n h).card) (mem_univ i),
    show Y i = X from Function.update_self ..] at eq
  unfold J at strict
  exact ⟨h,hn,by omega⟩

theorem reflect (hr : 3 ≤ r) (hu : EF.UnionBound u G)
    (hs : ∀ i, EF.Right (G i)) (hk : ∀ i, Peak (G i) (2*r) (K i))
    (heq : (∑ i, K i) = u) (i : Fin r) : Reflection (G i) (K i) := by
  intro s hp
  let k := K i
  let E := G i
  let L := layer (k+s) univ ∩ E
  have hits (X) (hx : X ∈ L) := first_hit (hit_of_peaks hr hu hs hk heq (i := i)
    (mem_inter.mp hx).2 (mem_powersetCard.mp (mem_inter.mp hx).1).2 hp)
  constructor
  · intro hs
    choose h ht hl he using hits
    rw [show n.choose (k-s-1) = (layer (k-s-1) (univ : Finset (Fin n))).card by rw [card_powersetCard,card_fin]]
    unfold count
    apply card_le_card_of_injective (f := fun X : ↥L =>
      (⟨flipAt X.1 (h X.1 X.2),mem_powersetCard.mpr ⟨subset_univ _,by
        have := he X.1 X.2
        have := (mem_powersetCard.mp (mem_inter.mp X.2).1).2
        omega⟩⟩ : ↥(layer (k-s-1) (univ : Finset (Fin n)))))
    intro X Y eq
    have e : flipAt X.1 (h X.1 X.2) = flipAt Y.1 (h Y.1 Y.2) := congrArg Subtype.val eq
    have le (A B : ↥L) (e : flipAt A.1 (h A.1 A.2) = flipAt B.1 (h B.1 B.2)) :
        h B.1 B.2 ≤ h A.1 A.2 := by
      by_contra! lt
      obtain ⟨hn,hh⟩ := ht A.1 A.2
      have d := flip_initial A.1 (le_refl _) hn
      rw [e] at d
      have d' := flip_initial B.1 lt.le (ht B.1 B.2).1
      exact hl B.1 B.2 _ lt ⟨hn,by omega⟩
    have heq := le_antisymm (le X Y e) (le Y X e.symm)
    rw [heq] at e
    exact Subtype.ext (by simpa only [flip_twice] using congrArg (fun W => flipAt W (h X.1 X.2)) e)
  · intro hs
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨_,_,_,e⟩ := hits X hx
    have := (mem_powersetCard.mp (mem_inter.mp hx).1).2
    omega

end ThreeWise.General
