module
public import CrossMany.Interior
@[expose] public section
noncomputable section
open EF Finset Unequal EMC
namespace CrossMany.Suffix
variable {m a k d L : ℕ} {X : PointSet m} {E F : Family m}
local notation "K" => (L:ℝ)
local notation "z" => level L m d k
local notation "S₀" => suffix m k
local notation "b" => a+1-level L m d k

theorem Last.outside (l : Last L d a X k) : (X \ S₀).card = b := by
  have := card_inter_add_card_sdiff X S₀
  have := l.eq
  omega

theorem Last.level_le (l : Last L d a X k) : z ≤ a+1 := by
  have := card_inter_add_card_sdiff X S₀
  have := l.eq
  omega

theorem Last.excess_le (l : Last L d a X k) (pos : 0 < z) : X.card ≤ a+k := by
  have u := card_le_card (inter_subset_right (s₁ := X) (s₂ := S₀))
  rw [card_suffix l.lt.le] at u
  have := l.eq
  omega

theorem Params.fixed (h : Params L m a d E) (kp : 0 < k) (km : k ≤ m)
    (hf : ∀ X ∈ F, X ∈ E ∧ a < X.card ∧ Last L d a X k)
    {w : ℝ} (hw : 0 < w) :
    weight w F ≤ (K^2+1)*delta E a d * topAtom w (m-k) (b) * (w+1)^k := by
  classical
  let r := fun X : PointSet m => (X ∩ S₀).card
  let A := layer (b) S₀ᶜ
  let P := fun j => patterns E a k j (slope L m d)
  have ca : A.card = (m-k).choose (b) := by
    rw [show A = _ from rfl,card_powersetCard,card_compl,Fintype.card_fin,card_suffix km]
  have le (X : PointSet m) : r X ≤ k :=
    (card_le_card inter_subset_right).trans_eq (card_suffix km)
  unfold weight
  rw [← sum_fiberwise_of_maps_to (t := range (k+1)) (g := r)
    (fun X _ => mem_range.mpr (Nat.lt_succ_of_le (le X))),add_pow,mul_sum]
  apply sum_le_sum
  intro j hj
  have jk := Nat.le_of_lt_succ (mem_range.mp hj)
  let B := F.filter fun X => r X = j
  have sub : B.card ≤ (P j ×ˢ A).card := by
    apply card_le_card_of_injOn (fun X => (X ∩ S₀,X \ S₀))
    · intro X hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      obtain ⟨x,y,l⟩ := hf X u
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,v⟩,
        X,x,y,l.tail,rfl,?_⟩,mem_powersetCard.mpr ⟨?_,l.outside⟩⟩
      · rw [← v]; exact l.eq
      exact fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
    intro X _ Y _ eq
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    change X ∩ S₀ = Y ∩ S₀ at e1
    change X \ S₀ = Y \ S₀ at e2
    ext i
    have u := Finset.ext_iff.mp e1 i
    have v := Finset.ext_iff.mp e2 i
    simp only [mem_inter,mem_sdiff] at u v
    tauto
  rw [card_product,ca] at sub
  have v : (B.card:ℝ) ≤ (P j).card * ((m-k).choose (b):ℝ) := by exact_mod_cast sub
  have q := pattern_bound (a := a) (Nat.zero_lt_of_lt h.size) h.size h.kp rfl h.right h.down kp km jk
  have u := v.trans (mul_le_mul_of_nonneg_right q (by positivity))
  trans ∑ _X ∈ B, w^(j+(b))
  · apply le_of_eq
    apply sum_congr rfl
    intro X hx
    obtain ⟨x,y⟩ := mem_filter.mp hx
    rw [← y,← (hf X x).2.2.outside]
    unfold r
    rw [card_inter_add_card_sdiff]
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right u (pow_pos hw _).le).trans
  rw [pow_add,one_pow,topAtom,ThreeWise.bin]
  exact le_of_eq (by ring)
end CrossMany.Suffix
