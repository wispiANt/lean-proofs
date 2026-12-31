module

public import AlonThree.Concentration
public import AlonThree.Independent

@[expose] public section

namespace AlonThree.Descent.Physical
open Finset Amplify Real

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    {p δ : ℝ}

/-- Restricting a Bernoulli list to any one color class leaves
independent coins on just that class. -/
theorem color_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (Y : Finset X) (A : Finset (X → Bool))
    (high : ∀ i ∈ A, Y.card * (p+2*δ) ≤ ((Y.filter fun x => i x = true).card : ℝ)) :
    ∑ i ∈ A, weight (fun _ => Trial.coin p) i ≤ exp (-(Y.card * δ^2)) := by
  let e := Equiv.piEquivPiSubtypeProd (fun x => x ∈ Y) (fun _ => Bool)
  let Z := {x : X // x ∉ Y}
  let f : (↥Y → Bool) → ℝ := weight fun _ => Trial.coin p
  let g : (Z → Bool) → ℝ := weight fun _ => Trial.coin p
  let E := A.image fun i => (e i).1
  have hcoin (x : Bool) : 0 ≤ Trial.coin p x := by
    cases x
    · exact sub_nonneg.mpr hp'
    · exact hp
  have hE : ∑ j ∈ E, f j ≤ exp (-(Y.card * δ^2)) := by
    rw [← Fintype.card_coe Y]
    apply upper_tail (fun _ => Trial.coin p) (fun _ => hcoin)
      (fun _ => Trial.coin_total p) (fun _ => {true}) hp hp' hd hd' (by simp [Trial.coin])
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [Fintype.card_coe]
    refine (high i hi).trans ?_
    apply Nat.cast_le.mpr
    apply le_of_eq
    apply card_bij (fun x h => (⟨x,(mem_filter.mp h).1⟩ : ↥Y))
    · exact fun x h => mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ he => congrArg Subtype.val he
    · exact fun x hx => ⟨x.val,mem_filter.mpr ⟨x.property,mem_singleton.mp (mem_filter.mp hx).2⟩,rfl⟩
  calc
    _ = ∑ z ∈ A.map e.toEmbedding, f z.1 * g z.2 := by
      rw [sum_map]
      refine sum_congr rfl fun i _ => ?_
      convert (Fintype.prod_subtype_mul_prod_subtype
        (fun x => x ∈ Y) (fun x => Trial.coin p (i x))).symm using 1
      · rfl
      unfold f g weight
      congr 3
      apply Subsingleton.elim
    _ ≤ ∑ z ∈ E ×ˢ (univ : Finset (Z → Bool)), f z.1 * g z.2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => mul_nonneg
        (weight_nonneg (fun _ => hcoin) z.1) (weight_nonneg (fun _ => hcoin) z.2))
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_univ _⟩
    _ = ∑ j ∈ E, f j := by
      have hg : ∑ z, g z = 1 := weight_total (fun _ => Trial.coin_total p)
      simp [sum_product, ← mul_sum, hg]
    _ ≤ _ := hE

end AlonThree.Descent.Physical
