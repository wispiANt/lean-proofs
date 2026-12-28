module

public import Joined.WindowMerge.DensityCenter
public import Joined.WindowMerge.FiberExchange
public import Joined.WindowMerge.PoolUniform

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowMerge

noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- A strictly positive slot tilt induces a strictly positive density
on every set in the uniform reference slice. -/
theorem fixed_pool_density_slice {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ) (c : ℝ) (n : ℕ) (hn : n ≤ K)
    (hclip : ∀ i j, |c*(v i-v j)| < 1) :
    let P := PoolPositions K I O ≃ α
    let w : ℝ := 1/Fintype.card P
    let f (p : P) := ∏ j ∈ Finset.range n, (1+c*poolSlot v j p)
    let mass (S : Finset α) := ∑ p : P, if referencePool p = S then w else 0
    let num (S : Finset α) := ∑ p : P, if referencePool p = S then w*f p else 0
    let T := (Finset.univ : Finset α).powersetCard (K+Fintype.card I)
    (∀ S ∈ T, mass S = 1/(T.card:ℝ)) ∧ (∀ S ∈ T, 0 < mass S ∧ 0 < num S/mass S) ∧
      (𝔼 S ∈ T, num S/mass S) = 1 := by
  intro P w f mass num T
  have hP : Nonempty P := inferInstanceAs (Nonempty (PoolPositions K I O ≃ α))
  have hw : 0 < w := by unfold w; positivity
  have hf (p : P) : 0 < f p := by
    apply Finset.prod_pos
    intro j hj
    have hj' := (Finset.mem_range.mp hj).trans_le hn
    simp only [poolSlot, dite_eq_left hj']
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp (abs_lt.mp (hclip _ _)).1
  have hm (S : Finset α) (hS : S ∈ T) : mass S = 1/(T.card:ℝ) := by
    have h := reference_pool_uniform (K := K) (I := I) (O := O)
      (fun U : Finset α => if U = S then (1:ℝ) else 0)
    change ((∑ p : P, (if referencePool p = S then (1:ℝ) else 0)*1) / Fintype.card P) =
      (∑ U ∈ T, if U = S then (1:ℝ) else 0) / T.card at h
    simpa only [mass,w,mul_one,sum_ite_eq',ite_eq_left hS,sum_div,ite_div,zero_div] using h
  have hpos (S : Finset α) (hS : S ∈ T) : 0 < mass S ∧ 0 < num S/mass S := by
    have hcard := Finset.card_pos.mpr (show T.Nonempty from ⟨S,hS⟩)
    have hmass : 0 < mass S := by rw [hm S hS]; positivity
    have hex : ∃ p : P, referencePool p = S := by
      by_contra! h
      have hz : mass S = 0 := Finset.sum_eq_zero fun p _ => ite_eq_right (h p)
      exact hmass.ne' hz
    obtain ⟨p,hp⟩ := hex
    refine ⟨hmass, div_pos (Finset.sum_pos' ?_ ⟨p,mem_univ _,?_⟩) hmass⟩
    · intro q _
      split
      · exact (mul_pos hw (hf q)).le
      · exact le_rfl
    · rw [ite_eq_left hp]
      exact mul_pos hw (hf p)
  have hmem (p : P) : referencePool p ∈ T := by
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    unfold referencePool
    rw [card_image_of_injective _ (show Function.Injective (fun i : Fin K ⊕ I => p (Sum.inl i)) from p.injective.comp Sum.inl_injective)]
    simp
  have hcard : 0 < T.card := Finset.card_pos.mpr ⟨_,hmem (Classical.choice hP)⟩
  have hnum : (∑ S ∈ T, num S) = 1 := by
    unfold num
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,ite_eq_left (hmem _),← Finset.mul_sum]
    have h := tilted_pool_density_mass (K := K) (I := I) (O := O) v c n hn
    change ((∑ p : P, (1:ℝ)*(∏ j ∈ Finset.range n, (1+c • poolSlot v j)) p) / Fintype.card P) = 1 at h
    simp only [one_mul,Finset.prod_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul] at h
    simpa only [w, f,one_div,mul_one,div_eq_inv_mul] using h
  refine ⟨hm,hpos,?_⟩
  rw [Finset.expect_eq_sum_div_card,div_eq_iff (by positivity : (T.card:ℝ) ≠ 0),one_mul]
  calc
    _ = ∑ S ∈ T, num S*T.card := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hm S hS,one_div,div_inv_eq_mul]
    _ = _ := by rw [← Finset.sum_mul,hnum,one_mul]


private theorem swap_image_mem {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (g : ι → α) (i j x : α) :
    x ∈ s.image (fun z => Equiv.swap i j (g z)) ↔ Equiv.swap i j x ∈ s.image g := by
  simp only [Finset.mem_image]
  exact exists_congr fun z => and_congr_right fun _ => (Equiv.eq_symm_apply (Equiv.swap i j)).symm

/-- The fixed-count density of the ordered pool has a logarithmic
exchange increment with explicit constants, including reversals. -/
theorem fixed_pool_log_exchange {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ) (c : ℝ) (n : ℕ) (hn : n ≤ K)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/64) (hclip : ∀ i j, |c*(v i-v j)| ≤ u)
    (S T : Finset α) (i j : α) (hi : i ∈ S) (hj : j ∉ S)
    (hT : ∀ x, x ∈ T ↔ Equiv.swap i j x ∈ S)
    (hS : S.card = K+Fintype.card I) (ht : T.card = S.card)
    (hn₂ : n ≤ (Sᶜ).card) :
    let P := PoolPositions K I O ≃ α
    let w : ℝ := 1/Fintype.card P
    let f (p : P) := ∏ j ∈ Finset.range n, (1+c*poolSlot v j p)
    let mass (S : Finset α) := ∑ p : P, if referencePool p = S then w else 0
    let num (S : Finset α) := ∑ p : P, if referencePool p = S then w*f p else 0
    let q := c*(v i-v j)
    let m₀ := (n:ℝ)/S.card+(n:ℝ)/(Sᶜ).card
    |Real.log (num T/mass T)-Real.log (num S/mass S)+q*m₀| ≤ 52*u*|q| *m₀ := by
  intro P w f mass num q m₀
  let Z := slotSet K (range n)
  let a (p : P) (z : Fin K) := p (Sum.inl (Sum.inl z))
  let b (p : P) (z : Fin K) := p (Sum.inr (Sum.inl z))
  let A (p : P) := Z.image (a p)
  let B (p : P) := Z.image (b p)
  let e (i j : α) : P ≃ P := Equiv.equivCongr (Equiv.refl _) (Equiv.swap i j)
  have he (i j : α) (p : P) (x : PoolPositions K I O) :
      e i j p x = Equiv.swap i j (p x) := rfl
  have hmem i j (p : P) x : x ∈ referencePool (e i j p) ↔ Equiv.swap i j x ∈ referencePool p := by
    simp only [referencePool,he]
    exact swap_image_mem _ _ _ _ _
  have hA i j (p : P) : j ∈ A (e i j p) ↔ i ∈ A p := by
    simpa only [A,a,he,Equiv.swap_apply_right] using swap_image_mem Z (a p) i j j
  have hB i j (p : P) : j ∈ B (e i j p) ↔ i ∈ B p := by
    simpa only [B,b,he,Equiv.swap_apply_right] using swap_image_mem Z (b p) i j j
  have ha (p : P) : Function.Injective (a p) :=
    p.injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  have hb (p : P) : Function.Injective (b p) :=
    p.injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  have hz : Z.card = n := by
    have h := congrArg Finset.card (slotSet_map (range_subset_range.mpr hn))
    simpa only [card_map,card_range] using h
  have hmarks (p : P) : A p ⊆ referencePool p ∧ B p ⊆ (referencePool p)ᶜ ∧
      (A p).card = n ∧ (B p).card = n := by
    refine ⟨?_,?_,(card_image_of_injective _ (ha p)).trans hz,(card_image_of_injective _ (hb p)).trans hz⟩
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨Sum.inl z,mem_univ _,rfl⟩
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      apply mem_compl.mpr
      intro h
      obtain ⟨y,_,hy⟩ := mem_image.mp h
      exact Sum.inl_ne_inr (p.injective hy)
  have hf (p : P) : f p = ∏ z ∈ Z, (1+c*(v (a p z)-v (b p z))) := by
    unfold f
    rw [← slotSet_map (range_subset_range.mpr hn),prod_map]
    refine prod_congr rfl fun z _ => ?_
    simp [poolSlot,a,b,z.isLt]
  have hw : 0 < w := by
    have : Nonempty P := inferInstanceAs (Nonempty (PoolPositions K I O ≃ α))
    unfold w
    positivity
  have hf₀ p : 0 ≤ w*f p := by
    rw [hf]
    refine mul_nonneg hw.le (prod_nonneg fun z _ => ?_)
    linarith [(abs_le.mp (hclip (a p z) (b p z))).1]
  obtain ⟨hm,hpos,_⟩ := fixed_pool_density_slice (I := I) (O := O) v c n hn
    (fun i j => (hclip i j).trans_lt (by linarith))
  have hs := mem_powersetCard.mpr ⟨subset_univ S,hS⟩
  have ht' := mem_powersetCard.mpr ⟨subset_univ T,ht.trans hS⟩
  have hs' : 0 < mass S := (hpos S hs).1
  have ht₀ : 0 < mass T := (hpos T ht').1
  have heq : mass T = mass S := (hm T ht').trans (hm S hs).symm
  have hns : 0 < num S := (div_pos_iff_of_pos_right hs').mp (hpos S hs).2
  have hnt : 0 < num T := (div_pos_iff_of_pos_right ht₀).mp (hpos T ht').2
  rw [heq,Real.log_div hnt.ne' hs'.ne', Real.log_div hns.ne' hs'.ne',sub_sub_sub_cancel_right]
  refine fiber_log_exchange referencePool A B (fun p => w*f p) v c u n hu hu' hclip
    hf₀ hmarks e hmem hA hB ?_ S T i j hi hj hT (by omega) hn₂ hns hnt
  intro l r p
  obtain ⟨hl,hr,hd⟩ := pair_product_label_swap Z (a p) (b p) (ha p) (hb p)
    (fun x y eq => Sum.inl_ne_inr (p.injective eq)) v c u hu hu' hclip l r
  have hnew : f (e l r p) =
      ∏ z ∈ Z, (1+c*(v (Equiv.swap l r (a p z))-v (Equiv.swap l r (b p z)))) := by
    simp only [hf,a,b,he]
  rw [hnew,hf p]
  refine ⟨?_,?_,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl hw.le
  · rw [mul_left_comm (1+8*u)]
    exact mul_le_mul_of_nonneg_left hr hw.le
  · intro hr' hl' m q'
    rw [mul_assoc w _ (1-q'*m), ← mul_sub,abs_mul,abs_of_pos hw,mul_assoc w,mul_assoc w]
    exact mul_le_mul_of_nonneg_left (hd hr' hl') hw.le

end
end WindowMerge
