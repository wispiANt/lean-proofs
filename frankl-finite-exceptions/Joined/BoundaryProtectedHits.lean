module

public import Joined.BoundaryMarks
public import Joined.BoundaryProtectedDeviation

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

open Classical in
theorem accepted_right_tag_mass (V W : Finset ℕ) (k l y : ℕ) (hy : y ∈ W)
    (E : Finset (Finset ℕ × Finset ℕ)) (Δ : ℝ) :
    let S := V.powersetCard k ×ˢ W.powersetCard l
    density (S.filter (fun X => y ∈ X.2)) (· ∈ E) ≤ Δ →
    density S (fun X => X ∈ E ∧ y ∈ X.2) ≤ Δ*((l : ℝ)/W.card) := by
  classical
  intro S hΔ
  let T := S.filter (fun X => y ∈ X.2)
  have hT : T = V.powersetCard k ×ˢ ((W.powersetCard l).filter (fun X => y ∈ X)) := by
    ext X
    simp only [T,S,mem_filter,mem_product]
    tauto
  have ht := slice_tagged_count W l y hy
  have hw : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
  have ht' : (W.card : ℝ)*(T.card : ℝ) = (l : ℝ)*S.card := by
    rw [hT,show S.card = (V.powersetCard k).card*(W.powersetCard l).card from card_product ..,card_product]
    push_cast
    have H : (W.card : ℝ)*((W.powersetCard l).filter (fun Y => y ∈ Y)).card =
        (l : ℝ)*(W.powersetCard l).card := by exact_mod_cast ht
    linear_combination ((V.powersetCard k).card : ℝ)*H
  have hTag : (T.card : ℝ) = ((l : ℝ)/W.card)*S.card := by
    apply mul_left_cancel₀ hw.ne'
    rw [ht',← mul_assoc,mul_div_cancel₀ _ hw.ne']
  have he : S.filter (fun X => X ∈ E ∧ y ∈ X.2) = T.filter (· ∈ E) := by
    ext X
    simp only [T,mem_filter]
    tauto
  have hΔ₀ : 0 ≤ Δ := (show 0 ≤ density T (· ∈ E) by unfold density; positivity).trans hΔ
  by_cases hS : S.card = 0
  · unfold density
    rw [hS,Nat.cast_zero,div_zero]
    positivity
  change density T (· ∈ E) ≤ Δ at hΔ
  unfold density at *
  rw [he]
  by_cases ht₀ : T.card = 0
  · have he₀ : (T.filter (· ∈ E)).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le ..).trans ht₀.le)
    simp only [he₀,Nat.cast_zero,zero_div]
    positivity
  · have hh := (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero ht₀)).mp hΔ
    rw [hTag] at hh
    rw [← mul_assoc] at hh
    exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hS)).mpr hh

open Classical in
theorem accepted_left_tag_mass (V W : Finset ℕ) (k l x : ℕ) (hx : x ∈ V)
    (E : Finset (Finset ℕ × Finset ℕ)) (Δ : ℝ) :
    let S := V.powersetCard k ×ˢ W.powersetCard l
    density (S.filter (fun X => x ∈ X.1)) (· ∈ E) ≤ Δ →
    density S (fun X => X ∈ E ∧ x ∈ X.1) ≤ Δ*((k : ℝ)/V.card) := by
  classical
  intro S hΔ
  let e := (Equiv.prodComm (Finset ℕ) (Finset ℕ)).toEmbedding
  let T := W.powersetCard l ×ˢ V.powersetCard k
  have hST : S.map e = T := by
    ext X
    simp [S,T,e,mem_map_equiv,mem_product,and_comm]
  have H := accepted_right_tag_mass W V l k x hx (E.map e) Δ
  have hTag : (T.filter (fun X => x ∈ X.2)) =
      (S.filter (fun X => x ∈ X.1)).map e := by
    rw [← hST,filter_map]
    rfl
  have he (X : Finset ℕ × Finset ℕ) : e X ∈ E.map e ↔ X ∈ E := mem_map' e
  have hΔ' : density (T.filter (fun X => x ∈ X.2)) (· ∈ E.map e) ≤ Δ := by
    rw [hTag,density,filter_map,card_map,card_map]
    simpa only [Function.comp_apply,he,density] using hΔ
  have hMass := H hΔ'
  change density T (fun X => X ∈ E.map e ∧ x ∈ X.2) ≤ _ at hMass
  rw [← hST,density,filter_map,card_map,card_map] at hMass
  simpa only [Function.comp_apply,he,density,show ∀ X : Finset ℕ × Finset ℕ, (e X).2 = X.1 from fun _ => rfl] using hMass

end WindowRanks
