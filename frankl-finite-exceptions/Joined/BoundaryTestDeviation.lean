module

public import Joined.BoundaryProtectedDeviation

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

/-- A monitored test may be unconditioned or a link through a fixed
label on either part. -/
inductive BoundaryTag where
  | none
  | left (x : ℕ)
  | right (y : ℕ)

noncomputable def boundaryTestMean (V W : Finset ℕ) (a c : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (tag : BoundaryTag) : ℝ :=
  match tag with
  | .none => partitionMean V W a c F
  | .left x => rightTaggedMean W V c a (fun Y X => F X Y) x
  | .right y => rightTaggedMean V W a c F y

def BoundaryTag.Survives (tag : BoundaryTag) (X : Finset ℕ × Finset ℕ) : Prop :=
  match tag with
  | .none => True
  | .left x => x ∉ X.1
  | .right y => y ∉ X.2

instance (tag : BoundaryTag) (X : Finset ℕ × Finset ℕ) : Decidable (tag.Survives X) := by
  cases tag <;> unfold BoundaryTag.Survives <;> infer_instance

theorem deviation_room_numbers (N u v H : ℕ) (s : ℝ) (hs : 2 ≤ s)
    (hu : u ≤ H) (hv : v ≤ H) (hN : (s+2)*H+2 ≤ N) :
    u+v ≤ N ∧ u < N ∧ s^2*(u*v) ≤ (N-u)*(N-v) := by
  have hH : (H : ℝ) ≤ N := by
    have H' := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ s+2 by linarith only [hs])
      (Nat.cast_nonneg (α := ℝ) H)
    linarith only [H', hN]
  have hu' : (u : ℝ) ≤ H := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ H := by exact_mod_cast hv
  have h₁ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ s+2 by linarith only [hs])
    (Nat.cast_nonneg (α := ℝ) H)
  refine ⟨by exact_mod_cast (show (u : ℝ)+v ≤ N by linarith only [hu',hv',h₁,hN]),
    by exact_mod_cast (show (u : ℝ) < N by linarith only [hu',h₁,hN,Nat.cast_nonneg (α := ℝ) H]),?_⟩
  have h₁' := mul_le_mul_of_nonneg_left hu' (show 0 ≤ s by linarith only [hs])
  have h₂' := mul_le_mul_of_nonneg_left hv' (show 0 ≤ s by linarith only [hs])
  calc
    _ = (s*(u : ℝ))*(s*(v : ℝ)) := by ring
    _ ≤ _ := mul_le_mul (by linarith only [h₁',hN,hu',Nat.cast_nonneg (α := ℝ) H])
      (by linarith only [h₂',hN,hv',Nat.cast_nonneg (α := ℝ) H])
      (by positivity) (sub_nonneg.mpr (hu'.trans hH))

open Classical in
theorem boundary_test_deviation (V W : Finset ℕ) (a b c d H₁ H₂ : ℕ) (s γ : ℝ)
    (hs : 2 ≤ s) (hγ : 0 < γ) (ha : a ≤ H₁) (hb : b ≤ H₁) (hc : c ≤ H₂) (hd : d ≤ H₂)
    (hV : (s+2)*H₁+3 ≤ V.card) (hW : (s+2)*H₂+3 ≤ W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1)
    (tag : BoundaryTag) :
    density (V.powersetCard b ×ˢ W.powersetCard d)
      (fun X => tag.Survives X ∧ 16/(s*Real.sqrt γ) <
        |boundaryTestMean (V \ X.1) (W \ X.2) a c F tag - boundaryTestMean V W a c F tag|) ≤ γ/64 := by
  classical
  have hs₀ : 0 < s := by linarith only [hs]
  have hV₀ := deviation_room_numbers V.card a b H₁ s hs ha hb (by linarith only [hV])
  have hW₀ := deviation_room_numbers W.card c d H₂ s hs hc hd (by linarith only [hW])
  cases tag with
  | none =>
    rw [product_deletion_event_density]
    simp only [BoundaryTag.Survives,true_and,boundaryTestMean]
    exact boundary_deletion_deviation hV₀.1 hV₀.2.1 hW₀.1 hW₀.2.1 hV₀.2.2 hW₀.2.2 hs₀ hγ F hF₀ hF₁
  | right y =>
    simp only [BoundaryTag.Survives,boundaryTestMean]
    have hW' : (s+2)*H₂+2 ≤ (W.erase y).card := by
      have H : W.card-1 ≤ (W.erase y).card := by
        by_cases h : y ∈ W
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      have H' : (W.card : ℝ)-1 ≤ (W.erase y).card := by
        have H'' : (W.card : ℝ) ≤ (W.erase y).card+1 := by exact_mod_cast (by omega : W.card ≤ (W.erase y).card+1)
        linarith only [H'']
      linarith only [hW,H']
    have hw := deviation_room_numbers (W.erase y).card (c-1) d H₂ s hs
      ((Nat.sub_le _ _).trans hc) hd hW'
    exact protected_right_deviation V W a b c d y s γ hV₀.1 hV₀.2.1 hw.1 hw.2.1 hV₀.2.2
      hw.2.2 hs₀ hγ F hF₀ hF₁
  | left x =>
    simp only [BoundaryTag.Survives,boundaryTestMean]
    let e := (Equiv.prodComm (Finset ℕ) (Finset ℕ)).toEmbedding
    have H : (W.powersetCard d ×ˢ V.powersetCard b).map e = V.powersetCard b ×ˢ W.powersetCard d := by
      ext X
      simp [e,mem_map_equiv,mem_product,and_comm]
    let E (X : Finset ℕ × Finset ℕ) := x ∉ X.1 ∧ 16/(s*Real.sqrt γ) <
      |rightTaggedMean (W \ X.2) (V \ X.1) c a (fun Y X => F X Y) x -
        rightTaggedMean W V c a (fun Y X => F X Y) x|
    let S := W.powersetCard d ×ˢ V.powersetCard b
    have Hmap : ((S.map e).filter E) = (S.filter (fun X => E (e X))).map e := by
      ext X
      simp only [mem_filter,mem_map]
      constructor
      · rintro ⟨⟨Y,hY,rfl⟩,hE⟩
        exact ⟨Y,⟨hY,hE⟩,rfl⟩
      · rintro ⟨Y,⟨hY,hE⟩,rfl⟩
        exact ⟨⟨Y,hY,rfl⟩,hE⟩
    change density (V.powersetCard b ×ˢ W.powersetCard d) E ≤ _
    rw [← H]
    unfold density
    change (((S.map e).filter E).card : ℝ)/((S.map e).card : ℝ) ≤ _
    rw [Hmap,card_map,card_map]
    have hV' : (s+2)*H₁+2 ≤ (V.erase x).card := by
      have H' : V.card-1 ≤ (V.erase x).card := by
        by_cases hh : x ∈ V
        · rw [card_erase_of_mem hh]
        · rw [erase_eq_of_notMem hh]; omega
      have H'' : (V.card : ℝ)-1 ≤ (V.erase x).card := by
        have H''' : (V.card : ℝ) ≤ (V.erase x).card+1 := by exact_mod_cast (by omega : V.card ≤ (V.erase x).card+1)
        linarith only [H''']
      linarith only [hV,H'']
    have hv := deviation_room_numbers (V.erase x).card (a-1) b H₁ s hs
      ((Nat.sub_le _ _).trans ha) hb hV'
    have HD := protected_right_deviation W V c d a b x s γ hW₀.1 hW₀.2.1 hv.1 hv.2.1 hW₀.2.2
      hv.2.2 hs₀ hγ (fun Y X => F X Y) (fun Y X => hF₀ X Y) (fun Y X => hF₁ X Y)
    let Q (X : Finset ℕ × Finset ℕ) := x ∉ X.2 ∧ 16/(s*Real.sqrt γ) <
      |rightTaggedMean (W \ X.1) (V \ X.2) c a (fun Y X => F X Y) x -
        rightTaggedMean W V c a (fun Y X => F X Y) x|
    have hFilter : S.filter (fun X => E (e X)) = S.filter Q :=
      filter_congr (fun X _ => show E (e X) ↔ Q X from Iff.rfl)
    rw [hFilter]
    exact HD

end WindowRanks
