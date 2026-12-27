module

public import PachTardos.Inactive
public import PachTardos.Relabel
public import LST.Finite

@[expose] public section

/-! Fair active segments. The only imported research theorem is
LST.fixed_dimension_proof, from the Lee–Siggers–Tokushige formalization
in LST. We use its exact equality list at p = 1/2. -/
noncomputable section
namespace PT.Relabel
open Finset Rank Height
variable {α : Type*} [LinearOrder α] {I : Finset α} {w : α → ℝ}
  {A D : Finset (Finset α)} {t : ℕ}

omit [LinearOrder α] in
lemma unit_weight (hw : ∀ i ∈ I, w i = 1) (ha : A ⊆ I.powerset) :
    weight w A = A.card := by
  unfold weight
  have h : ∀ E ∈ A, wt w E = 1 := fun E he =>
    prod_eq_one fun i hi => hw i (mem_powerset.mp (ha he) hi)
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]

lemma fair_mass {n} (X : LST.Family n) :
    LST.μ (1/2) X = X.card * ((1/2:ℝ)^n) := by
  unfold LST.μ
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun E _ => ?_
  have hh : E.card ≤ n := by simpa using E.card_le_univ
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,Nat.add_sub_of_le hh]

lemma fair_entry (hw : ∀ i ∈ I, w i = 1) (ht : 2 ≤ t) (hn : t ≤ I.card)
    (ha : A ⊆ I.powerset) (hd : D ⊆ I.powerset) (hc : admissible (I.card-t) A D)
    (ho : Rank.best w I (I.card-t) A D) :
    ∃ z, LST.Entry t (1/2) z (view I A) (view I D) := by
  obtain ⟨z,_,_,⟨X,Y,hxy,hz⟩,hbest⟩ :=
    ((LST.fixed_dimension_proof I.card t (1/2) (by omega) (by norm_num) (by norm_num)).2.2
      hn (by norm_num) (by norm_num)).1 ht
  have hv := view_cross hn hc
  obtain ⟨hle,hiff⟩ := hbest _ _ hv
  refine ⟨z,hiff.mp (le_antisymm hle ?_)⟩
  have hs (U : Family I.card) : U.image (decode I) ⊆ I.powerset := by
    intro E he
    obtain ⟨S,_,rfl⟩ := mem_image.mp he
    exact mem_powerset.mpr (decode_sub S)
  have hh := ho _ _ (hs X) (hs Y) (original_cross hxy)
  rw [unit_weight hw (hs X),unit_weight hw (hs Y),unit_weight hw ha,unit_weight hw hd,
      card_image_of_injective _ (inj I),card_image_of_injective _ (inj I)] at hh
  rw [← hz,fair_mass,fair_mass,fair_mass,fair_mass,view_card ha,view_card hd]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((1/2:ℝ)^I.card))]

theorem fair_cuts (hw : ∀ i ∈ I, w i = 1) (ht : 2 ≤ t) (hn : t ≤ I.card)
    (ha : A ⊆ I.powerset) (hd : D ⊆ I.powerset) (hc : admissible (I.card-t) A D)
    (ho : Rank.best w I (I.card-t) A D)
    (hs : ∀ i ∈ I, active i A ∧ active i D) :
    let r := I.card-t
    (A = cap I (r/2) ∧ D = cap I (r-r/2)) ∨
    (D = cap I (r/2) ∧ A = cap I (r-r/2)) := by
  obtain ⟨z,hz⟩ := fair_entry hw ht hn ha hd hc ho
  dsimp only
  rcases hz with ⟨j,_,S,hS,h1,h2⟩ | ⟨j,hj,he,_,hcases⟩
  · have hcard : S.card = t+j+j := by omega
    have hh (U : Family I.card) (hu : U = LST.block t j S) :
        ∀ X, X ∈ U ↔ t+j ≤ (X ∩ S).card := by simp [hu,LST.block]
    obtain ⟨hA,hc'⟩ := block_view ha (fun i hi => (hs i hi).1) hcard (hh _ h1)
    obtain ⟨hD,_⟩ := block_view hd (fun i hi => (hs i hi).2) hcard (hh _ h2)
    left
    rw [show (I.card-t)/2 = j by omega,show I.card-t-j = j by omega]
    exact ⟨hA,hD⟩
  · have hh (U : Family I.card) (a : ℕ) (hu : U = LST.D I.card a) :
        ∀ X, X ∈ U ↔ I.card-a ≤ X.card := by simp [hu,LST.D]
    rw [show (I.card-t)/2 = j-1 by omega,show I.card-t-(j-1) = j by omega]
    rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨full_view ha (hh _ _ h1) (by omega),full_view hd (hh _ _ h2) (by omega)⟩
    · exact Or.inr ⟨full_view hd (hh _ _ h1) (by omega),full_view ha (hh _ _ h2) (by omega)⟩
end PT.Relabel

namespace PT.Height
variable {α : Type*} [LinearOrder α] {I : Finset α} {w : α → ℝ}
  {A D : Finset (Finset α)} {t : ℕ}

theorem OrderedPair.listed (ht : 2 ≤ t) (hn : t ≤ I.card) (h : OrderedPair w I t A D) :
    Height.listed I t A D := by
  refine ordered_classification ?_ ht hn h
  intro J X Y hh hj hw hs
  exact Relabel.fair_cuts hw ht hj hh.left hh.right hh.feasible hh.optimal hs
end PT.Height
