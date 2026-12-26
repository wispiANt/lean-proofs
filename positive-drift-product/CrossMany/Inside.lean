module
public import CrossMany.Ballot
public import CrossMany.Dominance
@[expose] public section
noncomputable section
open EF Finset Unequal EMC Equiv.Perm
namespace CrossMany
variable {m j : ℕ} {S X Y : PointSet m}

abbrev Inside (S : PointSet m) := Equiv.Perm {x // x ∈ S}

theorem inside_exists (u : X ⊆ S) (v : Y ⊆ S) (e : X.card = Y.card) :
    ∃ π : Inside S, im (ofSubtype π) X = Y := by
  let A := X.subtype (· ∈ S)
  let B := Y.subtype (· ∈ S)
  have eq : A.card = B.card := by
    unfold A B
    rw [card_subtype,card_subtype,filter_true_of_mem (fun _ h => u h),
      filter_true_of_mem (fun _ h => v h),e]
  let f := Finset.equivOfCardEq eq
  refine ⟨f.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [card_im,e])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change ofSubtype f.extendSubtype x ∈ Y
  rw [ofSubtype_apply_of_mem _ (u hx)]
  exact mem_subtype.mp (f.extendSubtype_mem ⟨x,u hx⟩ (mem_subtype.mpr hx))

theorem inside_sub (π : Inside S) (u : X ⊆ S) : im (ofSubtype π) X ⊆ S := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact (ofSubtype_apply_mem_iff_mem π x).mpr (u hx)

theorem inside_card (π : Inside S) (Y : PointSet m) {T : PointSet m} (sub : S ⊆ T) :
    (im (ofSubtype π) Y ∩ T).card = (Y ∩ T).card := by
  have iff (x : Fin m) : ofSubtype π x ∈ T ↔ x ∈ T := by
    by_cases h : x ∈ S
    · exact iff_of_true (sub ((ofSubtype_apply_mem_iff_mem π x).mpr h)) (sub h)
    rw [ofSubtype_apply_of_not_mem _ h]
  have e : im (ofSubtype π) Y ∩ T = im (ofSubtype π) (Y ∩ T) := by
    ext y
    obtain ⟨x,rfl⟩ := (ofSubtype π).surjective y
    simp only [mem_inter,mem_im,Equiv.symm_apply_apply,iff]
  rw [e,card_im]

theorem inside_uniform (u : X ⊆ S) (hx : X.card = j) (E : Family m)
    (sub : E ⊆ layer j S) :
    (S.card.choose j:ℝ) * ∑ π : Inside S, hit E (im (ofSubtype π) X) =
      (Fintype.card (Inside S):ℝ)*E.card := by
  have same (W) (h : W ∈ layer j S) :
      ∑ π : Inside S, hit E (im (ofSubtype π) W) =
      ∑ π : Inside S, hit E (im (ofSubtype π) X) := by
    obtain ⟨v,w⟩ := mem_powersetCard.mp h
    obtain ⟨σ,rfl⟩ := inside_exists u v (hx.trans w.symm)
    simp_rw [← im_mul,← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl
  have each (π : Inside S) : ∑ W ∈ layer j S, hit E (im (ofSubtype π) W) = E.card := by
    trans ∑ W ∈ layer j S, hit E W
    · apply sum_bij' (fun W _ => im (ofSubtype π) W) (fun W _ => im (ofSubtype π⁻¹) W)
      · intro W hw
        exact mem_powersetCard.mpr ⟨inside_sub _ (mem_powersetCard.mp hw).1,
          (card_im _ _).trans (mem_powersetCard.mp hw).2⟩
      · intro W hw
        exact mem_powersetCard.mpr ⟨inside_sub _ (mem_powersetCard.mp hw).1,
          (card_im _ _).trans (mem_powersetCard.mp hw).2⟩
      · intro W _; rw [← im_mul,← map_mul]; simp
      · intro W _; rw [← im_mul,← map_mul]; simp
      · intro W _; rfl
    simp [hit,sum_ite_mem,inter_eq_right.mpr sub]
  have z := sum_congr (s₁ := layer j S) rfl same
  rw [sum_const,nsmul_eq_mul,card_powersetCard,sum_comm] at z
  rw [← z,sum_congr rfl (fun π _ => each π),sum_const,card_univ,nsmul_eq_mul]
end CrossMany
