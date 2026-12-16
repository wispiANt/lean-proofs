module

public import EK.Recover
public import EK.Size
public import EK.FiniteData

@[expose] public section


open Finset EMC
noncomputable section
namespace EK
variable {k : ℕ} {F : Family k} {M : Finset (Point k)}

/-- A zero density forces every set in the specified layer to be absent. -/
lemma density_zero_iff (F : Family k) {j : ℕ} (hj : j ≤ 4*k+1) :
    density F j = 0 ↔ ∀ X : Finset (Point k), X.card = j → X ∉ F := by
  rw [← mul_eq_zero_iff_right (Size.pos hj).ne', density_mul F hj]
  simp [eq_empty_iff_forall_notMem]
  grind

namespace Outside

def stars (M : Finset (Point k)) :=
  powersetCard k (univ : Finset (Point k)) \ powersetCard k (univ \ M)

lemma mem_stars {X : Finset (Point k)} :
    X ∈ stars M ↔ X.card = k ∧ (X ∩ M).Nonempty := by
  have h : X ⊆ univ \ M ↔ ¬ (X ∩ M).Nonempty := by
    simp [subset_iff, Finset.Nonempty]
  simp only [stars, mem_sdiff, mem_powersetCard, subset_univ, true_and, h]
  tauto

lemma card_stars (hk : 3 ≤ k) (hm : M.card = 2) :
    ((stars M).card : ℝ) = (Finite.A k : ℝ) * Size.w k k := by
  have sub : powersetCard k (univ \ M) ⊆ powersetCard k univ :=
    fun _ h => mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp h).2⟩
  unfold stars
  rw [card_sdiff_of_subset sub, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ M), hm, card_univ, Fintype.card_fin, Size.middle hk]
  unfold Finite.A Finite.n
  push_cast
  rfl

lemma contained (hout : density (F.filter (Disjoint M)) k = 0) :
    F.filter (fun X => X.card = k) ⊆ stars M := by
  intro X hx
  obtain ⟨a,c⟩ := mem_filter.mp hx
  refine mem_stars.mpr ⟨c, ?_⟩
  by_contra h
  have d : Disjoint M X := disjoint_left.mpr fun x m a => h ⟨x, mem_inter.mpr ⟨a,m⟩⟩
  exact (density_zero_iff _ (by omega : k ≤ 4*k+1)).mp hout X c (mem_filter.mpr ⟨a,d⟩)

lemma bound (hk : 3 ≤ k) (hm : M.card = 2)
    (hout : density (F.filter (Disjoint M)) k = 0) :
    density F k ≤ (Finite.A k : ℝ) := by
  have hw := Size.pos (by omega : k ≤ 4*k+1)
  apply le_of_mul_le_mul_right _ hw
  rw [density_mul F (by omega : k ≤ 4*k+1), ← card_stars hk hm]
  exact_mod_cast card_le_card (contained hout)

end Outside

/-- Equality from vanishing outside mass and any positive slope. -/
theorem recover_outside (hk : 3 ≤ k) (hm : M.card = 2) (hf : NoFour F) (he : ∅ ∉ F)
    (big : target k ≤ F.card) {δ : ℝ} (hd : 0 < δ)
    (slope : (Finite.A k : ℝ) + δ * density (univ \ F) (k+1) ≤ density F k)
    (hout : density (F.filter (Disjoint M)) k = 0) : F = marked k M := by
  have h := Outside.bound hk hm hout
  have hb : density (univ \ F) (k+1) = 0 := by
    by_contra hn
    have hp := (density_nonneg (univ \ F) (k+1)).lt_of_ne (Ne.symm hn)
    linarith only [h,slope,mul_pos hd hp]
  rw [hb, mul_zero, add_zero] at slope
  have hc : F.filter (fun X => X.card = k) = Outside.stars M := by
    refine eq_of_subset_of_card_le (Outside.contained hout) ?_
    have t := mul_le_mul_of_nonneg_right slope (Size.pos (by omega : k ≤ 4*k+1)).le
    rw [density_mul F (by omega : k ≤ 4*k+1), ← Outside.card_stars hk hm] at t
    exact_mod_cast t
  apply recover_marked (by omega) hm hf he big
  · intro X hx
    by_contra hn
    exact (density_zero_iff _ (by omega : k+1 ≤ 4*k+1)).mp hb X hx
      (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  intro X hx
  simpa [hx, Outside.mem_stars] using (show X ∈ F.filter (fun Y => Y.card = k) ↔
    X ∈ Outside.stars M by rw [hc])


/-- Version for conditional density on the complement of both marks. -/
theorem recover_outside_avg (hk : 3 ≤ k) (hm : M.card = 2) (hf : NoFour F) (he : ∅ ∉ F)
    (big : target k ≤ F.card) {δ : ℝ} (hd : 0 < δ)
    (slope : (Finite.A k : ℝ) + δ * density (univ \ F) (k+1) ≤ density F k)
    (hout : avg (layer k (univ \ M)) (ind F) = 0) : F = marked k M := by
  apply recover_outside hk hm hf he big hd slope
  have hc : (layer k (univ \ M)).card = (4*k+1-2).choose k := by
    rw [layer, card_powersetCard, card_sdiff_of_subset (subset_univ _), hm, card_univ,
      Fintype.card_fin]
  have eq : (layer k (univ \ M)).filter (· ∈ F) =
      (F.filter (Disjoint M)).filter (fun X => X.card = k) := by
    ext X
    simp only [layer, mem_filter, mem_powersetCard, subset_iff, mem_sdiff, mem_univ,
      true_and, disjoint_left]
    grind
  have hp : 0 < (((4*k+1-2).choose k : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : k ≤ 4*k+1-2)
  unfold avg ind at hout
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one, hc, div_eq_zero_iff] at hout
  rw [density, hout.resolve_right hp.ne', zero_div]

end EK
