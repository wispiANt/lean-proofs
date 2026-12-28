module

public import Joined.Location.EmbeddingHalfspaces

@[expose] public section

namespace Window.Location

open Finset

/-- The same coupling, viewed from the larger slice, has the conditional
law of uniform deletion of zeros. -/
theorem embedding_joint_reverse_mean {l L k : ℕ} (hk : k ≤ l) (hL : l ≤ L)
    (F : Row l → Row L → ℝ) :
    expectation (jointRows l L k) (fun z => F z.1 (embeddedRow z)) =
      (∑ Y ∈ slice L k, ∑ I ∈ (slice L l).filter (fun I => Y ⊆ I),
        if hI : I.card = l then F (compression I hI Y) Y else 0) /
        ((L.choose k:ℝ)*(L-k).choose (l-k)) := by
  let G (I Y : Row L) := if hI : I.card = l then F (compression I hI Y) Y else 0
  have h := retained_labels_joint_law (univ : Row L) k l hk G
  simp only [card_univ,Fintype.card_fin] at h
  change (∑ I ∈ slice L l, ∑ Y ∈ I.powersetCard k, G I Y)/_ = _ at h
  have h₁ (I : ↥(slice L l)) :
      (∑ X ∈ slice l k, F X (embeddedRow (X,I))) = ∑ Y ∈ I.val.powersetCard k, G I.val Y := by
    let R := I.val.orderEmbOfFin (mem_slice.mp I.property)
    have he : I.val.powersetCard k =
        (slice l k).map (Finset.mapEmbedding R.toEmbedding).toEmbedding := by
      conv_lhs => rw [← map_orderEmbOfFin_univ I.val (mem_slice.mp I.property)]
      rw [Finset.powersetCard_map]
      rfl
    rw [he,sum_map]
    apply sum_congr rfl
    intro X _
    dsimp only [G]
    rw [dite_eq_left (mem_slice.mp I.property)]
    change F X (X.map R.toEmbedding) = F (compression _ _ (X.map R.toEmbedding)) (X.map R.toEmbedding)
    rw [compression_map]
  unfold expectation jointRows
  rw [card_product,Nat.cast_mul,card_attach,show (slice L l).card = L.choose l by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin],show (slice l k).card = l.choose k by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin],sum_product,sum_comm,
    sum_congr rfl (fun I (_ : I ∈ (slice L l).attach) => h₁ I),
    sum_attach (slice L l) (fun I => ∑ Y ∈ I.powersetCard k, G I Y),mul_comm (l.choose k:ℝ)]
  exact h

/-- L¹ transfer under uniform deletion. The first error stays on the
smaller slice and the second is the joint score-sign discrepancy. -/
theorem deletion_test_l1_le {l L k : ℕ} (hk : k ≤ l) (hL : l ≤ L)
    (g U : Test l) (V : Test L) :
    expectation (slice L k) (fun Y => |deletionTest k g Y-V Y|) ≤
      expectation (slice l k) (fun X => |g X-U X|) +
      expectation (jointRows l L k) (fun z => |U z.1-V (embeddedRow z)|) := by
  let T (Y : Row L) := (slice L l).filter (fun I => Y ⊆ I)
  let D := ((L-k).choose (l-k):ℝ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.choose_pos (by omega : l-k ≤ L-k)
  have hT (Y : Row L) (hY : Y ∈ slice L k) : (T Y).card = (L-k).choose (l-k) := by
    unfold T slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ Y) (mem_slice.mp hY ▸ hk),
      card_univ,Fintype.card_fin,mem_slice.mp hY]
  let H (Y : Row L) := (∑ I ∈ T Y,
    if hI : I.card = l then |U (compression I hI Y)-V Y| else 0)/D
  have hpoint (Y : Row L) (hY : Y ∈ slice L k) :
      |deletionTest k g Y-V Y| ≤ deletionTest k (fun X => |g X-U X|) Y + H Y := by
    have hEq : (∑ _ ∈ T Y, V Y)/D = V Y := by
      rw [sum_const,nsmul_eq_mul,hT Y hY]
      exact mul_div_cancel_left₀ _ hD.ne'
    conv_lhs => rw [← hEq, deletionTest]
    change |(∑ I ∈ T Y, _) / D - (∑ _ ∈ T Y, V Y)/D| ≤ _ + H Y
    rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hD]
    unfold deletionTest H
    rw [← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ hD.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro I hI
    have hi := mem_slice.mp (mem_filter.mp hI).1
    simp only [dite_eq_left hi]
    exact abs_sub_le _ (U (compression I hi Y)) _
  have hAvg : expectation (slice L k) H =
      expectation (jointRows l L k) (fun z => |U z.1-V (embeddedRow z)|) := by
    rw [embedding_joint_reverse_mean hk hL (fun X Y => |U X-V Y|)]
    unfold expectation H
    rw [← sum_div,div_div,mul_comm D,show (slice L k).card = L.choose k by
      rw [slice,card_powersetCard,card_univ,Fintype.card_fin]]
  have hDmean := deletion_test_mean hk hL (fun X => |g X-U X|)
  rw [← hDmean,← hAvg]
  unfold expectation
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum hpoint) (by positivity)

/-- Finite diffuse transfer under uniform deletion, complementary to the
forward insertion estimate. -/
theorem deletion_halfspace_transfer {l L k : ℕ} (hk₀ : 0 < k) (hk : k < l) (hL : l ≤ L)
    (g : Test l) (w : ℕ → ℝ) (hw : Monotone w) (h₀ : ∑ j ∈ range (l*L), w j = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    let u := sourceMeshMean (l := l) (M := L) w
    let v := targetMeshMean (l := l) (M := L) w
    expectation (slice L k) (fun X => |deletionTest k g X-halfspaceScore v X|) ≤
      expectation (slice l k) (fun X => |g X-halfspaceScore u X|) +
      expectation (slice l k) (fun X => if |score u X| ≤ δ then 1 else 0) +
      (14*(k:ℝ)*((L-l:ℕ):ℝ)/l*((∑ j ∈ range (l*L), w j^2)/((l*L:ℕ):ℝ)))/δ^2 := by
  intro u v
  have h₁ := deletion_test_l1_le hk.le hL g (halfspaceScore u) (halfspaceScore v)
  have h₂ := halfspace_l1_transfer (jointRows l L k)
    (fun z => score u z.1) (fun z => score v (embeddedRow z)) δ hδ
  change expectation (jointRows l L k) (fun z => |halfspaceScore u z.1-halfspaceScore v (embeddedRow z)|) ≤
    _ at h₂
  have hp (F : Test l) : expectation (jointRows l L k) (fun z => F z.1) = expectation (slice l k) F := by
    unfold expectation jointRows
    rw [sum_product]
    simp only [sum_const,nsmul_eq_mul,← mul_sum,card_product,Nat.cast_mul]
    have hCard : (0:ℝ) < (slice L l).attach.card := by
      rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hL
    field_simp
  rw [hp (fun X => if |score u X| ≤ δ then 1 else 0)] at h₂
  have h₃ := embedding_joint_score_error hk₀ hk hL w hw h₀
  dsimp only at h₃
  have h₄ := div_le_div_of_nonneg_right h₃ (sq_nonneg δ)
  linarith only [h₁,h₂,h₄]


end Window.Location
