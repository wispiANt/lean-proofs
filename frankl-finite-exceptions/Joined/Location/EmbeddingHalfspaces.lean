module

public import Joined.Location.EmbeddingTransfer
public import Joined.Location.StepMesh

@[expose] public section

namespace Window.Location

open Finset LastTools Filter
open scoped Topology

def jointRows (l L k : ℕ) := (slice l k) ×ˢ (slice L l).attach

def embeddedRow {l L : ℕ} (z : Row l × ↥(slice L l)) : Row L :=
  z.1.map (z.2.val.orderEmbOfFin (mem_slice.mp z.2.property)).toEmbedding

theorem embedding_joint_mean {l L k : ℕ} (hk : k ≤ l) (hL : l ≤ L) (f : Test L) :
    expectation (jointRows l L k) (fun z => f (embeddedRow z)) =
      expectation (slice L k) f := by
  rw [← insertion_test_mean hk hL f]
  unfold expectation jointRows insertionTest
  rw [card_product,Nat.cast_mul,card_attach,show (slice L l).card = L.choose l by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin],sum_product]
  simp only [← sum_div,div_div,mul_comm (L.choose l : ℝ),embeddedRow]

theorem embedding_joint_score_error {l L k : ℕ} (hk₀ : 0 < k) (hk : k < l) (hL : l ≤ L)
    (w : ℕ → ℝ) (hw : Monotone w) (h₀ : ∑ j ∈ range (l*L), w j = 0) :
    let u := sourceMeshMean (l := l) (M := L) w
    let v := targetMeshMean (l := l) (M := L) w
    expectation (jointRows l L k) (fun z => (score u z.1-score v (embeddedRow z))^2) ≤
      14*(k:ℝ)*((L-l:ℕ):ℝ)/l*((∑ j ∈ range (l*L), w j^2)/((l*L:ℕ):ℝ)) := by
  intro u v
  have h := embedding_score_squared_error hk₀ hk hL w hw h₀
  dsimp only at h
  convert h using 1
  unfold expectation jointRows
  rw [card_product,Nat.cast_mul,card_attach,show (slice L l).card = L.choose l by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin],sum_product,sum_comm]
  simp only [← sum_div,div_div,smean_eq,card_univ,Fintype.card_fin,score,embeddedRow,slice,card_powersetCard]
  rfl

noncomputable def halfspaceScore {n : ℕ} (v : Fin n → ℝ) : Test n :=
  fun X => if 0 ≤ score v X then 1 else 0

/-- Finite diffuse transfer for uniform insertions. The target score can
be the average of the original step function on the shorter mesh. -/
theorem insertion_halfspace_transfer {l L k : ℕ} (hk₀ : 0 < k) (hk : k < l) (hL : l ≤ L)
    (g : Test L) (w : ℕ → ℝ) (hw : Monotone w) (h₀ : ∑ j ∈ range (l*L), w j = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    let u := sourceMeshMean (l := l) (M := L) w
    let v := targetMeshMean (l := l) (M := L) w
    expectation (slice l k) (fun X => |insertionTest g X-halfspaceScore u X|) ≤
      expectation (slice L k) (fun X => |g X-halfspaceScore v X|) +
      expectation (slice L k) (fun X => if |score v X| ≤ δ then 1 else 0) +
      (14*(k:ℝ)*((L-l:ℕ):ℝ)/l*((∑ j ∈ range (l*L), w j^2)/((l*L:ℕ):ℝ)))/δ^2 := by
  intro u v
  have h₁ := insertion_test_l1_le hk.le hL g (halfspaceScore v) (halfspaceScore u)
  have h₂ := halfspace_l1_transfer (jointRows l L k)
    (fun z => score v (embeddedRow z)) (fun z => score u z.1) δ hδ
  change expectation (jointRows l L k) (fun z => |halfspaceScore v (embeddedRow z)-halfspaceScore u z.1|) ≤
    _ at h₂
  rw [embedding_joint_mean hk.le hL (fun X => if |score v X| ≤ δ then 1 else 0)] at h₂
  have h₃ := embedding_joint_score_error hk₀ hk hL w hw h₀
  dsimp only at h₃
  have hs (z : Row l × ↥(slice L l)) : (score v (embeddedRow z)-score u z.1)^2 =
      (score u z.1-score v (embeddedRow z))^2 := by ring
  simp_rw [hs] at h₂
  have h₄ := div_le_div_of_nonneg_right h₃ (sq_nonneg δ)
  have he : expectation ((slice l k) ×ˢ (slice L l).attach) (fun p =>
      |halfspaceScore v (p.1.map (p.2.val.orderEmbOfFin (mem_slice.mp p.2.property)).toEmbedding)-
        halfspaceScore u p.1|) =
      expectation (jointRows l L k) (fun z => |halfspaceScore v (embeddedRow z)-halfspaceScore u z.1|) :=
    rfl
  rw [he] at h₁
  linarith only [h₁,h₂,h₄]

end Window.Location
