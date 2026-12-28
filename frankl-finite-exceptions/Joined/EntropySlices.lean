module

public import Joined.EntropyEvent
public import Joined.EntropyProducts

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

noncomputable def restrictLawPair {m n k l b c : ℕ} (p : RowPair m n → ℝ)
    (Y : RowPair m n) : ℝ :=
  ∑ X ∈ productSlice m n k l, if Y.1 ⊆ X.1 ∧ Y.2 ⊆ X.2 then
    p X / ((k.choose b : ℝ) * l.choose c) else 0

noncomputable def complementLawPair {m n k l b c : ℕ} (p : RowPair m n → ℝ)
    (Y : RowPair m n) : ℝ :=
  ∑ X ∈ productSlice m n k l, if PartDisjoint X Y then
    p X / (((m-k).choose b : ℝ) * (n-l).choose c) else 0

def Stmt_2_14 : Prop :=
  (∀ n k b : ℕ, b ≤ k → k ≤ n → ∀ p : Row n → ℝ, IsFiniteLaw (slice n k) p →
    cost (slice n b) (restrictLaw (k := k) (b := b) p) ≤
      (b : ℝ) / k * cost (slice n k) p) ∧
  (∀ n k l : ℕ, k + l ≤ n → ∀ p : Row n → ℝ, IsFiniteLaw (slice n k) p →
    cost (slice n l) (complementLaw (k := k) (l := l) p) ≤
      (l : ℝ) / (n-k : ℕ) * cost (slice n k) p) ∧
  (∀ n k b : ℕ, 0 < b → b ≤ k → k ≤ n →
    ∀ (E B : Family n), E ⊆ slice n k → E.Nonempty → B ⊆ slice n b →
      ∀ κ : ℝ, 0 < κ →
      let μ := fun X : Row n => if X ∈ E then (E.card : ℝ)⁻¹ else 0
      κ ≤ ∑ Y ∈ B, restrictLaw (k := k) (b := b) μ Y →
      density (slice n k) (· ∈ E) ≤
        ((2 : ℝ) ^ κ⁻¹ * density (slice n b) (· ∈ B)) ^ (κ * k / b)) ∧
  (∀ m n k l b c : ℕ, b ≤ k → k ≤ m → c ≤ l → l ≤ n →
    ∀ p : RowPair m n → ℝ, IsFiniteLaw (productSlice m n k l) p →
      cost (productSlice m n b c) (restrictLawPair (k := k) (l := l) (b := b) (c := c) p) ≤
        max ((b : ℝ) / k) ((c : ℝ) / l) * cost (productSlice m n k l) p) ∧
  (∀ m n k l b c : ℕ, k + b ≤ m → l + c ≤ n →
    ∀ p : RowPair m n → ℝ, IsFiniteLaw (productSlice m n k l) p →
      cost (productSlice m n b c) (complementLawPair (k := k) (l := l) (b := b) (c := c) p) ≤
        max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) * cost (productSlice m n k l) p)

end Window

namespace WindowCompare

open Window

private noncomputable def restrictKernel {n : ℕ} (k b : ℕ) (X Y : Row n) : ℝ :=
  if Y ⊆ X then (k.choose b : ℝ)⁻¹ else 0

private noncomputable def complementKernel {n : ℕ} (k b : ℕ) (X Y : Row n) : ℝ :=
  if Disjoint X Y then ((n-k).choose b : ℝ)⁻¹ else 0

private theorem disjoint_iff_subset_complement {n : ℕ} (X Y : Row n) :
    Disjoint X Y ↔ Y ⊆ Xᶜ := by
  rw [disjoint_left]
  exact ⟨fun h x hx => mem_compl.mpr (fun hX => h hX hx),
    fun h x hx hy => (mem_compl.mp (h hy)) hx⟩

private theorem restrict_kernel_stochastic {n k b : ℕ} (hb : b ≤ k) :
    IsStochastic (slice n k) (slice n b) (restrictKernel k b) := by
  classical
  intro X hX
  refine ⟨fun Y _ => by unfold restrictKernel; split_ifs <;> positivity, ?_⟩
  unfold restrictKernel
  rw [← sum_filter]
  have hset : (slice n b).filter (fun Y => Y ⊆ X) = X.powersetCard b := by
    ext Y
    simp [slice, mem_powersetCard, and_comm]
  rw [hset, sum_const, card_powersetCard, (mem_powersetCard.mp hX).2, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos hb).ne')

private theorem complement_kernel_stochastic {n k b : ℕ} (h : k + b ≤ n) :
    IsStochastic (slice n k) (slice n b) (complementKernel k b) := by
  intro X hX
  have hXX : Xᶜ ∈ slice n (n-k) := by
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hX).2]
  have he : complementKernel k b X = restrictKernel (n-k) b Xᶜ := by
    funext Y
    simp only [complementKernel, restrictKernel, disjoint_iff_subset_complement]
  rw [he]
  exact restrict_kernel_stochastic (by omega : b ≤ n-k) _ hXX

private theorem restrict_kernel_push {n k b : ℕ} (p : Row n → ℝ) :
    pushLaw (slice n k) (restrictKernel k b) p = restrictLaw (k := k) (b := b) p := by
  funext Y
  simp only [pushLaw, restrictKernel, restrictLaw, mul_ite, mul_zero, div_eq_mul_inv]

private theorem complement_kernel_push {n k b : ℕ} (p : Row n → ℝ) :
    pushLaw (slice n k) (complementKernel k b) p = complementLaw (k := k) (l := b) p := by
  funext Y
  simp only [pushLaw, complementKernel, complementLaw, mul_ite, mul_zero, div_eq_mul_inv]

private theorem restrict_kernel_pair {m n k l b c : ℕ} (p : RowPair m n → ℝ) :
    secondCoordinatePush (slice n l) (restrictKernel l c)
      (firstCoordinatePush (slice m k) (restrictKernel k b) p) =
        restrictLawPair (k := k) (l := l) (b := b) (c := c) p := by
  funext Y
  rw [restrictLawPair, productSlice, sum_product]
  simp only [secondCoordinatePush, firstCoordinatePush, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : Y.1 ⊆ x <;> by_cases hy : Y.2 ⊆ y <;>
    simp [restrictKernel, hx, hy, div_eq_mul_inv, mul_assoc, mul_comm] <;> ring

private theorem complement_kernel_pair {m n k l b c : ℕ} (p : RowPair m n → ℝ) :
    secondCoordinatePush (slice n l) (complementKernel l c)
      (firstCoordinatePush (slice m k) (complementKernel k b) p) =
        complementLawPair (k := k) (l := l) (b := b) (c := c) p := by
  funext Y
  rw [complementLawPair, productSlice, sum_product]
  simp only [secondCoordinatePush, firstCoordinatePush, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : Disjoint x Y.1 <;> by_cases hy : Disjoint y Y.2 <;>
    simp [PartDisjoint, complementKernel, hx, hy, div_eq_mul_inv, mul_assoc, mul_comm] <;> ring

theorem entropy_sampling_restrict_pair (m n k l b c : ℕ)
    (hb : b ≤ k) (hk : k ≤ m) (hc : c ≤ l) (hl : l ≤ n)
    (p : RowPair m n → ℝ) (hp : IsFiniteLaw (productSlice m n k l) p) :
    cost (productSlice m n b c) (restrictLawPair (k := k) (l := l) (b := b) (c := c) p) ≤
      max ((b : ℝ) / k) ((c : ℝ) / l) * cost (productSlice m n k l) p := by
  have hs {j M : ℕ} (h : j ≤ M) : (slice M j).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using h)
  have hh := entropy_tensor_contraction (hs hk) (hs hl) (hs (hb.trans hk)) (hs (hc.trans hl))
    (restrict_kernel_stochastic hb) (restrict_kernel_stochastic hc)
    ((b : ℝ) / k) ((c : ℝ) / l) (by positivity)
    (fun r hr => by rw [restrict_kernel_push]; exact entropy_sampling_restrict m k b hb hk r hr)
    (fun r hr => by rw [restrict_kernel_push]; exact entropy_sampling_restrict n l c hc hl r hr)
    p hp
  rw [restrict_kernel_pair] at hh
  exact hh

theorem entropy_sampling_complement_pair (m n k l b c : ℕ)
    (hb : k + b ≤ m) (hc : l + c ≤ n)
    (p : RowPair m n → ℝ) (hp : IsFiniteLaw (productSlice m n k l) p) :
    cost (productSlice m n b c) (complementLawPair (k := k) (l := l) (b := b) (c := c) p) ≤
      max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) * cost (productSlice m n k l) p := by
  have hs {j M : ℕ} (h : j ≤ M) : (slice M j).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using h)
  have hh := entropy_tensor_contraction
    (hs (show k ≤ m by omega)) (hs (show l ≤ n by omega))
    (hs (show b ≤ m by omega)) (hs (show c ≤ n by omega))
    (complement_kernel_stochastic hb) (complement_kernel_stochastic hc)
    ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) (by positivity)
    (fun r hr => by rw [complement_kernel_push]; exact entropy_sampling_complement m k b hb r hr)
    (fun r hr => by rw [complement_kernel_push]; exact entropy_sampling_complement n l c hc r hr)
    p hp
  rw [complement_kernel_pair] at hh
  exact hh

theorem entropy_sampling : Window.Stmt_2_14 :=
  ⟨entropy_sampling_restrict, entropy_sampling_complement, entropy_sampling_event,
    entropy_sampling_restrict_pair, entropy_sampling_complement_pair⟩

def EntropySamplingStatement : Prop :=
  (∀ n k b : ℕ, b ≤ k → k ≤ n → ∀ p : Row n → ℝ, IsFiniteLaw (slice n k) p →
    cost (slice n b) (restrictLaw (k := k) (b := b) p) ≤
      (b : ℝ) / k * cost (slice n k) p) ∧
  (∀ n k l : ℕ, k + l ≤ n → ∀ p : Row n → ℝ, IsFiniteLaw (slice n k) p →
    cost (slice n l) (complementLaw (k := k) (l := l) p) ≤
      (l : ℝ) / (n-k : ℕ) * cost (slice n k) p) ∧
  (∀ n k b : ℕ, 0 < b → b ≤ k → k ≤ n →
    ∀ (E B : Family n), E ⊆ slice n k → E.Nonempty → B ⊆ slice n b →
      ∀ κ : ℝ, 0 < κ →
      let μ := fun X : Row n => if X ∈ E then (E.card : ℝ)⁻¹ else 0
      κ ≤ ∑ Y ∈ B, restrictLaw (k := k) (b := b) μ Y →
      density (slice n k) (· ∈ E) ≤
        (((1 : ℝ) + 1) ^ κ⁻¹ * density (slice n b) (· ∈ B)) ^ (κ * k / b)) ∧
  (∀ m n k l b c : ℕ, b ≤ k → k ≤ m → c ≤ l → l ≤ n →
    ∀ p : RowPair m n → ℝ, IsFiniteLaw (productSlice m n k l) p →
      cost (productSlice m n b c) (restrictLawPair (k := k) (l := l) (b := b) (c := c) p) ≤
        max ((b : ℝ) / k) ((c : ℝ) / l) * cost (productSlice m n k l) p) ∧
  (∀ m n k l b c : ℕ, k + b ≤ m → l + c ≤ n →
    ∀ p : RowPair m n → ℝ, IsFiniteLaw (productSlice m n k l) p →
      cost (productSlice m n b c) (complementLawPair (k := k) (l := l) (b := b) (c := c) p) ≤
        max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) * cost (productSlice m n k l) p)

theorem entropy_sampling_comparison : EntropySamplingStatement := by
  simpa only [EntropySamplingStatement, Window.Stmt_2_14, one_add_one_eq_two] using entropy_sampling

end WindowCompare
