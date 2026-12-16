module

public import OrdinaryDiversity.Disjoint
public import OrdinaryDiversity.Majorant

@[expose] public section

noncomputable section
open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k j : ℕ} {f : ℕ → Vec α k} {v : Vec α k}

theorem Level.orthogonal {i : ℕ} {w : Vec α k} (hv : Level j v) (hw : Level i w)
    (h : j ≠ i) : v ⬝ᵥ w = 0 := by
  rcases lt_or_gt_of_ne h with e | e
  · rw [dotProduct_comm]; exact hw.2 _ e _ hv.1
  exact hv.2 _ e _ hw.1

theorem dot_level (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hj : j ≤ k) : v ⬝ᵥ f j = f j ⬝ᵥ f j := by
  rw [← hs,sum_dotProduct]
  exact sum_eq_single_of_mem j (mem_range.mpr (by omega)) fun i hi g =>
    (hf i (Nat.le_of_lt_succ (mem_range.mp hi))).orthogonal (hf j hj) g

def weight (f : ℕ → Vec α k) (i : ℕ) : ℝ :=
  (f i ⬝ᵥ f i) / (Fintype.card α).choose k

omit [DecidableEq α] in
theorem weight_nonneg (f : ℕ → Vec α k) (i : ℕ) : 0 ≤ weight f i :=
  div_nonneg (sum_nonneg (fun _ _ => mul_self_nonneg _)) (by positivity)

theorem weights_sum (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v) :
    ∑ i ∈ range (k+1), weight f i = (v ⬝ᵥ v) / (Fintype.card α).choose k := by
  have e : v ⬝ᵥ v = ∑ i ∈ range (k+1), f i ⬝ᵥ f i := by
    calc
      _ = v ⬝ᵥ ∑ i ∈ range (k+1), f i := by rw [hs]
      _ = _ := by rw [dotProduct_sum]; exact sum_congr rfl fun i hi =>
                    dot_level hf hs (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [e]
  simp only [weight,div_eq_mul_inv,sum_mul]

theorem weights_form (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    :
    ∑ j ∈ range (k+1), ((-1:ℝ)^j * (Fintype.card α-k-j).choose (k-j)) * weight f j =
      (v ⬝ᵥ (disj α k *ᵥ v)) / (Fintype.card α).choose k := by
  have e : v ⬝ᵥ (disj α k *ᵥ v) =
      ∑ j ∈ range (k+1), ((-1:ℝ)^j * (Fintype.card α-k-j).choose (k-j)) * (f j ⬝ᵥ f j) := by
    calc
      _ = v ⬝ᵥ (disj α k *ᵥ ∑ j ∈ range (k+1), f j) := by rw [hs]
      _ = _ := by
        rw [mulVec_sum,dotProduct_sum]
        apply sum_congr rfl
        intro j hj
        have g := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [(hf j g).eigen g,dotProduct_smul,dot_level hf hs g,smul_eq_mul]
  rw [e]
  simp only [weight,div_eq_mul_inv,sum_mul,mul_assoc]

theorem zero_level (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hk : k ≤ Fintype.card α) :
    f 0 = ((∑ A, v A) / ((Fintype.card α).choose k : ℝ)) • (1 : Vec α k) := by
  have span : space α k 0 = Submodule.span ℝ {(1 : Vec α k)} := by
    unfold space
    congr 1
    ext w
    constructor
    · rintro ⟨T,rfl⟩
      have ht : T.val = ∅ := card_eq_zero.mp T.property
      simp [ht]
    · rintro rfl
      exact ⟨⟨∅,rfl⟩,containsVec_empty k⟩
  have one : (1 : Vec α k) ∈ space α k 0 := by rw [span]; exact Submodule.subset_span rfl
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (span ▸ (hf 0 (by omega)).1 :
    f 0 ∈ Submodule.span ℝ {(1 : Vec α k)})
  have e : ∑ A, v A = c * ((Fintype.card α).choose k : ℝ) := by
    calc
      _ = v ⬝ᵥ (1 : Vec α k) := by simp [dotProduct]
      _ = f 0 ⬝ᵥ (1 : Vec α k) := by
        rw [← hs,sum_dotProduct]
        exact sum_eq_single_of_mem 0 (by simp) fun i hi ne =>
          (hf i (Nat.le_of_lt_succ (mem_range.mp hi))).2 0 (Nat.pos_of_ne_zero ne) _ one
      _ = _ := by
        rw [← hc,smul_dotProduct]
        simp only [dotProduct,Pi.one_apply,mul_one,sum_const,card_univ,nsmul_eq_mul,
          mul_one,smul_eq_mul,Rank,Set.powersetCard.fintypeCard]
  have hp : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [e,mul_div_cancel_right₀ _ hp.ne',hc]

theorem weight_zero (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hk : k ≤ Fintype.card α) :
    weight f 0 = ((∑ A, v A) / ((Fintype.card α).choose k : ℝ))^2 := by
  unfold weight
  rw [← dot_level hf hs (Nat.zero_le k),zero_level hf hs hk,dotProduct_smul]
  simp only [dotProduct,Pi.one_apply,mul_one,smul_eq_mul]
  ring

theorem disjoint_sum (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hd : ∀ A B : Rank α k, Disjoint A.val B.val → v A * v B = 0) :
    ∑ j ∈ range (k+1), ((-1 : ℝ)^j * ratio (Fintype.card α) k j) * weight f j = 0 := by

  have e : v ⬝ᵥ (disj α k *ᵥ v) = 0 := by
    unfold dotProduct
    apply sum_eq_zero
    intro A _
    rw [mulVec,dotProduct,mul_sum]
    apply sum_eq_zero
    intro B _
    simp only [disj,of_apply]
    split
    · next h =>
        rw [one_mul]
        apply hd
        exact h.symm
    simp
  have g := weights_form hf hs
  rw [e,zero_div] at g
  rw [← zero_div ((Fintype.card α-k).choose k : ℝ),← g,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  unfold ratio
  ring

end FranklWang.Slice
