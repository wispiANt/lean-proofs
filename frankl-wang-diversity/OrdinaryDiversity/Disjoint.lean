module

public import OrdinaryDiversity.Spectrum

@[expose] public section

noncomputable section
open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k j : ℕ} {v : Vec α k}

def disj (α : Type) [DecidableEq α] (k : ℕ) : Matrix (Rank α k) (Rank α k) ℝ :=
  Matrix.of fun A B => if Disjoint B.val A.val then 1 else 0

def avoidVec (T : Finset α) (t : ℕ) : Vec α t :=
  fun A => if A.val ⊆ Tᶜ then 1 else 0

theorem avoidance (T : Finset α) :
    avoidVec T k = ∑ U ∈ T.powerset, (-1 : ℝ)^#U • U.containsVec k := by
  ext A
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,containsVec_apply,mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  have e : T.powerset.filter (fun U => U ⊆ A.val) = (A.val ∩ T).powerset := by
    ext; simp [subset_inter_iff,and_comm]
  rw [e]
  have z : ∑ U ∈ (A.val ∩ T).powerset, (-1 : ℝ)^#U =
      if A.val ∩ T = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := A.val ∩ T))
  rw [z]
  simp [avoidVec,subset_compl_iff_disjoint_right,disjoint_iff_inter_eq_empty]

theorem avoid_dot (T : Finset α)
    (h : ∀ l < #T, ∀ w ∈ space α k l, v ⬝ᵥ w = 0) :
    v ⬝ᵥ avoidVec T k = (-1 : ℝ)^#T * (v ⬝ᵥ T.containsVec k) := by
  rw [avoidance,dotProduct_sum,sum_eq_single_of_mem T (by simp),dotProduct_smul,smul_eq_mul]
  intro U hu ne
  have lt : #U < #T := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,ne⟩)
  rw [dotProduct_smul,h #U lt _ (Submodule.subset_span ⟨⟨U,rfl⟩,rfl⟩),smul_zero]

theorem disj_contains (T : Finset α) (ht : #T ≤ k) :
    disj α k *ᵥ T.containsVec k =
      ((Fintype.card α-k-#T).choose (k-#T) : ℝ) • avoidVec T k := by
  ext A
  have e : (disj α k *ᵥ T.containsVec k) A =
      (#{B : Rank α k | B.val ⊆ A.valᶜ ∧ T ⊆ B.val} : ℝ) := by
    rw [mulVec,dotProduct,← sum_boole]
    apply sum_congr rfl
    intro B _
    simp only [disj,of_apply,containsVec_apply,subset_compl_iff_disjoint_right]
    split_ifs <;> simp_all
  rw [e,Set.powersetCard.card_filter_val _ (fun B => B ⊆ A.valᶜ ∧ T ⊆ B)]
  have eq : (univ.powersetCard k).filter (fun B => B ⊆ A.valᶜ ∧ T ⊆ B) =
      (A.valᶜ.powersetCard k).filter (fun B => #(B ∩ T) = #T) := by
    have iff (B : Finset α) : #(B ∩ T) = #T ↔ T ⊆ B := by
      constructor
      · intro h
        exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h.ge)
      intro h; rw [inter_eq_right.mpr h]
    ext; simp [iff]; tauto
  rw [eq,card_filter_powersetCard_card_inter _ _ ht,Pi.smul_apply,smul_eq_mul,avoidVec]
  split
  · next h =>
    have sub : T ⊆ A.valᶜ := subset_compl_iff_disjoint_right.mpr
      (subset_compl_iff_disjoint_right.mp h).symm
    rw [inter_eq_right.mpr sub,Nat.choose_self,one_mul,card_sdiff_of_subset sub,
      card_compl,A.property,mul_one]
  next h =>
    have lt : #(A.valᶜ ∩ T) < #T := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,fun e => h ?_⟩
      exact subset_compl_iff_disjoint_right.mpr
        (subset_compl_iff_disjoint_right.mp (inter_eq_right.mp e)).symm
    rw [Nat.choose_eq_zero_of_lt lt,zero_mul,Nat.cast_zero,mul_zero]

theorem Level.eigen (h : Level j v) (hj : j ≤ k) :
    disj α k *ᵥ v = ((-1:ℝ)^j * (Fintype.card α-k-j).choose (k-j)) • v := by
  let D := disj α k
  let r : ℝ := (-1:ℝ)^j * (Fintype.card α-k-j).choose (k-j)
  have mem : D *ᵥ v ∈ space α k j := by
    have hv := h.1
    clear h
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T,rfl⟩ := hx
      rw [show D = disj α k from rfl,disj_contains _ (by rw [T.property]; exact hj),avoidance]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro U hu
      have le : #U ≤ j := (card_le_card (mem_powerset.mp hu)).trans T.property.le
      exact Submodule.smul_mem _ _ (span_range_containsVec_mono le hj (Submodule.subset_span
        ⟨⟨U,rfl⟩,rfl⟩))
    | zero => simp
    | add x y _ _ a b => rw [mulVec_add]; exact Submodule.add_mem _ a b
    | smul c x _ a => rw [mulVec_smul]; exact Submodule.smul_mem _ _ a
  have sym : Dᵀ = D := by ext; simp [D,disj,disjoint_comm]
  have test : ∀ w ∈ space α k j, (D *ᵥ v - r • v) ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T,rfl⟩ := hx
      rw [sub_dotProduct,smul_dotProduct,← vecMul_transpose,← dotProduct_mulVec,sym]
      change v ⬝ᵥ (disj α k *ᵥ T.val.containsVec k) - r • (v ⬝ᵥ T.val.containsVec k) = 0
      rw [disj_contains _ (by rw [T.property]; exact hj),dotProduct_smul,
        avoid_dot _ (by rw [T.property]; exact h.2),T.property,smul_eq_mul,smul_eq_mul]
      unfold r; ring
    | zero => simp
    | add x y _ _ a b => rw [dotProduct_add,a,b,zero_add]
    | smul c x _ a => rw [dotProduct_smul,a,smul_zero]
  let z := D *ᵥ v - r • v
  have zero : z ⬝ᵥ z = 0 := test _ ((space α k j).sub_mem mem ((space α k j).smul_mem r h.1))
  apply sub_eq_zero.mp
  change z = 0
  ext A
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun X _ => mul_self_nonneg (z X))).mp
    zero A (mem_univ A))

end FranklWang.Slice
