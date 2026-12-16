module

public import OrdinaryDiversity.CrossRank
public import OrdinaryDiversity.IncGram
public import OrdinaryDiversity.ShadowStepPoints

@[expose] public section

noncomputable section
open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k t m : ℕ} {b : ℝ}
  {f : Vec α k} {g : Vec α t}

theorem avg_avoid (T : Finset α) (hkt : k ≤ t) (f : Vec α k) :
    avg t f ⬝ᵥ avoidVec T t =
    (t.choose k : ℝ)⁻¹ * ((Fintype.card α - #T - k).choose (t-k) * (f ⬝ᵥ avoidVec T k)) := by
  rw [avg,smul_dotProduct,smul_eq_mul,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
      inc_transpose_avoid T hkt,smul_dotProduct,smul_eq_mul,dotProduct_comm]

theorem avg_total (hkt : k ≤ t)
    (hb : (∑ A, f A) = b * (Fintype.card α).choose k) :
    (∑ B, avg t f B) = b * (Fintype.card α).choose t := by
  have h := avg_avoid (∅ : Finset α) hkt f
  simp only [avoidVec,dotProduct,compl_empty,subset_univ,ite_true,mul_one,hb,card_empty,
    tsub_zero] at h
  rw [h,inv_mul_eq_div,div_eq_iff (by exact_mod_cast (Nat.choose_pos hkt).ne')]
  have e : ((Fintype.card α).choose t : ℝ)*t.choose k =
      ((Fintype.card α).choose k : ℝ)*(Fintype.card α-k).choose (t-k) := by
    exact_mod_cast Nat.choose_mul hkt
  linarith only [congrArg (fun z : ℝ => b*z) e]

theorem moment_avg (hkt : k ≤ t) (ht : t ≤ Fintype.card α)
    (hf : ∀ A, f A = 0 ∨ f A = 1) (hg : ∀ B, g B = 0 ∨ g B = 1)
    (hfg : ∀ A B, A.val ⊆ B.val → f A ≤ g B)
    (hb : (∑ A, f A) = b * (Fintype.card α).choose k) :
    moment (avg t f) g = b := by
  have hp : 0 < ((Fintype.card α).choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  unfold moment
  rw [div_eq_iff hp.ne',← avg_total hkt hb]
  apply sum_congr rfl
  intro B _
  rcases hg B with h | h
  · have e : avg t f B = 0 := by
      rw [avg,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro A _
      simp only [inc,of_apply]
      split
      · next g => rcases hf A with hA | hA <;> linarith [hfg A B g]
      simp
    rw [e,zero_mul]
  rw [h,mul_one]

theorem avg_avoid_one (hkt : k ≤ t) (i : α) {d : ℝ}
    (h : f ⬝ᵥ avoidVec {i} k = d * (Fintype.card α-1).choose k) :
    avg t f ⬝ᵥ avoidVec {i} t = d * (Fintype.card α-1).choose t := by
  rw [avg_avoid _ hkt,card_singleton,h,inv_mul_eq_div,
    div_eq_iff (by exact_mod_cast (Nat.choose_pos hkt).ne')]
  have e : ((Fintype.card α-1).choose t : ℝ)*t.choose k =
      ((Fintype.card α-1).choose k : ℝ)*(Fintype.card α-1-k).choose (t-k) := by
    exact_mod_cast Nat.choose_mul hkt
  linarith only [congrArg (fun z : ℝ => d*z) e]

theorem avoid_one (i : α) (f : Vec α k) :
    f ⬝ᵥ avoidVec {i} k = (∑ A, f A) - f ⬝ᵥ point k i := by
  unfold dotProduct
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  have e : A.val ⊆ ({i} : Finset α)ᶜ ↔ i ∉ A.val := by
    simp [subset_iff]
  simp only [point,containsVec_apply,singleton_subset_iff,avoidVec,e]
  split_ifs <;> simp_all
