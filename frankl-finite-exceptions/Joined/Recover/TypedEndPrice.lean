module

public import Joined.Recover.BoundedWidthMarks
public import Joined.Recover.EndCountPartition

@[expose] public section

open Finset

namespace Window.Recover

def typedEndPrefix {B : ℕ} (τ : EndType B) (side : Bool) (j : ℕ) : ℕ :=
  τ.elim 0 fun z => ∑ c : Fin (B^2), if c.val < j then (z (side,c)).val else 0

noncomputable def typedEndLeft (a : Parameters) {B : ℕ} (H : ℝ) (τ : EndType B) (j : ℕ) : ℝ :=
  τ.elim 0 fun _ =>
    a.lam+(typedEndPrefix τ false j : ℝ)-(endCut a.r B j : ℝ)/a.r-(if j=B^2 then H else 0)

noncomputable def typedEndRight (a : Parameters) {B : ℕ} (H : ℝ) (τ : EndType B) (j : ℕ) : ℝ :=
  τ.elim 0 fun _ =>
    a.lam-(typedEndPrefix τ true j : ℝ)+(endCut a.r B j : ℝ)/a.r-(if j=B^2 then H else 0)

theorem typedEndLeft_eq (a : Parameters) {B : ℕ} (H : ℝ) {j : ℕ} (hj : j ≤ B^2)
    {X : Row a.n} {z : EndCell B → Fin (4*B+1)} (hτ : rowEndType a.r B X = some z) :
    typedEndLeft a H (some z) j = leftEndScore a X B H j := by
  have he := encoded_endPrefixCount false X hj hτ
  rw [endPrefixCount_left] at he
  simp only [typedEndLeft,Option.elim_some,typedEndPrefix,leftEndScore,← he]

theorem typedEndRight_eq (a : Parameters) {B : ℕ} (H : ℝ) {j : ℕ} (hj : j ≤ B^2)
    {X : Row a.n} {z : EndCell B → Fin (4*B+1)} (hτ : rowEndType a.r B X = some z)
    (hCut : endCut a.r B j ≤ a.n) :
    typedEndRight a H (some z) j = rightEndScore a X B H j := by
  have he := encoded_endPrefixCount true X hj hτ
  rw [endPrefixCount_right X hCut] at he
  have hC : Window.prefixCount (a.n-endCut a.r B j) X ≤ X.card := card_le_card inter_subset_left
  simp only [typedEndRight,Option.elim_some,typedEndPrefix,rightEndScore,← he,Nat.cast_sub hC]

theorem endCut_increment_sum (r B j : ℕ) :
    ∑ k ∈ range j, (endCut r B (k+1)-endCut r B k) = endCut r B j := by
  induction j with
  | zero => simp [endCut]
  | succ j ih =>
    rw [sum_range_succ,ih,Nat.add_sub_of_le (endCut_monotone r B (Nat.le_succ j))]

theorem endCut_centered_sum {r B j : ℕ} (z : Fin (B^2) → ℕ) (hj : j ≤ B^2) :
    (∑ k : Fin (B^2), if k.val < j then (z k : ℝ)-
      (endCut r B (k.val+1)-endCut r B k.val : ℕ)/(r : ℝ) else 0) =
      ((∑ k : Fin (B^2), if k.val < j then z k else 0) : ℝ)-(endCut r B j : ℝ)/r := by
  let f (k : ℕ) := if k < j then endCut r B (k+1)-endCut r B k else 0
  have hf : (∑ k : Fin (B^2), f k.val) = endCut r B j := by
    rw [Fin.sum_univ_eq_sum_range]
    have h : (range (B^2)).filter (· < j)=range j := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    dsimp [f]
    rw [← sum_filter,h,endCut_increment_sum]
  have hc : (∑ k : Fin (B^2), (f k.val : ℝ)/(r : ℝ)) = (endCut r B j : ℝ)/r := by
    rw [← sum_div,← Nat.cast_sum,hf]
  have he (k : Fin (B^2)) : (if k.val < j then (z k : ℝ)-
      (endCut r B (k.val+1)-endCut r B k.val : ℕ)/(r : ℝ) else 0) =
      ((if k.val < j then z k else 0 : ℕ) : ℝ)-(f k.val : ℝ)/(r : ℝ) := by
    dsimp [f]
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_sub_distrib,hc]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

/-- Rewrite the two grid prices as the signed centered cell-count score.
The only remaining terms are the common shift and terminal buffer. -/
theorem typedEndPrice_sum (a : Parameters) {B : ℕ} (H : ℝ)
    (pl pr : Fin (B^2+1) → ℝ) (hProb : (∑ j, pl j)+(∑ j, pr j)=1)
    (z : EndCell B → Fin (4*B+1)) :
    let marks (c : EndCell B) := if c.1 then -endMark Fin.val pr c.2.val else endMark Fin.val pl c.2.val
    (∑ j, pl j*typedEndLeft a H (some z) j.val)+
      (∑ j, pr j*typedEndRight a H (some z) j.val) =
    a.lam+(∑ c : EndCell B, marks c*((z c).val -
      (endCut a.r B (c.2.val+1)-endCut a.r B c.2.val : ℕ)/(a.r : ℝ))) -
      H*(pl (Fin.last (B^2))+pr (Fin.last (B^2))) := by
  have hj (j : Fin (B^2+1)) : j.val ≤ B^2 := by omega
  let f (side : Bool) (k : Fin (B^2)) := ((z (side,k)).val : ℝ)-
    (endCut a.r B (k.val+1)-endCut a.r B k.val : ℕ)/(a.r : ℝ)
  let L (j : Fin (B^2+1)) := ∑ k : Fin (B^2), if k.val < j.val then f false k else 0
  let R (j : Fin (B^2+1)) := ∑ k : Fin (B^2), if k.val < j.val then f true k else 0
  have hl (j : Fin (B^2+1)) : typedEndLeft a H (some z) j =
      a.lam+L j-(if j.val=B^2 then H else 0) := by
    rw [typedEndLeft,Option.elim_some,typedEndPrefix]
    unfold L f
    rw [endCut_centered_sum _ (hj j)]
    simp only [Option.elim_some,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    ring
  have hr (j : Fin (B^2+1)) : typedEndRight a H (some z) j =
      a.lam-R j-(if j.val=B^2 then H else 0) := by
    rw [typedEndRight,Option.elim_some,typedEndPrefix]
    unfold R f
    rw [endCut_centered_sum _ (hj j)]
    simp only [Option.elim_some,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    ring
  have hTerm (p : Fin (B^2+1) → ℝ) :
      (∑ j, p j*(if j.val=B^2 then H else 0))=p (Fin.last (B^2))*H := by
    rw [Finset.sum_eq_single (Fin.last (B^2))]
    · simp
    · intro j _ hj
      have h : j.val ≠ B^2 := fun he => hj (Fin.ext he)
      simp [h]
    · simp
  let M (c : EndCell B) := if c.1 then -endMark Fin.val pr c.2.val else endMark Fin.val pl c.2.val
  have hMarks : (∑ c : EndCell B, M c*f c.1 c.2) =
      (∑ k : Fin (B^2), endMark Fin.val pl k.val*f false k)-
        (∑ k : Fin (B^2), endMark Fin.val pr k.val*f true k) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,M,if_true,Bool.false_eq_true,if_false,neg_mul,sum_neg_distrib]
    ring
  change _ = a.lam+(∑ c : EndCell B, M c*f c.1 c.2)-H*(pl (Fin.last (B^2))+pr (Fin.last (B^2)))
  rw [hMarks]
  simp_rw [hl,hr,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hTerm]
  rw [show (∑ j, pl j*L j) = ∑ k : Fin (B^2), endMark Fin.val pl k.val*f false k from
      endMark_sum_identity Fin.val pl (f false),
    show (∑ j, pr j*R j) = ∑ k : Fin (B^2), endMark Fin.val pr k.val*f true k from
      endMark_sum_identity Fin.val pr (f true)]
  change ((∑ j, pl j)*a.lam+(∑ k, endMark Fin.val pl k.val*f false k)-
      pl (Fin.last (B^2))*H)+((∑ j, pr j)*a.lam-(∑ k, endMark Fin.val pr k.val*f true k)-
      pr (Fin.last (B^2))*H) = _
  have h := congrArg (fun x => x*a.lam) hProb
  nlinarith only [h]

end Window.Recover
