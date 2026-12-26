module

public import FranklWangUniform.Deletion
public import FranklWangUniform.ModelStep

@[expose] public section

namespace FranklWangUniform.Deletion
open Finset
noncomputable section

variable {n a t i : ℕ} {Q S : Finset (Fin n)} {v : Fin n}

def model (n a t i : ℕ) :=
  (threshold a (t+i) ((univ : Finset (Fin n)).filter fun x => x.val < t+2*i)).card

theorem model_eq (a : ℕ) (ha : a ≤ n) (hQ : Q.card = t+2*i) :
    (threshold a (t+i) Q).card = model n a t i := by
  have h : t+2*i ≤ n := by rw [← hQ]; simpa using card_le_univ Q
  apply Nat.mul_right_cancel (Nat.descFactorial_pos.mpr h)
  exact (threshold_count hQ ha).trans (threshold_count (initial_size n (t+2*i) h) ha).symm

def rule (k : ℕ) (D : Finset (Fin n)) := D.powerset.filter fun A => k ≤ A.card

theorem rule_count (a k : ℕ) (D : Finset (Fin n)) :
    count a D (rule k D) = (threshold a k D).card := by
  unfold count threshold
  congr 1
  ext A
  simp [rule]

theorem rule_inc (k : ℕ) (D : Finset (Fin n)) : IncreasingOn D (rule k D) := by
  intro A ha B hb hs
  exact mem_filter.mpr ⟨mem_powerset.mpr hb,(mem_filter.mp ha).2.trans (card_le_card hs)⟩

theorem rule_outcome (a u : ℕ) {w : Fin n} (hw : w ∈ Q) (hv : v ∉ Q)
    (hm : Q.card+1 = t+2*(i+1)) :
    count a Q (outcome t a Q (rule (t+(i+1)) (insert v Q)) v u w) =
      (threshold a (t+i) (Q.erase w)).card := by
  unfold count threshold
  congr 1
  ext A
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro _
  have hq : A ∩ Q ⊆ Q := inter_subset_right
  have hq' : A ∩ Q ⊆ insert v Q := hq.trans (subset_insert _ _)
  have hs : v ∉ A ∩ Q := fun h => hv (mem_inter.mp h).2
  have he : A ∩ Q.erase w = (A ∩ Q).erase w := by ext; simp; tauto
  rw [he]
  simp only [outcome,resolve,picks,mem_union,mem_inter,mem_filter,decide_eq_true_eq]
  simp only [Pivotal,rule,mem_filter,
    mem_powerset,hq,hq',Pivotal,insert_subset_insert v hq,card_insert_of_notMem hs,true_and,and_true]
  have hn (hc : (A ∩ Q).card = t+i) : ¬ DistinctPromotion n (Q.card+1) t a u (A ∩ Q).card := by
    unfold DistinctPromotion
    simp [show Q.card+1+t-2-(A ∩ Q).card = (A ∩ Q).card by omega]
  by_cases h : w ∈ A ∩ Q
  · rw [card_erase_of_mem h]
    grind
  · rw [erase_eq_of_notMem h]
    grind

theorem rule_loss (ha : a ≤ n) (ht : 1 ≤ t) (hv : v ∉ Q)
    (hm : Q.card+1 = t+2*(i+1)) :
    (∑ S ∈ Q.powerset, loss t a Q (rule (t+(i+1)) (insert v Q)) v S) =
      (↑(n-Q.card : ℕ) : ℤ) * Q.card * ((model n a t (i+1) : ℤ) - model n a t i) := by
  rw [total_loss (F := rule (t+(i+1)) (insert v Q)) _ _ hv (filter_subset _ _),rule_count,model_eq a ha
    (show (insert v Q).card = t+2*(i+1) by rw [card_insert_of_notMem hv,hm])]
  have h (u : ℕ) (w) (hw : w ∈ Q) :=
    (rule_outcome a u hw hv hm).trans (model_eq a ha
      (show (Q.erase w).card = t+2*i by rw [card_erase_of_mem hw]; omega))
  simp_rw [show ∀ u, (∑ w ∈ Q, ((model n a t (i+1) : ℤ) -
      count a Q (outcome t a Q (rule (t+(i+1)) (insert v Q)) v u w))) =
      ∑ _w ∈ Q, ((model n a t (i+1) : ℤ) - model n a t i) from
      fun u => sum_congr rfl (fun w hw => by rw [h u w hw])]
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,mul_assoc]

theorem cost_sign {d l : ℕ} (hn : n = d+l+t-1) (ha : a = l+t-1)
    (ht : 1 ≤ t) (hd : l ≤ d) (hm : Q.card+1 = t+2*(i+1))
    (hc : 0 < cost n Q.card a (t+i)) :
    i+1 < l ∧ (i+1)*(d-l+t-1) < (t-1)*l := by
  unfold cost at hc
  rw [← sub_mul] at hc
  have h := pos_of_mul_pos_left hc (by positivity)
  have e : Q.card-(t+i) = i+1 := by omega
  have hh : promotionCount a (t+i) (n-Q.card) * Q.card > (n-Q.card)*(i+1) := by
    rw [e] at h
    exact_mod_cast (show (↑(n-Q.card : ℕ) : ℤ) * ↑(i+1 : ℕ) <
      (↑(promotionCount a (t+i) (n-Q.card)) : ℤ) * Q.card by linarith)
  unfold promotionCount at hh
  have hl : i+1 < l := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le (by omega : a ≤ t+i),min_eq_right (by omega),zero_mul] at hh
    omega
  have bound := hh.trans_le (Nat.mul_le_mul_right Q.card (min_le_right (n-Q.card) (a-(t+i))))
  refine ⟨hl,?_⟩
  zify [show Q.card ≤ n by omega,show t+i ≤ a by omega,hd,ht,show 1 ≤ d-l+t by omega] at bound ⊢
  have e₁ : (Q.card : ℤ) = t+2*(i+1 : ℤ)-1 := by omega
  have e₂ : (a : ℤ) = l+t-1 := by omega
  have e₃ : (n : ℤ) = d+l+t-1 := by omega
  rw [e₁,e₂,e₃] at bound
  nlinarith only [bound]

theorem cost_nonneg {d l m : ℕ} (hn : n = d+l+t-1) (ha : a = l+t-1)
    (ht : 1 ≤ t) (hd : l ≤ d) (hm : m+1 = t+2*(i+1)) (hi : i+1 < l)
    (he : (i+1)*(d-l+t-1) ≤ (t-1)*l) :
    0 ≤ cost n m a (t+i) := by
  unfold cost
  rw [← sub_mul]
  apply mul_nonneg _ (by positivity)
  rw [sub_nonneg, promotionCount,min_eq_right (by omega : a-(t+i) ≤ n-m),
    show m-(t+i) = i+1 by omega]
  have h : (n-m)*(i+1) ≤ m*(a-(t+i)) := by
    zify [show m ≤ n by omega,show t+i ≤ a by omega,hd,ht,show 1 ≤ d-l+t by omega] at he ⊢
    rw [show (m : ℤ) = t+2*(i+1 : ℤ)-1 by omega,show (a : ℤ) = l+t-1 by omega,
      show (n : ℤ) = d+l+t-1 by omega]
    nlinarith only [he]
  exact_mod_cast h

theorem loss_nonneg {F : Family n} (ht : 1 ≤ t) (hv : v ∉ Q)
    (hm : Q.card+1 = t+2*(i+1)) (hf : IncreasingOn (insert v Q) F)
    (hc : 0 ≤ cost n Q.card a (t+i)) (S) (hs : S ∈ Q.powerset) :
    0 ≤ loss t a Q F v S := by
  rw [loss_formula a t hv ht (by omega) hf (mem_powerset.mp hs)]
  split
  · next e => rwa [show S.card = t+i by omega]
  exact le_rfl

theorem model_mono {d l : ℕ} (hn : n = d+l+t-1) (ha : a = l+t-1)
    (ht : 1 ≤ t) (hd : l ≤ d) (hi : i+1 < l) (he : (i+1)*(d-l+t-1) ≤ (t-1)*l) :
    model n a t i ≤ model n a t (i+1) := by
  obtain ⟨D,_,hc⟩ := exists_subset_card_eq (show t+2*(i+1) ≤ (univ : Finset (Fin n)).card by
    rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
  let Q := D.erase v
  have hQ : Q.card+1 = t+2*(i+1) := by rw [show Q.card = D.card-1 from card_erase_of_mem hv]; omega
  have hv' : v ∉ Q := notMem_erase _ _
  have h := rule_loss (by omega : a ≤ n) ht hv' hQ
  have hc' := cost_nonneg hn ha ht hd hQ hi he
  have hs := sum_nonneg (s := Q.powerset)
    (loss_nonneg ht hv' hQ (rule_inc (t+(i+1)) _) hc')
  rw [h] at hs
  have hpos : (0 : ℤ) < (↑(n-Q.card : ℕ) : ℤ) * Q.card := by
    have : 0 < n-Q.card := by omega
    have : 0 < Q.card := by omega
    positivity
  exact_mod_cast sub_nonneg.mp (nonneg_of_mul_nonneg_right hs hpos)

theorem model_chain {d l : ℕ} (hn : n = d+l+t-1) (ha : a = l+t-1)
    (ht : 1 ≤ t) (hd : l ≤ d) (hi : i < l) (he : i*(d-l+t-1) ≤ (t-1)*l)
    {j : ℕ} (hj : j ≤ i) : model n a t j ≤ model n a t i := by
  induction i, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ i hj ih =>
    exact (ih (by omega) ((Nat.mul_le_mul_right _ (Nat.le_succ i)).trans he)).trans
      (model_mono hn ha ht hd hi he)

theorem positive_loss {F : Family n} (ht : 1 ≤ t) (hv : v ∉ Q)
    (hm : Q.card+1 = t+2*(i+1)) (hf : IncreasingOn (insert v Q) F)
    (hc : 0 < cost n Q.card a (t+i)) (S) (hs : S ∈ Q.powerset) :
    loss t a Q F v S ≤ loss t a Q (rule (t+(i+1)) (insert v Q)) v S := by
  have sub := mem_powerset.mp hs
  have sub' := sub.trans (subset_insert v Q)
  have hn : v ∉ S := fun h => hv (sub h)
  rw [loss_formula a t hv ht (by omega) hf sub,loss_formula a t hv ht (by omega) (rule_inc _ _) sub]
  simp only [rule,mem_filter,mem_powerset,sub',insert_subset_insert v sub,card_insert_of_notMem hn,
    true_and]
  by_cases h : S.card = t+i
  · rw [h]
    split_ifs <;> omega
  split_ifs <;> omega

end
end FranklWangUniform.Deletion
