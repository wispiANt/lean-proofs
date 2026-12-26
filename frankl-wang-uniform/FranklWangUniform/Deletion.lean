module

public import FranklWangUniform.Promotion
public import FranklWangUniform.Reshift
public import FranklWangUniform.TraceCounts

@[expose] public section

namespace FranklWangUniform.Deletion
open Finset
noncomputable section
variable {n t a : ℕ} {Q S : Finset (Fin n)} {v : Fin n} {F : Family n}

def weight (b a r : ℕ) := if r ≤ a then b.choose (a-r) else 0

def count (a : ℕ) (Q : Finset (Fin n)) (F : Family n) :=
  ((layer n a).filter fun A => A ∩ Q ∈ F).card

theorem count_sum (a : ℕ) (hf : F ⊆ Q.powerset) :
    count a Q F = ∑ S ∈ F, weight (n-Q.card) a S.card := by
  unfold count
  rw [card_eq_sum_card_fiberwise (s := (layer n a).filter fun A => A ∩ Q ∈ F) (f := fun A => A ∩ Q) (t := F)
    (fun A h => (mem_filter.mp h).2)]
  apply sum_congr rfl
  intro S hs
  rw [← show ((layer n a).filter fun A => A ∩ Q = S).card =
    weight (n-Q.card) a S.card from trace_count (mem_powerset.mp (hf hs))]
  congr 1
  ext A
  simp only [mem_filter]
  grind

theorem weight_split (b a r : ℕ) (hb : 0 < b) :
    weight (b-1) a r + weight (b-1) a (r+1) = weight b a r := by
  by_cases h : r < a
  · rw [weight,weight,weight,ite_eq_left h.le,ite_eq_left (show r+1 ≤ a from h),ite_eq_left h.le,add_comm,
      show a-r = a-(r+1)+1 by omega,← Nat.choose_succ_succ',Nat.sub_add_cancel hb]
  by_cases e : r = a
  · subst r; simp [weight]
  simp [weight,show ¬r ≤ a by omega,show ¬r+1 ≤ a by omega]

theorem weight_present (b a r : ℕ) (hb : 0 < b) :
    b * weight (b-1) a (r+1) = promotionCount a r b * weight b a r := by
  by_cases h : r < a
  · rw [weight,weight,ite_eq_left (show r+1 ≤ a from h),ite_eq_left h.le]
    by_cases ha : a-r ≤ b
    · have e := Nat.add_one_mul_choose_eq (b-1) (a-(r+1))
      rw [Nat.sub_add_cancel hb,show a-(r+1)+1 = a-r by omega] at e
      rw [promotionCount,min_eq_right ha,e,mul_comm]
    rw [Nat.choose_eq_zero_of_lt (by omega : b-1 < a-(r+1)),
      Nat.choose_eq_zero_of_lt (by omega : b < a-r),mul_zero,mul_zero]
  simp [weight,promotionCount,show ¬r+1 ≤ a by omega,Nat.sub_eq_zero_of_le (by omega : a ≤ r)]

def blockMass (a : ℕ) (Q : Finset (Fin n)) (F : Family n) (S : Finset (Fin n)) : ℤ :=
  if S ∈ F then weight (n-Q.card) a S.card else 0

theorem block_sum (a : ℕ) (hf : F ⊆ Q.powerset) :
    (∑ S ∈ Q.powerset, blockMass a Q F S) = (count a Q F : ℤ) := by
  rw [count_sum a hf,Nat.cast_sum]
  unfold blockMass
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hf]

theorem split_sum {R : Type*} [AddCommMonoid R] (f : Finset (Fin n) → R) (hv : v ∉ Q) :
    (∑ S ∈ (insert v Q).powerset, f S) = ∑ S ∈ Q.powerset, (f S + f (insert v S)) := by
  have hd : Disjoint Q.powerset (Q.powerset.image (insert v)) := by
    apply disjoint_left.mpr
    intro A ha h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    exact hv ((mem_powerset.mp ha) (mem_insert_self _ _))
  have inj : Set.InjOn (fun A : Finset (Fin n) => insert v A) Q.powerset := by
    intro A ha B hb he
    have e := congrArg (fun X : Finset (Fin n) => X.erase v) he
    simpa only [erase_insert (show v ∉ A from fun h => hv (mem_powerset.mp ha h)),
      erase_insert (show v ∉ B from fun h => hv (mem_powerset.mp hb h))] using e
  rw [powerset_insert,sum_union hd,sum_image inj,sum_add_distrib]

def picks (t a : ℕ) (Q : Finset (Fin n)) (F : Family n) (v : Fin n) (u : ℕ) (w : Fin n) :=
  Q.powerset.filter fun S => @decide (Pivotal F v S ∧
    (DistinctPromotion n (Q.card+1) t a u S.card ∨
     (2*S.card+2 = Q.card+1+t ∧ w ∉ S)))
      (by unfold Pivotal DistinctPromotion; infer_instance) = true

def outcome (t a : ℕ) (Q : Finset (Fin n)) (F : Family n) (v : Fin n) (u : ℕ) (w : Fin n) :=
  resolve Q F (picks t a Q F v u w)

theorem outcome_sub (t a u : ℕ) (w : Fin n) :
    outcome t a Q F v u w ⊆ Q.powerset := union_subset inter_subset_right (filter_subset _ _)

theorem outcome_ok (u : ℕ) {w : Fin n} (hw : w ∈ Q)
    (ht : 1 ≤ t) (ha : 2*a ≤ n+t-1) (hv : v ∉ Q) (ho : ∀ x ∈ Q, x < v)
    (hs : ShiftedIn (insert v Q) F) (hm : IncreasingOn (insert v Q) F)
    (hi : PairwiseIntersecting t F) :
    IncreasingOn Q (outcome t a Q F v u w) ∧ PairwiseIntersecting t (outcome t a Q F v u w) := by
  have hq : Q.card+1 ≤ n := by
    simpa [card_insert_of_notMem hv] using card_le_univ (insert v Q)
  refine joint_resolution n a u (some w) (by simp [hw]) hq ha ht hv ho hs hm hi ?_
  intro S h
  simp only [picks,mem_filter,mem_powerset,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.imp_right (fun e => ⟨e.1,w,rfl,e.2⟩)⟩

def loss (t a : ℕ) (Q : Finset (Fin n)) (F : Family n) (v : Fin n) (S : Finset (Fin n)) : ℤ :=
  ∑ u ∈ range (n-Q.card), ∑ w ∈ Q,
    (blockMass a (insert v Q) F S + blockMass a (insert v Q) F (insert v S) -
      blockMass a Q (outcome t a Q F v u w) S)

def cost (n m a r : ℕ) : ℤ :=
  (m : ℤ) * promotionCount a r (n-m) * weight (n-m) a r -
    (↑(n-m : ℕ) : ℤ) * (↑(m-r : ℕ) : ℤ) * weight (n-m) a r

theorem loss_formula (a t : ℕ) (hv : v ∉ Q) (ht : 1 ≤ t) (hq : 0 < Q.card)
    (hm : IncreasingOn (insert v Q) F) (hs : S ⊆ Q) :
    loss t a Q F v S =
      if S ∉ F ∧ insert v S ∈ F ∧ 2*S.card+2 = Q.card+1+t then cost n Q.card a S.card else 0 := by
  have hnv : v ∉ S := fun h => hv (hs h)
  have hn : Q.card+1 ≤ n := by
    simpa [card_insert_of_notMem hv] using card_le_univ (insert v Q)
  have hb : 0 < n-Q.card := by omega
  have split' := weight_split (n-Q.card) a S.card hb
  have hs' : S ∈ Q.powerset := mem_powerset.mpr hs
  have hc : n-(Q.card+1) = n-Q.card-1 := by omega
  have he : n-(Q.card+1)+1 = n-Q.card := by omega
  by_cases h : S ∈ F
  · have h' := hm _ h _ (insert_subset_insert v hs) (subset_insert _ _)
    have ho (u) (w) : S ∈ outcome t a Q F v u w :=
      mem_union_left _ (mem_inter.mpr ⟨h,hs'⟩)
    simp only [loss,blockMass,ho,h,h',ite_true,card_insert_of_notMem hnv,
      card_insert_of_notMem hv,hc,← Nat.cast_add,split',sub_self,sum_const_zero,not_true_eq_false,
      false_and,ite_false]
  by_cases h' : insert v S ∈ F
  swap
  · have ho (u) (w) : S ∉ outcome t a Q F v u w := by
      simp [outcome,resolve,picks,Pivotal,h,h']
    simp [loss,blockMass,ho,h,h']
  have ho (u) (w) : S ∈ outcome t a Q F v u w ↔
      DistinctPromotion n (Q.card+1) t a u S.card ∨
        (2*S.card+2 = Q.card+1+t ∧ w ∉ S) := by
    simp only [outcome,resolve,picks,mem_union,mem_inter,mem_filter,decide_eq_true_eq]
    simp [Pivotal,h,h',hs']
  have base : (↑(n-Q.card : ℕ) : ℤ) * ((Q.card : ℤ) * weight (n-Q.card-1) a (S.card+1)) =
      (Q.card : ℤ) * promotionCount a S.card (n-Q.card) * weight (n-Q.card) a S.card := by
    rw [mul_left_comm,← Nat.cast_mul,weight_present _ _ _ hb,Nat.cast_mul,mul_assoc]
  unfold loss blockMass
  simp only [h,h',ite_false,ite_true,zero_add,card_insert_of_notMem hnv,card_insert_of_notMem hv,
    hc,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,base,not_false_eq_true,true_and]
  by_cases mid : 2*S.card+2 = Q.card+1+t
  · have eq (u) (w) : S ∈ outcome t a Q F v u w ↔ w ∉ S := by
      rw [ho,DistinctPromotion]
      have : Q.card+1+t-2-S.card = S.card := by omega
      simp [this,mid]
    simp_rw [eq,← sum_filter,← sdiff_eq_filter,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,
      card_range,ite_eq_left mid]
    unfold cost
    ring
  · have neq : S.card ≠ Q.card+1+t-2-S.card := by omega
    let P (u : ℕ) := @decide (DistinctPromotion n (Q.card+1) t a u S.card)
      (by unfold DistinctPromotion; infer_instance) = true
    have eq (u) (w) : S ∈ outcome t a Q F v u w ↔ P u := by simp [ho,mid,P]
    have hcard : ((range (n-Q.card)).filter P).card = promotionCount a S.card (n-Q.card) := by
      have hc' := distinct_promotion_card (M := n) (a := a) neq
      change ((range (n-(Q.card+1)+1)).filter P).card = promotionCount a S.card (n-(Q.card+1)+1) at hc'
      exact (congrArg (fun b => ((range b).filter P).card) he.symm).trans
        (hc'.trans (congrArg (promotionCount a S.card) he))
    simp_rw [eq,ite_eq_right mid]
    rw [sum_comm,← sum_filter]
    simp only [sum_const,nsmul_eq_mul,hcard]
    ring

theorem total_loss (t a : ℕ) (hv : v ∉ Q) (hf : F ⊆ (insert v Q).powerset) :
    (∑ S ∈ Q.powerset, loss t a Q F v S) =
      ∑ u ∈ range (n-Q.card), ∑ w ∈ Q, ((count a (insert v Q) F : ℤ) -
        count a Q (outcome t a Q F v u w)) := by
  unfold loss
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_sub_distrib,← split_sum _ hv,block_sum _ hf,block_sum _ (outcome_sub _ _ _ _)]

end
end FranklWangUniform.Deletion
