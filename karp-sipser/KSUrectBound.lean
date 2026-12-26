module
public import KSUrectAttach
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal KSScalar KSRect KSAttachment KSExposure KSRandom
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {E F H : V → V → Prop} {S A T W : Finset V} {k n K t : ℕ} {c δ ε : ℝ}

theorem no_links (sym : rev F = F) (p : Peels F H k) (h : Terminal H)
    (l : ∀ i ∈ W, ∃ j, H i j) (ss : S ⊆ W) (asub : nbr H S ⊆ W)
    (dis : Disjoint T W) (st : Stable (outside F W W) (· ∈ T))
    (s : Finset (Slots W W)) (links : ∀ i (hi : i ∉ W) j (hj : j ∈ W),
      F i j ↔ ((⟨i,hi⟩,⟨j,hj⟩) : Slots W W) ∈ s) :
    Disjoint (block W T S) s := by
  obtain ⟨Q,q,cov⟩ := extend_stable p h dis l st
  apply disjoint_left.mpr
  intro x hx xs
  obtain ⟨xt,ys⟩ := (mem_filter.mp hx).2
  have e : F x.2.val x.1.val := by rw [← sym]; exact (links _ x.1.property _ x.2.property).mpr xs
  have f := keep_stable_edge p q (l _ (ss ys)) (cov _ xt) e
  exact x.1.property (asub (mem_nbr.mpr ⟨x.2.val,ys,f⟩))

theorem charge (sym : rev F = F) (ca : candidate c δ ε n K t S A F)
    (base : outside F (S ∪ A) (S ∪ A) = outside E (S ∪ A) (S ∪ A))
    (dis : Disjoint T (S ∪ A)) (st : Stable (outside E (S ∪ A) (S ∪ A)) (· ∈ T))
    (s : Finset (Slots (S ∪ A) (S ∪ A)))
    (links : ∀ i (hi : i ∉ S ∪ A) j (hj : j ∈ S ∪ A),
      F i j ↔ ((⟨i,hi⟩,⟨j,hj⟩) : Slots (S ∪ A) (S ∪ A)) ∈ s) :
    Internal F S A ∧ event (proximity (S ∪ A) (S ∪ A) E K (2*t+1))
      (protect (S ∪ A) A E K t) ∅ (block (S ∪ A) T S) s := by
  obtain ⟨box,H,k,p,h,l,eq⟩ := candidate_data sym ca
  have revh : rev H = H := by
    have r := p.reverse
    rw [sym] at r
    exact (confluence r h.reverse p h).1
  rw [← base] at st
  exact ⟨box,⟨empty_subset _,no_links sym p h l subset_union_left (eq ▸ subset_union_right)
    dis st s links⟩,collision_ok p h l revh base s links A K t⟩

theorem attach_bound (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n) (hd : 0 < δ)
    (se : Small c δ ε (4 * volume K (2*t+1))) (hv : Fintype.card V = n)
    (size : A.card + 1 = S.card) (hk : (S.card : ℝ) ≤ ε*n)
    (ca : candidate c δ ε n K t S A E)
    (ht : (beta c - δ)*n ≤ T.card) (dis : Disjoint T (S ∪ A)) :
    mass (c/n) (event (proximity (S ∪ A) (S ∪ A) E K (2*t+1))
      (protect (S ∪ A) A E K t) ∅ (block (S ∪ A) T S)) ≤
    Real.exp (c*alpha c + S.card*exposureRate c δ) := by
  let W := S ∪ A
  let b := volume K (2*t+1)
  let d := 4*b*A.card
  have aa : 0 < A.card := by
    obtain ⟨H,k,_,_,w,eq⟩ := ca.2.2.2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨v,hv,_⟩ := w.rows i hi
    exact card_pos.mpr ⟨v,eq.symm ▸ hv⟩
  have ww := card_union_le S A
  have deg (x : Slots W W) : (proximity W W E K (2*t+1) x).card ≤ d := by
    refine (proximity_le _ _ _ _ _ _).trans ?_
    unfold d b
    rw [mul_comm 4, mul_assoc]
    apply Nat.mul_le_mul_left
    unfold W
    omega
  have lower : ((good E K t).card - S.card * (4*b)) * A.card ≤
      (protect W A E K t).card := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left ?_ _))
      (protect_card W A subset_union_right E K t)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (show W.card ≤ S.card * 4 by unfold W; omega)
  have count : S.card * (T.card - A.card) ≤ (block W T S).card := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
      (block_card W T S dis subset_union_left)
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := div_nonneg hc pn.le
  have hq := (div_lt_one pn).mpr hcn
  have small : 4 * ↑d * (c/n) ≤ (1:ℝ) := small_collision hc hn size hk se
  have est := joint hp hq (proximity W W E K (2*t+1)) _ _
    (protect_dis W ca.1 T E K t) (fun _ => mem_prox.mpr (near_refl _ _ _))
    (fun _ _ hy => mem_prox.mpr (near_symm (mem_prox.mp hy))) d deg small
  refine est.trans (Real.exp_le_exp.mpr ?_)
  refine le_trans ?_ (exposure_bound hc hn size hk se hd.le ca.2.2.1
    ((card_le_univ _).trans hv.le) ht)
  exact sub_le_sub (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr lower)
    (by change -(c/n) + 2*d*(c/n)^2 ≤ (0:ℝ); linarith [mul_le_mul_of_nonneg_right small hp]))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) hp)

end
end URect
