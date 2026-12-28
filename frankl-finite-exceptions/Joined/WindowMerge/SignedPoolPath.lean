module

public import Joined.WindowMerge.PoolPathFourth
public import Joined.WindowMerge.TwoEdgeGrid

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def gridBackwardPool {M n : ℕ} (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (j : Fin (n+1)) (x : S → Fin (n+2)) :
    Finset (Fin M) :=
  gridForwardPool (-v) S p j x

theorem grid_backward_pool_score {M n : ℕ} (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (j : Fin (n+1)) (x : S → Fin (n+2)) :
    (∑ z ∈ gridBackwardPool v S p j x, v z) - (∑ z ∈ referencePool p, v z) =
      ∑ i : S, (max (poolSlot (-v) i.val.val p) 0)*(if (x i).val ≤ j.val then 1 else 0) := by
  have h := grid_forward_pool_score (-v) S p j x
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,neg_sub_neg] at h
  exact h

theorem gridPathFinNonempty (n : ℕ) : (Finset.univ : Finset (Fin (n+1))).Nonempty :=
  ⟨Fin.last n,Finset.mem_univ _⟩

def gridReferencePathError {M n : ℕ} (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (t : Fin (n+1) → ℝ) (x : S → Fin (n+2)) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' (gridPathFinNonempty n)
    (fun j => |(∑ i ∈ referencePool p, v i) -
      (∑ i ∈ gridForwardPool v S p j x, v i) - t j|)

theorem grid_reference_path_error_nonneg {M n : ℕ} (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (t : Fin (n+1) → ℝ) (x : S → Fin (n+2)) :
    0 ≤ gridReferencePathError v S p t x :=
  (abs_nonneg _).trans (Finset.le_sup' (f := fun j => |(∑ i ∈ referencePool p, v i)-
    (∑ i ∈ gridForwardPool v S p j x, v i)-t j|) (Finset.mem_univ (Fin.last n)))

/-- The full signed path supremum joins the two directions using the
same reset count and initial ordering. Each pair has at most one
visible mark across the two directions. -/
def poolGridSignedErrorMoment {M n m : ℕ} (v : Fin M → ℝ) (rate l : ℝ)
    (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ) (q : ℕ) : ℝ :=
  resetReferenceMean (K := K) (I := I) (O := O) l
    (fun z : Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M =>
      let S := slotSet K (Finset.range z.1.val)
      let κ (i : S) := rate*max (poolSlot v i.val.val z.2) 0
      let rateNegative (i : S) := rate*max (poolSlot (-v) i.val.val z.2) 0
      ∑ x : S → TwoEdgeGridMark n m, (∏ i, twoEdgeGridMass s t (κ i) (rateNegative i) (x i)) *
        (max (gridReferencePathError v S z.2 s (fun i => twoEdgeLeftBin (x i)))
          (gridReferencePathError (-v) S z.2 t (fun i => twoEdgeRightBin (x i))))^q)

theorem pool_grid_signed_error_moment {M n m : ℕ} (v : Fin M → ℝ) (τ rate l : ℝ)
    (hτ : 0 ≤ τ) (hrate : 0 ≤ rate) (hl : 0 ≤ l) (hv : ∀ i, |v i| ≤ τ)
    (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ) (q : ℕ)
    (hs : Monotone s) (ht : Monotone t) (hs₀ : ∀ i, 0 ≤ s i) (ht₀ : ∀ i, 0 ≤ t i)
    (hsc : 2*rate*τ*s (Fin.last n) ≤ 1/2) (htc : 2*rate*τ*t (Fin.last m) ≤ 1/2) :
    poolGridSignedErrorMoment (K := K) (I := I) (O := O) v rate l s t q ≤
      poolGridErrorMoment (K := K) (I := I) (O := O) v rate l s q+
      poolGridErrorMoment (K := K) (I := I) (O := O) (-v) rate l t q := by
  let Z := Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M
  let R (z : Z) := slotSet K (Finset.range z.1.val)
  let G (w : Fin M → ℝ) (z : Z) (i : R z) := rate*max (poolSlot w i.val.val z.2) 0
  let A (z : Z) (x : R z → Fin (n+2)) := (gridReferencePathError v (R z) z.2 s x)^q
  let B (z : Z) (x : R z → Fin (m+2)) := (gridReferencePathError (-v) (R z) z.2 t x)^q
  let J (z : Z) (x : R z → TwoEdgeGridMark n m) :=
    ∏ i, twoEdgeGridMass s t (G v z i) (G (-v) z i) (x i)
  let L (z : Z) := ∑ y, (∏ i, gridMarkMass s (G v z i) (y i))*A z y
  let V (z : Z) := ∑ y, (∏ i, gridMarkMass t (G (-v) z i) (y i))*B z y
  have hG (w : Fin M → ℝ) (hw : ∀ i, |w i| ≤ τ) (z : Z) (i : R z) :
      G w z i ≤ 2*rate*τ := by
    have hi := i.val.isLt
    let x := z.2 (Sum.inl (Sum.inl i.val))
    let y := z.2 (Sum.inr (Sum.inl i.val))
    have hpoint : max (w x-w y) 0 ≤ 2*τ :=
      max_le (by linarith only [le_abs_self (w x),neg_le_abs (w y),hw x,hw y]) (by positivity)
    unfold G
    rw [poolSlot,dite_eq_left hi]
    exact (mul_le_mul_of_nonneg_left hpoint hrate).trans_eq (by ring)
  have hJ (z : Z) (x : R z → TwoEdgeGridMark n m) : 0 ≤ J z x := by
    refine Finset.prod_nonneg fun i _ => two_edge_grid_mass_nonneg s t (G v z i) (G (-v) z i)
      (mul_nonneg hrate (le_max_right _ _)) (mul_nonneg hrate (le_max_right _ _)) hs ht hs₀ ht₀ ?_ (x i)
    have h₁ := mul_le_mul_of_nonneg_right (hG v hv z i) (hs₀ (Fin.last n))
    have h₂ := mul_le_mul_of_nonneg_right (hG (-v) (by simpa [Pi.neg_apply] using hv) z i) (ht₀ (Fin.last m))
    linarith only [h₁,h₂,hsc,htc]
  have hL : resetReferenceMean l L = poolGridErrorMoment (K := K) (I := I) (O := O) v rate l s q := rfl
  have hV : resetReferenceMean l V = poolGridErrorMoment (K := K) (I := I) (O := O) (-v) rate l t q := rfl
  rw [← hL,← hV,← map_add]
  unfold poolGridSignedErrorMoment
  refine reset_reference_mono l hl _ (L+V) fun z => ?_
  have hm := two_edge_grid_product_marginals s t (G v z) (G (-v) z) (A z) (B z)
  change (∑ x : R z → TwoEdgeGridMark n m, J z x *
    (max (gridReferencePathError v (R z) z.2 s (fun i => twoEdgeLeftBin (x i)))
      (gridReferencePathError (-v) (R z) z.2 t (fun i => twoEdgeRightBin (x i))))^q) ≤ L z+V z
  dsimp only [L,V]
  rw [← hm.1,← hm.2,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hJ z x)
  dsimp only [A,B]
  rcases le_total (gridReferencePathError v (R z) z.2 s (fun i => twoEdgeLeftBin (x i)))
      (gridReferencePathError (-v) (R z) z.2 t (fun i => twoEdgeRightBin (x i))) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (grid_reference_path_error_nonneg _ _ _ _ _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (grid_reference_path_error_nonneg _ _ _ _ _) _)

/-- Both signed directions use the same uniform grid estimate, and
the bound also controls the fourth moment on the same coupling. -/
theorem pool_grid_signed_path_moments {M n m : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60)
    (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ)
    (hs : Monotone s) (ht : Monotone t) (hs₀ : ∀ i, 0 ≤ s i) (ht₀ : ∀ i, 0 ≤ t i)
    (hrateτ : 2*(d/l)*τ ≤ 1)
    (hsc : 2*(d/l)*τ*s (Fin.last n) ≤ 1/2) (htc : 2*(d/l)*τ*t (Fin.last m) ≤ 1/2) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    let C := 128*(B*(1+D)+D)*((1+s (Fin.last n))^12+(1+t (Fin.last m))^12)
    poolGridSignedErrorMoment (K := K) (I := I) (O := O) v (d/l) l s t 8 ≤ C*τ^4 ∧
    poolGridSignedErrorMoment (K := K) (I := I) (O := O) v (d/l) l s t 4 ≤ ((C+2)/2)*τ^2 := by
  dsimp only
  let rate := d/l
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let D := 161280*rate^8*Real.exp (7204*a)
  let C₁ := 128*(B*(1+D)+D)*(1+s (Fin.last n))^12
  let C₂ := 128*(B*(1+D)+D)*(1+t (Fin.last m))^12
  have hscore' : ∀ i, |(-v) i| ≤ τ := by simpa only [Pi.neg_apply,abs_neg] using hscore
  have hnorm' : d*(∑ i, ((-v) i)^2) = (M : ℝ)-1 := by
    simpa only [Pi.neg_apply,neg_sq] using hnorm
  have hcenter' : ∑ i, (-v) i = 0 := by simp [Pi.neg_apply,Finset.sum_neg_distrib,hcenter]
  have hrate : 0 ≤ rate := div_nonneg hd.le hl.le
  have h₁ : poolGridErrorMoment (K := K) (I := I) (O := O) v rate l s 8 ≤ C₁*τ^4 := by
    have h := pool_grid_error_eighth (K := K) (I := I) (O := O) v a d τ l hd hl hτ hsmall
      hscore hnorm hcenter n₀ hK hn₀ hpop hcap ha hdτ hvariance s hs hs₀ hrateτ hsc
    dsimp only at h
    convert h using 1
    dsimp only [C₁, B,D,rate]
    ring
  have h₂ : poolGridErrorMoment (K := K) (I := I) (O := O) (-v) rate l t 8 ≤ C₂*τ^4 := by
    have h := pool_grid_error_eighth (K := K) (I := I) (O := O) (-v) a d τ l hd hl hτ hsmall
      hscore' hnorm' hcenter' n₀ hK hn₀ hpop hcap ha hdτ hvariance t ht ht₀ hrateτ htc
    dsimp only at h
    convert h using 1
    dsimp only [C₂,B,D,rate]
    ring
  have h8 := pool_grid_signed_error_moment (K := K) (I := I) (O := O) v τ rate l hτ.le hrate hl.le
    hscore s t 8 hs ht hs₀ ht₀ hsc htc
  have h4 := pool_grid_signed_error_moment (K := K) (I := I) (O := O) v τ rate l hτ.le hrate hl.le
    hscore s t 4 hs ht hs₀ ht₀ hsc htc
  constructor
  · refine h8.trans ((add_le_add h₁ h₂).trans_eq ?_)
    dsimp only [C₁,C₂,B,D,rate]
    ring
  · have h₃ := pool_grid_error_fourth_from_eighth v τ rate l hτ hrate hl.le s hs hs₀ hscore
      (hsc.trans (by norm_num)) C₁ h₁
    have h₄ := pool_grid_error_fourth_from_eighth (-v) τ rate l hτ hrate hl.le t ht ht₀ hscore'
      (htc.trans (by norm_num)) C₂ h₂
    refine h4.trans ((add_le_add h₃ h₄).trans_eq ?_)
    dsimp only [C₁,C₂,B,D,rate]
    ring

end
end WindowMerge
