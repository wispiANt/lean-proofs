module

public import Joined.WindowMerge.ExchangePoolScore
public import Joined.WindowMerge.GridTranslationMoment
public import Joined.WindowMerge.PoolDriftEighth

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

private theorem fourth_add_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h := (convexOn_pow (𝕜 := ℝ) 4).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ)+1/2=1)
  simp only [smul_eq_mul] at h
  nlinarith only [h]

private theorem fourth_plus_centered_eighth (A : ℝ) (hA : 0 ≤ A) :
    (1+A)^4 ≤ 256*(1+(A-1)^8) := by
  let z := |A-1|
  have hz : 0 ≤ z := abs_nonneg _
  have h := pow_le_pow_left₀ (show 0 ≤ 1+A by positivity)
    (show 1+A ≤ 2+z by dsimp [z]; linarith only [le_abs_self (A-1)]) 4
  have h4 := fourth_add_nonneg 2 z (by norm_num) hz
  have h8 : z^8 = (A-1)^8 := by dsimp only [z]; rw [show (8:ℕ)=2*4 by decide,pow_mul,sq_abs,← pow_mul]
  have hl : z^4 ≤ 1+z^8 := by nlinarith only [sq_nonneg (z^4-1/2)]
  rw [← h8]
  nlinarith only [h,h4,hl,show 0 ≤ z^8 by positivity]

/-- The forward pool at a finite grid time uses exactly the initial
marked pairs whose marks have appeared and whose forward gap is positive. -/
def gridForwardPool {M n : ℕ} (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (j : Fin (n+1))
    (x : S → Fin (n+2)) : Finset (Fin M) :=
  exchangedPool (extendPoolMarks S (fun i =>
    decide (0 < poolSlot v i.val.val p ∧ (x i).val ≤ j.val))) p

theorem grid_forward_pool_score {M n : ℕ} (v : Fin M → ℝ) (S : Finset (Fin K))
    (p : GridPoolOrders (K := K) (I := I) (O := O) M) (j : Fin (n+1)) (x : S → Fin (n+2)) :
    (∑ z ∈ referencePool p, v z) - (∑ z ∈ gridForwardPool v S p j x, v z) =
      ∑ i : S, (max (poolSlot v i.val.val p) 0)*(if (x i).val ≤ j.val then 1 else 0) := by
  rw [gridForwardPool, restricted_exchange_score_difference]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : 0 < poolSlot v i.val.val p <;> by_cases hx : (x i).val ≤ j.val
  · simp [hs,hx,max_eq_left hs.le]
  · simp [hs,hx]
  · simp [hs,hx,max_eq_right (le_of_not_gt hs)]
  · simp [hs,hx]

set_option maxHeartbeats 900000 in
/-- For one initial ordering, the finite-grid supremum of the actual
score error is bounded by the conditional path fluctuation and the
eighth power of the drift discrepancy. -/
theorem grid_forward_pool_eighth_fixed {M : ℕ}
    (v : Fin M → ℝ) (τ rate : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hrate : 0 ≤ rate) (hrateτ : 2*rate*τ ≤ 1) (hscore : ∀ x, |v x| ≤ τ)
    (n : ℕ) (t : Fin (n+1) → ℝ) (ht : Monotone t) (ht0 : ∀ j, 0 ≤ t j)
    (hclip : 2*rate*τ*t (Fin.last n) ≤ 1/2)
    (S : Finset (Fin K)) (p : GridPoolOrders (K := K) (I := I) (O := O) M) :
    let u := t (Fin.last n)
    let δ (i : S) := max (poolSlot v i.val.val p) 0
    let A := rate*(∑ i, (δ i)^2)
    let V₀ := ∑ z ∈ referencePool p, v z
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    (∑ x : S → Fin (n+2), (∏ i, gridMarkMass t (rate*δ i) (x i))*
      ((Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
        (fun j => |V₀-(∑ z ∈ gridForwardPool v S p j x, v z)-t j|))^8) ≤
      128*(1+u)^12*(B*τ^4*(1+(A-1)^8)+(A-1)^8) := by
  dsimp only
  let N := Fin.last n
  let u := t N
  let δ (i : S) := max (poolSlot v i.val.val p) 0
  let κ (i : S) := rate*δ i
  let A := rate*(∑ i, (δ i)^2)
  let Ω := S → Fin (n+2)
  let W (x : Ω) := ∏ i, gridMarkMass t (κ i) (x i)
  let Y (j : Fin (n+1)) (x : Ω) :=
    (∑ i, δ i*(if (x i).val ≤ j.val then 1 else 0))-t j*A
  let M₀ (x : Ω) := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |Y j x|)
  let M₁ (x : Ω) := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
    (fun j => |(∑ z ∈ referencePool p, v z)-(∑ z ∈ gridForwardPool v S p j x, v z)-t j|)
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  have hδ (i : S) : 0 ≤ δ i ∧ δ i ≤ 2*τ := by
    refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
    let x := p (Sum.inl (Sum.inl i.val))
    let y := p (Sum.inr (Sum.inl i.val))
    rw [poolSlot,dif_pos i.val.isLt]
    change v x-v y ≤ 2*τ
    linarith only [le_abs_self (v x),neg_le_abs (v y),hscore x,hscore y]
  have hκ (i : S) : 0 ≤ κ i ∧ κ i ≤ 1 := by
    refine ⟨mul_nonneg hrate (hδ i).1, ?_⟩
    have h := mul_le_mul_of_nonneg_left (hδ i).2 hrate
    dsimp [κ]
    linarith only [h,hrateτ]
  have hu : 0 ≤ u := ht0 N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hκu (i : S) : κ i*u ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ i).2 hrate) hu
    dsimp only [κ,u] at h ⊢
    linarith only [h,hclip]
  have hW0 (x : Ω) : 0 ≤ W x := Finset.prod_nonneg fun i _ =>
    grid_mark_mass_nonneg t (κ i) (hκ i).1 ht ht0
      (fun j => (mul_le_mul_of_nonneg_left (ht (Fin.le_last j)) (hκ i).1).trans
        ((hκu i).trans (by norm_num))) (x i)
  have hmass : ∑ x, W x = 1 := by
    change (∑ x : Ω, ∏ i, gridMarkMass t (κ i) (x i)) = 1
    rw [← Fintype.prod_sum]
    simp only [grid_mark_mass_total, Finset.prod_const_one]
  have hArewrite : (∑ i, κ i*δ i) = A := by
    dsimp [A,κ]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc := grid_translation_centered_eighth n t ht ht0 δ κ τ hτ hδ hκ hκu
  simp only [hArewrite] at hc
  change (∑ x, W x*(M₀ x)^8) ≤ _ at hc
  have hQ : (4*τ)^2+4*τ*u*A ≤ 16*τ*(1+u)*(1+A) := by
    nlinarith only [mul_le_mul_of_nonneg_left hτ1 hτ.le, hA, hu,
      mul_nonneg hτ.le hA,mul_nonneg hτ.le hu,mul_nonneg (mul_nonneg hτ.le hu) hA]
  have hQ' : ((4*τ)^2+4*τ*u*A)^4 ≤
      16^4*256*τ^4*(1+u)^4*(1+(A-1)^8) := by
    refine (pow_le_pow_left₀ (by positivity) hQ 4).trans ?_
    have h := mul_le_mul_of_nonneg_left (fourth_plus_centered_eighth A hA)
      (show 0 ≤ (16:ℝ)^4*τ^4*(1+u)^4 by positivity)
    calc
      _ = (16:ℝ)^4*τ^4*(1+u)^4*(1+A)^4 := by ring
      _ ≤ _ := h.trans_eq (by ring)
  have hU : 1+u^8 ≤ (1+u)^8 := by
    simpa only [one_pow] using (pow_add_pow_le (n := 8) (x := (1:ℝ)) (y := u) (by norm_num) hu (by decide))
  have hm (x : Ω) : M₁ x ≤ M₀ x+u*|A-1| := by
    apply Finset.sup'_le
    intro j _
    rw [grid_forward_pool_score]
    change |(∑ i, δ i*(if (x i).val ≤ j.val then 1 else 0))-t j| ≤ _
    have he : (∑ i, δ i*(if (x i).val ≤ j.val then 1 else 0))-t j =
        Y j x+t j*(A-1) := by dsimp [Y]; ring
    rw [he]
    have hb := abs_add_le (Y j x) (t j*(A-1))
    rw [abs_mul, abs_of_nonneg (ht0 j)] at hb
    exact hb.trans (add_le_add
      (Finset.le_sup' (f := fun k => |Y k x|) (Finset.mem_univ j))
      (mul_le_mul_of_nonneg_right (ht (Fin.le_last j)) (abs_nonneg _)))
  have hm0 (x : Ω) : 0 ≤ M₀ x :=
    (abs_nonneg (Y N x)).trans (Finset.le_sup' (f := fun j => |Y j x|) (Finset.mem_univ N))
  have hm1 (x : Ω) : 0 ≤ M₁ x := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun j => |(∑ z ∈ referencePool p, v z)-
      (∑ z ∈ gridForwardPool v S p j x, v z)-t j|) (Finset.mem_univ N))
  change (∑ x, W x*(M₁ x)^8) ≤ 128*(1+u)^12*(B*τ^4*(1+(A-1)^8)+(A-1)^8)
  have hrec : (∑ x, W x*(M₁ x)^8) ≤
      128*((∑ x, W x*(M₀ x)^8)+u^8*(A-1)^8) := by
    calc
      _ ≤ ∑ x, W x*(128*((M₀ x)^8+(u*|A-1|)^8)) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hW0 x)
        exact (pow_le_pow_left₀ (hm1 x) (hm x) 8).trans
          (eighth_add_nonneg _ _ (hm0 x) (mul_nonneg hu (abs_nonneg _)))
      _ = ∑ x, 128*(W x*(M₀ x)^8 + W x*(u^8*(A-1)^8)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_pow,abs_pow_eight]
        ring
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,hmass,one_mul]
  have hc' : (∑ x, W x*(M₀ x)^8) ≤ (1+u)^12*(B*τ^4*(1+(A-1)^8)) := by
    refine hc.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hU (by positivity)) hQ'
      (by positivity) (by positivity)).trans_eq ?_
    dsimp [B]
    ring
  have hu12 : u^8 ≤ (1+u)^12 := by
    refine (pow_le_pow_left₀ hu (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) 8).trans ?_
    exact pow_le_pow_right₀ (le_add_of_nonneg_right hu) (by norm_num)
  refine hrec.trans ?_
  have h := add_le_add hc' (mul_le_mul_of_nonneg_right hu12 (Even.pow_nonneg (by decide : Even 8) (A-1)))
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 128)).trans_eq ?_
  ring

end
end WindowMerge
