module

public import Joined.WindowMerge.PoolPathMoment

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

/-- The path-error moment on the finite grid under the reset-Poisson
pool displacement. Each grid law is the exact law of the marks on
that grid. -/
def poolGridErrorMoment {M n : ℕ} (v : Fin M → ℝ)
    (rate l : ℝ) (t : Fin (n+1) → ℝ) (q : ℕ) : ℝ :=
  resetReferenceMean (K := K) (I := I) (O := O) l
    (fun z : Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M =>
      let S := slotSet K (Finset.range z.1.val)
      let δ (i : S) := max (poolSlot v i.val.val z.2) 0
      let V₀ := ∑ i ∈ referencePool z.2, v i
      ∑ x : S → Fin (n+2), (∏ i, gridMarkMass t (rate*δ i) (x i)) *
        ((Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
          (fun j => |V₀-(∑ i ∈ gridForwardPool v S z.2 j x, v i)-t j|))^q)

set_option maxHeartbeats 1200000 in
/-- The eighth-moment path supremum bound in the finite-grid form of
§12.4(c). Its constant depends on the pool size and Poisson fraction,
and is uniform in the time grid and the score list. -/
theorem pool_grid_error_eighth {M n : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60)
    (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (t : Fin (n+1) → ℝ) (ht : Monotone t) (ht0 : ∀ j, 0 ≤ t j)
    (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*t (Fin.last n) ≤ 1/2) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    poolGridErrorMoment (K := K) (I := I) (O := O) v (d/l) l t 8 ≤
      128*(B*(1+D)+D)*τ^4*(1+t (Fin.last n))^12 := by
  dsimp only
  let Z := Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M
  let rate := d/l
  let u := t (Fin.last n)
  let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let D := 161280*rate^8*Real.exp (7204*a)
  let A (z : Z) := rate*(∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2)
  let E (z : Z) := (A z-1)^8
  have hτ1 : τ ≤ 1 := hsmall.trans (by norm_num)
  have hrate : 0 ≤ rate := div_nonneg hd.le hl.le
  have hu : 0 ≤ u := ht0 _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hτ84 : τ^8 ≤ τ^4 := by
    have h := pow_le_one₀ hτ.le hτ1 (n := 4)
    calc
      _ = τ^4*τ^4 := by ring
      _ ≤ τ^4*1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := mul_one _
  have hτ81 : τ^8 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have hE : resetReferenceMean l E ≤ D*τ^8 :=
    reset_pool_drift_eighth v a d τ l hd hl hτ hsmall hscore hnorm hcenter
      n₀ hK hn₀ hpop hcap ha hdτ hvariance
  unfold poolGridErrorMoment
  refine (reset_reference_mono l hl.le _
    (fun z : Z => 128*(1+u)^12*(B*τ^4*(1+E z)+E z)) ?_).trans ?_
  · intro z
    let S := slotSet K (Finset.range z.1.val)
    have hS : Finset.range z.1.val ⊆ Finset.range K :=
      Finset.range_subset_range.mpr ((Nat.le_of_lt_succ z.1.isLt).trans hK)
    have hsum : (∑ i : S, (max (poolSlot v i.val.val z.2) 0)^2) =
        ∑ j ∈ Finset.range z.1.val, (max (poolSlot v j z.2) 0)^2 := by
      change (∑ i : S, (fun j : Fin K => (max (poolSlot v j.val z.2) 0)^2) i.val) = _
      calc
        _ = ∑ j ∈ S, (max (poolSlot v j.val z.2) 0)^2 :=
          Finset.sum_coe_sort S (fun j : Fin K => (max (poolSlot v j.val z.2) 0)^2)
        _ = _ := by
          conv_rhs => rw [← slotSet_map hS, Finset.sum_map]
          rfl
    have h := grid_forward_pool_eighth_fixed v τ rate hτ hτ1 hrate hrateτ hscore n t ht ht0 hclip S z.2
    simp only [hsum] at h
    exact h
  · let W := 128*(1+u)^12
    have hf : (fun z : Z => 128*(1+u)^12*(B*τ^4*(1+E z)+E z)) =
        W • ((B*τ^4) • ((fun _ : Z => 1)+E)+E) := by
      funext z
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,W]
    rw [hf]
    rw [map_smul,map_add,map_smul,map_add,reset_reference_const,smul_eq_mul,smul_eq_mul]
    have hEa : resetReferenceMean l E ≤ D := hE.trans
      ((mul_le_mul_of_nonneg_left hτ81 hD).trans_eq (mul_one _))
    have hEb : resetReferenceMean l E ≤ D*τ^4 := hE.trans
      (mul_le_mul_of_nonneg_left hτ84 hD)
    have h := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hEa)
        (mul_nonneg hB (show 0 ≤ τ^4 by positivity))) hEb
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ W by dsimp [W]; positivity)).trans_eq ?_
    dsimp [W,B,D,rate,u]
    ring

end
end WindowMerge
