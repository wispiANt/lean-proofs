module

public import Joined.Tree.ClippedGroupMean

@[expose] public section

open Finset Window

namespace WindowTree

/-- A one-row clipped partition is exactly the clipped row test. -/
theorem clipped_partition_one_iff {n d low high : ℕ} (D : Family n) (I X : Row n) :
    clippedPartition D I 1 d low high X ↔ clippedRowPass D I d low high X := by
  constructor
  · rintro ⟨R,hR,_,hpass⟩
    have hx : R 0 = X := by
      rw [← hR]
      ext y
      simp only [mem_biUnion,mem_univ,true_and,Fin.exists_fin_one]
    exact hx ▸ hpass 0
  · intro h
    exact ⟨fun _ => X,by ext y; simp,fun i j hij => (hij (Subsingleton.elim i j)).elim,fun _ => h⟩

/-- Above the bottom, the original test and the clipped single-row
test agree on a valid ordered row of the given rank. -/
theorem clipped_single_prefix_above_bottom {m N n K g M L : ℕ}
    (D : Family n) (hD : ∀ X ∈ D, X.card = K+g)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hM : M ≤ K) (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ))
    (hI : (K : ℤ)+z ≤ m) (hO : (g : ℤ)-z ≤ N) (hG : L ≤ g) :
    clippedPartition D (univ.map σ) 1 (K+g) (K-M) (K+L) (chainPool σ τ K g z) ↔
      chainPool σ τ K g z ∈ D := by
  rw [clipped_partition_one_iff]
  have hzi : 0 ≤ (K : ℤ)+z := by have := (mem_Ioc.mp hz).1; omega
  have hzo : 0 ≤ (g : ℤ)-z := by have := (mem_Ioc.mp hz).2; omega
  have hi : ((K : ℤ)+z).toNat ≤ m := by omega
  have ho : ((g : ℤ)-z).toNat ≤ N := by omega
  have he := chainBlock_inside_card (K := K) (g := g) σ τ hd 0 0 z (by simpa using hi)
  rw [chainBlock_zero] at he
  have hl : K-M < ((K : ℤ)+z).toNat := by
    have := (mem_Ioc.mp hz).1
    omega
  have hu : ((K : ℤ)+z).toNat ≤ K+L := by
    have := (mem_Ioc.mp hz).2
    omega
  constructor
  · intro h
    have h' := h.2.2.2
    rw [he] at h'
    exact h'.resolve_left (ne_of_gt hl)
  · intro h
    exact ⟨hD _ h,by rw [he]; exact hl.le,by rwa [he],Or.inr h⟩

end WindowTree

namespace WindowTree

open scoped BigOperators

/-- The power norm used for a merger below completion is the true
centered norm of its clipped integer law. -/
noncomputable def CompletedOrderData.clippedSpread {m N n : ℕ} (A : CompletedOrderData m N n)
    (b : ℕ) (h : ℝ) : ℝ :=
  letI : CharZero ℝ := poolExpectCharZero
  let μ := 𝔼 π, (A.clippedCutoff b π : ℝ)
  (𝔼 π, |(A.clippedCutoff b π : ℝ)-μ|^h)^(1/h : ℝ)

/-- Below a completed group, the centered norm is bounded by its clip
width, uniformly over all orders of the two parts. -/
theorem clipped_group_spread_le {m N n : ℕ} (A : CompletedOrderData m N n)
    (b : ℕ) (h : ℝ) (hh : 0 < h) (hLM : A.L ≤ A.M) :
    0 ≤ A.clippedSpread b h ∧ A.clippedSpread b h ≤ 2*b*A.M := by
  let S := (univ : Finset (OrderPair m N))
  let w : OrderPair m N → ℝ := fun _ => (S.card : ℝ)⁻¹
  let X (π : OrderPair m N) := (A.clippedCutoff b π : ℝ)
  have hc : A.lo b ≤ A.hi b :=
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg A.M)).trans
      (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hw (f : OrderPair m N → ℝ) : (∑ π ∈ S, w π*f π) = 𝔼 π, f π := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [w,S,card_univ,div_eq_mul_inv,← mul_sum]
    ring
  have hn : (∑ π ∈ S, w π) = 1 := by simpa only [mul_one,Fintype.expect_const] using hw (fun _ => 1)
  have hX (π : OrderPair m N) (_ : π ∈ S) : X π ∈ Set.Icc (A.lo b : ℝ) (A.hi b : ℝ) := by
    have h := lastPassing_bounds hc (fun z =>
      clippedPartition A.family (univ.map A.inside) b (A.K+A.g) (A.K-A.M) (A.K+A.L)
        (A.pool b π z))
    exact ⟨Int.cast_le.mpr h.1,Int.cast_le.mpr h.2⟩
  have hbound := clipped_centered_power_norm S w X (A.lo b) (A.hi b) h
    (Int.cast_le.mpr hc) hh (fun _ _ => by dsimp [w]; positivity) hn hX
  unfold centeredPowerNorm weightedPowerNorm at hbound
  simp only [hw] at hbound
  refine ⟨?_,hbound.trans ?_⟩
  · unfold CompletedOrderData.clippedSpread
    exact Real.rpow_nonneg (expect_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  · have hm : (A.L : ℝ) ≤ A.M := Nat.cast_le.mpr hLM
    simp only [CompletedOrderData.hi,CompletedOrderData.lo,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
    nlinarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b)]

/-- The local §24.2 mean error below the first completed group costs
at most C M²/K per row, using only the clip-width moment bounds. -/
theorem clipped_group_mean_charge {m N n : ℕ} (A : CompletedOrderData m N n)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (C h : ℝ) (hC : 0 ≤ C) (hh : 0 < h)
    (hK : 0 < A.K) (hLM : A.L ≤ A.M) :
    C*A.clippedSpread a h*A.clippedSpread b h/(((a+b : ℕ) : ℝ)*A.K) ≤
      ((a+b : ℕ) : ℝ)*(C*(A.M : ℝ)^2/A.K) := by
  have hA := clipped_group_spread_le A a h hh hLM
  have hB := clipped_group_spread_le A b h hh hLM
  rw [Nat.cast_add]
  exact clipped_merger_mean_per_row a b A.K A.M C _ _ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
    (Nat.cast_pos.mpr hK) (by positivity) hC hA.1 hB.1 hA.2 hB.2

end WindowTree
