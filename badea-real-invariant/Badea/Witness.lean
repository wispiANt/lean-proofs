module

public import Badea.StageTransfer

@[expose] public section
open Filter Topology
namespace Badea

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem unbounded_witness
    (V : ∀ n, E n →ₗᵢ[ℝ] E (n+1))
    (J : ∀ n, E n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] E n)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x) (hp : ∀ n x, P n (J n x) = x)
    (A B R : ∀ n, E n →L[ℝ] E n)
    (hAB : ∀ n, A n * R n = B n)
    (hR : ∀ n x, R (n+1) (V n x) = V n (R n x))
    (hbig : ∀ n : ℕ, ∃ x : E (n+1), x ≠ 0 ∧ (n:ℝ)*‖x‖ ≤ ‖R (n+1) x‖)
    (T C : H →L[ℝ] H)
    (ht : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (A n) x) atTop (𝓝 (T x)))
    (hc : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (B n) x) atTop (𝓝 (C x))) :
    ∀ K : ℝ, ∃ x y : H, K * ‖x‖ < ‖y‖ ∧ T y = C x := by
  intro K
  obtain ⟨k,hk⟩ := exists_nat_gt K
  obtain ⟨v,hv,hv'⟩ := hbig k
  let x := J (k+1) v
  let y := J (k+1) (R (k+1) v)
  refine ⟨x,y,?_,?_⟩
  · unfold x y
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact (mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr hv)).trans_le hv'
  have h (n : ℕ) (hn : k+1 ≤ n) : ∃ w : E n, J n w = x ∧ J n (R n w) = y := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨v,rfl,rfl⟩
    | succ n _ ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      exact ⟨V n w,(hJ n w).trans hw, by rw [hR,hJ,hw']⟩
  apply tendsto_nhds_unique (ht y)
  apply (hc x).congr'
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain ⟨w,hw,hw'⟩ := h n hn
  rw [← hw, ← hw', extendStage_at _ _ (hp n), extendStage_at _ _ (hp n), ← hAB]
  rfl

end Badea
