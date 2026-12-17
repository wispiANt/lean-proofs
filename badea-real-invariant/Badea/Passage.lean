module

public import Badea.Limits
public import Badea.PolyLimit
public import Badea.AveragingLimit
public import Badea.AveragingSlots

@[expose] public section

open Filter Topology Polynomial IspMinimal
open scoped InnerProductSpace
noncomputable section
namespace Badea

def orbitSpan {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T C : H →L[ℝ] H) (x : H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (fun j : ℕ => (T ^ j) (T (T x))) ∪
    Set.range (fun j : ℕ => (T ^ j) (C (T x))))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem orbit_smul (T C : H →L[ℝ] H) (r : ℝ) (x : H) :
    orbitSpan T C (r • x) ≤ orbitSpan T C x := by
  apply Submodule.span_le.mpr
  rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · simp only [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j,rfl⟩))
  · simp only [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j,rfl⟩))

omit [CompleteSpace H] in
private theorem net_error {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E →ₗᵢ[ℝ] H) (A B : E →L[ℝ] E) (Q : H →L[ℝ] H) {r d : ℝ}
    (hr : 0 ≤ r) (hd : d ≤ r) (he : ‖B-A‖ ≤ r)
    (hq : ∀ x, ‖Q (J x) - J (B x)‖ ≤ d * ‖x‖) (x : E) :
    ‖Q (J x) - J (A x)‖ ≤ 3*r*‖x‖ := by
  have h1 := ((B-A).le_opNorm x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [sub_apply] at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub (Q (J x)) (J (B x)) (J (A x))
  rw [← J.map_sub,J.norm_map] at h2
  exact h2.trans ((add_le_add (hq x) h1).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

variable (h : canStep)
  (J : ∀ n, EAt h n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] EAt h n)
  (hj : ∀ n x, J (n+1) (inc h n x) = J n x) (hd : Dense (⋃ n, Set.range (J n)))
  (hP : ∀ n, ‖P n‖ ≤ 1) (hp : ∀ n x, P n (J n x) = x)
  (T C : H →L[ℝ] H)
  (ht : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (U h n) x) atTop (𝓝 (T x)))
  (hc : ∀ x, Tendsto (fun n => extendStage (J n) (P n) (D h n) x) atTop (𝓝 (C x)))

include hp hP
omit [CompleteSpace H] in
theorem extended_U (n : ℕ) : ‖extendStage (J n) (P n) (U h n)‖ ≤ 1 := by
  rw [extendStage_norm _ _ (hp n) (hP n)]
  exact U_norm h n

omit [CompleteSpace H] in
theorem extended_D (n : ℕ) : ‖extendStage (J n) (P n) (D h n)‖ ≤ 2 := by
  rw [extendStage_norm _ _ (hp n) (hP n)]
  exact D_norm h n

include hj hd ht hc
set_option maxHeartbeats 1200000 in
theorem transfer_test (k : ℕ) (A : EAt h k →L[ℝ] EAt h k) (ha : A ∈ tests (stage h k)) :
    ∃ Q : H →L[ℝ] H, ‖Q‖ ≤ 2 ∧
      (∀ x, ‖Q (J k x) - J k (A x)‖ ≤ 3*half k*‖x‖) ∧ ∀ x, Q x ∈ orbitSpan T C x := by
  obtain ⟨p,hp',hb,he⟩ := (test_net (stage h k) (half k) (half_pos k)).choose_spec A ha
  obtain ⟨Q,hq,hw⟩ := poly_limit (stage h) J P hp T C
    (extended_U h J P hP hp) (extended_D h J P hP hp) ht hc p
  have hs (n : ℕ) (hn : k ≤ n) := (edge h n).step (X*p) (tracks_net h k n hn p hp')
  obtain ⟨hQ,hE⟩ := stage_transfer_bounds (inc h) J P hj hd hP hp
    (fun n => op (stage h n) (X*p)) k (loss h) (loss_sum h) (fun n => (loss_pos h n).le)
    (fun n hn => (hs n hn).1) (fun n hn => (hs n hn).2) Q hq
  exact ⟨Q,hQ.trans ((add_le_add hb ((loss_tail h k).trans (half_small k))).trans (by norm_num)),
    net_error (J k) A _ Q (half_pos k).le (loss_tail h k) he hE,hw⟩

set_option maxHeartbeats 1200000 in
theorem separation (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z ∈ orbitSpan T C x, 0 < ⟪z,y⟫_ℝ := by
  have hm := monotone_images (inc h) J hj
  refine averaging_limit (fun n => (edge h n).s) J P hj hP hp (projections_tendsto J P hm hd hP hp)
    (fun n => tests (stage h n)) (loss h) (fun n => (edge h n).μ)
    (fun n => (loss_pos h n).le) ?_ (fun n => (edge h n).positive) ?_
    (fun n => (edge h n).place) (fun n => realTests_zero _ _) (fun n => (edge h n).reach)
    (orbitSpan T C) (transfer_test h J P hj hd hP hp T C ht hc) (orbit_smul T C) x y hx hy
  · intro n
    apply (loss_le h n).trans
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  · intro n
    simpa only [Nat.add_assoc] using loss_margin h n

end Badea
