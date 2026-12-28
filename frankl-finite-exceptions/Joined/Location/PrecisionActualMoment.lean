module

public import Joined.Location.PrecisionActualCoupling

@[expose] public section

namespace Window.Location

open Finset

theorem precision_cast_score_row {n m : ℕ} (he : n = m) (v : Fin m → ℝ) (X : Row n) :
    score v (precisionCastRow he X) = score (precisionCastCoefficients he.symm v) X := by subst m; rfl

theorem precision_cast_residual {n : ℕ} {a : Parameters} (he : n = a.n) (b : Split a)
    (q : PrecisionScore n) (X : Row n) :
    (cast (congrArg PrecisionScore he) q).residual b (precisionCastRow he X) =
      score q.coeff X-((prefixCount b.m X:ℝ)-b.K)+q.intercept := by
  cases a
  dsimp at he
  subst n
  unfold PrecisionScore.residual Split.offset
  push_cast
  rfl

theorem precision_cast_score_centered {n m : ℕ} (he : n = m) (v : Fin n → ℝ)
    (hv : ∑ x,v x = 0) : ∑ x,precisionCastCoefficients he v x = 0 := by subst m; exact hv

set_option maxHeartbeats 1700000 in
/-- The actual joint rows transport the two score normalizations with
a conditional squared error controlled by the mesh change. -/
theorem precision_actual_fiber_moment (a : Parameters) (K h : ℕ) (j : ℤ)
    (v : Fin (a.r*a.d) → ℝ) (hv : Monotone v) (hv₀ : ∑ x,v x = 0)
    (hr : 0 < a.r) (hd : 0 < a.d)
    (hm : (Split.pure a K).m ≤ a.n)
    (hm' : (Split.pure (auxiliaryParameters a h) K).m ≤ a.r*a.d)
    (hGeom : let b := Split.pure a K; let b' := Split.pure (auxiliaryParameters a h) K
      let k := precisionFirstRank K j; let l := precisionLastRank b.g j
      b'.m ≤ b.m ∧ b.N ≤ b'.N ∧ 0 < k ∧ k < b'.m ∧ 0 < l ∧ l < b.N ∧
      k+l = a.d ∧ (k:ℝ)/b'.m ≤ 4/(a.r:ℝ) ∧ (l:ℝ)/b'.N ≤ 4/(a.r:ℝ))
    (hD : 0 < precisionPartSlope (Split.pure (auxiliaryParameters a h) K).m v) :
    let b := Split.pure a K
    let b' := Split.pure (auxiliaryParameters a h) K
    let D := precisionPartSlope b'.m v
    let V := precisionPartVariance b'.m a.r v
    let q := precisionOriginalWitness a K h v
    expectation (precisionActualFiber a K h j) (fun p =>
      (score v (precisionActualAuxiliary a K h p)-D*q.residual b (precisionActualOriginal a K h p))^2) ≤
      112*(((b.m-b'.m:ℕ):ℝ)/b'.m+((b'.N-b.N:ℕ):ℝ)/b.N)*V := by
  intro b b' D V w
  let k := precisionFirstRank K j
  let l := precisionLastRank b.g j
  obtain ⟨hM,hN,hk,hkm,hl,hlN,hkl,hRates⟩ := hGeom
  let h₀ := ((a.t-h:ℕ):ℝ)/a.r
  have e : b.m+b.N = a.n := Nat.add_sub_of_le hm
  have e' : b'.m+b'.N = a.r*a.d := Nat.add_sub_of_le hm'
  have hi := hk.trans hkm
  have ho := hl.trans hlN
  let u := precisionCastCoefficients e'.symm v
  let q := precisionRescaledWitness (m := b.m) (N := b.N) hi (ho.trans_le hN) u a.r h₀
  have hw : w = cast (congrArg PrecisionScore e) q :=
    precision_original_witness_eq a K h v hm hm' hi (ho.trans_le hN)
  have hSl : precisionPartSlope b'.m u = D := precision_cast_coefficients_slope _ _ _
  have hVa : precisionPartVariance b'.m (a.r:ℝ) u = V := precision_cast_coefficients_variance _ _ _ _
  have hC : ∑ x,u x = 0 := precision_cast_score_centered e'.symm v hv₀
  have hMu : ((k:ℝ)+l)/((b'.m+b'.N:ℕ):ℝ)*b'.m = (K:ℝ)+h₀ := by
    rw [← Nat.cast_add,hkl,e']
    exact auxiliary_prefix_mean a K h hr hd
  have hAux := precision_rescaled_coupling_moment hi hM ho hN hk hkm hl hlN u
    (precision_cast_coefficients_mono e'.symm v hv) hC a.r h₀ K (by exact_mod_cast hr)
    (show 0 < precisionPartSlope b'.m u by rw [hSl]; exact hD) hMu hRates
  change expectation (precisionActualFiber a K h j) (fun p =>
    (score u (precisionAuxRow p)-precisionPartSlope b'.m u*
      (score q.coeff (precisionOriginalRow p)-((k:ℝ)-K)+h₀))^2) ≤ _ at hAux
  rw [hSl,hVa] at hAux
  have hPoint (p : LocationJointPoint a K h) (hp : p ∈ precisionActualFiber a K h j) :
      score v (precisionActualAuxiliary a K h p)-D*w.residual b (precisionActualOriginal a K h p) =
      score u (precisionAuxRow p)-D*(score q.coeff (precisionOriginalRow p)-((k:ℝ)-K)+h₀) := by
    unfold precisionActualAuxiliary precisionActualOriginal
    rw [dite_eq_left hm,dite_eq_left hm']
    change score v (precisionCastRow e' (precisionAuxRow p))-
      D*w.residual b (precisionCastRow e (precisionOriginalRow p)) = _
    rw [precision_cast_score_row e' v (precisionAuxRow p),hw,precision_cast_residual e b q (precisionOriginalRow p)]
    have hk' : p.1.1.card = k := mem_slice.mp (mem_product.mp (mem_product.mp hp).1).1
    have hJ : prefixCount b.m (precisionOriginalRow p) = k := by
      unfold precisionOriginalRow
      rw [join_parts_prefix]
      unfold embeddedRow
      rw [card_map,hk']
    rw [hJ]
    rfl
  have heq : expectation (precisionActualFiber a K h j) (fun p =>
      (score v (precisionActualAuxiliary a K h p)-D*w.residual b (precisionActualOriginal a K h p))^2) =
      expectation (precisionActualFiber a K h j) (fun p =>
        (score u (precisionAuxRow p)-D*(score q.coeff (precisionOriginalRow p)-((k:ℝ)-K)+h₀))^2) := by
    unfold expectation
    exact congrArg (fun z : ℝ => z/_) (sum_congr rfl (fun p hp => congrArg (fun z : ℝ => z^2) (hPoint p hp)))
  exact heq.le.trans hAux

end Window.Location
