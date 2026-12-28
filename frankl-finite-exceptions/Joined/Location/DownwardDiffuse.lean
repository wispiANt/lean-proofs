module

public import Joined.Location.DownwardMesh

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The shorter-mesh normalized energy is close to the original
normalized energy, uniformly in the relative width change. -/
theorem downward_mesh_norm_gap {l L k : ℕ} (hl : 0 < l) (hL : l ≤ L)
    (hk : 0 < k) (v : Fin L → ℝ) (hv : Monotone v) :
    let u := downwardMeshScore (l := l) (hl.trans_le hL) v
    let E := (k:ℝ)/L*(∑ j,v j^2)
    (√((k:ℝ)/l*(∑ j,u j^2))-√E)^2 ≤ 12*((L-l:ℕ):ℝ)/l*E := by
  intro u E
  have hL₀ : 0 < L := hl.trans_le hL
  let w := refineStep hL₀ l v
  have h := embedding_mesh_norm_comparison hl hL w (refine_step_monotone hL₀ l v hv)
  change (√((∑ i : Fin l,u i^2)/l)-
    √((∑ j : Fin L,(targetMeshMean (l := l) w j)^2)/L))^2 ≤ _ at h
  have hQ (j : Fin L) : targetMeshMean (l := l) w j = v j := target_mesh_of_step hl hL₀ v j
  simp_rw [hQ] at h
  have hW : (∑ j ∈ range (l*L),w j^2) = (l:ℝ)*(∑ j,v j^2) := by
    change (∑ j ∈ range (l*L),(fun x : ℝ => x^2) (refineStep hL₀ l v j)) = _
    rw [Nat.mul_comm l L,refine_step_sum hL₀ hl v (fun x => x^2)]
  rw [hW] at h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hL' : (0:ℝ) < L := by exact_mod_cast hL₀
  have h' := mul_le_mul_of_nonneg_left h hk'.le
  have he (U V : ℝ) :
      (k:ℝ)*(√U-√V)^2 = (√((k:ℝ)*U)-√((k:ℝ)*V))^2 := by
    rw [Real.sqrt_mul hk'.le,Real.sqrt_mul hk'.le,← mul_sub,mul_pow,Real.sq_sqrt hk'.le]
  rw [he,show (k:ℝ)*((∑ i : Fin l,u i^2)/l) = (k:ℝ)/l*(∑ i,u i^2) by ring,
    show (k:ℝ)*((∑ j : Fin L,v j^2)/L) = E by unfold E; ring] at h'
  refine h'.trans_eq ?_
  unfold E
  push_cast
  field_simp

/-- The diffuse approximation of a test transfers asymptotically to a
shorter mesh by uniform insertion. Exact unit variance is not needed. -/
theorem diffuse_insertion_limit {l L k : ℕ → ℕ}
    (hL : ∀ i, 0 < L i) (hKL : ∀ᶠ i in atTop, 0 < k i ∧ k i < l i ∧ l i ≤ L i)
    (f : (i : ℕ) → Test (L i)) (v : (i : ℕ) → Fin (L i) → ℝ)
    (hv : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ j,v i j) = 0)
    (hE : Tendsto (fun i => (k i:ℝ)/L i*(∑ j,(v i j)^2)) atTop (𝓝 1))
    (hDiff : Tendsto (fun i => expectation (slice (L i) (k i))
      (fun X => |f i X-halfspaceScore (v i) X|)) atTop (𝓝 0))
    (hBall : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      expectation (slice (L i) (k i)) (fun X => if |score (v i) X| ≤ δ then (1:ℝ) else 0) ≤ C*δ)
    (hη : Tendsto (fun i => ((L i-l i:ℕ):ℝ)/l i) atTop (𝓝 0)) :
    Tendsto (fun i => expectation (slice (l i) (k i))
      (fun X => |insertionTest (f i) X-halfspaceScore (downwardMeshScore (hL i) (v i)) X|)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBall⟩ := hBall
  apply Metric.tendsto_nhds.2
  intro ρ hρ
  let δ := ρ/(4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C*δ = ρ/4 := by dsimp [δ]; field_simp
  have h₁ := hDiff.eventually (gt_mem_nhds (show 0 < ρ/4 by positivity))
  have h₂ := ((hη.mul hE).const_mul 14).eventually
    (gt_mem_nhds (show 14*((0:ℝ)*1) < (ρ/4)*δ^2 by rw [zero_mul,mul_zero]; positivity))
  filter_upwards [h₁,h₂,hBall δ hδ,hKL,hv] with i hFit hLen hBand hK hi
  have h := downward_halfspace_transfer hK.1 hK.2.1 hK.2.2 (f i) (v i) hi.1 hi.2 δ hδ
  have hLen' : 14*((L i-l i:ℕ):ℝ)/l i*((k i:ℝ)/L i*(∑ j,(v i j)^2))/δ^2 < ρ/4 := by
    apply (div_lt_iff₀ (by positivity)).2
    have hLen' : 14*(((L i-l i:ℕ):ℝ)/l i*((k i:ℝ)/L i*(∑ j,(v i j)^2))) < ρ/4*δ^2 := hLen
    simpa only [← mul_assoc,mul_div_assoc] using hLen'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by
    unfold expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))]
  rw [he] at hBand
  have hFit' : expectation (slice (L i) (k i)) (fun X => |f i X-halfspaceScore (v i) X|) < ρ/4 := hFit
  refine h.trans_lt ?_
  linarith only [hFit',hBand,hLen',hρ]

end Window.Location

namespace Window.Location

open Filter Finset
open scoped Topology

/-- Downward averaging retains the unit limiting energy on any mesh
whose relative length change tends to zero. -/
theorem downward_mesh_energy_limit {l L d : ℕ → ℕ} (hL : ∀ i, 0 < L i)
    (hDims : ∀ᶠ i in atTop, 0 < d i ∧ 0 < l i ∧ l i ≤ L i)
    (v : (i : ℕ) → Fin (L i) → ℝ)
    (hV : ∀ᶠ i in atTop, Monotone (v i))
    (hE : Tendsto (fun i => (d i:ℝ)/L i*(∑ j,(v i j)^2)) atTop (𝓝 1))
    (hLen : Tendsto (fun i => ((L i-l i:ℕ):ℝ)/l i) atTop (𝓝 0)) :
    let u i := downwardMeshScore (l := l i) (hL i) (v i)
    Tendsto (fun i => (d i:ℝ)/l i*(∑ j,(u i j)^2)) atTop (𝓝 1) := by
  intro u
  let A i := (d i:ℝ)/L i*(∑ j,(v i j)^2)
  let B i := (d i:ℝ)/l i*(∑ j,(u i j)^2)
  have hNon i : 0 ≤ B i := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hB : Tendsto (fun i => √(B i)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ρ hρ
    have hTop := ((hLen.mul hE).const_mul 12).eventually
      (gt_mem_nhds (show 12*((0:ℝ)*1) < (ρ/2)^2 by rw [zero_mul,mul_zero]; positivity))
    have hA := (Real.continuous_sqrt.continuousAt.tendsto.comp hE).eventually
      (Metric.ball_mem_nhds (√(1:ℝ)) (show 0 < ρ/2 by positivity))
    filter_upwards [hDims,hV,hTop,hA] with i hi hv ht ha
    have hGap := downward_mesh_norm_gap hi.2.1 hi.2.2 hi.1 (v i) hv
    have hGap' : (√(B i)-√(A i))^2 < (ρ/2)^2 := hGap.trans_lt (by
      have ht' : 12*(((L i-l i:ℕ):ℝ)/l i*A i) < (ρ/2)^2 := ht
      change 12*((L i-l i:ℕ):ℝ)/l i*A i < (ρ/2)^2
      simpa only [mul_assoc,mul_div_assoc] using ht')
    have hb : dist (√(B i)) (√(A i)) < ρ/2 := by
      rw [Real.dist_eq,← sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      exact hGap'
    have ha' : dist (√(A i)) 1 < ρ/2 := by simpa only [Function.comp_def,Real.sqrt_one] using ha
    exact (dist_triangle _ _ _).trans_lt (by linarith only [hb,ha'])
  have h := hB.pow 2
  simp_rw [Real.sq_sqrt (hNon _),one_pow] at h
  exact h

/-- A diffuse coefficient maximum stays diffuse under downward averaging. -/
theorem downward_mesh_max_limit {l L : ℕ → ℕ} (hL : ∀ i, 0 < L i)
    (v : (i : ℕ) → Fin (L i) → ℝ) (hV : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0)) :
    Tendsto (fun i => maxAbs (downwardMeshScore (l := l i) (hL i) (v i))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold maxAbs; positivity)
    (Eventually.of_forall fun i => ?_) hV
  have hMax (x : Fin (L i)) : |v i x| ≤ maxAbs (v i) := by
    have hh := le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
    simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hh
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro j _
  exact (Real.toNNReal_mono (downward_mesh_score_bound (hL i) (v i) _ hMax j)).trans
    (by simp only [maxAbs,Real.toNNReal_coe]; exact le_rfl)

end Window.Location
