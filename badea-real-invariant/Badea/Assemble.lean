module

public import Badea.Finite
public import Badea.Link
public import Badea.AveragingSlots

@[expose] public section

/-! Packaging finite distorted blocks as real links in the tower. -/

open IspMinimal Polynomial
namespace Badea

private theorem transfer_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : E →ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E) (B D : F →L[ℝ] F) (r δ : ℝ)
    (hD : ‖D‖ ≤ r) (hc : ∀ x, D (ι x) = ι (A x)) (he : ‖B-D‖ ≤ δ) :
    ‖B‖ ≤ r + δ ∧ ∀ x, ‖B (ι x) - ι (A x)‖ ≤ δ * ‖x‖ := by
  refine ⟨by linarith [norm_sub_norm_le B D], fun x => ?_⟩
  have h := (B-D).le_opNorm (ι x)
  rw [sub_apply, hc, ι.norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

private theorem small_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A T : E →L[ℝ] E) (ht : ‖T‖ ≤ 1) : ‖A * T‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ} (g : Geometry K)
    (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)
    (hd : 1 ≤ d) (h₀ : l 0 = 0) (h₁ : l (Fin.last d) = 0)

include h₀ h₁ in
private theorem endPair_norm (A : K →L[ℂ] K) :
    ‖realize (slots g φ l) (endPair d A A)‖ ≤ ‖realize g A‖ := by
  apply realize_bound _ _ (norm_nonneg (realize g A))
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), slots_sq, mul_pow, slots_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [endPair, coord_apply]
  split_ifs with hj hj'
  · subst j
    simpa [weight, h₀, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (realize_le g A (v 0)) 2
  · subst j
    simpa [weight, h₁, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (realize_le g A (v (Fin.last d))) 2
  · simp [weight]
    positivity

omit [FiniteDimensional ℂ K] in
private theorem endPair_Vmap (A : K →L[ℂ] K) (v : K) :
    endPair d A A (Vmap d K v) = Vmap d K (A v) := by
  rw [← lift_Vmap]
  apply PiLp.ext
  intro i
  rw [endPair, coord_apply, lift_apply]
  split_ifs with h h'
  · rfl
  · rfl
  · rw [Vmap_apply_ne h h', map_zero, map_zero]

include hd h₀ h₁ in
private theorem compatible (A : K →L[ℂ] K) (B : Pw d K →L[ℂ] Pw d K)
    (hB : ∀ v, B (Vmap d K v) = Vmap d K (A v)) (x : g.embed.range) :
    realize (slots g φ l) B (slotIncl g φ l hd h₀ h₁ x) =
      slotIncl g φ l hd h₀ h₁ (realize g A x) := by
  obtain ⟨v,rfl⟩ := (chart g).surjective x
  rw [slotIncl_apply, realize_chart, realize_chart, slotIncl_apply, hB]

include hd h₀ h₁ in
set_option maxHeartbeats 700000 in
private theorem test_transfer (t : K →L[ℂ] K) (hk : ∀ x, φ (t x) = 0)
    (s : Pw d K →L[ℂ] Pw d K) (p : ℂ[X]) (δ : ℝ)
    (hf : ‖realize (slots g φ l) (aeval s (X*p)) -
      realize (slots g φ l) (lift d (aeval t (X*p)))‖ ≤ δ) :
    let G := slots g φ l
    let ι := slotIncl g φ l hd h₀ h₁
    ‖realize G (aeval s (X*p))‖ ≤ ‖realize g (aeval t (X*p))‖ + δ ∧
      ∀ x, ‖realize G (aeval s (X*p)) (ι x) - ι (realize g (aeval t (X*p)) x)‖ ≤ δ * ‖x‖ :=
  transfer_bound _ _ _ _ _ _
    (repeat_opNorm g φ l t hk (X*p) (by simp))
    (compatible g φ l hd h₀ h₁ _ _ (lift_Vmap _)) hf

include hd h₀ h₁ in
set_option maxHeartbeats 700000 in
private theorem phase_transfer (t : K →L[ℂ] K) (ht : ‖realize g t‖ ≤ 1)
    (D : (slots g φ l).embed.range →L[ℝ] (slots g φ l).embed.range) (δ : ℝ)
    (he : ‖D - realize (slots g φ l) (endPair d (Complex.I • t^2) (Complex.I • t^2))‖ ≤ δ) :
    let ι := slotIncl g φ l hd h₀ h₁
    ‖D‖ ≤ ‖realize g (Complex.I • t)‖ + δ ∧
      ∀ x, ‖D (ι x) - ι ((realize g (Complex.I • t) * realize g t) x)‖ ≤ δ * ‖x‖ := by
  have h : realize g (Complex.I • t^2) = realize g (Complex.I • t) * realize g t := by
    rw [← map_mul, smul_mul_assoc, pow_two]
  have hn := endPair_norm g φ l h₀ h₁ (Complex.I • t^2)
  rw [h] at hn
  rw [← h]
  exact transfer_bound _ _ _ _ _ _
    (hn.trans (small_product _ _ ht))
    (compatible g φ l hd h₀ h₁ _ _ (endPair_Vmap _)) he

private theorem stretch_chart (M : ℝ) (u : K) (hu : u ≠ 0)
    (h : M * ‖g.embed u‖ ≤ ‖g.embed (Complex.I • u)‖) :
    ∃ x : g.embed.range, x ≠ 0 ∧ M * ‖x‖ ≤ ‖realize g (Complex.I • 1) x‖ := by
  refine ⟨chart g u, fun he => hu ((chart g).injective (he.trans (map_zero _).symm)), ?_⟩
  rw [realize_chart, smul_apply, one_apply_eq_self]
  exact h

include hd h₀ h₁ in
private theorem rotation_compatible (x : g.embed.range) :
    realize (slots g φ l) (Complex.I • 1) (slotIncl g φ l hd h₀ h₁ x) =
      slotIncl g φ l hd h₀ h₁ (realize g (Complex.I • 1) x) := by
  apply compatible
  intro v
  rw [smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self, map_smul]

open scoped InnerProductSpace

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem canStep_proof : canStep := by
  classical
  intro b M δ F hδ
  obtain ⟨φ,hk,d,hd,l,h₀,h₁,s,hs,hsc,⟨u,hu,hu'⟩,hf,hp,⟨a,ha⟩,μ,hμ,hr⟩ :=
    finite_step b.g b.t b.q b.cyclic b.pos b.small M (F.image (fun p => X*p)) δ hδ
  have hd' : 1 ≤ d := by omega
  have hq : b.q < b.q * (d+1) := by
    rw [Nat.mul_succ]
    have := Nat.mul_pos b.pos hd'
    omega
  let c : Block := ⟨Pw d b.K, slots b.g φ l,s,b.q * (d+1),by omega,hs,hsc⟩
  have hphase := phase_transfer b.g φ l hd' h₀ h₁ b.t b.small.le _ δ ha
  refine ⟨⟨c, ⟨slotSplit b.g φ l hd' h₀ h₁, μ, hμ, hq, ?_, ?_, ?_, ?_, ?_,
    a, hphase.1, hphase.2⟩⟩⟩
  · exact rotation_compatible b.g φ l hd' h₀ h₁
  · exact stretch_chart (slots b.g φ l) M u hu hu'
  · intro p h
    exact test_transfer b.g φ l hd' h₀ h₁ b.t hk s p δ
      (hf (X*p) (Finset.mem_image_of_mem _ h))
  · exact slotSplit_places b.g φ l hd' h₀ h₁ b.t s δ hp
  · exact slotSplit_reach b.g φ l hd' h₀ h₁ s μ hr

end Badea
