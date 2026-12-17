module

public import Badea.Averaging
public import Badea.ConcreteSlots

@[expose] public section

/-! Realization of the two scaled endpoint projections and the pairing formula
in the distorted real geometry. -/
open IspMinimal
open scoped InnerProductSpace
noncomputable section
namespace Badea

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ} (g : Geometry K)
    (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)

def realTests (t : K →L[ℂ] K) : Set (g.embed.range →L[ℝ] g.embed.range) :=
  {D | ∃ A ∈ Alg2 t, ‖realize g A‖ ≤ 1 ∧ realize g A = D}

theorem realTests_zero (t : K →L[ℂ] K) : 0 ∈ realTests g t := by
  exact ⟨0, zero_mem_Alg2 t, realize_bound g _ zero_le_one (by simp), map_zero _⟩

def slotProjection (P : Pw d K →L[ℂ] K) :
    (slots g φ l).embed.range →L[ℝ] g.embed.range :=
  letI := (chart (slots g φ l)).finiteDimensional
  LinearMap.toContinuousLinearMap ((chart g).toLinearMap.comp
    ((P.restrictScalars ℝ).toLinearMap.comp (chart (slots g φ l)).symm.toLinearMap))

theorem slotProjection_apply (P : Pw d K →L[ℂ] K) (x : Pw d K) :
    slotProjection g φ l P (chart (slots g φ l) x) = chart g (P x) := by
  change chart g (P ((chart (slots g φ l)).symm (chart (slots g φ l) x))) = _
  rw [LinearEquiv.symm_apply_apply]

variable (hd : 1 ≤ d) (h₀ : l 0 = 0) (h₁ : l (Fin.last d) = 0)

def slotIncl (hd : 1 ≤ d) (h₀ : l 0 = 0) (h₁ : l (Fin.last d) = 0) :
    g.embed.range →ₗᵢ[ℝ] (slots g φ l).embed.range where
  toLinearMap := (chart (slots g φ l)).toLinearMap.comp
    (((Vmap d K).restrictScalars ℝ).toLinearMap.comp (chart g).symm.toLinearMap)
  norm_map' v := by
    obtain ⟨x,rfl⟩ := (chart g).surjective v
    change ‖chart (slots g φ l) (Vmap d K ((chart g).symm (chart g x)))‖ = _
    rw [LinearEquiv.symm_apply_apply]
    exact endpoint_isometry g φ l hd h₀ h₁ x

include hd h₀ h₁ in
omit [FiniteDimensional ℂ K] in
theorem slotIncl_apply (x : K) :
    slotIncl g φ l hd h₀ h₁ (chart g x) = chart (slots g φ l) (Vmap d K x) := by
  change chart (slots g φ l) (Vmap d K ((chart g).symm (chart g x))) = _
  rw [LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℂ K] in
include hd h₀ h₁ in
theorem endpoint_energy (v : Pw d K) :
    ‖g.embed (Vminus d K v)‖ ^ 2 + ‖g.embed (Vplus d K v)‖ ^ 2 ≤
      2 * ‖(slots g φ l).embed v‖ ^ 2 := by
  have hr : 0 ≤ Real.sqrt 2 := by positivity
  rw [Vminus_apply, Vplus_apply, slots_sq]
  simp only [sq2, Complex.coe_smul, map_smul, norm_smul, mul_pow,
    Real.norm_of_nonneg hr, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : ∑ i ∈ ({0, Fin.last d} : Finset (Fin (d+1))), weight g φ (l i) (v i) ≤
      ∑ i, weight g φ (l i) (v i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intros; unfold weight; positivity)
  simpa [Finset.sum_pair (zero_ne_last hd), h₀, h₁, weight, zero_ne_last hd] using hs

set_option synthInstance.maxHeartbeats 160000 in
def slotSplit (hd : 1 ≤ d) (h₀ : l 0 = 0) (h₁ : l (Fin.last d) = 0) :
    EndSplit g.embed.range (slots g φ l).embed.range where
  incl := slotIncl g φ l hd h₀ h₁
  left := slotProjection g φ l (Vminus d K)
  right := slotProjection g φ l (Vplus d K)
  left_incl v := by
    obtain ⟨x,rfl⟩ := (chart g).surjective v
    rw [slotIncl_apply, slotProjection_apply, Vminus_Vmap hd]
  right_incl v := by
    obtain ⟨x,rfl⟩ := (chart g).surjective v
    rw [slotIncl_apply, slotProjection_apply, Vplus_Vmap hd]
  energy v := by
    obtain ⟨x,rfl⟩ := (chart (slots g φ l)).surjective v
    rw [slotProjection_apply, slotProjection_apply]
    exact endpoint_energy g φ l hd h₀ h₁ x

omit [FiniteDimensional ℂ K] in
theorem graph_inner_zero (x y : K) :
    ⟪graph g φ 0 x, graph g φ 0 y⟫_ℝ = ⟪g.embed x, g.embed y⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪g.embed x, g.embed y⟫_ℝ + ⟪(0 : ℝ) * (φ x).re, (0 : ℝ) * (φ y).re⟫_ℝ = _
  simp

omit [FiniteDimensional ℂ K] in
include hd h₀ h₁ in
theorem endPair_inner (A B : K →L[ℂ] K) (v w : Pw d K) :
    ⟪(slots g φ l).embed (endPair d A B v), (slots g φ l).embed w⟫_ℝ =
      ⟪g.embed (A (v 0)), g.embed (w 0)⟫_ℝ +
      ⟪g.embed (B (v (Fin.last d))), g.embed (w (Fin.last d))⟫_ℝ := by
  change ⟪(WithLp.toLp 2 fun i => graph g φ (l i) (endPair d A B v i) :
    PiLp 2 (fun _ : Fin (d+1) => WithLp 2 (g.H × ℝ))),
    WithLp.toLp 2 (fun i => graph g φ (l i) (w i))⟫_ℝ = _
  rw [PiLp.inner_apply, Finset.sum_eq_add_of_mem 0 (Fin.last d)
    (Finset.mem_univ _) (Finset.mem_univ _) (zero_ne_last hd)]
  · simp [endPair, (zero_ne_last hd).symm, h₀, h₁, graph_inner_zero, -WithLp.prod_inner_apply]
  · intro j _ hj
    simp [endPair, hj.1, hj.2]

omit [FiniteDimensional ℂ K] in
theorem scaled_inner (A : K →L[ℂ] K) (v w : K) :
    ⟪g.embed (A (sq2 • v)), g.embed (sq2 • w)⟫_ℝ =
      2 * ⟪g.embed (A v), g.embed w⟫_ℝ := by
  rw [map_smul A]
  simp only [map_smul, sq2, Complex.coe_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem realize_chart (A : K →L[ℂ] K) (x : K) :
    realize g A (chart g x) = chart g (A x) := represented_apply g A x

include hd h₀ h₁ in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem slotSplit_places (t : K →L[ℂ] K) (s : Pw d K →L[ℂ] Pw d K) (δ : ℝ)
    (hp : ∀ A ∈ Alg2 t, ‖realize g A‖ ≤ 1 → ∀ B ∈ Alg2 t, ‖realize g B‖ ≤ 1 →
      ∃ T ∈ Alg2 s, ‖realize (slots g φ l) T‖ ≤ 1 ∧
      ‖realize (slots g φ l) T - realize (slots g φ l) (endPair d A B)‖ < δ) :
    (slotSplit g φ l hd h₀ h₁).Places (realTests g t) (realTests (slots g φ l) s) δ := by
  apply EndSplit.places_of_norm
  rintro _ ⟨A,hA,hAn,rfl⟩ _ ⟨B,hB,hBn,rfl⟩
  obtain ⟨T,hT,hTn,he⟩ := hp A hA hAn B hB hBn
  refine ⟨_, ⟨T,hT,hTn,rfl⟩, _, he.le, ?_⟩
  intro v w
  obtain ⟨x,rfl⟩ := (chart (slots g φ l)).surjective v
  obtain ⟨y,rfl⟩ := (chart (slots g φ l)).surjective w
  simp only [slotSplit, slotProjection_apply, realize_chart, Vminus_apply, Vplus_apply]
  change ⟪(slots g φ l).embed (endPair d A B x), (slots g φ l).embed y⟫_ℝ =
    (⟪g.embed (A (sq2 • x 0)), g.embed (sq2 • y 0)⟫_ℝ +
     ⟪g.embed (B (sq2 • x (Fin.last d))), g.embed (sq2 • y (Fin.last d))⟫_ℝ) / 2
  rw [endPair_inner g φ l hd h₀ h₁, scaled_inner, scaled_inner]
  ring

private theorem near_anchor {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s : EndSplit E F)
    (a : E) (ha : 7/8 ≤ ‖a‖) (ha' : ‖a‖ ≤ 1)
    (v : F) (hv : ‖v - s.incl a‖ ≤ 1/4) :
    ‖v‖ ≤ 2 ∧ 1/2 ≤ ‖s.left v‖ ∧ 1/2 ≤ ‖s.right v‖ := by
  have h := (s.energy_sub v a).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by norm_num))
  have hu := norm_sub_norm_le v (s.incl a)
  rw [s.incl.norm_map] at hu
  have hl : ‖s.left v - a‖ ≤ 3/8 := by nlinarith [sq_nonneg ‖s.right v - a‖]
  have hr : ‖s.right v - a‖ ≤ 3/8 := by nlinarith [sq_nonneg ‖s.left v - a‖]
  rw [norm_sub_rev] at hl hr
  exact ⟨by linarith, by linarith [norm_sub_norm_le a (s.left v)],
    by linarith [norm_sub_norm_le a (s.right v)]⟩

omit [FiniteDimensional ℂ K] in
private theorem unscale_slot (v : K) (h : 1/2 ≤ ‖g.embed (sq2 • v)‖) :
    1/4 ≤ ‖g.embed v‖ := by
  rw [sq2, Complex.coe_smul, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (g.embed v))]

include hd h₀ h₁ in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem slotSplit_reach (s : Pw d K →L[ℂ] Pw d K) (μ : ℝ)
    (h : ∀ v w : Pw d K, ‖(slots g φ l).embed v‖ ≤ 2 → ‖(slots g φ l).embed w‖ ≤ 2 →
      1/4 ≤ ‖g.embed (v 0)‖ → 1/4 ≤ ‖g.embed (w (Fin.last d))‖ →
      ∃ A ∈ Alg2 s, ‖realize (slots g φ l) A‖ ≤ 1 ∧
        μ ≤ ⟪(slots g φ l).embed w, (slots g φ l).embed (A v)⟫_ℝ)
    (a b : g.embed.range) (ha : 7/8 ≤ ‖a‖) (ha' : ‖a‖ ≤ 1)
    (hb : 7/8 ≤ ‖b‖) (hb' : ‖b‖ ≤ 1)
    (v w : (slots g φ l).embed.range)
    (hv : ‖v - (slotSplit g φ l hd h₀ h₁).incl a‖ ≤ 1/4)
    (hw : ‖w - (slotSplit g φ l hd h₀ h₁).incl b‖ ≤ 1/4) :
    ∃ D ∈ realTests (slots g φ l) s, μ ≤ ⟪D v,w⟫_ℝ := by
  obtain ⟨x,rfl⟩ := (chart (slots g φ l)).surjective v
  obtain ⟨y,rfl⟩ := (chart (slots g φ l)).surjective w
  obtain ⟨hx,hl,_⟩ := near_anchor (slotSplit g φ l hd h₀ h₁) a ha ha' _ hv
  obtain ⟨hy,_,hr⟩ := near_anchor (slotSplit g φ l hd h₀ h₁) b hb hb' _ hw
  simp only [slotSplit, slotProjection_apply, Vminus_apply, Vplus_apply] at hl hr
  obtain ⟨A,hA,hAn,hp⟩ := h x y hx hy
    (unscale_slot g (x 0) hl) (unscale_slot g (y (Fin.last d)) hr)
  refine ⟨_, ⟨A,hA,hAn,rfl⟩, ?_⟩
  rw [realize_chart, real_inner_comm]
  exact hp

end Badea
