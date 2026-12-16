module

public import Zhao.Polar
public import Zhao.Model

@[expose] public section

/-! Quantitative intertwining including leakage out of the model space. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

def error (A : Op K d) (B : Op K n) (T : V K n →ₗᵢ[K] V K d) :=
  ‖A.comp T.toContinuousLinearMap - T.toContinuousLinearMap.comp B‖

lemma rank_dist (T : V K n →ₗᵢ[K] V K d) (a : V K d) (b x : V K n)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖proj a (T x) - T (proj b x)‖ ≤ 2 * ‖a - T b‖ * ‖x‖ := by
  have e : proj a (T x) - T (proj b x) =
      ⟪a,T x⟫_K • (a - T b) + ⟪a - T b,T x⟫_K • T b := by
    rw [inner_sub_left, T.inner_map_map, proj, proj, rankOne_apply, rankOne_apply, map_smul,
      smul_sub, sub_smul]
    abel
  have h : ‖⟪a,T x⟫_K‖ ≤ ‖x‖ := (norm_inner_le_norm _ _).trans
    (by rw [T.norm_map]; simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg x))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, T.norm_map]
  have h' := norm_inner_le_norm (𝕜 := K) (a - T b) (T x)
  rw [T.norm_map] at h'
  nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (a-T b)),
    mul_le_mul_of_nonneg_right h' (norm_nonneg b),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg (a-T b)) (norm_nonneg x))]

variable {A : Fin n → Op K d} {v : V K d}
namespace Frame
variable (f : Frame A v) {t : ℝ}

lemma qdiff (e : V K n) (hflat : ∀ i, ⟪e,basis K n i⟫_K = (Real.sqrt (1/(n:ℝ)) : K))
    (ht : 0 ≤ t)
    (hw : ∀ x, ⟪e,x⟫_K = 0 → ‖x‖^2 - ‖f.W x‖^2 ≤ (5*t)^2 * ‖x‖^2)
    (i j : Fin n) : |f.q i - f.q j| ≤ 10*t := by
  let x := basis K n i - basis K n j
  have hx : ⟪e,x⟫_K = 0 := by unfold x; rw [inner_sub_right, hflat, hflat, sub_self]
  have h2 : ‖x‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [OrthonormalBasis.norm_eq_one, OrthonormalBasis.norm_eq_one]; norm_num
  have he : ‖⟪v,f.F x⟫_K‖ = |f.q i - f.q j| := by
    rw [norm_inner_symm]
    simp only [x, F, map_sub, synth_apply, inner_sub_left, f.av]
    rw [← ofReal_sub, norm_ofReal]
  have h := hw x hx
  rw [W, comp_apply, perp_sq f.unit, he] at h
  apply norm_from_sq _ (by positivity)
  nlinarith only [h, pow_le_pow_left₀ (norm_nonneg _) (f.con x) 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg (5*t))]

lemma close (hn : 1 ≤ n) (T : V K n →ₗᵢ[K] V K d) (hte : T (flat K n) = v)
    (ht : 0 ≤ t) (hwe : ‖f.W (flat K n)‖ ≤ 3*t)
    (hc : ∀ x, ⟪flat K n,x⟫_K = 0 → ‖f.W x - T x‖ ≤ 5*t * ‖x‖)
    (hq : ∀ i, |f.q i - coef n (1/2)| ≤ 12*t) (i : Fin n) :
    ‖f.a i - T (u K n (1/2) i)‖ ≤ 20*t := by
  let e := flat K n
  let b := basis K n i
  have he := flat_unit (K := K) hn
  have hb : ‖b‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have h1 := hc (perp e b) (perp_orth he b)
  have h2 : ‖⟪e,b⟫_K‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [hb, show ‖e‖ = 1 from he, one_mul])
  have ha : f.a i = f.W b + (f.q i : K) • v := by
    have h : ⟪v,f.a i⟫_K = (f.q i : K) := by rw [← inner_conj_symm, f.av, conj_ofReal]
    simp only [W, comp_apply, b, F, synth_apply, perp_apply, h, sub_add_cancel]
  have hx : f.a i - T (u K n (1/2) i) =
      (f.W (perp e b) - T (perp e b)) + ⟪e,b⟫_K • f.W e +
        ((f.q i - coef n (1/2) : ℝ) : K) • v := by
    rw [ha, u_eq, map_add, map_smul, hte, ofReal_sub, sub_smul]
    change f.W b + _ - (T (perp e b) + _) = _
    rw [show f.W (perp e b) = f.W b - ⟪e,b⟫_K • f.W e by rw [perp_apply, map_sub, map_smul]]
    abel
  rw [hx]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_ofReal, f.unit, mul_one]
  have h3 : ‖perp e b‖ ≤ 1 := (perp_le he b).trans hb.le
  have h4 : ‖f.W e‖ ≤ 3*t := hwe
  nlinarith only [h1, mul_le_mul_of_nonneg_left h3 ht, hq i,
    mul_le_mul h2 h4 (norm_nonneg _) zero_le_one]

lemma finish (hn : 1 ≤ n) (T : V K n →ₗᵢ[K] V K d) (hte : T (flat K n) = v)
    (ht : 0 ≤ t) (hclose : ∀ i, ‖f.a i - T (u K n (1/2) i)‖ ≤ 20*t)
    (hr : ∀ x, ⟪flat K n,x⟫_K = 0 →
        ‖T x‖^2 - ‖adjoint f.F (T x)‖^2 ≤ (8*t)^2 * ‖x‖^2) (i : Fin n) :
    error (A i) (model K n (1/2) i) T ≤ 60*t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := perp (flat K n) x
  have hy : ‖y‖ ≤ ‖x‖ := perp_le (flat_unit hn) _
  have he := (f.residual i (T y)).trans (hr y (perp_orth (flat_unit hn) x))
  have h0 : A i v = proj (f.a i) v := by rw [proj, rankOne_apply, f.av, f.act]
  have eq : A i (T y) - proj (f.a i) (T y) = A i (T x) - proj (f.a i) (T x) := by
    simp only [y, perp_apply, map_sub, map_smul, hte, h0]
    abel
  rw [eq, ← mul_pow] at he
  have hu : ‖u K n (1/2) i‖ ≤ 1 := by
    apply norm_from_sq _ zero_le_one
    rw [u_sq hn (by norm_num)]
    norm_num
  change ‖A i (T x) - T (proj (u K n (1/2) i) x)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (proj (f.a i) (T x)) _).trans ?_
  apply (add_le_add (norm_from_sq he (by positivity)) (rank_dist T _ _ _ (f.anorm i) hu)).trans
  nlinarith only [mul_le_mul_of_nonneg_left hy ht,
    mul_le_mul_of_nonneg_right (hclose i) (norm_nonneg x), mul_nonneg ht (norm_nonneg x)]
end Frame

/-- Quantitative reducing block, with the prescribed witness and an ambient
operator norm bound (including the component outside the range of T). -/
theorem reducing_block (hn : 2 ≤ n) (ha : Data A) (hv : ‖v‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/(8*(n:ℝ)))
    (hl : endpoint n - δ^2 ≤ loss A v) :
    ∃ T : V K n →ₗᵢ[K] V K d, T (flat K n) = v ∧
      ∀ i, error (A i) (model K n (1/2) i) T ≤ 60*n*δ := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by omega
  let t := (n:ℝ)*δ
  let e := flat K n
  have he : ‖e‖ = 1 := flat_unit hn1
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/8 := by
    rw [le_div_iff₀ (by positivity)] at hs
    unfold t
    linarith
  obtain ⟨f⟩ := frame_exists ha hv
  obtain ⟨G, p, D, hg, hD, hp, htr, hflat, heq⟩ := f.witness
  rw [f.wloss, heq] at hl
  have h : Near f.q p D δ := ⟨hn',hδ,ht',f.nonneg,hD,f.qs,hp,hl⟩
  have hv' : 1 - ‖G e‖^2 ≤ 8*t^2 := by
    unfold e t
    linarith only [h.variance, hflat]
  have hwe : ‖f.W e‖ ≤ 3*t := by
    rw [hg, he] at hv'
    exact norm_from_sq (by nlinarith) (by positivity)
  have htr' : energy (G.comp (perp e)) ≤ (5*t)^2 := by
    rw [energy_perp G he, htr]
    unfold t at *
    nlinarith only [h.traceD, hp, hv', sq_nonneg ((n:ℝ)*δ)]
  have hw (x) (hx : ⟪e,x⟫_K = 0) : ‖x‖^2 - ‖f.W x‖^2 ≤ (5*t)^2 * ‖x‖^2 := by
    have hh := (energy_le (G.comp (perp e)) x).trans (mul_le_mul_of_nonneg_right htr' (sq_nonneg _))
    rwa [comp_apply, perp_apply, hx, zero_smul, sub_zero, hg] at hh
  obtain ⟨T, hte, hc⟩ := f.correct he ht ht' hw
  have hq := h.coordinate (coef n (1/2)) (by unfold coef; positivity)
    (by rw [coef_sq (by norm_num)]; ring) (f.qdiff e flat_ip ht hw)
  have hcl := f.close hn1 T hte ht hwe (fun x hx => (hc x hx).1) hq
  refine ⟨T, hte, fun i => ?_⟩
  rw [mul_assoc]
  exact f.finish hn1 T hte ht hcl (fun x hx => (hc x hx).2) i

end Zhao
