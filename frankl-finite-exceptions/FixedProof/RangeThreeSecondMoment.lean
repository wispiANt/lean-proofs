module

public import FixedProof.RangeThreeCutoffApproximation
public import FixedProof.LocationNormalize
public import FixedProof.CutoffCentralData

@[expose] public section

open Finset
open scoped BigOperators Classical Pointwise

namespace Last

/-- The covariance identity at the cut retains the coefficient v(r)
in the upper bound for the normalized score's second moment. -/
theorem Cut.central_score_second {r n m d K t u : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    {c : Fin n → ℝ} (hc : Centred m c) :
    avg n m (fun σ => lin c (chain m d σ K) ^ 2) ≤ (v r + 8 * η) * normSq c := by
  obtain ⟨m1, n1, _, _, _, _, _, _⟩ := cut.shares (by linarith only [cut.η1])
  obtain ⟨vi, vo⟩ := cut.central_variances
  have hi := (abs_le.mp vi).2
  have ho := (abs_le.mp vo).2
  simp only [chain_eq, sq]
  rw [cov_all m1 n1 (start n m d K) c hc]
  unfold normSq
  rw [split_sides (m := m) (fun x => c x ^ 2)]
  simp only [sq]
  rw [mul_add]
  apply add_le_add <;> apply mul_le_mul_of_nonneg_right
  · linarith only [hi]
  · exact sum_nonneg fun _ _ => mul_self_nonneg _
  · linarith only [ho]
  · exact sum_nonneg fun _ _ => mul_self_nonneg _

set_option maxHeartbeats 1250000 in
/-- The upper second-moment estimate needed in the nonvanishing-scale
case of Proposition 64, with any requested coefficient error. -/
theorem range_three_modified_second_upper {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ δ ε : ℝ, 0 < δ → 4 * ((r : ℝ) - 1) * δ ≤ 1 → 0 < ε →
    ∃ T γ : ℝ, 0 < γ ∧
    ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
      (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let S : ℝ := transition r m x.d K x.F δ₀
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      avg x.n m (fun σ => (f.cut σ : ℝ) ^ 2) ≤ v r * (normSq c + ε * S ^ 2) := by
  obtain ⟨C, δp, C0, δp0, norm⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨δa, δa0, approx⟩ := range_three_modified_score_approximation hr hξ0 hξ1
  obtain ⟨_, Td, γd, _, γd0, loc⟩ := normalized_location_scores hr hξ0 hξ1
  have v0 : 0 < v r := v_pos (by exact_mod_cast hr)
  refine ⟨min δp δa, lt_min δp0 δa0, ?_⟩
  intro δ₀ δ00 δsmall δ ε δ0 band ε0
  obtain ⟨Tp, γp, γp0, projData⟩ := norm δ₀ δ00 (δsmall.trans (min_le_left _ _)) 1 one_pos
  let θ := min 1 (v r * ε / (4 * (1 + v r) * C ^ 2))
  have θ0 : 0 < θ := lt_min one_pos (by positivity)
  have θ1 : θ ≤ 1 := min_le_left _ _
  let a := v r * ε / (4 * (1 + 1 / θ))
  have a0 : 0 < a := by dsimp [a]; positivity
  obtain ⟨Ta, γa, γa0, app⟩ := approx δ₀ δ00 (δsmall.trans (min_le_right _ _)) δ a δ0 band a0
  let γ := min (min γp γd) (min γa (θ / 8))
  refine ⟨max (max Tp Td) Ta, γ, lt_min (lt_min γp0 γd0) (lt_min γa0 (by positivity)), ?_⟩
  intro x K₀ m K η ht hlog hw hn hη cut L c cross S f
  have tl := (le_max_left _ _).trans ht
  have gl := hη.trans (min_le_left _ _)
  have gr := hη.trans (min_le_right _ _)
  have Cnorm := (projData x K₀ m K η ((le_max_left _ _).trans tl) hlog hw hn
    (gl.trans (min_le_left _ _)) cut).1
  have nrm : normSq c ≤ C ^ 2 * S ^ 2 := by
    have z := (Real.sqrt_le_left (show 0 ≤ C * S by positivity)).mp Cnorm
    rwa [mul_pow] at z
  have n0 : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_, _, hc, _, _, _⟩ := loc x K₀ m K η ((le_max_right _ _).trans tl) hlog hw hn
    (gl.trans (min_le_right _ _)) cut
  let Z := fun σ => lin c (chain m x.d σ K)
  let T := fun σ => (f.cut σ : ℝ)
  let E := fun σ => T σ - Z σ
  have hZ := cut.central_score_second hc
  have hE := app x K₀ m K η ((le_max_right _ _).trans ht) hlog hw hn
    (gr.trans (min_le_left _ _)) cut cross
  have ηθ : 8 * η ≤ θ := by
    have b := gr.trans (min_le_right _ _)
    linarith only [b]
  have θsmall : θ * (4 * (1 + v r) * C ^ 2) ≤ v r * ε :=
    (le_div_iff₀ (show 0 < 4 * (1 + v r) * C ^ 2 by positivity)).mp (min_le_right _ _)
  have pt (σ : Equiv.Perm (Fin x.n)) (_ : σ ∈ sides x.n m) :
      T σ ^ 2 ≤ (1 + θ) * Z σ ^ 2 + (1 + 1 / θ) * E σ ^ 2 := by
    apply le_of_mul_le_mul_left _ θ0
    have e : θ * ((1 + θ) * Z σ ^ 2 + (1 + 1 / θ) * E σ ^ 2) =
        (θ + θ ^ 2) * Z σ ^ 2 + (θ + 1) * E σ ^ 2 := by field_simp [θ0.ne']
    rw [e]
    dsimp only [E]
    nlinarith only [sq_nonneg (θ * Z σ - (T σ - Z σ))]
  have coef : (1 + θ) * (v r + 8 * η) ≤ v r + (v r + 2) * θ := by
    nlinarith only [mul_le_mul_of_nonneg_left ηθ (show 0 ≤ 1 + θ by positivity),
      mul_le_mul_of_nonneg_left θ1 θ0.le]
  have room : ((v r + 2) * θ) * normSq c ≤ (v r * ε / 2) * S ^ 2 := by
    have b := mul_le_mul_of_nonneg_left nrm (show 0 ≤ (v r + 2) * θ by positivity)
    have c' : θ * ((v r + 2) * C ^ 2) ≤ v r * ε / 2 := by
      nlinarith only [θsmall, mul_nonneg (mul_nonneg v0.le θ0.le) (sq_nonneg C)]
    nlinarith only [b, mul_le_mul_of_nonneg_right c' (sq_nonneg S)]
  have eCost : (1 + 1 / θ) * (a * S ^ 2) ≤ (v r * ε / 2) * S ^ 2 := by
    have e : (1 + 1 / θ) * a = v r * ε / 4 := by
      dsimp [a]
      field_simp [θ0.ne']
    rw [← mul_assoc, e]
    nlinarith only [mul_nonneg (mul_nonneg v0.le ε0.le) (sq_nonneg S)]
  calc
    _ ≤ avg x.n m (fun σ => (1 + θ) * Z σ ^ 2 + (1 + 1 / θ) * E σ ^ 2) := avg_mono pt
    _ ≤ (1 + θ) * ((v r + 8 * η) * normSq c) + (1 + 1 / θ) * (a * S ^ 2) := by
      rw [avg_add, avg_mul, avg_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hZ (by positivity)) (mul_le_mul_of_nonneg_left hE (by positivity))
    _ ≤ (v r + (v r + 2) * θ) * normSq c + (v r * ε / 2) * S ^ 2 := by
      rw [← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right coef n0) eCost
    _ ≤ _ := by nlinarith only [room]

end Last
