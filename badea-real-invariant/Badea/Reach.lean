module

public import Badea.Realize
public import Badea.Chain

@[expose] public section

/-! Uniform real reach. The open-cover argument is adapted from Anthropic, PBC
(2026), Minimal/Lemma2Reach.lean, Apache-2.0. -/
open IspMinimal
open scoped InnerProductSpace
namespace Badea

theorem uniform_positive {X : Type} [TopologicalSpace X] {α : Type}
    (F : α → X → ℝ) (hc : ∀ i, Continuous (F i)) (A : Set X) (hA : IsCompact A)
    (h : ∀ x ∈ A, ∃ i, 0 < F i x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ A, ∃ i, μ ≤ F i x := by
  let U : ℕ → Set X := fun n => {z | ∃ i, 1 / ((n : ℝ) + 1) < F i z}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨i, hz⟩
    exact ⟨{z | 1 / ((n : ℝ) + 1) < F i z}, fun _ hy => ⟨i, hy⟩,
      isOpen_lt continuous_const (hc i), hz⟩
  have hmono : Monotone U := by
    rintro m n hmn z ⟨i, hz⟩
    exact ⟨i, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    intro z hz
    obtain ⟨i, hi⟩ := h z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hi
    exact Set.mem_iUnion.2 ⟨n, i, hn⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hn hz
  exact ⟨i, hi.le⟩

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ}

omit [FiniteDimensional ℂ K] in
theorem last_pairing (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)
    (w : Pw d K) (j : Fin (d+1)) (hw : w j ≠ 0) :
    0 < ⟪(slots g φ l).embed w, (slots g φ l).embed (sing j (w j))⟫_ℝ := by
  change 0 < ⟪(WithLp.toLp 2 fun i => graph g φ (l i) (w i) :
    PiLp 2 (fun _ : Fin (d+1) => WithLp 2 (g.H × ℝ))),
    WithLp.toLp 2 (fun i => graph g φ (l i) (sing j (w j) i))⟫_ℝ
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp only [sing_apply_self]
    exact real_inner_self_pos.mpr (fun h => hw (graph_injective g φ (l j)
      (h.trans (map_zero _).symm)))
  · intro i _ hi
    simp [sing_apply_ne hi]
  · simp

theorem compact_ball {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : Geometry V) :
    IsCompact {x | ‖g.embed x‖ ≤ 2} := by
  let := (chart g).finiteDimensional
  let := FiniteDimensional.proper ℝ g.embed.range
  have he : {x | ‖g.embed x‖ ≤ 2} =
      (chart g).symm '' Metric.closedBall 0 2 := by
    ext x
    constructor
    · intro hx
      exact ⟨chart g x, by rw [Metric.mem_closedBall, dist_zero_right]; exact hx,
        LinearEquiv.symm_apply_apply _ _⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      change ‖chart g ((chart g).symm y)‖ ≤ 2
      rwa [LinearEquiv.apply_symm_apply]
  rw [he]
  exact (isCompact_closedBall _ _).image (chart g).symm.toLinearMap.continuous_of_finiteDimensional

private theorem rescale_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) : ‖(‖x‖ + 1)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < ‖x‖ + 1)).mpr (by linarith)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1600000 in
theorem real_reach (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)
    (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) :
    let G := slots g φ l
    ∃ μ : ℝ, 0 < μ ∧ ∀ v w : Pw d K, ‖G.embed v‖ ≤ 2 → ‖G.embed w‖ ≤ 2 →
      1/4 ≤ ‖g.embed (v 0)‖ → 1/4 ≤ ‖g.embed (w (Fin.last d))‖ →
      ∃ A ∈ Alg2 S, ‖realize G A‖ ≤ 1 ∧ μ ≤ ⟪G.embed w, G.embed (A v)⟫_ℝ := by
  intro G
  let B := {v | ‖G.embed v‖ ≤ 2}
  let P : Set (Pw d K × Pw d K) := (B ×ˢ B) ∩
    ({z | 1/4 ≤ ‖g.embed (z.1 0)‖} ∩ {z | 1/4 ≤ ‖g.embed (z.2 (Fin.last d))‖})
  have cg := g.embed.continuous_of_finiteDimensional
  have cG := G.embed.continuous_of_finiteDimensional
  have hp : IsCompact P := by
    apply ((compact_ball G).prod (compact_ball G)).inter_right
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  let I := {A : Pw d K →L[ℂ] Pw d K // A ∈ Alg2 S ∧ ‖realize G A‖ ≤ 1}
  let F : I → (Pw d K × Pw d K) → ℝ := fun A z => ⟪G.embed z.2, G.embed (A.val z.1)⟫_ℝ
  have hf : ∀ i, Continuous (F i) := by intro i; unfold F; exact (cG.comp continuous_snd).inner (cG.comp (i.val.continuous.comp continuous_fst))
  have hpos : ∀ z ∈ P, ∃ i, 0 < F i z := by
    rintro ⟨v,w⟩ ⟨_, hv, hw⟩
    have hv' : v 0 ≠ 0 := by
      intro h
      change 1/4 ≤ ‖g.embed (v 0)‖ at hv
      rw [h, map_zero, norm_zero] at hv
      norm_num at hv
    have hw' : w (Fin.last d) ≠ 0 := by
      intro h
      change 1/4 ≤ ‖g.embed (w (Fin.last d))‖ at hw
      rw [h, map_zero, norm_zero] at hw
      norm_num at hw
    obtain ⟨A,hA,ha⟩ := reach_last T q hT0 hq hd u η ε S hB hpow v hv' (w (Fin.last d))
    let r := (‖realize G A‖ + 1)⁻¹
    have hr : 0 < r := by unfold r; positivity
    have hrA : r • A ∈ Alg2 S := by
      rw [← Complex.coe_smul]
      exact smul_mem_Alg2 _ hA
    have hnorm : ‖realize G (r • A)‖ ≤ 1 := by
      rw [map_smul]
      exact rescale_norm (realize G A)
    refine ⟨⟨r • A, hrA, hnorm⟩, ?_⟩
    change 0 < ⟪G.embed w, G.embed (r • A v)⟫_ℝ
    rw [ha, map_smul, real_inner_smul_right]
    exact mul_pos hr (last_pairing g φ l w _ hw')
  obtain ⟨μ,hμ,h⟩ := uniform_positive F hf P hp hpos
  refine ⟨μ,hμ,fun v w hv hw hv' hw' => ?_⟩
  obtain ⟨A,ha⟩ := h (v,w) ⟨⟨hv,hw⟩,hv',hw'⟩
  exact ⟨A.val,A.property.1,A.property.2,ha⟩

end Badea
