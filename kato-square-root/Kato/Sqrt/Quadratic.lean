module

/- Graph-level resolvent identities for a square root, and the dyadic quadratic estimate (Q) of
informal-proof.md section 2. -/
public import Kato.Sqrt.Cayley

@[expose] public section

open scoped InnerProductSpace Topology

noncomputable section

namespace Kato

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem snd_unique {R : H →ₗ.[ℂ] H} {x y y' : H} (h : (x, y) ∈ R.graph) (h' : (x, y') ∈ R.graph) :
    y = y' := R.mem_graph_snd_inj h h' rfl

theorem closed_of_max {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) {ι : Type*} {l : Filter ι}
    [l.NeBot] {x y : ι → H} {a b : H} (h : ∀ i, (x i, y i) ∈ R.graph)
    (hx : Filter.Tendsto x l (𝓝 a)) (hy : Filter.Tendsto y l (𝓝 b)) : (a, b) ∈ R.graph := by
  obtain ⟨E, -, hg⟩ := exists_cayG hR
  rw [hg, mem_cayG']
  refine tendsto_nhds_unique ((E.continuous.tendsto _).comp (hx.add hy))
    ((hy.sub hx).congr fun i => ?_)
  exact (mem_cayG'.1 (hg ▸ h i)).symm

/-- `x + t R x = f` is solvable. -/
theorem solve [CompleteSpace H] {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) {t : ℝ} (ht : 0 < t)
    (f : H) : ∃ x y, (x, y) ∈ R.graph ∧ x + (t : ℂ) • y = f := by
  obtain ⟨E, hE, hg⟩ := exists_cayG hR
  have hne : (1 + t : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + t : ℝ) ≠ 0)
  have hlt : ‖((1 - t) / (1 + t) : ℂ) • E‖ < 1 := by
    have h1 : ‖((1 - t) / (1 + t) : ℂ)‖ < 1 := by
      rw [show ((1 - t) / (1 + t) : ℂ) = (((1 - t) / (1 + t) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + t),
        div_lt_one (by positivity), abs_lt]
      constructor <;> linarith
    rw [norm_smul]
    nlinarith [norm_nonneg E, norm_nonneg ((1 - t) / (1 + t) : ℂ)]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hlt
  set w := (u⁻¹).val ((1 + t : ℂ)⁻¹ • f) with hw
  have h1 : w - ((1 - t) / (1 + t) : ℂ) • E w = (1 + t : ℂ)⁻¹ • f := by
    have : (u.val * (u⁻¹).val) ((1 + t : ℂ)⁻¹ • f) = (1 + t : ℂ)⁻¹ • f := by
      rw [u.mul_inv]; rfl
    rw [hu] at this
    change w - ((1 - t) / (1 + t) : ℂ) • E w = _ at this
    exact this
  refine ⟨w - E w, w + E w, hg ▸ mem_cayG.2 ⟨w, rfl, rfl⟩, ?_⟩
  calc w - E w + (t : ℂ) • (w + E w)
      = (1 + t : ℂ) • (w - ((1 - t) / (1 + t) : ℂ) • E w) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hne]; module
    _ = f := by rw [h1, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- From `c + s • l = x` with `c, x` in the domain, so is `l`. -/
theorem mem_of_add_smul {R : H →ₗ.[ℂ] H} {x y c c1 l : H} {s : ℂ} (hs : s ≠ 0)
    (hx : (x, y) ∈ R.graph) (hc : (c, c1) ∈ R.graph) (h : c + s • l = x) :
    ∃ l1, (l, l1) ∈ R.graph ∧ c1 + s • l1 = y := by
  refine ⟨s⁻¹ • (y - c1), ?_, ?_⟩
  · have := R.graph.smul_mem s⁻¹ (R.graph.sub_mem hx hc)
    have e : l = s⁻¹ • (x - c) := by
      rw [← h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [e]; exact this
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]; abel

/-- `R` commutes with `(1+t²L)⁻¹`. -/
theorem IsSqrtOp.comm {R L : H →ₗ.[ℂ] H} (hR : IsSqrtOp R L) (hL : L.IsMaximalAccretive)
    {t : ℝ} (ht : 0 < t) {x y c l d m : H} (hxy : (x, y) ∈ R.graph) (hc : (c, l) ∈ L.graph)
    (hcx : c + ((t ^ 2 : ℝ) : ℂ) • l = x) (hd : (d, m) ∈ L.graph)
    (hdy : d + ((t ^ 2 : ℝ) : ℂ) • m = y) : (c, d) ∈ R.graph ∧ (d, l) ∈ R.graph := by
  have hs : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : t ^ 2 ≠ 0)
  obtain ⟨c1, h1, h2⟩ := (hR.2 _ _).1 hc
  obtain ⟨l1, h3, h4⟩ := mem_of_add_smul hs hxy h1 hcx
  have : c1 = d := solve_unique hL ((hR.2 _ _).2 ⟨_, h2, h3⟩) hd (sq_nonneg t) (h4.trans hdy.symm)
  exact this ▸ ⟨h1, h2⟩

theorem sq_bound {R : H →ₗ.[ℂ] H} (hR : R.IsMaximalAccretive) {t : ℝ} (ht : 0 < t) {y y1 y2 : H}
    (h1 : (y, y1) ∈ R.graph) (h2 : (y1, y2) ∈ R.graph) :
    t * ‖y1‖ ≤ 2 * ‖y‖ + ‖((t ^ 2 : ℝ) : ℂ) • y2‖ := by
  have h0 : (y - (t : ℂ) • y1, y1 - (t : ℂ) • y2) ∈ R.graph :=
    R.graph.sub_mem h1 (R.graph.smul_mem (t : ℂ) h2)
  have h3 := norm_le_add_smul hR h0 ht.le
  rw [show y - (t : ℂ) • y1 + (t : ℂ) • (y1 - (t : ℂ) • y2) = y - ((t ^ 2 : ℝ) : ℂ) • y2 by
    push_cast; module] at h3
  have h4 : ‖(t : ℂ) • y1‖ = t * ‖y1‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  rw [← h4, show (t : ℂ) • y1 = y - (y - (t : ℂ) • y1) by abel]
  calc _ ≤ ‖y‖ + ‖y - (t : ℂ) • y1‖ := norm_sub_le _ _
    _ ≤ ‖y‖ + (‖y‖ + ‖((t ^ 2 : ℝ) : ℂ) • y2‖) := by
      gcongr; exact h3.trans (norm_sub_le _ _)
    _ = _ := by ring

variable [CompleteSpace H]

/-- One telescoping step: `p = (1+tR)⁻¹g`, `q = (1+2tR)⁻¹g`, `s = R(1+t²L)⁻¹g`. -/
theorem quad_step {R L : H →ₗ.[ℂ] H} (hR : IsSqrtOp R L) (hL : L.IsMaximalAccretive)
    {t : ℝ} (ht : 0 < t) {g p p' q q' w s τ : H}
    (hp : (p, p') ∈ R.graph) (hpg : p + (t : ℂ) • p' = g)
    (hq : (q, q') ∈ R.graph) (hqg : q + ((2 * t : ℝ) : ℂ) • q' = g)
    (hw : (w, s) ∈ R.graph) (hs : (s, τ) ∈ R.graph) (hwg : w + ((t ^ 2 : ℝ) : ℂ) • τ = g) :
    (t * ‖s‖) ^ 2 ≤ 75 * (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
  have ht2 : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : t ^ 2 ≠ 0)
  have h2t : ((2 * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * t ≠ 0)
  obtain ⟨z, s1, hz, hzp⟩ := solve hR.1 (by positivity : 0 < 2 * t) p
  obtain ⟨s2, hs1, hs2⟩ := mem_of_add_smul h2t hp hz hzp
  have hg : g = z + (3 * t : ℂ) • s1 + (2 * t ^ 2 : ℂ) • s2 := by
    rw [← hpg, ← hzp, ← hs2]; push_cast; module
  have hqz : q = z + (t : ℂ) • s1 := by
    have h0 : (z + (t : ℂ) • s1, s1 + (t : ℂ) • s2) ∈ R.graph :=
      R.graph.add_mem hz (R.graph.smul_mem (t : ℂ) hs1)
    refine solve_unique hR.1 hq h0 (by positivity : 0 ≤ 2 * t) ?_
    rw [hqg, hg]; push_cast; module
  -- the telescoping gain
  have hgain : 3 * (t * ‖s1‖) ^ 2 ≤ ‖p‖ ^ 2 - ‖q‖ ^ 2 := by
    rw [hqz, ← hzp, normSq_add_smul, normSq_add_smul]
    nlinarith [mul_nonneg ht.le (re_nonneg hR.1 hz)]
  -- `(1+t²L)⁻¹` applied to `z` and `R z`
  obtain ⟨c, l, hc, hcz⟩ := solve hL (by positivity : 0 < t ^ 2) z
  obtain ⟨c1, h1, h2⟩ := (hR.2 _ _).1 hc
  obtain ⟨l1, h3, h4⟩ := mem_of_add_smul ht2 hz h1 hcz
  have hc1 : ‖c1‖ ≤ ‖s1‖ := by
    rw [← h4]; exact norm_le_add_smul hL ((hR.2 _ _).2 ⟨_, h2, h3⟩) (sq_nonneg t)
  have hl : t * ‖l‖ ≤ 4 * ‖s1‖ := by
    have h5 := sq_bound hR.1 ht h2 h3
    have h6 : ‖((t ^ 2 : ℝ) : ℂ) • l1‖ ≤ ‖s1‖ + ‖c1‖ := by
      rw [eq_sub_iff_add_eq'.2 h4]; exact norm_sub_le _ _
    linarith
  have hs' : s = (2 : ℂ) • s1 - c1 + (3 * t : ℂ) • l := by
    have k1 : ((2 : ℂ) • z - c + (3 * t : ℂ) • c1, (2 : ℂ) • s1 - c1 + (3 * t : ℂ) • l) ∈ R.graph :=
      R.graph.add_mem (R.graph.sub_mem (R.graph.smul_mem _ hz) h1) (R.graph.smul_mem _ h2)
    have k2 : ((2 : ℂ) • s1 - c1 + (3 * t : ℂ) • l, (2 : ℂ) • s2 - l + (3 * t : ℂ) • l1) ∈ R.graph :=
      R.graph.add_mem (R.graph.sub_mem (R.graph.smul_mem _ hs1) h2) (R.graph.smul_mem _ h3)
    have k3 : w = (2 : ℂ) • z - c + (3 * t : ℂ) • c1 := by
      refine solve_unique hL ((hR.2 _ _).2 ⟨_, hw, hs⟩) ((hR.2 _ _).2 ⟨_, k1, k2⟩) (sq_nonneg t) ?_
      rw [hwg, hg]
      calc _ = (2 : ℂ) • z + (2 * t ^ 2 : ℂ) • s2 - (c + ((t ^ 2 : ℝ) : ℂ) • l)
            + (3 * t : ℂ) • (c1 + ((t ^ 2 : ℝ) : ℂ) • l1) := by rw [hcz, h4]; module
        _ = _ := by push_cast; module
    exact snd_unique hw (k3 ▸ k1)
  have hsn : ‖s‖ ≤ 2 * ‖s1‖ + ‖c1‖ + 3 * (t * ‖l‖) := by
    rw [hs']
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_smul]; simp
    · rw [norm_smul]; simp [abs_of_pos ht, mul_assoc]
  have h7 : t * ‖s‖ ≤ 15 * (t * ‖s1‖) := by
    nlinarith
  calc (t * ‖s‖) ^ 2 ≤ (15 * (t * ‖s1‖)) ^ 2 := by gcongr
    _ = 75 * (3 * (t * ‖s1‖) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- (Q): `Σ ‖2^k R (1+4^k L)⁻¹ g‖² ≤ 75 ‖g‖²`. -/
theorem quad {R L : H →ₗ.[ℂ] H} (hR : IsSqrtOp R L) (hL : L.IsMaximalAccretive) (g : H)
    {w s τ : ℤ → H} (hw : ∀ k, (w k, s k) ∈ R.graph) (hs : ∀ k, (s k, τ k) ∈ R.graph)
    (hg : ∀ k, w k + ((((2 : ℝ) ^ k) ^ 2 : ℝ) : ℂ) • τ k = g) (n N : ℕ) :
    ∑ m ∈ Finset.range N, ((2 : ℝ) ^ ((m : ℤ) - n) * ‖s (m - n)‖) ^ 2 ≤ 75 * ‖g‖ ^ 2 := by
  choose p p' hp hpg using fun k : ℤ => solve hR.1 (by positivity : 0 < (2 : ℝ) ^ k) g
  have h1 : ∀ m ∈ Finset.range N, ((2 : ℝ) ^ ((m : ℤ) - n) * ‖s (m - n)‖) ^ 2 ≤
      75 * ‖p (m - n)‖ ^ 2 - 75 * ‖p (((m + 1 : ℕ) : ℤ) - n)‖ ^ 2 := fun m _ => by
    rw [← mul_sub]
    have e : ((2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - n)) = 2 * (2 : ℝ) ^ ((m : ℤ) - n) := by
      rw [show (((m + 1 : ℕ) : ℤ) - n) = 1 + ((m : ℤ) - n) by push_cast; ring,
        zpow_add₀ two_ne_zero, zpow_one]
    exact quad_step hR hL (by positivity) (hp _) (hpg _) (hp _) (by rw [← e]; exact hpg _)
      (hw _) (hs _) (hg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_range_sub' (fun m : ℕ => 75 * ‖p ((m : ℤ) - n)‖ ^ 2)]
  have h2 : ‖p (((0 : ℕ) : ℤ) - n)‖ ≤ ‖g‖ := by
    rw [← hpg (((0 : ℕ) : ℤ) - n)]
    exact norm_le_add_smul hR.1 (hp _) (by positivity)
  have h3 : ‖p (((0 : ℕ) : ℤ) - n)‖ ^ 2 ≤ ‖g‖ ^ 2 := by gcongr
  nlinarith [sq_nonneg ‖p ((N : ℤ) - n)‖]

end Kato
