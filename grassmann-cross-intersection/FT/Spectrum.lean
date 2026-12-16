module

public import FT.CountsDisj
public import FT.SpectrumScalar
public import FT.SpectrumFilter

@[expose] public section

/-! Rectangular disjointness, including the point-space equality case. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a b j : ℕ}

private lemma multiplier_eq (q : ℝ) (n a b j : ℕ) :
    multiplier q n a b j = C q n a b j * leading q j := by
  induction j with
  | zero => simp [C_zero, multiplier, leading]
  | succ j ih => rw [multiplier, C_succ, leading, ih]; unfold stepRatio; ring

lemma disjAvg_leading (hab : a + b ≤ finrank K V)
    {S : Submodule K V} (hS : finrank K S = j) (hj : j ≤ b) :
    disjAvg a (inc b S) - multiplier (Fintype.card K) (finrank K V) a b j • inc a S ∈
      layer K V a (j-1) := by
  have h := away_leading points_card (fun S _ hj => exists_rank_le S hj) hS a
  have he : disjAvg a (inc b S) = C (Fintype.card K) (finrank K V) a b j • away a S := by
    ext A
    rw [disjAvg_indicator hab S (by omega) A, hS]
    rfl
  rw [he, multiplier_eq, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ h

lemma disjAvg_layer (hab : a + b ≤ finrank K V)
    {f : Gr K V b → ℝ} (hf : f ∈ layer K V b j) :
    disjAvg a f ∈ layer K V a j := by
  induction hf using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨S,hS,rfl⟩ := he
    by_cases h : finrank K S ≤ b
    · have hm := layer_mono ((Nat.sub_le _ 1).trans hS) (disjAvg_leading hab rfl h)
      have hs := Submodule.smul_mem (layer K V a j)
        (multiplier (Fintype.card K) (finrank K V) a b (finrank K S)) (inc_mem_layer _ hS)
      have h' := Submodule.add_mem _ hm hs
      rwa [sub_add_cancel] at h'
    · have hzero : inc b S = 0 := by
        ext B
        exact ite_eq_right (fun hle => h ((Submodule.finrank_mono hle).trans B.property.le))
      simp [hzero, show disjAvg a (0 : Gr K V b → ℝ) = 0 by ext; simp [disjAvg]]
  | zero =>
    rw [show disjAvg a (0 : Gr K V b → ℝ) = 0 by ext; simp [disjAvg]]
    exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [disjAvg_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [disjAvg_smul]; exact Submodule.smul_mem _ _ h

lemma disjAvg_points (hab : a + b ≤ finrank K V) (_ha : 0 < a) (_hb : 0 < b)
    {f : Gr K V b → ℝ} (hf : f ∈ points K V b) :
    disjAvg a f ∈ points K V a := disjAvg_layer hab hf

lemma disjAvg_high (hab : a + b ≤ finrank K V) (_ha : 0 < a) (_hb : 0 < b)
    {f : Gr K V b → ℝ} (hf : high f) : high (disjAvg a f) := by
  intro g hg
  rw [disjAvg_adjoint hab]
  exact hf _ (disjAvg_layer (by omega) hg)

def disjOp (a b : ℕ) :
    (Gr K V b → ℝ) →ₗ[ℝ] (Gr K V a → ℝ) where
  toFun := disjAvg a
  map_add' := disjAvg_add a
  map_smul' := disjAvg_smul a

lemma disjAvg_centered_point (hab : a+a ≤ finrank K V) (ha : 0 < a)
    {f : Gr K V a → ℝ} (hf : f ∈ points K V a) (hf0 : avg f = 0) :
    disjAvg a f = (-odds K V a) • f := by
  have hrel : disjAvg a f - (-odds K V a) • f ∈ layer K V a 0 := by
    apply layer_triangular (disjOp a a) (-odds K V a)
      (fun _ h => disjAvg_layer hab h) _ f hf
    intro S hS
    have h := disjAvg_leading hab hS ha
    rw [multiplier_one] at h
    exact h
  have hz : avg (disjAvg a f - (-odds K V a) • f) = 0 := by
    rw [← ip_one_right, ip_sub_left, ip_smul_left, ip_one_right, ip_one_right,
      avg_disjAvg hab, hf0, mul_zero, sub_self]
  exact sub_eq_zero.mp ((ip_self_eq_zero _).mp (centered_orthogonal hz _ hrel))

lemma disjAvg_pair_leading (hab : a+b ≤ finrank K V)
    (hja : j < a) (hjb : j < b) (S : Submodule K V) (hS : finrank K S = j+1) :
    disjAvg b (disjAvg a (inc b S)) -
      (multiplier (Fintype.card K) (finrank K V) a b (j+1) *
       multiplier (Fintype.card K) (finrank K V) b a (j+1)) • inc b S ∈ layer K V b j := by
  have hba : b+a ≤ finrank K V := by omega
  have h₁ := disjAvg_layer hba (disjAvg_leading hab hS hjb)
  have h₂ := disjAvg_leading hba hS hja
  rw [disjAvg_sub, disjAvg_smul] at h₁
  rw [mul_smul]
  have h := Submodule.add_mem _ h₁
    (Submodule.smul_mem _ (multiplier (Fintype.card K) (finrank K V) a b (j+1)) h₂)
  rwa [smul_sub, sub_add_sub_cancel] at h

private lemma disjAvg_bound (hab : a+b ≤ finrank K V) {L : ℝ} (hL : 0 ≤ L)
    (cut : ℕ) (hcut : cut = 0 → odds K V a * odds K V b ≤ L)
    (hl : odds K V a * odds K V b / 4 ≤ L)
    (f : Gr K V b → ℝ) (hf : ∀ g ∈ layer K V b cut, ip f g = 0) :
    ip (disjAvg a f) (disjAvg a f) ≤ L * ip f f := by
  let T : (Gr K V b → ℝ) →ₗ[ℝ] (Gr K V b → ℝ) := (disjOp b a).comp (disjOp a b)
  have hba : b+a ≤ finrank K V := by omega
  rw [disjAvg_adjoint hab]
  apply layer_bound L T _ _ cut _ f hf
  · intro u v
    change ip (disjAvg b (disjAvg a u)) v = ip u (disjAvg b (disjAvg a v))
    rw [disjAvg_adjoint hba, disjAvg_adjoint hab]
  · exact fun _ _ _ h => disjAvg_layer hba (disjAvg_layer hab h)
  · intro j hj hj'
    by_cases hja : j < a
    · refine ⟨_, ?_, disjAvg_pair_leading hab hja hj⟩
      rcases Nat.eq_zero_or_pos j with he|hp
      · subst j
        rw [multiplier_one_prod]
        exact hcut (by omega)
      · exact (multiplier_gap_prod hab hja hj hp).trans hl
    · refine ⟨0,hL,?_⟩
      intro S hS
      rw [zero_smul, sub_zero]
      exact disjAvg_layer hba (layer_mono (le_of_not_gt hja) (layer_full _))

/-- Norm estimate for the rectangle on centered functions, in either direction. -/
theorem disjAvg_sq (hab : a+b ≤ finrank K V) (ha : 0 < a) (hb : 0 < b)
    {f : Gr K V b → ℝ} (hf : avg f = 0) :
    ip (disjAvg a f) (disjAvg a f) ≤ odds K V a * odds K V b * ip f f := by
  have hp := mul_pos (odds_pos ha (show a < finrank K V by omega))
    (odds_pos hb (show b < finrank K V by omega))
  exact disjAvg_bound hab hp.le 0 (fun _ => le_rfl) (by linarith) f (centered_orthogonal hf)

/-- The factor-of-two gap on the orthogonal complement of the point span. -/
theorem disjAvg_sq_high (hab : a+b ≤ finrank K V) (ha : 0 < a) (hb : 0 < b)
    {f : Gr K V b → ℝ} (hf : high f) :
    ip (disjAvg a f) (disjAvg a f) ≤ (odds K V a * odds K V b / 4) * ip f f := by
  have hp := mul_pos (odds_pos ha (show a < finrank K V by omega))
    (odds_pos hb (show b < finrank K V by omega))
  exact disjAvg_bound hab (by linarith) 1 (by simp) le_rfl f hf

theorem disjAvg_sq_eq (hab : a+a ≤ finrank K V) (ha : 0 < a)
    {f : Gr K V a → ℝ} (hf : avg f = 0)
    (heq : ip (disjAvg a f) (disjAvg a f) = odds K V a * odds K V a * ip f f) :
    f ∈ points K V a ∧ disjAvg a f = (-odds K V a) • f := by
  suffices f ∈ points K V a from ⟨this, disjAvg_centered_point hab ha this hf⟩
  obtain ⟨p,g,rfl,hp,hg⟩ := point_split f
  have hp0 : avg p = 0 := by
    rw [← ip_one_right, ip_add_left, ip_one_right, ip_one_right, high_avg_eq_zero hg, add_zero] at hf
    exact hf
  have ht := disjAvg_high hab ha ha hg _ (disjAvg_points hab ha ha hp)
  rw [disjAvg_add] at heq
  simp only [ip_add_left, ip_add_right, ip_comm p g, hg p hp, ht,
    ip_comm (disjAvg a p) (disjAvg a g)] at heq
  have ho := odds_pos ha (show a < finrank K V by omega)
  have hz : ip g g = 0 := by
    by_contra h
    have hpos := mul_pos (mul_pos ho ho) ((ip_self_nonneg g).lt_of_ne (Ne.symm h))
    linarith only [heq, disjAvg_sq_high hab ha ha hg, disjAvg_sq hab ha ha hp0, hpos]
  rwa [(ip_self_eq_zero _).mp hz, add_zero]

end FT
