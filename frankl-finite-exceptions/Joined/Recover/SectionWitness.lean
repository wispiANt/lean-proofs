module

public import Joined.Recover.SectionLayoutBridge
public import Joined.SectionSequenceBounds

@[expose] public section

open Filter Finset Diffuse
open scoped Topology

namespace Window.Recover

theorem section_geometry {s : Sequence} (hs : s.Base) (σ : SectionSpec s) (hσ : σ.scale) :
    ∀ᶠ i in atTop, let a := s.params i
      8 ≤ a.r ∧ 0 < a.n ∧ 0 < a.d ∧ a.d ≤ a.n ∧ 32*σ.B i ≤ a.d ∧
      4*σ.B i*a.r ≤ a.n ∧ 1/(a.r:ℝ) ≤ a.p ∧ a.p ≤ (3/2)/(a.r:ℝ) ∧
      0 < a.r*σ.S i ∧ 2*(a.r*σ.S i) ≤ σ.middle i ∧
      1 ≤ σ.L₀ i ∧ 1 ≤ Real.log (2+(σ.S i:ℝ)) := by
  have hGrowth := hσ.2.2.2.2
  have h₁ : Tendsto (fun i => (σ.B i:ℝ)^2/(s.params i).d) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hGrowth
    exact Eventually.of_forall fun i => le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (Sequence.theta_pos hs i).le)
  have hM := hσ.2.2.2.1
  simp only [SectionSpec.middle, ← Nat.cast_mul] at hM
  simpa only [SectionSpec.middle] using section_eventual_geometry s hs σ.B σ.S σ.L₀
    hσ.1 (Eventually.of_forall hσ.2.1) h₁ hM

theorem section_edgeBall_eq {s : Sequence} (σ : SectionSpec s) (i : ℕ) :
    σ.edgeBall i = sectionEndBall (σ.middle i) ((s.params i).r*σ.S i) := by
  have he : {v | ∃ j ≤ σ.middle i,
      edgeDist (σ.middle i) j ≤ (s.params i).r*σ.S i ∧ v = prefixVec (σ.middle i) j} =
      prefixVec (σ.middle i) '' {j | j ≤ σ.middle i ∧
        min j (σ.middle i-j) ≤ (s.params i).r*σ.S i} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, edgeDist]
    aesop
  unfold SectionSpec.edgeBall sectionEndBall endPrefixSpan
  rw [he]
  ext w
  simp [Metric.mem_closedBall, dist_zero_right]

theorem section_witness {s : Sequence} (hs : s.Base) (σ : SectionSpec s) (hσ : σ.scale) :
    ∀ᶠ i in atTop, ∀ τ g, g ∈ σ.carrier i τ →
      ∃ X ∈ s.family i, rowEndType (s.params i).r (σ.B i) X = τ ∧
        ∀ j ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) j) g - σ.H₀ i ≤
          (σ.midCount i j X : ℝ)-σ.midRate i τ*j := by
  classical
  filter_upwards [section_geometry hs σ hσ, G4_sigma_bounds s hs] with i hi hn
  obtain ⟨hr,_,_,_,_,hends,_,_,hS,hM,hL,_⟩ := hi
  have hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))).trans hends
  have hMpos : 0 < σ.middle i := by omega
  have hLpos : 0 < σ.L₀ i := by linarith
  intro τ g hg
  obtain ⟨x,hx,b,hb,hg⟩ := hg
  obtain ⟨_,X,hX,hτ,hPrefix⟩ := hx
  let Y : Finset (Fin (σ.middle i)) := (X.map (sectionLayout hEnds).symm.toEmbedding).toRight
  have hMid (j : ℕ) (hj : j ≤ σ.middle i) : countPrefix Y j = σ.midCount i j X :=
    section_midCount_split σ i j hEnds hj X
  have hBase : x ∈ gaussianSection {Y} (σ.midRate i τ) (σ.noiseScale i) (σ.e i) := by
    refine ⟨Y,Finset.mem_singleton_self _,?_⟩
    intro j hj
    rw [centeredPrefix, hMid j hj]
    exact hPrefix j hj
  have hb' : b ∈ sectionEndBall (σ.middle i) ((s.params i).r*σ.S i) :=
    section_edgeBall_eq σ i ▸ hb
  have hBudget := gaussianSection_log_budget (M := σ.middle i) (S := σ.S i) {Y} (σ.midRate i τ)
    (σ.noiseScale i) σ.C₀ (σ.x i) (σ.L₀ i) hMpos
    (show 0 < (s.params i).r by omega) hn.1 hn.2.2 σ.C₀_pos.le hLpos
  obtain ⟨Z,hZ,hZprefix⟩ := hBudget g ⟨x,hBase,b,hb',hg⟩
  have hZY : Z = Y := Finset.mem_singleton.mp hZ
  refine ⟨X,hX,hτ,?_⟩
  intro j hj
  have h := hZprefix j hj
  rw [hZY, centeredPrefix, hMid j hj] at h
  exact h

end Window.Recover
