module

public import Joined.DenseBoundaryCandidates
public import Joined.DenseBoundaryLargeRank

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 850000 in
open Classical in
/-- The only remaining case of the dense boundary has enough
accepted rows of rank one, with a constant independent of ε. -/
theorem dense_boundary_rank_one (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∀ (s : Sequence) (K : ℕ → ℕ) (h : BoundarySetting s K c₁),
      Tendsto (fun i => (Split.pure (s.params i) (K i)).p (s.family i) 0) atTop (𝓝 1) →
      let moved i := (badOutside (Split.pure (s.params i) (K i)) (s.family i) ε).card
      ∀ᶠ i in atTop, let b := shiftedSplit (s.params i) (K i) (moved i)
        (moved i = 0 ∧ s.family i = block (s.params i) (K i)) ∨
        (0 < moved i ∧ γ*(moved i : ℝ)/(s.params i).r ≤ b.p (s.family i) 1) := by
  classical
  obtain ⟨J,hJ,H⟩ := dense_boundary_large_rank c₁ hc₁
  let γ : ℝ := 1/(4*Real.exp 1*Real.exp 1*(J : ℝ)^2)
  have hJ₀ : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨γ,by positivity,?_⟩
  intro ε hε hεhalf s K h hp moved
  obtain ⟨hmove,hDense,hLinks⟩ := dense_boundary_move_links c₁ ε hc₁ hε hεhalf s K h hp
  have hLarge := H (ε/2) (by positivity) (by linarith only [hεhalf]) s K moved h hmove hDense hLinks
  have hCand := dense_boundary_rank_candidates c₁ ε hc₁ hε hεhalf s K h hp
  have hEll := shifted_ell_small c₁ hc₁ s K moved h hmove (1/J) (by positivity)
  filter_upwards [hCand,hLarge,hEll,h.1,shifted_rank_populations c₁ hc₁ s K moved h hmove]
    with i hC hL hE hBase hPop
  let a := s.params i
  let b := shiftedSplit a (K i) (moved i)
  let D := s.family i
  rcases hC with ho | ⟨j,hj,hP⟩
  · exact Or.inl ho
  have hj₁ := (mem_Icc.mp hj).1
  have hj₂ := (mem_Icc.mp hj).2
  have hJ' : j < J := by
    by_contra! h
    exact (not_le_of_gt (hL j h hj₂)) hP
  have hmo : 0 < moved i := hj₁.trans hj₂
  have hE' : b.ell * j ≤ 1 := by
    have hJJ : (j : ℝ) ≤ J := by exact_mod_cast hJ'.le
    have h₁ := mul_le_mul_of_nonneg_left hJJ hE.1
    have h₂ := mul_le_mul_of_nonneg_right hE.2 hJ₀.le
    change b.ell*(j : ℝ) ≤ 1
    have h₃ : (1 : ℝ)/J*J = 1 := by field_simp
    calc
      _ ≤ b.ell*J := h₁
      _ ≤ 1/J*J := h₂
      _ = _ := h₃
  obtain ⟨hD₀,hRoom,hK,hr,_,_⟩ := hPop
  have hr₀ : (0 : ℝ) < a.r := by
    exact_mod_cast (show 0 < (s.params i).r from Nat.lt_of_lt_of_le (by decide) hr)
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj₁
  have hm₀ : (0 : ℝ) < moved i := by exact_mod_cast hmo
  change (moved i : ℝ)*Real.exp (-(b.ell*j))/(4*Real.exp 1*a.r*(j : ℝ)^2) ≤ b.p D j at hP
  have hP₀ : 0 < b.p D j := (show 0 < (moved i : ℝ)*Real.exp (-(b.ell*j))/
    (4*Real.exp 1*(a.r : ℝ)*(j : ℝ)^2) by positivity).trans_le hP
  have hRank : (b.rank (j : ℤ)).Nonempty := by
    by_contra! he
    rw [Split.p,he,empty_inter,card_empty,Nat.cast_zero,zero_div] at hP₀
    exact (lt_irrefl _) hP₀
  have hb₀ : b.m ≤ a.n := by change a.d+b.m ≤ a.n at hRoom; omega
  have hb₁ : b.g ≤ b.N := by
    change a.d+b.m ≤ a.n at hRoom
    change a.d-b.K ≤ a.n-b.m
    omega
  have hR := Window.rank_bounds hb₀ hK hRank
  have hP₁ : b.p D j ≤ b.p D 1 := by
    have h1 := positive_acceptance_antitone b D hBase.2.2.2.2.1 hBase.2.2.2.2.2.1
      hD₀ hRoom hK hb₁ hj₁ (by have H := hR.2.1; omega) (by have H := hR.2.2.1; omega)
    simpa using h1
  refine Or.inr ⟨hmo,?_⟩
  calc
    _ = (moved i : ℝ)*Real.exp (-1)/(4*Real.exp 1*a.r*(J : ℝ)^2) := by
      dsimp [γ]
      rw [Real.exp_neg]
      ring
    _ ≤ (moved i : ℝ)*Real.exp (-(b.ell*j))/(4*Real.exp 1*a.r*(j : ℝ)^2) := by
      have hNum := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hE')) hm₀.le
      have hDen : 4*Real.exp 1*(a.r : ℝ)*(j : ℝ)^2 ≤ 4*Real.exp 1*(a.r : ℝ)*(J : ℝ)^2 := by
        gcongr
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen).trans
        (div_le_div_of_nonneg_right hNum (by positivity))
    _ ≤ _ := hP.trans hP₁

end WindowRanks
