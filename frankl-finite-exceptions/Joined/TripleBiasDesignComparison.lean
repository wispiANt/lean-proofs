module

public import Joined.TripleBiasPartitionComparison
public import Joined.TripleDesignSizes
public import Joined.TripleDesignVariance
public import Joined.TripleGroupDraws
public import Joined.TripleNestedScore
public import Joined.TriplePartitionMean
public import Joined.TriplePartitionMoment

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem triple_bias_design_comparison (L J d₀ : ℝ) (hL : 0 ≤ L) (hJ : 1 ≤ J) (hd₀ : 0 < d₀) :
    ∃ W M : ℝ, 0 ≤ W ∧ 1 ≤ M ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C E : Finset α) (B D F : Finset β) (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h)
    (f g k : ℤ → Finset α → Finset β → Bool)
    (_ : Disjoint A C) (_ : Disjoint B D) (_ : Disjoint (A ∪ C) E) (_ : Disjoint (B ∪ D) F)
    (_ : TrialRankTest l h A B f) (_ : TrialRankTest l h C D g)
    (_ : TrialRankTest (l+l) (h+h) E F k)
    (c : α → ℝ) (d : β → ℝ) (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (_ : ∀ x, |c x| ≤ L) (_ : ∀ y, |d y| ≤ L)
    (r t u P : ℝ) (v : ℝ≥0)
    (_ : TripleDesignSizes (Fintype.card α) A.card C.card E.card l h r t P J)
    (_ : TripleDesignSizes (Fintype.card β) B.card D.card F.card (-h) (-l) r u P J)
    (_ : (v:ℝ) = (1-1/r)*((∑ x, c x^2)+(∑ y, d y^2))/(r*P^2))
    (_ : d₀*(v:ℝ) ≤ 1/32)
    (_ : l+3*h ≤ 0) (e : ℝ) (_ : TripleResidualFloor A B l h f c d P e)
    (_ : TripleResidualFloor C D l h g c d P e)
    (_ : TripleResidualFloor E F l (h+h) k c d P e),
    let j := triplePartitionTest A C B D l h f g
    let b := triplePartitionTest (A ∪ C) E (B ∪ D) F (l+l) (h+h) j k
    let ψ (i : ℤ) := (i.natAbs : ℝ)^16
    let row := normalizedTilt d₀ v
    let m := trialCutoffAverage A B l h f ψ + trialCutoffAverage C D l h g ψ +
      trialCutoffAverage E F (l+l) (h+h) k ψ + Real.exp (6*e)*P^16
    let result := trialCutoffAverage ((A ∪ C) ∪ E) ((B ∪ D) ∪ F) ((l+l)+(l+l)) ((h+h)+(h+h)) b
    result ψ ≤ M*(P^16+m) ∧
    tripleRow A B l h f c d P row + tripleRow C D l h g c d P row +
      tripleRow E F (l+l) (h+h) k c d P row - W*(1+m/P^16) ≤ result (fun i => (i:ℝ)) := by
  let V := 1+1/d₀
  let T := max (24*V) (10*d₀)
  let K := max (1+T) (120*V*(2*J))
  have hJ' : 0 < J := by linarith
  have hV : 1 ≤ V := le_add_of_nonneg_right (by positivity)
  have hV' : 0 < V := by linarith
  have hT : 24*V ≤ T := le_max_left _ _
  have hK : 1+T ≤ K := le_max_left _ _
  have hk' : 120*V*(2*J) ≤ K := le_max_right _ _
  obtain ⟨W,M,hW,hM,hcmp⟩ := triple_bias_partition_comparison L T (1/(2*J)) K d₀ (4*V) hL hd₀
    (le_max_right _ _) (by positivity) (by linarith) (by positivity)
  refine ⟨W,M,hW,hM,?_⟩
  intro α β _ _ _ _ A C E B D F l h hl hh f g k hac hbd hae hbf hf hg hk c d hc hd hbc hbd'
    r t u P v hx hy hv hsmall hclip e ff fg fk j b ψ row m result
  obtain ⟨xi,xo,xz,x₁,x₂,n₁,ma,mc⟩ := triple_design_sizes _ _ _ _ _ _ _ _ _ _ hx
  obtain ⟨yi,yo,yz,y₁,y₂,n₂,mb,md⟩ := triple_design_sizes _ _ _ _ _ _ _ _ _ _ hy
  simp only [TripleDesignSizes,Nat.cast_ofNat] at hx hy
  obtain ⟨ht,hr,_,hp,hpt,_⟩ := hx
  obtain ⟨hu,_,_,_,hpu,_⟩ := hy
  have hP : 1 ≤ P := by linarith
  have hP' : 0 < P := by linarith
  obtain ⟨hvar,hw,energy⟩ := triple_design_variance (Fintype.card α) (Fintype.card β) r t u P
    (∑ x, c x^2) (∑ y, d y^2) d₀ v hr (by linarith) (by linarith) hP' ht hu
    (by positivity) (by positivity) hd₀ hv hsmall
  let a := 1/(r-1)
  let σ := (1+a)*(1-2*a)*(v:ℝ)
  obtain ⟨ha,ha',h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := triple_group_variances r _ v (by linarith) hvar
  have hz (i) (hi : i ∈ Icc ((l+l)+(l+l)) ((h+h)+(h+h))) :
      |(i:ℝ)| ≤ t/4 ∧ |(i:ℝ)| ≤ u/4 := by
    refine ⟨xz i hi,?_⟩
    have := yz (-i) (by rw [mem_Icc] at hi ⊢; omega)
    simpa using this
  have hi (i) (hi : i ∈ Icc (l+l) (h+h)) := hz i (by rw [mem_Icc] at hi ⊢; omega)
  simp only [← neg_add] at md y₁ y₂
  rw [← card_union_of_disjoint hac] at xo mc x₁ x₂
  rw [← card_union_of_disjoint hbd] at yo md y₁ y₂
  rw [← card_union_of_disjoint hae] at x₂
  rw [← card_union_of_disjoint hbf] at y₂
  have hinner := triple_group_draws A C B D l h c d r t u P 1 (2*J) V T K 2 a a
    (Real.sqrt (2*(1+a)*(v:ℝ))) (Real.sqrt ((1-a^2)*(v:ℝ))) (Real.sqrt ((1-a^2)*(v:ℝ)))
    le_rfl (by norm_num) xi yi hi hV hT hK hk' (by norm_num) (by norm_num) rfl rfl
    (by positivity) (by positivity) (by positivity) hw h₃ h₄ (by rw [one_mul]; exact h₄)
  have houter := triple_group_draws (A ∪ C) E (B ∪ D) F (l+l) (h+h) c d r t u P 2 (2*J)
    V T K (3/2) (a/(1-a)) (2*a) (Real.sqrt (3/2*(1+a)*(v:ℝ))) (Real.sqrt (σ/(1-a)))
    (Real.sqrt (2*σ)) (by norm_num) le_rfl xo yo hz hV hT hK hk' (by norm_num) (by norm_num)
    h₁ h₂ (by positivity) (by positivity) (by positivity) hw h₅ h₆ h₇
  refine hcmp A C E B D F l h hl hh f g k hac hbd hae hbf hf hg hk c d hc hd hbc hbd'
    P hP n₁ n₂ n₁ n₂ ma mb mc md a v ha ha' hsmall hclip e ff fg fk ?_ ?_ hinner houter
  · apply energy _ _ x₁
    simpa only [sub_eq_add_neg] using y₁
  · apply energy _ _ x₂
    simpa only [sub_eq_add_neg] using y₂

end Window.Pairs
