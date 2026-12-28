module

public import Joined.BoundaryGreedyObservables

@[expose] public section

open Finset Window LastStretch WindowCompare
open scoped BigOperators

namespace WindowRanks

private theorem density_decidable_irrel {Ω : Type*} (S : Finset Ω) (C : Ω → Prop)
    (d₁ d₂ : DecidablePred C) : @density Ω S C d₁ = @density Ω S C d₂ :=
  congrArg (@density Ω S C) (Subsingleton.elim _ _)

open Classical in
private theorem four_exception_bound {Ω : Type*} [DecidableEq Ω]
    (S : Finset Ω) (E : Fin 4 → Ω → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : ∀ i, @density Ω S (E i) (fun a => Classical.propDecidable (E i a)) ≤ ρ/64) :
    @density Ω S (fun X => ∃ i ∈ (univ : Finset (Fin 4)), E i X)
      (fun a => Classical.propDecidable (∃ i ∈ (univ : Finset (Fin 4)), E i a)) ≤ ρ/4 := by
  have H := density_finite_union_le S (univ : Finset (Fin 4)) E
  have hSum : (∑ i : Fin 4, density S (E i)) ≤ ∑ _ : Fin 4, ρ/64 :=
    sum_le_sum fun i _ => h i
  have hScale : (∑ _ : Fin 4, ρ/64) ≤ ρ/4 := by simp; linarith only [hρ]
  exact ((density_decidable_irrel _ _ _ _).trans_le H).trans (hSum.trans hScale)

set_option maxHeartbeats 2000000 in
open Classical in
theorem boundary_greedy_step (V W : Finset ℕ) (k l a c x y z : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hxV : x ∈ V) (hyW : y ∈ W) (hzW : z ∈ W)
    (E : Finset (Finset ℕ × Finset ℕ)) (G : Finset ℕ → Finset ℕ → ℝ)
    (hG₀' : ∀ A B, 0 ≤ G A B) (hG₁ : ∀ A B, G A B ≤ 1)
    (s Δ ρ : ℝ) (hs : 2 ≤ s) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (hρ : 0 < ρ)
    (hGuard : 3*Δ/s ≤ ρ/4) :
    let H₁ := max k a
    let H₂ := max l c
    let S := V.powersetCard k ×ˢ W.powersetCard l
    let F (A B : Finset ℕ) : ℝ := if (A,B) ∈ E then 1 else 0
    let μ := partitionMean V W k l F
    let loss := 32*Real.sqrt (Real.sqrt Δ)/s + 64/s^2
    let err := 16/(s*Real.sqrt ρ)
    (s+2)*H₁+3 ≤ V.card → (s+2)*H₂+3 ≤ W.card → ρ ≤ μ →
    (∀ w ∈ V, density (S.filter (fun X => w ∈ X.1)) (· ∈ E) ≤ Δ) →
    (∀ w ∈ W, density (S.filter (fun X => w ∈ X.2)) (· ∈ E) ≤ Δ) →
    ∃ R ∈ S, R ∈ E ∧ Disjoint R.1 {x} ∧ Disjoint R.2 {y,z} ∧
      μ-loss ≤ partitionMean (V \ R.1) (W \ R.2) k l F ∧
      boundaryTestMean (V \ R.1) (W \ R.2) k l F (.left x) ≤ boundaryTestMean V W k l F (.left x)+err ∧
      boundaryTestMean (V \ R.1) (W \ R.2) k l F (.right y) ≤ boundaryTestMean V W k l F (.right y)+err ∧
      partitionMean (V \ R.1) (W \ R.2) a c G ≤ partitionMean V W a c G+err ∧
      boundaryTestMean (V \ R.1) (W \ R.2) a c G (.right z) ≤ boundaryTestMean V W a c G (.right z)+err := by
  classical
  intro H₁ H₂ S F μ loss err hV hW hμ hLink₁ hLink₂
  have hS₀ : 0 < s := by linarith only [hs]
  have hF₀ (A B : Finset ℕ) : 0 ≤ F A B := by dsimp [F]; split_ifs <;> norm_num
  have hF₁ (A B : Finset ℕ) : F A B ≤ 1 := by dsimp [F]; split_ifs <;> norm_num
  have hVk : s*k ≤ (V.card : ℝ)-k-1 := by
    have H : (k : ℝ) ≤ H₁ := by exact_mod_cast le_max_left k a
    have HH := mul_le_mul_of_nonneg_left H (show 0 ≤ s+2 by positivity)
    nlinarith only [HH,hV,Nat.cast_nonneg (α := ℝ) k]
  have hWl : s*l ≤ (W.card : ℝ)-l-1 := by
    have H : (l : ℝ) ≤ H₂ := by exact_mod_cast le_max_left l c
    have HH := mul_le_mul_of_nonneg_left H (show 0 ≤ s+2 by positivity)
    nlinarith only [HH,hW,Nat.cast_nonneg (α := ℝ) l]
  have hVc : k ≤ V.card := by exact_mod_cast (show (k : ℝ) ≤ V.card by
    linarith only [hVk,mul_nonneg hS₀.le (Nat.cast_nonneg (α := ℝ) k)])
  have hmu : density S (· ∈ E) = μ := product_slice_passing_density V W k l E
  have hMeanΔ : μ ≤ Δ := hmu ▸ density_le_of_all_left_links V W k l hk hVc E Δ hLink₁
  have hD₁ (w : ℕ) (hw : w ∈ V) :
      deg V k (partitionFirstMarginal W l F) w ≤ Δ := by
    have hh := (boundary_tagged_event_mean V W k l hk hl E).1 w hw
    have he : deg V k (partitionFirstMarginal W l F) w =
        boundaryTestMean V W k l F (.left w) := by
      unfold deg partitionFirstMarginal boundaryTestMean rightTaggedMean
      exact partition_average_commute _ _ _ _ _
    rw [he,← hh]
    exact hLink₁ w hw
  have hD₂ (w : ℕ) (hw : w ∈ W) :
      deg W l (partitionSecondMarginal V k F) w ≤ Δ := by
    have hh := (boundary_tagged_event_mean V W k l hk hl E).2 w hw
    have he : deg W l (partitionSecondMarginal V k F) w =
        boundaryTestMean V W k l F (.right w) := by
      unfold deg partitionSecondMarginal boundaryTestMean rightTaggedMean partitionMean
      exact (partition_average_commute _ _ _ _ _).symm
    rw [he,← hh]
    exact hLink₂ w hw
  let Bad (X : Finset ℕ × Finset ℕ) :=
    partitionMean (V \ X.1) (W \ X.2) k l F < μ-loss
  have hBad : density S Bad ≤ density S (· ∈ E)/8 := by
    rw [hmu,show S = _ by rfl,product_deletion_event_density]
    have H := small_product_drop hs hk hl hVk hWl hΔ hΔ₁ F hF₀ hF₁ hMeanΔ hD₁ hD₂
    dsimp only at H
    have he : μ-loss = μ-32*Real.sqrt (Real.sqrt Δ)/s-64/s^2 := by
      dsimp [loss]
      ring
    simpa only [Bad,he] using H
  let Fns : Fin 4 → Finset ℕ → Finset ℕ → ℝ := ![G,G,F,F]
  let atypes : Fin 4 → ℕ := ![a,a,k,k]
  let ctypes : Fin 4 → ℕ := ![c,c,l,l]
  let tags : Fin 4 → BoundaryTag := ![.none,.right z,.left x,.right y]
  let obs (i : Fin 4) (V W : Finset ℕ) :=
    boundaryTestMean V W (atypes i) (ctypes i) (Fns i) (tags i)
  let ex (i : Fin 4) (X : Finset ℕ × Finset ℕ) :=
    (tags i).Survives X ∧ err < |obs i (V \ X.1) (W \ X.2) - obs i V W|
  have hex (i : Fin 4) : density S (ex i) ≤ ρ/64 := by
    have ha' : atypes i ≤ H₁ := by fin_cases i <;> simp [atypes,H₁]
    have hc' : ctypes i ≤ H₂ := by fin_cases i <;> simp [ctypes,H₂]
    have hF'₀ : ∀ A B, 0 ≤ Fns i A B := by fin_cases i <;> simp [Fns,hF₀,hG₀']
    have hF'₁ : ∀ A B, Fns i A B ≤ 1 := by fin_cases i <;> simp [Fns,hF₁,hG₁]
    exact boundary_test_deviation V W (atypes i) k (ctypes i) l H₁ H₂ s ρ hs hρ ha'
      (le_max_left _ _) hc' (le_max_left _ _) hV hW (Fns i) hF'₀ hF'₁ (tags i)
  have hMore := four_exception_bound S ex ρ hρ.le (fun i =>
    (density_decidable_irrel _ _ _ _).trans_le (hex i))
  have hGuard' : (({x} : Finset ℕ).card : ℝ)*(Δ*((k : ℝ)/V.card)) +
      (({y,z} : Finset ℕ).card : ℝ)*(Δ*((l : ℝ)/W.card)) ≤ ρ/4 := by
    have hVpos : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
    have hWpos : (0 : ℝ) < W.card := by
      have H : 0 ≤ s*l := by positivity
      linarith only [hWl,H,Nat.cast_nonneg (α := ℝ) l]
    have H₁' : (k : ℝ)/V.card ≤ 1/s := (div_le_div_iff₀ hVpos hS₀).mpr (by
      rw [one_mul,mul_comm]; linarith only [hVk,Nat.cast_nonneg (α := ℝ) k])
    have H₂' : (l : ℝ)/W.card ≤ 1/s := (div_le_div_iff₀ hWpos hS₀).mpr (by
      rw [one_mul,mul_comm]; linarith only [hWl,Nat.cast_nonneg (α := ℝ) l])
    have H'' : (({y,z} : Finset ℕ).card : ℝ) ≤ 2 := by
      exact_mod_cast (show ({y,z} : Finset ℕ).card ≤ 2 from (card_insert_le _ _).trans (by simp))
    simp only [card_singleton,Nat.cast_one,one_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left H₁' hΔ.le)
      (mul_le_mul H'' (mul_le_mul_of_nonneg_left H₂' hΔ.le) (by positivity) (by norm_num))).trans ?_
    convert hGuard using 1 <;> ring
  have hρ' : ρ ≤ density S (· ∈ E) := hμ.trans_eq hmu.symm
  obtain ⟨R,hRS,hRE,hPl,hPr,hNoBad,hNoMore⟩ := choose_boundary_deletion V W k l E {x} {y,z}
    Bad (fun X => ∃ i ∈ (univ : Finset (Fin 4)), ex i X) Δ ρ hρ hΔ.le hρ' (singleton_subset_iff.mpr hxV) (insert_subset hyW (singleton_subset_iff.mpr hzW))
    (fun u hu => hLink₁ u ((singleton_subset_iff.mpr hxV) hu))
    (fun u hu => hLink₂ u ((insert_subset hyW (singleton_subset_iff.mpr hzW)) hu)) hGuard' hBad hMore
  have hAlive (i : Fin 4) : (tags i).Survives R := by
    have hL : x ∉ R.1 := fun H => disjoint_left.mp hPl H (mem_singleton_self _)
    have hR : y ∉ R.2 := fun H => disjoint_left.mp hPr H (mem_insert_self ..)
    have hZ : z ∉ R.2 := fun H => disjoint_left.mp hPr H (mem_insert_of_mem (mem_singleton_self _))
    fin_cases i <;> simp [tags,BoundaryTag.Survives,hL,hR,hZ]
  have hObs (i : Fin 4) :
      obs i (V \ R.1) (W \ R.2) ≤ obs i V W+err := by
    have H : |obs i (V \ R.1) (W \ R.2) - obs i V W| ≤ err := by
      by_contra! H
      exact hNoMore ⟨i,mem_univ i,hAlive i,H⟩
    linarith only [(le_abs_self _).trans H]
  refine ⟨R,hRS,hRE,hPl,hPr,le_of_not_gt hNoBad,?_,?_,?_,?_⟩
  · exact hObs 2
  · exact hObs 3
  · exact hObs 0
  · exact hObs 1

end WindowRanks
