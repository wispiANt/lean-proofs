module
public import FK.MixedCount
public import FK.Density

@[expose] public section

namespace FK
open EMC Finset EMC.Marked UniformEMC Mixed

lemma coordCap_large {k : ℕ} (hk : 20 ≤ k) :
    coordCap k ≤ 2*k/(3*(k:ℝ)+1) + 1/10000 := by
  have h := (density_loss hk).2
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he : 3*(k:ℝ)/(2*k+1)*(1-EMC.Cert.a k) = 2*k/(3*(k:ℝ)+1) := by
    unfold EMC.Cert.a
    field_simp
    ring
  have hp : 0 < 3*(k:ℝ)/(2*k+1) := by positivity
  have hl : 3*(k:ℝ)/(2*k+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold coordCap
  linarith only [he,hl,mul_lt_mul_of_pos_left h hp]

theorem mixed_large_of_count {n k : ℕ} (hn : n = 3*k+1) (hk : 20 ≤ k)
    {F : Finset (Finset (Fin n))} (hs : ∀ X ∈ F, X.card = k) (hnt : NoThree F)
    (hshift : UniformEMC.Shifted F)
    (hcard : F.card = hmSize n k + 1) {i j : Fin n}
    (hi : i.val = 0) (hj : j.val = 1) (hd : (UniformEMC.dPart F i j).Nonempty)
    (hw : 7 * (2*k-1).choose (k-1) < 5 * (dPart F i j).card) :
    (17 * coeff k (ind F) i + 8 * coeff k (ind F) j) / 25 ≤ 2*k/(3*(k:ℝ)+1) - 1639/10000 := by
  have havg := avg_density (by omega) hn hs hcard
  have hc := coordCap_large hk
  have hl := small_loss hk
  have hk : 3 ≤ k := by omega
  have hij : i < j := by omega
  let s := ground i j
  have hg : s.card = 3*k-1 := by rw [show s.card = _ from ground_card hij.ne]; omega
  let a := (k:ℝ)/(4*(2*k-1))
  let r := avg (layer (k-1) s) (R F i j)
  let x := (avg (layer (k-1) s) (miss F j) - avg (layer (k-1) s) (miss F i))/4
  have he := outside_pos hn hk hs hij.ne hd
  have hre := outside_gap hn hk hs hcard hij.ne
  have hden : (0:ℝ) < ((3*k-1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ 3*k-1 by omega)
  have hre₁ : r ≤ avg (layer k s) (ind F) + 1/40000 := by
    refine hre.trans (add_le_add_right ?_ _)
    rw [div_le_div_iff₀ hden (by norm_num : (0:ℝ) < 40000)]
    have h' : 40000 * ((2*k-1).choose (k-1) : ℝ) < ((3*k-1).choose k : ℝ) := by
      exact_mod_cast hl
    linarith
  have hre₂ : r ≤ 12/7 * avg (layer k s) (ind F) := by
    refine hre.trans ?_
    dsimp [s]
    rw [avg, sum_outside hs, card_powersetCard, ground_card hij.ne, show n-2 = 3*k-1 by omega,
      ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hden]
    have h' : 7 * ((2*k-1).choose (k-1) : ℝ) < 5 * ((dPart F i j).card : ℝ) := by
      exact_mod_cast hw
    linarith
  obtain ⟨hx, hxr, hv⟩ := gaps hshift hij k
  have hm : avg (layer k s) (fun X => avg (layer (k-1) (s \ X)) (R F i j) +
      a * avg (layer (k-1) X) (R F i j)) = (1+a)*r := by
    rw [avg_add, avg_mul_left, avg_disj_marginal s k (k-1) (by omega),
      avg_inc_marginal (by omega : k ≤ s.card) (by omega : k-1 ≤ k)]
    dsimp [r]
    ring
  have hz : 164/1000 ≤ r - 18*x/25 := by
    refine large_scalar (T := ind F) (k0 := fun X => avg (layer (k-1) (s \ X)) (R F i j))
      (I := fun X => avg (layer (k-1) X) (R F i j)) hk (a := a) rfl ?_
      (fun X => disjoint_mean hnt hij.ne hg) (fun X => inside_mean hk hshift hi hj)
      rfl he hre₁ hre₂ hx hxr hm (mixed_variance hk hg rfl rfl hv)
    intro X _
    simp only [ind]
    split <;> simp
  have hc₁ := coord_cap hn hk hij.ne havg
  have hc₂ := coord_cap hn hk hij.ne.symm havg
  rw [show ground j i = ground i j by unfold ground; rw [pair_comm]] at hc₂
  dsimp [r,x,s] at hz
  rw [mean_R] at hz
  linarith only [hc₁,hc₂,hz,hc]

end FK
