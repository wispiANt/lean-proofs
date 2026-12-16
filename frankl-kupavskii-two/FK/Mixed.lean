module
public import FK.MixedTest
public import FK.MixedLarge
public import FK.WitnessSmall

@[expose] public section

namespace FK
open Finset UniformEMC EMC EMC.Marked Mixed

variable {n k : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}

theorem mixed_large (hn : n = 3*k+1) (hk : 20 ≤ k)
    (hs : ∀ X ∈ F, X.card = k) (hnt : NoThree F)
    (hshift : Shifted F) (hcard : F.card = hmSize n k + 1)
    (hi : i.val = 0) (hj : j.val = 1) (hd : (dPart F i j).Nonempty) :
    (17 * coeff k (ind F) i + 8 * coeff k (ind F) j) / 25 ≤ 2*k/(3*(k:ℝ)+1) - 1639/10000 :=
  mixed_large_of_count hn hk hs hnt hshift hcard hi hj hd
    (witness_large hk hn (by omega) hs hnt hd (by omega))

theorem mixed_small (hn : n = 3*k+1) (hk : 7 ≤ k) (hk' : k ≤ 19)
    (hs : ∀ X ∈ F, X.card = k) (hnt : NoThree F)
    (hshift : Shifted F) (hcard : F.card = hmSize n k + 1)
    (hi : i.val = 0) (hj : j.val = 1) (hd : (dPart F i j).Nonempty) :
    (19 * coeff k (ind F) i + 10 * coeff k (ind F) j) / 29 ≤ cap k := by
  have hij : i < j := by omega
  have havg := avg_density hk hn hs hcard
  have hw := witness_small hk hk' hn hij.ne hs hnt hd (by omega)
  obtain ⟨a,hrow⟩ := all_rows hk hk'
  have ha : 0 ≤ a := hrow.1
  let s := ground i j
  have hg : s.card = 3*k-1 := by rw [show s.card = _ from ground_card hij.ne]; omega
  let r := avg (layer (k-1) s) (R F i j)
  let x := (avg (layer (k-1) s) (miss F j) - avg (layer (k-1) s) (miss F i))/4
  let m := r + (4*share k-2)*x
  let f := tilt (share k) F i j
  let V := fun X => avg (layer (k-1) (s \ X)) f + a * avg (layer (k-1) X) f
  have he := outside_pos hn (by omega) hs hij.ne hd
  have he' : (lower k (Mixed.dist k) : ℝ)/((3*k-1).choose k : ℝ) ≤
      avg (layer k s) (ind F) := by
    rw [avg, sum_outside hs, card_powersetCard, hg]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hw
  have hre := outside_gap hn (by omega) hs hcard hij.ne
  obtain ⟨hx, hxr, _⟩ := gaps hshift hij k
  obtain ⟨hm,hv⟩ := tilt_moments hshift hij k (share k)
  have hmean : avg (layer k s) V = (1+a)*m := by
    unfold V
    rw [avg_add, avg_mul_left, avg_disj_marginal s k (k-1) (by omega),
      avg_inc_marginal (by omega : k ≤ s.card) (by omega : k-1 ≤ k)]
    change avg (layer (k-1) s) f = m at hm
    rw [hm]; ring
  have hz : coordCap k - cap k ≤ r - 18*x/29 := by
    refine small_scalar (T := ind F) (V := V) hrow ?_ ?_ rfl he hre he' hx hxr rfl hmean
      (tilt_variance (by omega) hg ha hm hv)
    · intro X _
      simp only [ind]
      split <;> simp
    intro X hX ht
    unfold V f
    rw [tilt_inside (by omega) hshift hi hj hX ht, mul_zero, add_zero]
    exact outside_mean (by omega) hnt hshift hij hg hX ht
  have hc₁ := coord_cap hn (by omega) hij.ne havg
  have hc₂ := coord_cap hn (by omega) hij.ne.symm havg
  rw [show ground j i = ground i j by unfold ground; rw [pair_comm]] at hc₂
  dsimp [r,x,s] at hz
  rw [mean_R] at hz
  linarith only [hc₁,hc₂,hz]

end FK
