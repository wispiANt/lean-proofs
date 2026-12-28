module

public import Joined.ActualPairErrorAssembly
public import Joined.PairAggregateMomentUpper
public import Joined.PairCrossLowerBound
public import Joined.PairProjectionWindow

@[expose] public section

open Finset Window Filter
open scoped BigOperators Topology

namespace WindowRanks

set_option maxHeartbeats 480000

/-- The pair aggregate error in the short finite window. This
combines the actual first-stop, conditional comparison and greedy
moment estimates. -/
theorem split_projection_finite_pair_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hLo : -(M : ℤ) ≤ L) (hL : L ≤ (M : ℤ))
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d),
    pairAggregateError f ≤ 16*(M : ℝ)*mergerGain f+C*(M : ℝ)^3/min b.K b.g := by
  obtain ⟨K₁,C₁,hC₁,H₁⟩ := pair_cross_moment_lower_bounds
  obtain ⟨K₂,C₂,hC₂,H₂⟩ := pair_aggregate_moment_upper
  refine ⟨max K₁ K₂,4*C₁+C₂,by positivity,?_⟩
  intro a b M L f hf hm hLo hL hKM hgM hKi hgi hK₀ hSize
  by_cases hM : 0 < M
  · let E := 4*(M : ℝ)*mergerGain f+C₁*(M : ℝ)^3/min b.K b.g
    obtain ⟨h₁,h₂⟩ := H₁ f hf hm hLo hL hKM hgM hKi hgi (by omega) hSize
    have hB := H₂ f hf hm hLo hL hKM hgM hKi hgi (by omega) hSize hM
    refine (actual_pair_error_of_cross_bounds f hf E E (C₂*(M : ℝ)^3/min b.K b.g)
      h₁ h₂ hB).trans_eq ?_
    unfold E
    ring
  · have hM' : M = 0 := by omega
    subst M
    have hL' : L = 0 := by omega
    rw [pair_aggregate_zero_width f hf hL']
    simp

/-- Merger gain is nonnegative for the actual private trial. -/
theorem private_merger_gain_nonneg {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) : 0 ≤ mergerGain f :=
  sum_nonneg fun z _ => div_nonneg (sum_nonneg fun A _ =>
    mul_nonneg (frozen_aggregate_trial_probability f hf z A).1
      (sub_nonneg.mpr (frozen_aggregate_trial_probability f hf z A).2)) (by positivity)

/-- Proposition 24.3 with its actual independent private extensions
and the degree-one projection under the original short-window
sequence assumptions. -/
theorem split_projection (c₁ : ℝ) (hc : 0 < c₁) : Stmt_24_3 c₁ := by
  obtain ⟨K₀,C,hC,H⟩ := split_projection_finite_pair_bound
  let c := min 1 c₁
  have hc' : 0 < c := lt_min (by norm_num) hc
  refine ⟨48+3*C/c,by positivity,?_⟩
  intro D hD hProj
  let q := max 6 K₀
  filter_upwards [pair_window_room D c₁ hc hD q,hD.2.1,
    hD.2.2.1.2.1,hD.2.2.2.2,pair_projection_variance_window D c₁ hc hD hProj]
    with i hRoom hw hg hf hProjBound
  let b := Split.pure (D.s.params i) (D.K i)
  let M := D.M i
  let f := D.tests i
  change c₁*(D.K i : ℝ) ≤ (b.g : ℝ) at hg
  obtain ⟨hm,hK,hg₀,hKi,hgi,hKM,hgM⟩ := hRoom
  have hCount : 0 < f.count := by
    by_contra! hn
    have hEmpty : (univ : Finset (Fin f.count)) = ∅ := by
      rw [← card_eq_zero,card_univ,Fintype.card_fin]
      omega
    have hWeight := hf.2.1
    change (∑ u, f.weight u) = 1 at hWeight
    rw [hEmpty,sum_empty] at hWeight
    norm_num at hWeight
  have hT := hf.2.2 ⟨0,hCount⟩
  have hSize : b.K+b.g = (D.s.params i).d := by
    simp only [b,Split.pure,Split.g]
    exact Nat.add_sub_of_le hw.1
  have hq : 6 ≤ q ∧ K₀ ≤ q := ⟨le_max_left _ _,le_max_right _ _⟩
  have hShortK : 6*(M+1) ≤ b.K := (Nat.mul_le_mul_right _ hq.1).trans hKM
  have hShortG : 6*(M+1) ≤ b.g := (Nat.mul_le_mul_right _ hq.1).trans hgM
  have hThreshold : K₀ ≤ min b.K b.g := by
    exact le_min (hq.2.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hKM))
      (hq.2.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hgM))
  have hFinite := H f hf hm hT.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1 hShortK hShortG hKi hgi hThreshold hSize
  have hK' : (0 : ℝ) < D.K i := by exact_mod_cast hK
  have hMin : (0 : ℝ) < ((min b.K b.g : ℕ) : ℝ) := by exact_mod_cast (lt_min hK hg₀)
  have hDen : c*(D.K i : ℝ) ≤ ((min b.K b.g : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min
      (by
        change min 1 c₁*(D.K i : ℝ) ≤ (D.K i : ℝ)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 c₁) hK'.le)
      ((mul_le_mul_of_nonneg_right (min_le_right 1 c₁) hK'.le).trans hg)
  have hDiv : C*(M : ℝ)^3/min b.K b.g ≤ (C/c)*(M : ℝ)^3/D.K i := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ C*(M : ℝ)^3 by positivity)
      (mul_pos hc' hK') hDen
    refine h.trans_eq ?_
    ring
  change pairAggregateError f ≤ 16*(M : ℝ)*D.gain i+C*(M : ℝ)^3/min b.K b.g at hFinite
  have hGain : 0 ≤ D.gain i := private_merger_gain_nonneg f hf
  change pairAggregateError f + f.average (fun o u => (D.residual i o u)^2) ≤
    (48+3*C/c)*(M : ℝ)*(D.gain i+(M : ℝ)^2/D.K i)
  calc
    _ ≤ 3*pairAggregateError f := by linarith only [hProjBound]
    _ ≤ 3*(16*(M : ℝ)*D.gain i+(C/c)*(M : ℝ)^3/D.K i) := by
      exact mul_le_mul_of_nonneg_left
        (hFinite.trans (add_le_add (le_refl (16*(M : ℝ)*D.gain i)) hDiv)) (by norm_num)
    _ ≤ _ := by
      have hAdd : 0 ≤ 3*(C/c)*(M : ℝ)*D.gain i+48*(M : ℝ)^3/D.K i := by positivity
      calc
        _ ≤ 3*(16*(M : ℝ)*D.gain i+(C/c)*(M : ℝ)^3/D.K i)+
            (3*(C/c)*(M : ℝ)*D.gain i+48*(M : ℝ)^3/D.K i) := le_add_of_nonneg_right hAdd
        _ = _ := by ring

end WindowRanks
