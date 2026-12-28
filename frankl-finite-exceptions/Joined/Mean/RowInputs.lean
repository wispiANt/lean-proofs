module

public import Joined.Long.MeanBound
public import Joined.Mean.TiltedRow

@[expose] public section

/-! `RowInput` for every design which fits, along the sequence. The factor of the likelihood
is `O(B/S)` and the norm of `Δ/P` is `O(B/P)`, with `B` the budget. -/

open Finset Filter Window WindowRanks WindowShort WindowLong Window.Pairs
open scoped BigOperators Topology

namespace WindowMean

/-- The sizes of a design along the sequence. `ρ` bounds all relative numbers of labels. -/
structure DesignRoom {a : Parameters} (b : Split a) (M L : ℕ) (S B C ρ : ℝ) : Prop where
  rows : 16 ≤ a.r
  clip : L ≤ M
  inside : 96 ≤ b.K ∧ 20*M ≤ b.K ∧ 19*(a.r*b.K) ≤ 20*b.m
  outside : 96 ≤ b.g ∧ 20*M ≤ b.g ∧ 19*(a.r*b.g) ≤ 20*b.N
  rate : 0 ≤ ρ ∧ ρ ≤ 1/36
  holes : (a.t:ℝ)+a.r ≤ ρ*(a.r*b.K)
  slots : ((a.r*b.g:ℕ):ℝ)-b.N+a.r ≤ ρ*(a.r*b.g)
  energy : ρ*S^2 ≤ C*B
  free_in : a.r*b.K+a.t = b.m
  budget : 1 ≤ B

set_option maxHeartbeats 600000 in
theorem design_room {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ, 0 < Q → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ ρ : ℝ, ρ*b.P ≤ η ∧ DesignRoom b (clipM b Q) (clipL b) (q i).scale ((q i).budget b) C ρ := by
  obtain ⟨C₁,hC₁,hz⟩ := slope_sizes h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1
  obtain ⟨C₂,-,hF⟩ := long_facts h
  obtain ⟨C₃,-,hB⟩ := budget_le_slope h
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  refine ⟨2*C₁+9,by linarith,?_⟩
  intro Q hQ η hη
  filter_upwards [hz (min (η/4) (1/100)) (by positivity),hF (1/200) (by norm_num),hB,
    hPT.eventually_ge_atTop (max 40 (18/η)),h.1.2.1.eventually_ge_atTop 16,
    eventually_power_gap hPT (show (11/10:ℝ) < 2 by norm_num) (600*Q),
    location_feasible h.1 h.2.2.1 h.2.2.2.2.1]
    with i hz hF hB hP hr hgap hfe
  intro b
  change LongFacts (s.params i) (K i) (q i) C₂ (1/200) at hF
  obtain ⟨hα,hβ,-,-,-,hS,hrate,-⟩ := hz
  change 0 < b.α at hα
  change 0 < b.β at hβ
  change (b.α+b.β)*(q i).scale^2 ≤ C₁*(q i).budget b at hS
  change (b.α+b.β)*b.P ≤ _ at hrate
  have hP₀ : 40 ≤ b.P := (le_max_left _ _).trans hP
  have hP₁ : 18/η ≤ b.P := (le_max_right _ _).trans hP
  have hPK : b.P^2 = b.K := hfe.2.2.2.1
  have hKK : (b.K:ℝ) = K i := rfl
  have hr₀ : (16:ℝ) ≤ (s.params i).r := by exact_mod_cast hr
  have hK : (1600:ℝ) ≤ b.K := by rw [← hPK]; nlinarith only [hP₀]
  have hg : (b.K:ℝ)/3 ≤ b.g := hF.g_ge
  have hm : (b.m:ℝ) = (s.params i).t+(s.params i).r*b.K := hF.m_eq
  have hαm : b.α*b.m = (s.params i).t := hF.alpha_eq
  have hβN : b.β*b.N = (s.params i).t+(s.params i).u := hF.beta_eq
  have ho : ((s.params i).r:ℝ)*b.g = b.N+(s.params i).t+(s.params i).u := hF.outside_eq
  have hrt : b.α+b.β ≤ 1/200 := hF.rates
  have hN : (0:ℝ) < b.N := hF.N_pos
  have ht : (0:ℝ) ≤ (s.params i).t := Nat.cast_nonneg _
  have hSK : (q i).scale^2 ≤ 1/200*b.K := hF.scale_le
  have hL : (20*(clipM b Q:ℕ):ℝ) ≤ b.K/3 := by
    have h₁ : ((clipL b:ℕ):ℝ) ≤ b.P^(11/10:ℝ) := Nat.floor_le (by positivity)
    have h₂ : ((clipM b Q:ℕ):ℝ) = 10*Q*clipL b := by unfold clipM; push_cast; ring
    change (600*Q:ℝ)*b.P^(11/10:ℝ) ≤ b.P^(2:ℝ) at hgap
    rw [Real.rpow_two,hPK] at hgap
    rw [h₂]
    have := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 600*Q)
    linarith
  have ha₁ : b.α*b.P ≤ η/4 := by
    have := hrate.trans (min_le_left _ _)
    have := mul_pos hβ (by linarith : 0 < b.P)
    linarith
  have hb₁ : (b.α+b.β)*b.P ≤ η/4 := hrate.trans (min_le_left _ _)
  have hKpos : (0:ℝ) < b.K := by linarith
  have hβN' : b.β*b.N ≤ 1/200*b.N := mul_le_mul_of_nonneg_right (by linarith) hN.le
  have hmpos : (0:ℝ) ≤ b.m := Nat.cast_nonneg _
  have hαm' : b.α*b.m ≤ 1/200*b.m := mul_le_mul_of_nonneg_right (by linarith) hmpos
  have hm2 : (b.m:ℝ) ≤ 2*((s.params i).r*b.K) := by linarith
  refine ⟨2*(b.α+b.β)+4/b.K,?_,hr,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨by positivity,?_⟩,?_,?_,?_,?_,hB.1⟩
  · have : 4/(b.K:ℝ)*b.P = 4/b.P := by rw [← hPK]; field_simp
    have h₂ : 4/b.P ≤ η/4 := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hη] at hP₁
      linarith
    rw [add_mul,this]
    linarith
  · unfold clipM; nlinarith [Nat.zero_le (clipL b)]
  · exact_mod_cast (by linarith : (96:ℝ) ≤ b.K)
  · exact_mod_cast (by push_cast; linarith : ((20*clipM b Q:ℕ):ℝ) ≤ b.K)
  · have : 19*(((s.params i).r:ℝ)*b.K) ≤ 20*b.m := by
      rw [hm]; have : 0 ≤ ((s.params i).r:ℝ)*b.K := by positivity
      linarith
    exact_mod_cast this
  · exact_mod_cast (by linarith : (96:ℝ) ≤ b.g)
  · exact_mod_cast (by push_cast; linarith : ((20*clipM b Q:ℕ):ℝ) ≤ b.g)
  · have : 19*(((s.params i).r:ℝ)*b.g) ≤ 20*b.N := by
      rw [ho,add_assoc,← hβN]
      linarith
    exact_mod_cast this
  · have : 4/(b.K:ℝ) ≤ 4/1600 := by gcongr
    linarith
  · have h₁ : b.α*b.m ≤ 2*b.α*((s.params i).r*b.K) := by
      have := mul_le_mul_of_nonneg_left hm2 hα.le
      linarith
    have h₂ : 4/(b.K:ℝ)*((s.params i).r*b.K) = 4*(s.params i).r := by field_simp
    have h₃ : 0 ≤ b.β*((s.params i).r*b.K) := by positivity
    rw [add_mul,h₂,← hαm]
    linarith
  · have hgp : (0:ℝ) < b.g := by linarith
    have h₂ : ((s.params i).r:ℝ) ≤ 4/(b.K:ℝ)*((s.params i).r*b.g) := by
      have : (1:ℝ) ≤ 4/(b.K:ℝ)*b.g := by rw [div_mul_eq_mul_div,one_le_div hKpos]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ (s.params i).r)
      linarith
    have h₃ : b.β*b.N ≤ b.β*((s.params i).r*b.g) :=
      mul_le_mul_of_nonneg_left (by rw [ho]; linarith [mul_pos hβ hN]) hβ.le
    have h₄ : 0 ≤ b.α*((s.params i).r*b.g) := by positivity
    have h₅ : 0 ≤ b.β*((s.params i).r*b.g) := by positivity
    push_cast
    rw [add_mul]
    linarith
  · have h₁ : 4/(b.K:ℝ)*(q i).scale^2 ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_one hKpos]; linarith
    have := hB.1
    change 1 ≤ (q i).budget b at this
    rw [add_mul]
    linarith
  · exact_mod_cast (by linarith : ((s.params i).r:ℝ)*b.K+(s.params i).t = b.m)

theorem sqrt_exp_sub_one {V : ℝ} (hV : 0 ≤ V) (hV' : V ≤ 1) :
    Real.sqrt (Real.exp V-1) ≤ 2*Real.sqrt V := by
  have h := Real.abs_exp_sub_one_le (x := V) (by rwa [abs_of_nonneg hV])
  rw [abs_of_nonneg hV] at h
  calc _ ≤ Real.sqrt (2^2*V) := Real.sqrt_le_sqrt (by linarith [le_abs_self (Real.exp V-1)])
    _ = _ := by rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]

end WindowMean
