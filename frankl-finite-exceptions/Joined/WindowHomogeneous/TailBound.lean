module

public import Joined.WindowHomogeneous.Inputs

@[expose] public section

/-! Part (iii) of Theorem H from the inputs, end of §18. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

theorem tail_littleO {ε : ℝ} (hI : SectionInputs ε) {s : HomogeneousSequence}
    (hs : s.Valid ε) {b : ℝ} (hb : 0 < b) : LittleO (s.tail b) s.xi := by
  by_contra hcon
  unfold LittleO at hcon
  push Not at hcon
  obtain ⟨c₁,hc₁,hfreq⟩ := hcon
  have hfreq' : ∃ᶠ i in atTop, c₁*s.xi i ≤ s.tail (min b (1/2)) i := by
    refine (hfreq.and_eventually (eventually_good hs)).mono ?_
    rintro i ⟨hi,hg⟩
    have h₁ := tail_nonneg hg b
    rw [abs_of_nonneg h₁,abs_of_pos (xi_pos hg)] at hi
    exact hi.le.trans (tail_anti hg (min_le_left _ _))
  set b' := min b (1/2) with hb'
  have hb₀ : 0 < b' := lt_min hb (by norm_num)
  have hb₁ : b' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨φ,hφ,hφt⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨C,c,δ₀,hC,hc,hδ₀,hδ₁,hI⟩ := hI
  let δ := min δ₀ (b'/8)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδδ : δ ≤ 1/10 := (min_le_left _ _).trans hδ₁
  have hδb : 4*δ < b' := by have := min_le_right δ₀ (b'/8); change 4*min _ _ < _; linarith
  obtain ⟨g,hg,hgq⟩ := (hI δ hδ (min_le_left _ _)).2 b' hδb hb₁ c₁ hc₁
  let K := 30/δ+C+20
  obtain ⟨q,hq,hq₁,hq₀⟩ := (hgq.and ((hg.eventually_ge_atTop K).and
    (eventually_gt_atTop 0))).exists
  have hs' := restrict_valid hs hφ
  obtain ⟨T,hT,hsum⟩ := hq (restrict s φ) hs' (Eventually.of_forall hφt)
  obtain ⟨i,hg,hT,hsum⟩ := ((eventually_good hs').and ((hT 1 one_pos).and hsum)).exists
  set S := restrict s φ
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq₀
  have hη := cut_pos hδ hq₀
  have hηδ := cut_le hδ hq₀
  have hξ := xi_pos hg
  have hD := discrepancy_le_xi (s := S) (i := i)
  have hD₀ := leafDiscrepancy_le (s := S) (i := i) hη hηδ (by linarith)
  have hD₁ := leafDiscrepancy_nonneg (s := S) (i := i) (η := cut δ q) (δ := δ)
  have htail := tail_le_discrepancy hg hη (by linarith)
  have hmiss := missing_nonneg (δ := δ) hg
  have hM := abs_le.mp (abs_cubic_le hg)
  have hJ := pairCubic_le hg
  have hτ := tau_le_xi (s := S) (i := i)
  have hμ := abs_le.mp (abs_mu_le_xi (s := S) (i := i))
  have hmean := leafMean_eq (s := S) (i := i) hη hδ
  obtain ⟨hπ₀,hπ₁⟩ := sqrt_two_pi_bounds
  set p := Real.sqrt (2*Real.pi)
  -- E[f1{V<-η}] ≤ (10q/δ)ξ
  have ht : S.tail (cut δ q) i ≤ 10*q/δ*S.xi i := by
    have h₁ : cut δ q*(10*q/δ) = 1 := by unfold cut; field_simp
    have h₂ : cut δ q*S.tail (cut δ q) i ≤ cut δ q*(10*q/δ*S.xi i) := by
      rw [← mul_assoc,h₁,one_mul]; exact htail.trans hD
    exact le_of_mul_le_mul_left h₂ hη
  have hB : (0:ℝ) ≤ 10*q/δ := by positivity
  have hmean' : -(1+10*q/δ)*S.xi i ≤ leafMean S (cut δ q) δ i := by
    rw [hmean]; nlinarith
  have hpm : -(3*(1+10*q/δ)*S.xi i) ≤ p*leafMean S (cut δ q) δ i := by
    have hx : 0 ≤ (1+10*q/δ)*S.xi i := by positivity
    nlinarith
  have hCD : C*δ*leafDiscrepancy S (cut δ q) δ i ≤ C*S.xi i := by
    have h₁ : δ*leafDiscrepancy S (cut δ q) δ i ≤ S.xi i :=
      (mul_le_of_le_one_left hD₁ (by linarith)).trans (hD₀.trans hD)
    calc
      _ = C*(δ*leafDiscrepancy S (cut δ q) δ i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hC.le
  have hT₁ := (abs_le.mp hT).1
  have hfin : g q*S.xi i ≤ (3*(1+10*q/δ)+C+6)*S.xi i := by nlinarith
  have hfin' := le_of_mul_le_mul_right hfin hξ
  have hgK : K*q ≤ g q := (le_div_iff₀ (by linarith)).mp hq₁
  have hKq : 3*(1+10*q/δ)+C+6 < K*q := by
    have h₁ : K*q = 3*(10*q/δ)+C*q+20*q := by simp only [K]; ring
    rw [h₁]; nlinarith
  linarith

end WindowHomogeneous
