module
public import PSizeLaw

@[expose] public section

/-! A linear lower bound on the number of live vertices, sufficient for
the parity switch. The warning depth can be chosen after the degree cap
because only radius-one neighbourhoods enter the stability comparison. -/
namespace PSize
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology Filter ULocal URect
noncomputable section
variable {c z δ : ℝ}

theorem mixed_law (hc : 0 < c) (hz : 0 < z) (hd : 0 < δ) (t : ℕ) :
    Usually c z (fun n s =>
      |((active (mixed (2*t+1)) (U.net s)).card:ℝ) - n*vol c t| ≤ δ*n) := by
  unfold Usually
  filter_upwards [KSApprox.eventually_valid c,ulaw_mixed hc t _ (mul_pos hd hz)] with n hn h
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn.1
  exact tail_from_error hn.1 (by positivity) ((div_le_one pn).mpr hn.2)
    hd _ _ (fun _ => abs_nonneg _) (fun _ a => by rw [mul_comm]; exact le_of_not_ge a) h

theorem large (he : Real.exp 1 < c) :
    ∃ δ > (0:ℝ), U.Typical c (fun n E => δ*n ≤ (live (core E)).card) := by
  have hc := (Real.exp_pos _).trans he
  let δ := limit c / 8
  have hd : 0 < δ := div_pos (limit_pos he) (by norm_num)
  refine ⟨δ,hd,?_⟩
  intro z hz
  have hz' : 0 < z/4 := by positivity
  obtain ⟨K,hK⟩ := (clean_law hc.le hz' hd 1).exists
  let L := (volume K 1 : ℝ)
  have hL : 0 < L := by simp [L,volume]; positivity
  let r := δ/L
  have hr : 0 < r := div_pos hd hL
  have vl : 7*δ < limit c := by unfold δ; linarith [limit_pos he]
  obtain ⟨t,v,_,b⟩ := (((vol_limit hc).eventually (lt_mem_nhds vl)).and (rate_choice hc hr)).exists
  obtain ⟨ε,hε,hh⟩ := U.robust_all hc he.ne' r hr (z/4) hz'
  have hh' : Usually c (z/4) (fun n s => robust c r ε n (U.net s)) := hh
  have f := Usually.and hc.le (Usually.and hc.le hK hh')
    (Usually.and hc.le (mixed_law hc hz' hd t) (root_law hc.le hz' hr (2*t+1+1)))
  rw [show z/4+z/4+(z/4+z/4)=z by ring] at f
  refine Usually.imp hc.le f ?_
  rintro n hn s ⟨⟨dirty,rob⟩,mixed_count,root_count⟩
  obtain ⟨T,low,_,st⟩ := rob ∅ (by simp; positivity)
  rw [show outside (U.net s) ∅ ∅ = U.net s by funext i j; simp [outside]] at st
  have tr := trim (U.rev_net s) st t K
  have sub : T ⊆ active (root (2*t+1+1)) (U.net s) :=
    fun i h => mem_active.mpr (stable_active (U.rev_net s) st h t)
  have tt := Nat.cast_le (α := ℝ) |>.mpr tr
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (card_le_card sub)] at tt
  have gap : ((active (root (2*t+1+1)) (U.net s)).card:ℝ) - T.card ≤ 3*r*n := by
    linarith [(abs_le.mp root_count).2,mul_le_mul_of_nonneg_right (abs_le.mp b).2 hn.le]
  have cost := mul_le_mul_of_nonneg_right gap hL.le
  rw [show 3*r*n*L = 3*δ*n by unfold r; field_simp] at cost
  change _ * L ≤ _ at cost
  change 7*δ < vol c t at v
  dsimp only [L] at cost
  linarith [(abs_le.mp mixed_count).1,mul_le_mul_of_nonneg_right v.le hn.le,mul_pos hd hn]

#print axioms large

end
end PSize
