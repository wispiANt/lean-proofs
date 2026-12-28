module

public import Joined.WindowHomogeneous.ErrorSequence
public import Joined.WindowMerge.MergeScales

@[expose] public section

/-! The group tests of a sequence as tests of a merge: shifted, and passing near the bottom. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Filter Finset
open scoped BigOperators Topology
namespace WindowHomogeneous
noncomputable section
variable {s : HomogeneousSequence} {i : ℕ} {C₀ ε : ℝ} {q n : ℕ}

theorem repairable_slice {N : ℕ} {A : Family N} {d m k : ℕ} {U : Row N} :
    Repairable (A.filter fun X => X.card = d) d m U k ↔ Repairable A d m U k := by
  constructor <;> rintro ⟨R,T,h₁,h₂,h₃⟩ <;> refine ⟨R,T,h₁,fun a => ?_,h₃⟩
  · exact ⟨(mem_filter.mp (h₂ a).1).1,(h₂ a).2⟩
  · exact ⟨mem_filter.mpr (h₂ a),(h₂ a).2⟩

theorem support_closed (hs : Good s i) :
    RightClosed ((support s i).filter fun X => X.card = s.d i) := by
  intro X hX x hx y hy hxy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
  refine mem_filter.mpr ⟨mem_support.mpr ((mem_support.mp h₁).trans_le
    (hs.shifted.2 X ?_ x hx y hy hxy)),?_⟩
  · unfold Window.slice; exact mem_powersetCard.mpr ⟨subset_univ _,h₂⟩
  · unfold rightShift
    rw [card_insert_of_notMem (fun h => hy (mem_erase.mp h).2),card_erase_add_one hx,h₂]

theorem groupTest_shift (hs : Good s i) : RightShift (s.coeff i) (groupTest s i C₀ ε q n) := by
  intro S x y hx hy hv h
  have hm : Monotone (s.coeff i) := hs.scores.1
  have hxy : x < y := lt_of_not_ge fun h' => (hm h').not_gt hv
  have h₁ : GroupPass ((support s i).filter fun X => X.card = s.d i) (s.coeff i) C₀ (s.d i) n
      (allowed ε q n) S := ⟨h.1,h.2.imp_right repairable_slice.mpr⟩
  have h₂ := h₁.shift (support_closed hs) hm hxy hx hy
  exact ⟨h₂.1,h₂.2.imp_right repairable_slice.mp⟩

theorem pool_order {N d n : ℕ} (h : 5*(n*d) ≤ 3*N) :
    Nonempty (PoolPositions (pairsOf d n) (InRest d n) (OutRest N d n) ≃ Fin N) := by
  have p := pairsOf_mul d n
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_sum,Fintype.card_fin]; omega

theorem std_node {N d n : ℕ} (h : 5*(n*d) ≤ 3*N) :
    PoolNode N d n (pairsOf d n) (InRest d n) (OutRest N d n) (1/40) := by
  have p := pairsOf_mul d n
  refine ⟨pool_order h,?_,?_⟩
  · rw [Fintype.card_fin]; omega
  · change ⌊nodeRate d n+nodeRate d n⌋₊ ≤ _
    rw [nodeRate_floor]; omega

/-- `1 ≤ P_z(E)+P_z(not E)`. -/
theorem poolProb_compl {N d n : ℕ} {v : Fin N → ℝ} {τ H z : ℝ} (w : ScoreWin N d v τ H)
    (hn : 0 < n) (hsz : 5*(n*d) ≤ 3*N) (hz : |z| ≤ n*H) (E : Finset (Fin N) → Prop) :
    1 ≤ poolProb d n v z E+poolProb d n v z fun S => ¬E S := by
  haveI := pool_order hsz
  have h := poolProb_or w hn hz E fun S => ¬E S
  refine le_trans (le_of_eq ?_) h
  have h₁ := tilted_pool_mass (K := pairsOf d n) (I := InRest d n) (O := OutRest N d n) v
    (nodeRate d n) (-z*d) (by rw [nodeRate_floor]; have := pairsOf_mul d n; omega)
  unfold poolProb
  simp only [em,if_true]
  exact h₁.symm

theorem group_bottom {R : ℝ} (hs : Good s i) (hN : 12 ≤ s.N i)
    (w : ScoreWin (s.N i) (s.d i) (s.coeff i) (s.tau i) R) (hn : 0 < n)
    (hsz : 5*(n*s.d i) ≤ 3*s.N i) (hC₀ : 0 ≤ C₀) (hR : 4*C₀ ≤ R) :
    1-poolProb (s.d i) n (s.coeff i) (-(n*R)/2) (groupTest s i C₀ ε q n) ≤
      4*Real.exp (-(n*R^2/2304)) := by
  have hR₀ := w.H_nonneg
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hz : |-(n*R)/2| ≤ n*R := by
    have := mul_nonneg hn₀ hR₀
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := poolProb_compl w hn hsz hz (groupTest s i C₀ ε q n)
  have h₂ : 5*n ≤ 3*s.r i := by
    have e : 3*s.N i = (3*s.r i)*s.d i := by simp only [HomogeneousSequence.N]; ring
    rw [e,← mul_assoc] at hsz
    exact Nat.le_of_mul_le_mul_right hsz hs.d_pos
  have h₃ := bottom_fail_small hs hN (std_node hsz) hn h₂ (by norm_num) (by norm_num)
    (H := R/2) (by have := w.small; linarith) hC₀ (by linarith) (k := allowed ε q n)
    (A := support s i)
  have e₁ : -(n*(R/2)) = -(n*R)/2 := by ring
  have e₂ : n*(R/2)^2/576 = n*R^2/2304 := by ring
  rw [e₁,e₂] at h₃
  have h₄ : poolProb (s.d i) n (s.coeff i) (-(n*R)/2) (fun S => ¬groupTest s i C₀ ε q n S) ≤
    4*Real.exp (-(n*R^2/2304)) := h₃
  linarith

/-- The scale conditions of 14.3 hold eventually. -/
theorem eventually_scaleOK {ε : ℝ} (hs : s.Valid ε) {R h : ℝ} (hR : 1 ≤ R) (hh : 2 < h)
    (hh' : h < 17/8) : ∀ᶠ i in atTop, ScaleOK h (s.tau i) (winR R (s.tau i)) (s.d i) := by
  have hτ : ∀ᶠ i in atTop, 0 < s.tau i := by
    filter_upwards [eventually_good hs] with i hi using tau_pos hi
  have ht : Tendsto s.tau atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.2.2.2.1,hτ⟩
  have h₁ : Tendsto (fun i => s.tau i*winR R (s.tau i)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
    · filter_upwards [hτ] with i hi
      have : 0 ≤ winR R (s.tau i) := by unfold winR; positivity
      exact ha.trans_le (by positivity)
    · filter_upwards [ht.eventually (small_window (R := R) (γ := 32*a) (by linarith)
        (by positivity))] with i hi
      have := hi.1
      change winR R (s.tau i)*s.tau i ≤ _ at this
      linarith
  have hd : Tendsto (fun i => (s.d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.2.1
  have h₂ : Tendsto (fun i => winR R (s.tau i)/s.d i) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (Real.tendsto_sqrt_atTop.comp hd).inv_tendsto_atTop
    · exact Eventually.of_forall fun i => by unfold winR; positivity
    · filter_upwards [eventually_scale (C := 1) hs hR] with i hi
      obtain ⟨-,-,h₂₀,-,-,-,h₁₀,-,hHd,-⟩ := hi
      have hd₀ : (0:ℝ) < s.d i := by exact_mod_cast (by omega : 0 < s.d i)
      have hsq : winR R (s.tau i) ≤ Real.sqrt (s.d i) := Real.le_sqrt_of_sq_le hHd
      change _ ≤ (Real.sqrt (s.d i))⁻¹
      rw [div_le_iff₀ hd₀]
      calc
        _ ≤ Real.sqrt (s.d i) := hsq
        _ = (Real.sqrt (s.d i))⁻¹*(Real.sqrt (s.d i)*Real.sqrt (s.d i)) := by
          have := Real.sqrt_pos.mpr hd₀
          field_simp
        _ = _ := by rw [Real.mul_self_sqrt hd₀.le]
  exact uniform_merge_scales h 2 (1/120) hh hh' (by norm_num) (by norm_num) s.tau
    (fun i => winR R (s.tau i)) (fun i => s.d i) (fun i => NNReal.coe_nonneg _)
    (fun i => by unfold winR; positivity) hd h₁ h₂

end
end WindowHomogeneous
