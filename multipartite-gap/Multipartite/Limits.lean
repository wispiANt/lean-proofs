module
public import Multipartite.Upper
@[expose] public section
namespace Gap
open Filter Real

theorem below_worst {k r} (hk : 2 ≤ k) (s : Bool) (G : Graph k r)
    (h : s = true → G.Spanning) : G.cost ≤ worst s k r := by
  unfold worst
  refine le_csSup ?_ ⟨G,h,rfl⟩
  exact ⟨2*r-1, by rintro _ ⟨H,_,rfl⟩; exact H.bound hk⟩

theorem worst_bound {k r} (hk : 2 ≤ k) (s : Bool) : worst s k r ≤ 2*r := by
  apply csSup_le'
  rintro _ ⟨G,_,rfl⟩
  exact (G.bound hk).trans (Nat.sub_le _ _)

theorem necessary (s : Bool) (k : ℕ → ℕ) (hk : ∀ᶠ r in atTop, 2 ≤ k r)
    (h : NearTwo s k) : Tendsto (fun r => log (k r) / r) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hk] with r hr
    exact ha.trans_le (div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ k r by omega)))
      (Nat.cast_nonneg _))
  intro c hc
  obtain ⟨e,he,H⟩ := upper c hc
  let t := min e 1
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [hk,H,eventually_ge_atTop 2,
    (tendsto_order.mp h).1 (2-t) (by linarith)] with r hr hH hr' hw
  have hp : 0 < (r : ℝ) := by positivity
  rw [div_lt_iff₀ hp, log_lt_iff_lt_exp (by positivity)]
  by_contra! hn
  have w : worst s (k r) r ≤ ⌊(2-t)*r⌋₊ := by
    apply csSup_le'
    rintro _ ⟨G,_,rfl⟩
    exact Nat.le_floor ((hH _ hr hn G).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hp.le))
  have nn : 0 ≤ (2-t)*r := by
    have : t ≤ 1 := min_le_right _ _
    exact mul_nonneg (by linarith) hp.le
  exact ((lt_div_iff₀ hp).mp hw).not_ge
    ((Nat.cast_le.mpr w).trans (Nat.floor_le nn))

theorem sufficient (low : Lower) (s : Bool) (k : ℕ → ℕ)
    (hk : ∀ᶠ r in atTop, 2 ≤ k r)
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ r in atTop, (k r : ℝ) ≤ exp (c*r)) :
    NearTwo s k := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,hc,H⟩ := low ((2-a)/2) (by linarith)
    filter_upwards [hk,H,h c hc,eventually_ge_atTop 2] with r hr hH h' hr'
    obtain ⟨G,hG,hg⟩ := hH _ hr h'
    have hw : (G.cost : ℝ) ≤ worst s (k r) r := by exact_mod_cast below_worst hr s G (fun _ => hG)
    rw [lt_div_iff₀ (by positivity : 0 < (r : ℝ))]
    nlinarith [show 0 < (r : ℝ) by positivity]
  · intro a ha
    filter_upwards [hk,eventually_ge_atTop 2] with r hr hr'
    have hw : (worst s (k r) r : ℝ) ≤ 2*r := by exact_mod_cast worst_bound (r := r) hr s
    rw [div_lt_iff₀ (by positivity : 0 < (r : ℝ))]
    nlinarith [show 0 < (r : ℝ) by positivity]

theorem transition_of_lower (low : Lower) : Transition := by
  intro s k hk
  have h := Eventually.of_forall hk (f := atTop)
  refine ⟨necessary s k h, fun ht => sufficient low s k h ?_⟩
  intro c hc
  filter_upwards [(tendsto_order.mp ht).2 c hc,eventually_ge_atTop 2] with r hr hr'
  have := hk r
  exact ((log_lt_iff_lt_exp (by positivity)).mp ((div_lt_iff₀ (by positivity)).mp hr)).le

theorem linear (c : ℝ) (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop, (r : ℝ) + 1 ≤ exp (c*r) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4 / c^2))] with r hr
  change 4 / c^2 ≤ (r : ℝ) at hr
  have h := (div_le_iff₀ (by positivity : 0 < c^2)).mp hr
  have hn : 0 ≤ (r : ℝ) := by positivity
  rw [show c*r = c*r/2 + c*r/2 by ring, exp_add]
  have hb := add_one_le_exp (c*r/2)
  apply le_trans _ (mul_self_le_mul_self (by positivity) hb)
  nlinarith [mul_le_mul_of_nonneg_right h hn, mul_nonneg hc.le hn]

theorem diagonals_of_lower (low : Lower) : Diagonals := by
  intro s
  constructor
  · exact sufficient low s id (eventually_ge_atTop 2)
      fun c hc => (linear c hc).mono fun r h => (le_add_of_nonneg_right zero_le_one).trans h
  · apply sufficient low
    · filter_upwards [eventually_ge_atTop 2] with r hr using by omega
    · intro c hc
      simpa only [Nat.cast_add,Nat.cast_one] using linear c hc

theorem shifted_of_lower (low : Lower) : Shifted := by
  obtain ⟨c,hc,H⟩ := low (1/2) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (H.and (linear c hc))
  filter_upwards [eventually_ge_atTop (N+3)] with r hr
  obtain ⟨h,h'⟩ := hN (r-1) (by omega)
  have aux (k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ r) :
      ∃ G : Graph k (r-1), G.Spanning ∧ r-1 < G.cost := by
    have hh : (k : ℝ) ≤ ((r-1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show k ≤ r-1+1 by omega)
    obtain ⟨G,hg,ht⟩ := h k hk (hh.trans h')
    refine ⟨G,hg,?_⟩
    have hp : (0 : ℝ) < ((r-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
    exact_mod_cast (show ((r-1 : ℕ) : ℝ) < G.cost by linarith)
  exact ⟨aux r (by omega) le_rfl, aux (r-1) (by omega) (by omega)⟩
end Gap
