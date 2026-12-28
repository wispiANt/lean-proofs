module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

open Filter Finset
open scoped Topology

namespace WindowTree

/-- Pass from pointwise rank limits to a slowly growing clip. The
given ceiling can encode any other scale restrictions. Inside the
chosen clip the error is controlled simultaneously at all powers up
to the clip width. -/
theorem cutoff_diagonal (d : ℕ → ℕ → ℝ) (dLim : ℕ → ℝ) (cap : ℕ → ℕ)
    (hlim : ∀ k, Tendsto (fun n => d n k) atTop (𝓝 (dLim k)))
    (hcap : Tendsto cap atTop atTop) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ (∀ n, L n ≤ cap n) ∧
      ∀ n k p, 1 ≤ k → k ≤ L n → p ≤ L n →
        |d n k - dLim k| ≤ 1/((k : ℝ)+1)^p := by
  classical
  let ready (n ℓ : ℕ) : Prop := ∀ k p, 1 ≤ k → k ≤ ℓ → p ≤ ℓ →
    |d n k - dLim k| ≤ 1/((k : ℝ)+1)^p
  let candidates n := (range (cap n + 1)).filter (ready n)
  have hzero (n : ℕ) : 0 ∈ candidates n := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega : 0 < cap n + 1),
      fun k _ hk hz _ => (by omega : False).elim⟩
  let L n := (candidates n).max' ⟨0, hzero n⟩
  have hL (n : ℕ) : L n ∈ candidates n := max'_mem _ _
  refine ⟨L, ?_, fun n => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (hL n)).1),
    fun n => (mem_filter.mp (hL n)).2⟩
  apply tendsto_atTop.mpr
  intro m
  have hready : ∀ᶠ n in atTop, ready n m := by
    have he (k : ℕ) : ∀ᶠ n in atTop, |d n k-dLim k| ≤ 1/((k : ℝ)+1)^m := by
      have hε : 0 < 1/((k : ℝ)+1)^m := by positivity
      filter_upwards [Metric.tendsto_nhds.mp (hlim k) _ hε] with n hn
      exact le_of_lt (by simpa only [Real.dist_eq] using hn)
    have hfinite : ∀ᶠ n in atTop, ∀ k ∈ range (m+1), |d n k-dLim k| ≤ 1/((k : ℝ)+1)^m :=
      (eventually_all_finset (range (m+1))).mpr (fun k _ => he k)
    filter_upwards [hfinite] with n hn k p _ hk hp
    refine (hn k (mem_range.mpr (by omega))).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k] : (1 : ℝ) ≤ (k : ℝ)+1) hp
  filter_upwards [tendsto_atTop.mp hcap m, hready] with n hcn hn
  exact le_max' (candidates n) m (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)

/-- The same clip transfers all the fixed power bounds of the limiting
rejection ranks. For power p, the added coefficient is at most one. -/
theorem cutoff_diagonal_power (d : ℕ → ℕ → ℝ) (dLim : ℕ → ℝ) (cap : ℕ → ℕ)
    (C : ℕ → ℝ)
    (hlim : ∀ k, Tendsto (fun n => d n k) atTop (𝓝 (dLim k)))
    (hcap : Tendsto cap atTop atTop)
    (hdecay : ∀ p k : ℕ, 1 ≤ k → dLim k ≤ C p/(k : ℝ)^p) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ (∀ n, L n ≤ cap n) ∧
      ∀ p : ℕ, ∀ᶠ n in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ L n →
        d n k ≤ (C p+1)/(k : ℝ)^p := by
  obtain ⟨L,hL,hLc,herr⟩ := cutoff_diagonal d dLim cap hlim hcap
  refine ⟨L,hL,hLc,fun p => ?_⟩
  filter_upwards [tendsto_atTop.mp hL p] with n hp k hk hkL
  have h := (le_abs_self (d n k-dLim k)).trans (herr n k p hk hkL hp)
  have hd := hdecay p k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : 1/((k : ℝ)+1)^p ≤ 1/(k : ℝ)^p :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hk'.le (by linarith) _)
  rw [add_div]
  linarith only [h,hd,hs]


/-- Choose an even group size tending to infinity while enforcing
any finite collection of estimates at each fixed group size. The
ceiling allows the scale bounds of the growing clip to be kept. -/
theorem slow_even_group_choice (ready : ℕ → ℕ → Prop) (cap : ℕ → ℕ)
    (q₀ : ℕ) (hcap : Tendsto cap atTop atTop)
    (hready : ∀ b : ℕ, ∀ᶠ n in atTop, ready n (2*(q₀+b))) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      (∀ n, Even (q n) ∧ 2*q₀ ≤ q n) ∧
      ∀ᶠ n in atTop, ready n (q n) ∧ q n ≤ cap n := by
  classical
  let C n := (range (cap n + 1)).filter
    (fun b => ready n (2*(q₀+b)) ∧ 2*(q₀+b) ≤ cap n)
  let f n := (insert 0 (C n)).max' ⟨0,mem_insert_self _ _⟩
  let q n := 2*(q₀+f n)
  have hfloor (b : ℕ) : ∀ᶠ n in atTop, b ∈ C n := by
    filter_upwards [tendsto_atTop.mp hcap (2*(q₀+b)),hready b] with n hn hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hr,hn⟩
  refine ⟨q,?_,fun n => ⟨⟨q₀+f n,by dsimp [q]; omega⟩,by dsimp [q]; omega⟩,?_⟩
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [hfloor m] with n hm
    have h : m ≤ f n := le_max' _ _ (mem_insert_of_mem hm)
    dsimp [q]
    omega
  · filter_upwards [hfloor 1] with n hn
    have h₁ : 1 ≤ f n := le_max' _ _ (mem_insert_of_mem hn)
    have hm : f n ∈ insert 0 (C n) := max'_mem _ _
    rcases mem_insert.mp hm with hz | hh
    · omega
    · exact (mem_filter.mp hh).2

end WindowTree
