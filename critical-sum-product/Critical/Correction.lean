module
public import Critical.OptimalRanks
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF CrossMany Real Filter Topology Finset
namespace Critical.Corr
variable {r n t : ℕ} {p c u : Fin r → ℝ} {a : ℝ}

def Fits (p c : Fin r → ℝ) (t : ℕ) (a K : ℝ) (n : ℕ) (v : ℝ) :=
  |log v-approx p c t a n| ≤ K/n

def Located (p c : Fin r → ℝ) (t : ℕ) (K : ℝ) (n : ℕ) (u : Fin r → ℝ) :=
  (∀ i, |disp p c n u i| ≤ K) ∧ 0 ≤ slack t n u ∧ slack t n u ≤ K/√n

theorem fit_of_scaled (hn : 0 < n) {K v : ℝ}
    (h : |n*(log v-approx p c t a n)| ≤ K) : Fits p c t a K n v := by
  have j : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos j,mul_comm] at h
  exact (le_div_iff₀ j).mpr h

/-- Theorem 9. The same constants work for all optimizers at each sufficiently large n. -/
theorem correction (hp : Parameters p) (ht : r ≤ t) (hc : ∑ i, c i = 0)
    (hg : gaussian p c = G p) :
    0 < bracket p c t ∧ ∃ a : ℝ, 0 < a ∧ (∀ i, rate (1-p i) (c i) = a) ∧
    (∀ b, Rounded p c t b → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      Fits p c t a K n (score p (block n (b n)))) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      Fits p c t a K n (Mn p t n) ∧
      (∀ U : Fin r → Family n, Cross t U → score p U = Mn p t n →
        Located p c t K n (actual p U)) ∧
      (∀ b : Fin r → ℕ, (∑ i, b i) = n-t →
        (∀ d : Fin r → ℕ, (∑ i, d i) = n-t →
          Finite.H p n (fun i => d i) ≤ Finite.H p n (fun i => b i)) →
        Fits p c t a K n (Finite.H p n (fun i => b i)) ∧ Located p c t K n (fun i => b i)) ∧
      (∀ u ∈ Finite.simplex r n t, IsMaxOn (Finite.H p n) (Finite.simplex r n t) u →
        Fits p c t a K n (Finite.H p n u) ∧ Located p c t K n u) := by
  obtain ⟨a,ha,d⟩ := multiplier hp hc hg
  refine ⟨bracket_pos hp ht hc,a,ha,d,fun b hb => ?_,?_⟩
  · obtain ⟨K,hK,h⟩ := rounded_error hp hc hg d hb
    exact ⟨K,hK,by filter_upwards [h,eventually_gt_atTop 0] with n hn l using fit_of_scaled l hn⟩
  obtain ⟨b,hb⟩ := rounded_exists hp hc t
  obtain ⟨B,hB,lo⟩ := rounded_error hp hc hg d hb
  obtain ⟨C,hC,hi⟩ := upper_error hp hc hg d t
  let K := B+C+(B+C)/a
  have k : B+C ≤ K := le_add_of_nonneg_right (by positivity)
  have k' : B+C ≤ K*a := (div_le_iff₀ ha).mp (le_add_of_nonneg_left (by positivity))
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [lo,hi,hb.choose_spec,eventually_gt_atTop 0] with n l h w hn
  obtain ⟨tn,s,_⟩ := w
  rw [Finite.score_block hp s] at l
  have j : (0:ℝ) < n := by exact_mod_cast hn
  have aux (u : Fin r → ℝ) (m : ∀ i, u i ∈ Set.Icc (0:ℝ) n) (e : 0 ≤ slack t n u)
      (z : Finite.H p n (fun i => b n i) ≤ Finite.H p n u) :
      Fits p c t a K n (Finite.H p n u) ∧ Located p c t K n u := by
    have x := mul_le_mul_of_nonneg_left (log_le_log (Finite.H_pos hp (Finite.caps_mem s)) z) j.le
    have y := (abs_le.mp l).1
    have f := h u m
    have g : 0 ≤ a*√n*slack t n u := by positivity
    have v : 0 ≤ ∑ i, |disp p c n u i| := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨fit_of_scaled hn (abs_le.mpr ⟨by linarith,by linarith⟩),fun i => ?_,e,?_⟩
    · have i' := single_le_sum (f := fun j => |disp p c n u j|) (fun _ _ => abs_nonneg _) (mem_univ i)
      linarith
    · rw [le_div_iff₀ (sqrt_pos.mpr j)]
      apply le_of_mul_le_mul_left _ ha
      linarith
  have opt (U : Fin r → Family n) (v : Cross t U) (e : score p U = Mn p t n) :
      Fits p c t a K n (Mn p t n) ∧ Located p c t K n (actual p U) := by
    obtain ⟨m,z,y⟩ := feasible hp ht tn v e
    rw [← y]
    exact aux _ m z ((Finite.integer_le hp tn s).trans y.ge)
  obtain ⟨U,v,e⟩ := Mn_realized hp t n
  refine ⟨(opt U v e).1,fun V hV eV => (opt V hV eV).2,fun f hf mf => ?_,fun u hu mu => ?_⟩
  · have a' := Finite.caps_mem hf
    exact aux _ (Finite.simple_mem a') (simple_slack tn a').ge (mf _ s)
  exact aux _ (Finite.simple_mem hu) (simple_slack tn hu).ge (mu (Finite.caps_mem s))
end Critical.Corr
