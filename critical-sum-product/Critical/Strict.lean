module
public import Critical.Marginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology Real
namespace Critical
variable {r n t : ℕ} {p x : Fin r → ℝ}

def slack (p x : Fin r → ℝ) (t n : ℕ) := (n : ℝ)-t-∑ i, ranks p x n i
def share (p x : Fin r → ℝ) (n : ℕ) (i : Fin r) := (ranks p x n i+1)/n
theorem root_top : Tendsto (fun n : ℕ => √n) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

namespace Profile

theorem slack_lim (hp : Parameters p) (P : Profile p t x) :
    Tendsto (fun n : ℕ => slack p x t n / √n) atTop (𝓝 (-∑ i, quant p x i)) := by
  have h := (P.total_limit hp).neg.sub ((tendsto_const_nhds (x := (t : ℝ))).div_atTop root_top)
  simpa only [slack,sub_zero,← neg_div,← sub_div,neg_sub,sub_right_comm] using h

theorem scaled_lim (hp : Parameters p) (P : Profile p t x) (i : Fin r) :
    Tendsto (fun n : ℕ => (share p x n i-(1-p i))*√n) atTop (𝓝 (quant p x i)) := by
  have h := (P.limit hp i).add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop root_top)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold offset share
  field_simp
  rw [sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem share_lim (hp : Parameters p) (P : Profile p t x) (i : Fin r) :
    Tendsto (fun n : ℕ => share p x n i) atTop (𝓝 (1-p i)) := by
  have h := ((P.scaled_lim hp i).div_atTop root_top).add_const (1-p i)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_right₀ _ (by positivity : √(n : ℝ) ≠ 0),sub_add_cancel]

theorem good (hp : Parameters p) (P : Profile p t x) :
    ∀ᶠ n : ℕ in atTop, ∀ i, share p x n i ∈ Set.Ioo (0 : ℝ) 1 ∧
      ranks p x n i ∈ Set.Icc (0 : ℝ) (n-1 : ℝ) := by
  apply eventually_all.mpr
  intro i
  have q := hp.omit i
  filter_upwards [(P.share_lim hp i).eventually
    (Ioo_mem_nhds (half_lt_self q.1) q.2),
    eventually_threshold (half_pos q.1) 0 1,eventually_gt_atTop 0] with n h g hn
  have u : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨l,b⟩ := h
  refine ⟨⟨(half_pos q.1).trans l,b⟩,?_⟩
  unfold share at l b
  constructor <;> nlinarith [(lt_div_iff₀ u).mp l,(div_lt_iff₀ u).mp b]

theorem step (hp : Parameters p) (ht : r ≤ t) (P : Profile p t x) :
    ∀ᶠ n : ℕ in atTop,
      let m := n+1
      let b := share p x m
      (∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∑ i, b i) + slack p x t m / m ≤ 1 ∧
      1 - (slack p x t m - slack p x t n) < ∑ i, pooled (b i) (1-p i) 1 := by
  have hr : Nonempty (Fin r) := ⟨⟨0,by have := hp.rows; omega⟩⟩
  filter_upwards [P.good hp,(tendsto_add_atTop_nat 1).eventually (P.good hp)] with n g g'
  refine ⟨fun i => (g' i).1,?_,?_⟩
  · simp only [share,slack,← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [show (r : ℝ) ≤ t by exact_mod_cast ht]
  have h (i) : ranks p x (n+1) i - ranks p x n i <
      pooled (share p x (n+1) i) (1-p i) 1 := by
    have e : mix n (1-p i) (ranks p x n i) 1 = x i := by
      rw [mix,sub_add_cancel,ranks,(rank_spec n (hp.omit i) (Set.Ioo_subset_Icc_self (P.interior i))).2]
      ring
    have a := pooling (hp.omit i) (g i).2 (h := 1) ⟨zero_lt_one,le_rfl⟩
    simp only [pool,e] at a
    simpa only [share,ranks,Nat.cast_add,Nat.cast_one] using a
  refine lt_of_eq_of_lt ?_ (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i))
  rw [sum_sub_distrib,slack,slack,Nat.cast_add,Nat.cast_one]
  ring

theorem slack_pos (hp : Parameters p) (ht : r ≤ t) (P : Profile p t x) :
    ∀ᶠ n : ℕ in atTop, 0 < slack p x t n := by
  suffices ∀ᶠ n : ℕ in atTop, 0 < slack p x t (n+1) by
    obtain ⟨N,hN⟩ := eventually_atTop.mp this
    filter_upwards [eventually_gt_atTop N] with m hm
    cases m with
    | zero => omega
    | succ n => exact hN n (by omega)
  filter_upwards [P.step hp ht,P.bound,(tendsto_add_atTop_nat 1).eventually P.bound] with n h a b
  have s : 0 ≤ slack p x t (n+1) := sub_nonneg.mpr b
  have u := pooled_sum_le h.1 hp.omit
    (le_trans (le_add_of_nonneg_right (div_nonneg s (Nat.cast_nonneg _))) h.2.1)
    hp.critical.le (h := 1) ⟨zero_le_one,le_rfl⟩
  linarith only [h.2.2,u,show 0 ≤ slack p x t n from sub_nonneg.mpr a]

theorem recurrence (hp : Parameters p) (ht : r ≤ t) (P : Profile p t x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let m : ℝ := ↑(n+1)
      slack p x t (n+1) / (2*(m+C*√m)) ≤ slack p x t (n+1) - slack p x t n := by
  let j : Fin r := ⟨0,by have := hp.rows; omega⟩
  let q := 1-p j
  have hq := hp.omit j
  have v : 0 < q*(1-q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  let K := |quant p x j| - (∑ i, quant p x i) + 1
  have kp : 0 < K := by unfold K; linarith [abs_nonneg (quant p x j),P.nonpos hp]
  let C := K/(q*(1-q))
  have cp : 0 < C := div_pos kp v
  refine ⟨C,cp,?_⟩
  have aux : ∀ᶠ m : ℕ in atTop, 0 < slack p x t m / m ∧
      share p x m j + slack p x t m / m < 1 ∧
      |share p x m j-q| + slack p x t m / m ≤ C / √m * (q*(1-q)) := by
    have e := ((P.scaled_lim hp j).abs.add (P.slack_lim hp))
    have l := (P.share_lim hp j).add ((P.slack_lim hp).div_atTop root_top)
    rw [add_zero] at l
    filter_upwards [e.eventually (gt_mem_nhds (show |quant p x j| + -(∑ i, quant p x i) < K
      by unfold K; linarith)),l.eventually (gt_mem_nhds hq.2),P.slack_pos hp ht,
      eventually_gt_atTop 0] with m h a s hm
    have u := sqrt_nonneg (m : ℝ)
    rw [abs_mul,abs_of_nonneg u] at h
    refine ⟨div_pos s (by positivity),?_,?_⟩
    · simpa [div_div,Real.mul_self_sqrt] using a
    rw [div_mul_eq_mul_div,show C*(q*(1-q)) = K from div_mul_cancel₀ _ v.ne',
      le_div_iff₀ (by positivity)]
    rw [add_mul,div_mul_eq_mul_div,show slack p x t m * √m / m = slack p x t m / √m by
      field_simp; rw [sq_sqrt (Nat.cast_nonneg m)]]
    exact h.le
  filter_upwards [P.step hp ht,(tendsto_add_atTop_nat 1).eventually aux] with n h g
  have a := pooled_deficit j h.1 hp.omit hp.critical g.1 h.2.1 g.2.1
    (div_nonneg cp.le (sqrt_nonneg _)) g.2.2
  dsimp only
  have eq (m : ℝ) (hm : 0 < m) (z : ℝ) :
      z / (2*(m+C*√m)) = z/m/(2*(1+C/√m)) := by
    field_simp
    linarith only [congrArg (fun y => z*C*y) (sq_sqrt hm.le)]
  rw [eq _ (by positivity)]
  linarith only [a,h.2.2]

private theorem compare_step {n m C a b : ℝ} (hn : 0 ≤ n) (hm : m = n+1)
    (hc : 0 < C) (hb : 0 < b) (h : b/(2*(m+C*√m)) ≤ b-a) :
    a/(√n+(2*C+1)) ≤ b/(√m+(2*C+1)) := by
  have mp : 0 < m := by linarith
  have sn := sqrt_nonneg n
  have sm := sqrt_pos.mpr mp
  have u := sq_sqrt hn
  have v := sq_sqrt mp.le
  have d : √m ≤ √n+1 := by nlinarith
  have e : (√m-√n)*(√m+√n) = 1 := by nlinarith
  have l : 2*(m+C*√m) ≤ (√m+(2*C+1))*(√m+√n) := by
    nlinarith only [v,mul_le_mul_of_nonneg_left d sm.le,mul_nonneg (by positivity : 0 ≤ 2*C+1) sn]
  have g := (div_le_iff₀ (by positivity : 0 < (√m+(2*C+1))*(√m+√n))).mp
    ((div_le_div_of_nonneg_left hb.le (by positivity) l).trans h)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √m+√n)
  linarith only [g,congrArg (fun y => b*y) e]

theorem strict (hp : Parameters p) (ht : r ≤ t) (P : Profile p t x) :
    ∑ i, quant p x i < 0 := by
  obtain ⟨C,hc,h⟩ := P.recurrence hp ht
  let f (n : ℕ) := slack p x t n / (√n+(2*C+1))
  have ev : ∀ᶠ n : ℕ in atTop, 0 < f n ∧ f n ≤ f (n+1) := by
    filter_upwards [h,P.slack_pos hp ht,(tendsto_add_atTop_nat 1).eventually (P.slack_pos hp ht)]
      with n g s w
    exact ⟨div_pos s (by positivity),compare_step (Nat.cast_nonneg n) (by push_cast; ring) hc w g⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  have pos : 0 < -(∑ i, quant p x i) := by
    apply lt_of_lt_of_le (hN N le_rfl).1
    apply ge_of_tendsto (P.slack_lim hp)
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,P.slack_pos hp ht] with n hn hn' s
    have l : f N ≤ f n := by
      clear s hn'
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (hN n hn).2
    exact l.trans (div_le_div_of_nonneg_left s.le (by positivity) (le_add_of_nonneg_right (by positivity)))
  exact neg_pos.mp pos

end Profile

theorem gaussian_lt (hp : Parameters p) {c : Fin r → ℝ} (hc : ∑ i, c i < 0) :
    gaussian p c < G p := by
  have hr : 0 < r := by have := hp.rows; omega
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine lt_of_lt_of_le ?_ (gaussian_le_G (balance_sum hr c) p)
  unfold gaussian normalMass
  apply lt_of_not_ge
  intro h
  have l := Real.log_le_log (prod_pos (fun i _ => (Phi_mem _).1)) h
  rw [Real.log_prod (fun i _ => (Phi_mem _).1.ne'), Real.log_prod (fun i _ => (Phi_mem _).1.ne')] at l
  apply (not_lt.mpr l)
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  apply log_lt_log (Phi_mem _).1
  apply normal_strict hp i
  unfold balance
  linarith [div_neg_of_neg_of_pos hc (by positivity : (0 : ℝ) < r)]


theorem Mn_lt_G (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n) : Mn p t n < G p := by
  obtain ⟨U,h,e⟩ := Mn_realized hp t n
  rw [← e]
  by_cases pos : 0 < score p U
  · have P := profile_of_cross hp ht hn h pos
    have a := gaussian_lt hp (P.strict hp ht)
    simpa only [score,gaussian,normal_quant hp P.interior] using a
  exact (le_of_not_gt pos).trans_lt (G_pos p)
end Critical
