module
public import Critical.LogEdge
public import Critical.Sandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.Corr
variable {q : ℝ}

def err (q c : ℝ) (n : ℕ) (s : ℝ) :=
  (n:ℝ)*(log (F n q (base q c n+s))-model q c n s)

theorem local_error (hq : q ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    ∃ b A L C : ℝ, 0 < b ∧ 0 < A ∧ 0 < L ∧ 0 < C ∧ ∀ D : ℝ,
      ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ D →
        -A*s^2-L*|s|-C ≤ err q c n s ∧ err q c n s ≤ -b*s^2+L*|s|+C := by
  obtain ⟨b,A,hb,hA,a⟩ := quadratic hq c
  obtain ⟨L,hL,l⟩ := adj_lip hq c
  obtain ⟨C,hC,N,e⟩ := log_edge hq c
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp (a.and (l.and e))
  refine ⟨b,A,L,C,hb,hA,hL,hC,fun D => ?_⟩
  have lim : ∀ᶠ n in atTop, step n*D < ρ :=
    (step_zero.mul_const D).eventually (gt_mem_nhds (by simpa using hρ))
  filter_upwards [lim,eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn' hn''
  intro s hs
  obtain ⟨hp,he⟩ := step_spec hn''
  let x := c+step n*s
  have u : x-c = step n*s := by simp [x]
  have v : |x-c| = step n*|s| := by rw [u,abs_mul,abs_of_pos hp]
  obtain ⟨⟨a₁,a₂⟩,d,f⟩ := h (y := x) (by
    rw [Real.dist_eq,v]; exact (mul_le_mul_of_nonneg_left hs hp.le).trans_lt hn)
  rw [v,abs_le] at d
  rw [u] at a₁ a₂
  have j := abs_le.mp (f n hn')
  have r : base q x n = base q c n+s := by
    have t : (0:ℝ) < n := by exact_mod_cast hn''
    unfold base x step
    field_simp
    ring
  rw [r] at j
  have k : step n^2 * err q c n s = log (F n q (base q c n+s))-model q c n s := by
    rw [err,← mul_assoc,he,one_mul]
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [k,model]
    linarith only [a₁,j.1,mul_le_mul_of_nonneg_left d.1 hp.le]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [k,model]
    linarith only [a₂,j.2,mul_le_mul_of_nonneg_left d.2 hp.le]

theorem bounded_error (hq : q ∈ Set.Ioo (0:ℝ) 1) (c D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ D → |err q c n s| ≤ C := by
  obtain ⟨b,A,L,C,hb,hA,hL,hC,h⟩ := local_error hq c
  refine ⟨A*D^2+L*|D|+C,by positivity,?_⟩
  filter_upwards [h D] with n hn
  intro s hs
  obtain ⟨a,u⟩ := hn s hs
  have v := hs.trans (le_abs_self _)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left (sq_le_sq.mpr v) hA.le,
    mul_le_mul_of_nonneg_left v hL.le,mul_nonneg hb.le (sq_nonneg s),mul_nonneg hA.le (sq_nonneg D)]

theorem base_mem (hq : q ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, base q c n ∈ Set.Icc (0:ℝ) n := by
  have a := sigma_pos hq
  have t : Tendsto (fun n : ℕ => σ q*√n) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop a
  filter_upwards [t.eventually (eventually_gt_atTop |c/σ q|),eventually_gt_atTop 0] with n l hn
  have u := Edge.central hq hn l
  rw [show (n:ℝ)*q+σ q*√n*(c/σ q) = base q c n by unfold base; field_simp] at u
  exact ⟨u.hu,u.hv.le⟩

theorem global_error (hq : q ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (0:ℝ) (n:ℝ),
      err q c n (u-base q c n) + |u-base q c n| ≤ K := by
  obtain ⟨b,A,L,C,hb,_,hL,hC,h⟩ := local_error hq c
  let R := 1+(L+1+2*C)/b
  have r : 1 < R := lt_add_of_pos_right _ (by positivity)
  have rp : 0 < R := by linarith
  refine ⟨(L+1)*(2*R)+C,by positivity,?_⟩
  filter_upwards [h (2*R),base_mem hq c] with n hn m
  have far (N : ℕ) (s : ℝ) (l : R ≤ |s|) (v : |s| ≤ (N:ℝ))
      (u : base q c n+s ∈ Set.Icc (0:ℝ) n) : err q c n s+|s| ≤ -C := by
    induction N generalizing s with
    | zero =>
      simp only [Nat.cast_zero] at v
      linarith
    | succ N ih =>
      by_cases w : |s| ≤ 2*R
      · have d := (hn s w).2
        have e := (div_lt_iff₀ hb).mp (show (L+1+2*C)/b < |s| by unfold R at l; linarith)
        rw [← sq_abs s] at d
        linarith only [d,mul_lt_mul_of_pos_right e (rp.trans_le l),mul_lt_mul_of_pos_left (r.trans_le l) hC]
      push_cast at v
      have d := ih (s/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
        (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
        (by constructor <;> linarith [u.1,u.2,m.1,m.2])
      have e := (hn 0 (by rw [abs_zero]; positivity)).1
      have j := Finite.mid m u (by
        intro eq
        have : s = 0 := by linarith
        simp [this] at l
        linarith) hq
      rw [show (base q c n+(base q c n+s))/2=base q c n+s/2 by ring] at j
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at d
      unfold err model at d e ⊢
      simp only [add_zero,abs_zero] at e
      linarith only [d,e,mul_le_mul_of_nonneg_left j.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  intro u hu
  by_cases w : |u-base q c n| ≤ 2*R
  · linarith only [(hn _ w).2,mul_nonneg hb.le (sq_nonneg (u-base q c n)),
      mul_le_mul_of_nonneg_left w hL.le,w]
  obtain ⟨N,hN⟩ := exists_nat_gt |u-base q c n|
  exact (far N _ (by linarith) hN.le (by simpa using hu)).trans
    ((neg_nonpos.mpr hC.le).trans (by positivity))
end Critical.Corr
