module
public import Critical.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF CrossMany Real Filter Topology Finset
namespace Critical.Corr
variable {r n t : ℕ} {p c u : Fin r → ℝ} {a : ℝ}

def approx (p c : Fin r → ℝ) (t : ℕ) (a : ℝ) (n : ℕ) :=
  log (G p)-a/√n*bracket p c t

def slack (t n : ℕ) (u : Fin r → ℝ) := (n:ℝ)-t-∑ i, u i
def disp (p c : Fin r → ℝ) (n : ℕ) (u : Fin r → ℝ) (i : Fin r) :=
  u i-base (1-p i) (c i) n

theorem model_sum (hp : Parameters p) (hc : ∑ i, c i = 0) (hg : gaussian p c = G p)
    (ha : ∀ i, rate (1-p i) (c i) = a) (t n : ℕ) (u : Fin r → ℝ) :
    (∑ i, model (1-p i) (c i) n (disp p c n u i)) =
      approx p c t a n - a*step n*slack t n u := by
  have k (i) : Edge.K (1-p i) (c i/σ (1-p i)) =
      2/3-(1-p i)/3-skew p c i/6 := by
    rw [Edge.K,Edge.D,sigma_compl,skew]; ring
  have f : ∑ i, g (1-p i) (c i) = log (G p) := by
    rw [← hg,log_gaussian]; simp [g,sigma_compl]
  have d : ∑ i, disp p c n u i = (∑ i, u i)-n := by
    simp [disp,base,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hp.critical,hc]
  simp only [model,adj,ha,k,← mul_add,sum_add_distrib,← mul_sum,f,d,sum_sub_distrib,
    ← sum_div,hp.critical,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold approx step bracket slack
  ring

theorem err_sum (hp : Parameters p) (hc : ∑ i, c i = 0) (hg : gaussian p c = G p)
    (ha : ∀ i, rate (1-p i) (c i) = a) (t : ℕ)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) n) :
    (∑ i, err (1-p i) (c i) n (disp p c n u i)) =
      n*(log (Finite.H p n u)-approx p c t a n)+a*√n*slack t n u := by
  have l : log (Finite.H p n u) = ∑ i, log (F n (1-p i) (u i)) :=
    log_prod fun i _ => (Finite.F_pos (hu i) (hp.omit i)).ne'
  have e (i) : base (1-p i) (c i) n + disp p c n u i = u i := by simp [disp]
  have j : (n:ℝ)*step n = √n := by
    rw [step,mul_one_div,div_sqrt]
  simp only [err,e,← mul_sum,sum_sub_distrib,model_sum hp hc hg ha t n u,l]
  linarith only [congrArg (fun x => a*x*slack t n u) j]

theorem upper_error (hp : Parameters p) (hc : ∑ i, c i = 0) (hg : gaussian p c = G p)
    (ha : ∀ i, rate (1-p i) (c i) = a) (t : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ u : Fin r → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) n) →
      n*(log (Finite.H p n u)-approx p c t a n)+a*√n*slack t n u+
      (∑ i, |disp p c n u i|) ≤ K := by
  choose K k h using fun i => global_error (hp.omit i) (c i)
  refine ⟨(∑ i, K i)+1,by linarith [sum_nonneg (s := univ) (fun i _ => (k i).le)],?_⟩
  filter_upwards [eventually_all.mpr h] with n hn
  intro u hu
  rw [← err_sum hp hc hg ha t hu,← sum_add_distrib]
  exact (sum_le_sum (fun i _ => hn i _ (hu i))).trans (le_add_of_nonneg_right zero_le_one)

theorem simple_slack (hn : t ≤ n) (hu : u ∈ Finite.simplex r n t) :
    slack t n u = 0 := by
  rw [slack,show ∑ i, u i = ((n-t : ℕ):ℝ) from hu.2,Nat.cast_sub hn,sub_self]

theorem rounded_error (hp : Parameters p) (hc : ∑ i, c i = 0) (hg : gaussian p c = G p)
    (ha : ∀ i, rate (1-p i) (c i) = a) {b : ℕ → Fin r → ℕ} (hb : Rounded p c t b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |n*(log (score p (block n (b n)))-approx p c t a n)| ≤ K := by
  obtain ⟨D,hD⟩ := hb
  choose K k h using fun i => bounded_error (hp.omit i) (c i) D
  refine ⟨(∑ i, K i)+1,by linarith [sum_nonneg (s := univ) (fun i _ => (k i).le)],?_⟩
  filter_upwards [eventually_all.mpr h,hD] with n hn h'
  obtain ⟨l,s,w⟩ := h'
  have u := Finite.caps_mem s
  have e := err_sum hp hc hg ha t (Finite.simple_mem u)
  rw [simple_slack l u,mul_zero,add_zero,← Finite.score_block hp s] at e
  rw [← e]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hn i _ (w i))).trans
    (le_add_of_nonneg_right zero_le_one))
end Critical.Corr
