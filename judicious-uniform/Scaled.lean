module

public import Reduction
public import Criterion

@[expose] public section

open Finset TwoColours
noncomputable section
namespace AllColours

variable {V : Type} {r : ℕ} {a b : ℝ}

def scale (r : ℕ) (a m : ℝ) (w : Finset V → ℝ) (S : Finset V) :=
  w S / (2^r * (a^r * m))

theorem cancel (T : Family V) (w : Finset V → ℝ) (x : V → ℝ) (p : ℝ)
    {m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    2^r * traceLoad r T (scale r a m w) x p = traceLoad r T w x p / (a^r*m) := by
  unfold traceLoad scale
  rw [mul_sum,sum_div]
  exact sum_congr rfl fun S _ => by field_simp

/-- An integral solution (including an endpoint) or a paid interior point. -/
def Paid [DecidableEq V] (r : ℕ) (T : Family V) (w z : Finset V → ℝ) : Prop :=
  ∃ (x : V → ℝ) (p : ℝ), valid x ∧ red r T w p x ≤ 1 ∧
    ((∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧ blu r T z p x ≤ 1 ∨
     p ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ (n : ℕ) (K : ℝ), 0 < n ∧ r ≤ n+1 ∧ 0 ≤ K ∧
       Ceiling n (p/(1-p)) (1-red r T w p x) K ∧
       blu r T z p x + K * cov r T w z x p ≤ 1)

def Budget (r : ℕ) (a b : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) → 0 < ∑ S ∈ T, w S →
    Paid r T (scale r a (∑ S ∈ T, w S) w) (scale r b (∑ S ∈ T, w S) w)

theorem traces (ha : 0 < a) (hb : 0 < b) (h : Budget r a b) : Traces r a b := by
  intro V _ _ T w ht hw
  let m := ∑ S ∈ T, w S
  have hm : 0 ≤ m := sum_nonneg hw
  rcases hm.eq_or_lt with hz | hp
  · have hzero : ∀ S ∈ T, w S = 0 := (sum_eq_zero_iff_of_nonneg hw).mp hz.symm
    have vanishes (x : V → ℝ) (p : ℝ) : traceLoad r T w x p = 0 :=
      sum_eq_zero fun S hS => by rw [hzero S hS, zero_mul]
    refine ⟨fun _ => 0, 0, fun _ => Or.inl rfl, by simp, ?_, ?_⟩ <;>
      rw [vanishes, sum_eq_zero hzero, mul_zero]
  have pos {c : ℝ} (hc : 0 < c) : ∀ S ∈ T, 0 ≤ scale r c m w S :=
    fun S hS => div_nonneg (hw S hS) (by positivity)
  have done (x : V → ℝ) (p : ℝ)
      (hf : red r T (scale r a m w) p x ≤ 1)
      (hg : blu r T (scale r b m w) p x ≤ 1) :
      traceLoad r T w x p ≤ a^r * m ∧ traceLoad r T w (blue x) (1-p) ≤ b^r * m := by
    rw [red,cancel _ _ _ _ ha hp,div_le_iff₀ (by positivity),one_mul] at hf
    rw [blu,cancel _ _ _ _ hb hp,div_le_iff₀ (by positivity),one_mul] at hg
    exact ⟨hf,hg⟩
  obtain ⟨x,p,hx,hf,⟨hi,hpc,hg⟩|⟨hpc,n,K,hn,hr,hk,hc,hpay⟩⟩ := h V T w ht hw hp
  · exact ⟨x,p,hi,hpc,done x p hf hg⟩
  obtain ⟨y,q,hy,_,hq,hr',hb'⟩ := criterion hn hr ht (pos ha) (pos hb) hx hpc hk hf hc hpay
  exact ⟨y,q,hy,hq,done y q hr' hb'⟩

theorem low (hr : r ≤ 3) (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1) :
    Budget r a b := by
  intro V _ _ T w ht _ hm
  have const {c : ℝ} (hc : 0 < c) :
      2^r * traceLoad r T (scale r c (∑ S ∈ T, w S) w) (fun _ => c) c = 1 := by
    rw [cancel _ _ _ _ hc hm]
    apply (div_eq_iff (by positivity)).mpr
    rw [one_mul,mul_sum,traceLoad]
    refine sum_congr rfl fun S hS => ?_
    rw [prod_const,← pow_add,Nat.add_sub_of_le (ht S hS).le,mul_comm]
  have he : 1-a = b := by linarith
  have hf : red r T (scale r a (∑ S ∈ T, w S) w) a (fun _ => a) = 1 := const ha
  refine ⟨fun _ => a,a,fun _ => ⟨ha.le,by linarith⟩,hf.le,
    Or.inr ⟨⟨ha,by linarith⟩,2,0,by decide,hr,le_rfl,?_,?_⟩⟩
  · exact cubic_ceiling (div_pos ha (by linarith)) (sub_nonneg.mpr hf.le)
  · simp only [zero_mul,add_zero,blu,he,show blue (fun _ : V => a) = (fun _ => b) from funext (fun _ => he)]
    exact (const hb).le

end AllColours
