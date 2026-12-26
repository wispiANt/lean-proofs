module

public import KSStability
public import KSApprox

@[expose] public section

/-! An empirical count is close in mean square to the prediction obtained
by independently resampling one column and inspecting the other columns. -/
namespace KSRandom
noncomputable section
open Finset KSAttachment Filter Topology
variable {p n a a' h h' z : ℝ}

private theorem product_transfer (hn : 0 ≤ n)
    (hz : 0 ≤ z ∧ z ≤ 1) (ha : 0 ≤ a' ∧ a' ≤ n)
    (hh : 0 ≤ h ∧ h ≤ 1) (hh' : 0 ≤ h' ∧ h' ≤ 1) :
    (z-h)*(a-n*h) ≤ (z-h')*(a'-n*h') + 2*(|a'-a| + n*|h'-h|) := by
  have lhs : |(z-h)*(a-a')| ≤ |a'-a| := by
    rw [abs_mul,abs_sub_comm a' a]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have rhs : |(h'-h)*(a'+n*(z-h-h'))| ≤ |h'-h| *(2*n) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have lo : -2 ≤ z-h-h' := by linarith
    have hi : z-h-h' ≤ 1 := by linarith
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left lo hn, mul_le_mul_of_nonneg_left hi hn]
  linarith [(le_abs_self _).trans lhs, (le_abs_self _).trans rhs,abs_nonneg (a'-a)]

variable {U : Type} [Fintype U] [DecidableEq U]
local notation "N" => (Fintype.card U : ℝ)
local notation "Graph" => Finset (U × U)

def predictionError (p : ℝ) (b : U → Graph → ℝ) (g : ℕ → ℝ) :=
  ∑ i : U, avg p (fun s => |avg p (fun t => b i (mix (col i) s t)) - g (rows (s \ col i))|)

private theorem after_resample (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : U) (b : Graph → ℝ) (f : Graph → ℕ) (g : ℕ → ℝ)
    (hf : ∀ s, f s ≤ Fintype.card U) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1) :
    avg p (fun s => (b s - g (rows (s \ col i))) *
      ((f (s \ col i) : ℝ) - N*g (rows (s \ col i)))) ≤
    N * avg p (fun s => |avg p (fun t => b (mix (col i) s t)) - g (rows (s \ col i))|) := by
  rw [← resample p (col i), ← avg_mul]
  apply avg_mono hp hp'
  intro s
  have eq (t : Graph) : mix (col i) s t \ col i = s \ col i := by
    ext x
    by_cases h : x ∈ col i <;> simp only [Finset.mem_sdiff, mem_mix, h] <;> simp
  simp_rw [eq]
  rw [avg_mul_right, avg_sub, avg_const]
  conv_rhs => rw [mul_comm]
  have nonneg : 0 ≤ N := Nat.cast_nonneg _
  have norm : |(f (s \ col i) : ℝ) - N*g (rows (s \ col i))| ≤ N := by
    obtain ⟨lo,hi⟩ := hg (rows (s \ col i))
    have up : (f (s \ col i) : ℝ) ≤ N := Nat.cast_le.mpr (hf _)
    rw [abs_le]
    constructor <;> linarith [mul_nonneg nonneg lo, mul_le_mul_of_nonneg_left hi nonneg,
      Nat.cast_nonneg (α := ℝ) (f (s \ col i))]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left norm (abs_nonneg _)

private theorem column_moment (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : U) (b : Graph → ℝ) (f : Graph → ℕ) (g : ℕ → ℝ)
    (hb : ∀ s, 0 ≤ b s ∧ b s ≤ 1) (hf : ∀ s, f s ≤ Fintype.card U)
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (lip : ∀ k l : ℕ, |g k - g l| ≤ p * |(k:ℝ)-l|) :
    avg p (fun s => (b s - g (rows s)) * ((f s : ℝ) - N*g (rows s))) ≤
    N * avg p (fun s => |avg p (fun t => b (mix (col i) s t)) - g (rows (s \ col i))|) +
      2 * (avg p (fun s => |(f (s \ col i) : ℝ) - f s|) +
        N*p * avg p (fun s => |(rows (s \ col i) : ℝ) - rows s|)) := by
  refine le_trans ?_ (add_le_add (after_resample hp hp' i b f g hf hg) le_rfl)
  rw [← avg_mul (x := N*p), ← avg_add, ← avg_mul, ← avg_add]
  apply avg_mono hp hp'
  intro s
  have nonneg : 0 ≤ N := Nat.cast_nonneg _
  have up : (f (s \ col i) : ℝ) ≤ N := Nat.cast_le.mpr (hf _)
  refine (product_transfer nonneg (hb s) ⟨Nat.cast_nonneg _, up⟩
    (hg (rows s)) (hg (rows (s \ col i)))).trans ?_
  rw [mul_assoc N p]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (lip _ _) nonneg)) (by norm_num))

theorem resampling_moment {err : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (b : U → Graph → ℝ) (f : Graph → ℕ) (g : ℕ → ℝ)
    (hb : ∀ i s, 0 ≤ b i s ∧ b i s ≤ 1) (hf : ∀ s, f s ≤ Fintype.card U)
    (total : ∀ s, (∑ i, b i s) = (f s : ℝ))
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (lip : ∀ k l : ℕ, |g k - g l| ≤ p * |(k:ℝ)-l|)
    (pred : predictionError p b g ≤ err) :
    avg p (fun s => ((f s : ℝ) - N * g (rows s))^2) ≤
      2 * (changeSum p f + N*p*changeSum p (rows (U:=U))) + N*err := by
  have eq (s : Graph) : ((f s : ℝ) - N * g (rows s))^2 =
      ∑ i, (b i s - g (rows s))*((f s : ℝ) - N*g (rows s)) := by
    rw [← sum_mul, sum_sub_distrib, total, sum_const, card_univ, nsmul_eq_mul, sq]
  simp_rw [eq]
  rw [avg_sum]
  have sum := sum_le_sum (s := univ)
    (fun i _ => column_moment hp hp' i (b i) f g (hb i) hf hg lip)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at sum
  refine sum.trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left pred (Nat.cast_nonneg _))

theorem moment_tail {V : Type} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (he : 0 < ε) (hn : 0 < n)
    (f g : Finset V → ℝ) :
    mass p (fun s => ε ≤ |f s/n - g s|) * (n*ε)^2 ≤
    avg p (fun s => (f s - n*g s)^2) := by
  rw [← avg_ind, ← avg_mul_right]
  apply avg_mono hp hq
  intro s
  by_cases h : ε ≤ |f s/n - g s|
  · rw [ind_yes h,one_mul,← sq_abs (f s - n*g s)]
    apply pow_le_pow_left₀ (by positivity)
    have eq : f s - n*g s = n*(f s/n - g s) := by field_simp
    rw [eq,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left h hn.le
  rw [ind_no h,zero_mul]
  exact sq_nonneg _

private theorem change_bound {q Q : ℝ} (hn : 1 ≤ n) (hQ : 0 < Q) (hq : Q ≤ q)
    (h : q*a ≤ n * Real.sqrt n + 2*n) : a ≤ 3/Q*(n*Real.sqrt n) := by
  have hs := Real.one_le_sqrt.mpr hn
  have hn' : 0 < n := by linarith
  have hq' := hQ.trans_le hq
  calc
    a ≤ (n * Real.sqrt n + 2*n) / q := (le_div_iff₀ hq').mpr (by linarith)
    _ ≤ (n * Real.sqrt n + 2*n) / Q :=
      div_le_div_of_nonneg_left (by positivity) hQ hq
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right hQ).mpr
      nlinarith

def momentRate (c Q ε n : ℝ) :=
  ((2*(1+c)+c/Q)*(3/Q) / ε^2) / Real.sqrt n

theorem tendsto_momentRate (c Q ε : ℝ) :
    Tendsto (fun n : ℕ => momentRate c Q ε n) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

theorem resampling_tail {c Q ε : ℝ} (hn : 1 ≤ N) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hpc : N*p = c) (hQ : 0 < Q)
    (hq : Q ≤ (1-p)^Fintype.card U) (he : 0 < ε)
    (b : U → Graph → ℝ) (f : Graph → ℕ) (g : ℕ → ℝ)
    (hb : ∀ i s, 0 ≤ b i s ∧ b i s ≤ 1) (hf : ∀ s, f s ≤ Fintype.card U)
    (total : ∀ s, (∑ i, b i s) = (f s : ℝ))
    (dir : (∀ i s, f s ≤ f (s \ col i) + 1) ∨ (∀ i s, f (s \ col i) ≤ f s + 1))
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (lip : ∀ k l : ℕ, |g k - g l| ≤ p * |(k:ℝ)-l|)
    (pred : predictionError p b g ≤
      p / (1-p)^Fintype.card U * changeSum p (rows (U:=U))) :
    mass p (fun s => ε ≤ |(f s : ℝ)/N - g (rows s)|) ≤ momentRate c Q ε N := by
  have hn' : 0 < N := by linarith
  have err := resampling_moment hp hp' b f g hb hf total hg lip pred
  have tail := moment_tail hp hp' he hn' (fun s => (f s : ℝ)) (fun s => g (rows s))
  have cf := change_bound hn hQ hq (count_shift hp hp' N hn' rfl f hf dir)
  have cr := change_bound hn hQ hq (count_shift hp hp' N hn' rfl
    (rows (U:=U)) (fun _ => card_le_univ _)
    (Or.inl (fun i s => (rows_up i s).trans (Nat.le_succ _))))
  let K := 3/Q*(N*Real.sqrt N)
  have aux : c/(1-p)^Fintype.card U * changeSum p (rows (U:=U)) ≤ c/Q*K := by
    calc
      _ ≤ c/(1-p)^Fintype.card U*K :=
        mul_le_mul_of_nonneg_left cr (div_nonneg hc (hQ.le.trans hq))
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc hQ hq)
        (by unfold K; positivity)
  rw [← mul_assoc N (p / _), ← mul_div_assoc, hpc] at err
  apply le_of_mul_le_mul_right _ (show 0 < (N*ε)^2 by positivity)
  refine (tail.trans err).trans ?_
  calc
    _ ≤ 2*(K+c*K)+c/Q*K :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add cf (mul_le_mul_of_nonneg_left cr hc)) (by norm_num)) aux
    _ = momentRate c Q ε N * (N*ε)^2 := by
      unfold K momentRate
      have a := Real.sqrt_pos.mpr hn'
      field_simp
      rw [Real.sq_sqrt hn'.le]

theorem resampling_eventually {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (b : Fin n → Finset (Fin n × Fin n) → ℝ)
      (f : Finset (Fin n × Fin n) → ℕ) (g : ℕ → ℝ),
    (∀ i s, 0 ≤ b i s ∧ b i s ≤ 1) → (∀ s, f s ≤ n) →
    (∀ s, (∑ i, b i s) = (f s : ℝ)) →
    ((∀ i s, f s ≤ f (s \ col i) + 1) ∨ (∀ i s, f (s \ col i) ≤ f s + 1)) →
    (∀ k, 0 ≤ g k ∧ g k ≤ 1) →
    (∀ k l : ℕ, |g k - g l| ≤ (c/n) * |(k:ℝ)-l|) →
    predictionError (c/n) b g ≤ (c/n) / (1-c/n)^n * changeSum (c/n) (rows (U:=Fin n)) →
    mass (c/n) (fun s => ε ≤ |(f s : ℝ)/n - g (rows s)|) ≤
      momentRate c (Real.exp (-c)/2) ε n := by
  filter_upwards [KSApprox.eventually_valid c, KSApprox.vacancy_lower hc] with n hn hq
  intro b f g hb hf total dir hg lip pred
  have pos : (0:ℝ) < n := by exact_mod_cast hn.1
  have hp := div_nonneg hc pos.le
  have hp' := (div_le_one pos).mpr hn.2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.1
  have hreal : 0 < Real.exp (-c)/2 := half_pos (Real.exp_pos _)
  have bound := resampling_tail (U:=Fin n) (by simpa using hn') hc hp hp'
    (by rw [Fintype.card_fin, mul_div_cancel₀ _ pos.ne']) hreal
    (by simpa using hq) he b f g hb (by simpa using hf) total dir hg lip (by simpa using pred)
  simpa using bound

theorem resampling_concentration {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε)
    (b : ∀ n : ℕ, Fin n → Finset (Fin n × Fin n) → ℝ)
    (f : ∀ n : ℕ, Finset (Fin n × Fin n) → ℕ) (g : ℕ → ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop,
      (∀ i s, 0 ≤ b n i s ∧ b n i s ≤ 1) ∧ (∀ s, f n s ≤ n) ∧
      (∀ s, (∑ i, b n i s) = (f n s : ℝ)) ∧
      ((∀ i s, f n s ≤ f n (s \ col i) + 1) ∨ (∀ i s, f n (s \ col i) ≤ f n s + 1)) ∧
      (∀ k, 0 ≤ g n k ∧ g n k ≤ 1) ∧
      (∀ k l : ℕ, |g n k - g n l| ≤ (c/n) * |(k:ℝ)-l|) ∧
      predictionError (c/n) (b n) (g n) ≤
        (c/n) / (1-c/n)^n * changeSum (c/n) (rows (U:=Fin n))) :
    Tendsto (fun n : ℕ => mass (c/n) (fun s => ε ≤ |(f n s : ℝ)/n - g n (rows s)|))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_momentRate c (Real.exp (-c)/2) ε)
  · filter_upwards [KSApprox.eventually_valid c] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn.1
    have hp := div_nonneg hc pos.le
    have hp' := (div_le_one pos).mpr hn.2
    rw [← avg_ind]
    have low := avg_mono (V := Fin n × Fin n) hp hp' (f := fun _ => 0)
      (g := fun s => ind (ε ≤ |(f n s : ℝ)/n - g n (rows s)|))
      (fun s => (ind_bounds _).1)
    rw [avg_const] at low
    exact low
  · filter_upwards [h,resampling_eventually hc he] with n h' ready
    obtain ⟨hb,hf,total,dir,hg,lip,pred⟩ := h'
    exact ready _ _ _ hb hf total dir hg lip pred

#print axioms resampling_moment
#print axioms resampling_concentration
end
end KSRandom
