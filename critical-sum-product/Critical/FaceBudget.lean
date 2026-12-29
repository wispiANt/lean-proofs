module
public import Critical.ApproxHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real CrossMany Filter Topology
namespace Critical.TwoRow
variable {k l r : ℕ} {x α ε η : ℝ}

def scale (ε : ℝ) := -log ε
def length (x ε : ℝ) := scale ε/(2*(-log x))

theorem scale_top : Tendsto scale (𝓝[>] (0:ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

theorem length_bounds (hx : x ∈ Set.Ioo (0:ℝ) 1) (u : x ≤ 1/2)
    (e : 0 < ε) (z : 1 ≤ scale ε) :
    0 < length x ε ∧ length x ε ≤ scale ε ∧ (x^⌈length x ε⌉₊)^2 ≤ ε := by
  have b : 1 ≤ 2*(-log x) := by linarith [log_le_sub_one_of_pos hx.1]
  have c : 0 < 2*(-log x) := by linarith
  have d : 0 < scale ε := by linarith
  refine ⟨div_pos d c,div_le_self d.le b,?_⟩
  have w := (div_le_iff₀ c).mp (Nat.le_ceil (length x ε))
  unfold scale at w
  apply (log_le_log_iff (pow_pos (pow_pos hx.1 _) _) e).mp
  rw [log_pow,log_pow]; push_cast; linarith

theorem head_budget (ha : 0 < α) (u : α ≤ 1/2) (v : 0 < η) (b : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ l : ℕ, (l:ℝ) ≤ 2*L →
      2*(b:ℝ)*l*(1-α)^⌈η*L⌉₊ ≤ 1 := by
  have a := mul_pos ha v
  have h : Tendsto (fun L => (α*η*L)*exp (-(α*η*L))) atTop (𝓝 0) := by
    simpa only [pow_one,id_eq,Function.comp_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop a)
  have g : ∀ᶠ L : ℝ in atTop, 4*b*((α*η*L)*exp (-(α*η*L))) < α*η :=
    (h.const_mul (4*b:ℝ)).eventually (gt_mem_nhds (by simpa using a))
  filter_upwards [g] with L hL
  intro l hl
  have f : 0 < 1-α := by linarith
  have s : (1-α)^⌈η*L⌉₊ ≤ exp (-(α*η*L)) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_exp]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos f)
      (Nat.cast_nonneg (α := ℝ) ⌈η*L⌉₊),mul_le_mul_of_nonneg_left (Nat.le_ceil (η*L)) ha.le]
  apply le_trans (mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 2*b*l))
  apply le_of_mul_le_mul_left _ a
  linarith only [hL,mul_le_mul_of_nonneg_left hl
    (by positivity : (0:ℝ) ≤ α*η*(2*b)*exp (-(α*η*L)))]

theorem candidate (ha : 0 < α) (u : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc α (1/2:ℝ), ∃ k : ℕ, 1 ≤ k ∧
      (k:ℝ) ≤ length x ε + 2*η*scale ε + 3 ∧
      ∃ D : Family k, Downward D ∧ (μ x D-1/2)^2 ≤ ε := by
  obtain ⟨b,h⟩ := half_uniform ha u
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (head_budget ha u v b)] with ε e z j
  intro x hx
  have i : x ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans_le hx.1,by linarith [hx.2]⟩
  obtain ⟨a,s,d⟩ := length_bounds i hx.2 e z
  let k := 2*⌈η*scale ε⌉₊
  let l := ⌈length x ε⌉₊
  have g : (l:ℝ) < length x ε+1 := Nat.ceil_lt_add_one a.le
  have f : (⌈η*scale ε⌉₊:ℝ) < η*scale ε+1 :=
    Nat.ceil_lt_add_one (mul_nonneg v.le (by linarith))
  have y : 0 < l := Nat.ceil_pos.mpr a
  obtain ⟨D,m,w⟩ := h k l (by unfold k; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
                              exact j l (by linarith)) x hx
  refine ⟨k+l,by omega,?_,D,m,(sq_le_sq.mpr ?_).trans d⟩
  · unfold k; push_cast; linarith
  rw [abs_of_nonneg w.1]
  exact w.2.trans (le_abs_self _)

variable {p : Fin r → ℝ} {i j : Fin r}

theorem extra_loss (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε) (k : ℕ) :
    1-(∏ a ∈ One.rest i j, p a)^k ≤ k*ε := by
  let y := ∏ a ∈ One.rest i j, p a
  have m := (One.rest_sum ne (fun a => 1-p a)).trans hp.critical
  have d := Cert.prod_loss (fun a => (hp.valid a).1.le)
    (y := fun _ => 1) (fun a => (hp.valid a).2.le) (fun _ => le_rfl) (One.rest i j)
  rw [prod_const_one] at d
  have h : 1-y ≤ ε := by unfold y; linarith
  have a : 0 ≤ y := prod_nonneg fun a _ => (hp.valid a).1.le
  have b : y ≤ 1 := prod_le_one₀ (fun a _ => (hp.valid a).1.le) (fun a _ => (hp.valid a).2.le)
  change 1-y^k ≤ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,h,mul_le_of_le_one_left (sub_nonneg.mpr b)
      (pow_le_one₀ a b (n := k))]

theorem baseline (ha : 0 < α) (u : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (r : ℕ) (p : Fin r → ℝ), Parameters p →
      ∀ i j : Fin r, i ≠ j → 1-p i ∈ Set.Icc α (1/2:ℝ) → p j = 1-p i+ε →
      1/4-ε*length (1-p i) ε/4-η*ε*scale ε ≤ M p 1 := by
  filter_upwards [self_mem_nhdsWithin,candidate ha u v,
    scale_top.eventually (eventually_ge_atTop (4/η))] with ε hε c m
  intro r p hp i j ne hx e
  obtain ⟨k,_,s,D,d,w⟩ := c _ hx
  let y := (∏ a ∈ One.rest i j, p a)^k
  have a : y ≤ 1 := pow_le_one₀ (prod_nonneg fun a _ => (hp.valid a).1.le)
    (prod_le_one₀ (fun a _ => (hp.valid a).1.le) (fun a _ => (hp.valid a).2.le))
  have b : 1-y ≤ k*ε := extra_loss hp ne e k
  have z : 0 < ε := hε
  apply le_trans _ (dual_lower hp ne d)
  change _ ≤ _ * y
  linarith only [b,w,mul_le_of_le_one_right (sq_nonneg (μ (1-p i) D-1/2)) a,
    mul_le_mul_of_nonneg_right s z.le,mul_le_mul_of_nonneg_right ((div_le_iff₀ v).mp m) z.le,z]
end Critical.TwoRow
