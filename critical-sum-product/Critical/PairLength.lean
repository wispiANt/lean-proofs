module
public import Critical.PairBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real CrossMany Filter Topology
namespace Critical.TwoRow
variable {k b : ℕ} {α ε η : ℝ}

theorem winner_length (ha : 0 < α) (u : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (r : ℕ) (p : Fin r → ℝ), Parameters p →
      ∀ i j : Fin r, i ≠ j → 1-p i ∈ Set.Icc α (1/2:ℝ) → p j = 1-p i+ε →
      ∀ k : ℕ, ∀ D : Family k, Winner p i j D → (k:ℝ) ≤ (1+η)*length (1-p i) ε := by
  let B := -log α
  have f : 0 < B := by unfold B; linarith [log_le_sub_one_of_pos ha]
  let δ := η/(1+η+4*B)
  have d : 0 < δ := by unfold δ; positivity
  have l : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have e : δ*(1+η+4*B) = η := div_mul_cancel₀ _ (by positivity)
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 1),
    winner_budget ha u d] with ε he y g
  intro r p hp i j ne hx w k D h
  obtain ⟨m,n⟩ := g _ _ hp i j ne hx w k D h
  have z : 0 < ε := he
  have a := (length_bounds (hp.omit i) hx.2 z y).1
  have c : scale ε ≤ length (1-p i) ε*(2*B) := by
    have q : 0 < -log (1-p i) := neg_pos.mpr (log_neg (hp.omit i).1 (hp.omit i).2)
    calc
      _ = length (1-p i) ε*(2*(-log (1-p i))) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold B; linarith [log_le_log ha hx.1]) a.le
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr l) z)
  linarith only [m,n,sq_nonneg (μ (1-p i) D-1/2),
    mul_le_mul_of_nonneg_left c (mul_pos d z).le,congrArg (fun x => x*ε*length (1-p i) ε) e]

theorem odd_length (hb : 3 ≤ b) (ho : Odd b) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (r : ℕ) (p : Fin r → ℝ), Parameters p →
      ∀ i j : Fin r, i ≠ j → 1-p i = 1/(b:ℝ) → p j = 1-p i+ε →
      ∀ k : ℕ, ∀ D : Family k, Winner p i j D → (1-η)*length (1-p i) ε ≤ (k:ℝ) := by
  have b' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have y : (0:ℝ) < b := by linarith
  have ha : 0 < 1/(b:ℝ) := by positivity
  have u : 1/(b:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ y (by norm_num)]; linarith
  have a : Tendsto (fun L : ℝ => (η*L)*exp (-(η*L))) atTop (𝓝 0) := by
    simpa only [pow_one,id_eq,Function.comp_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop v)
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 1),
    winner_budget ha u (by norm_num : (0:ℝ) < 1),
    scale_top.eventually (a.eventually (gt_mem_nhds (show 0 < η/3 by positivity)))]
    with ε he m g f
  intro r p hp i j ne hx w k D h
  have z : 0 < ε := he
  have l : 1-p i ∈ Set.Icc (1/(b:ℝ)) (1/2) := hx.symm ▸ (Set.left_mem_Icc.mpr u)
  obtain ⟨s,t⟩ := g _ _ hp i j ne l w k D h
  have d := (length_bounds (hp.omit i) l.2 z m).2.1
  have j' := odd_gap ho D
  rw [← hx] at j'
  have c : (1/((b:ℝ)^k))^2 ≤ 3*ε*scale ε := by
    have q := pow_le_pow_left₀ (by positivity) j' 2
    rw [sq_abs,show (1/(2*(b:ℝ)^k))^2 = (1/((b:ℝ)^k))^2/4 by ring] at q
    linarith only [q,s,t,mul_le_mul_of_nonneg_left d z.le]
  have e : 3*scale ε ≤ exp (η*scale ε) := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)] at f
    apply le_of_mul_le_mul_left _ v; linarith
  have q := c.trans (show 3*ε*scale ε ≤ ε*exp (η*scale ε) by
    linarith only [mul_le_mul_of_nonneg_left e z.le])
  have a' := log_le_log (by positivity) q
  rw [log_pow,one_div,log_inv,log_pow,log_mul z.ne' (exp_pos _).ne',log_exp] at a'
  rw [hx,length,one_div,log_inv,neg_neg,← mul_div_assoc,div_le_iff₀
    (mul_pos (by norm_num) (log_pos (by linarith : (1:ℝ) < b)))]
  unfold scale at *
  push_cast at a'
  linarith only [a']

theorem odd_asymptotic (hb : 3 ≤ b) (ho : Odd b) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (r : ℕ) (p : Fin r → ℝ), Parameters p →
      ∀ i j : Fin r, i ≠ j → 1-p i = 1/(b:ℝ) → p j = 1-p i+ε →
      ∀ k : ℕ, ∀ D : Family k, Winner p i j D →
      |(1/4-M p 1)/(ε*scale ε)-1/(8*log b)| ≤ η := by
  have b' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have y : (0:ℝ) < b := by linarith
  have ha : 0 < 1/(b:ℝ) := by positivity
  have u : 1/(b:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ y (by norm_num)]; linarith
  let δ := min η (1/2)
  have d : 0 < δ := lt_min v (by norm_num)
  have a : δ ≤ 1/2 := min_le_right _ _
  have z : δ ≤ η := min_le_left _ _
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 1),
    winner_budget ha u d,odd_length hb ho d] with ε he m g f
  intro r p hp i j ne hx w k D h
  have e : 0 < ε := he
  have s : 0 < scale ε := by linarith
  have l : 1-p i ∈ Set.Icc (1/(b:ℝ)) (1/2) := hx.symm ▸ (Set.left_mem_Icc.mpr u)
  obtain ⟨q,t⟩ := g _ _ hp i j ne l w k D h
  obtain ⟨c,b₁,_⟩ := length_bounds (hp.omit i) l.2 e m
  have j' := f _ _ hp i j ne hx w k D h
  have g' : 1/(8*log b)*(ε*scale ε) = ε*length (1-p i) ε/4 := by
    rw [hx,length,one_div (b:ℝ),log_inv,neg_neg]
    ring
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity),add_mul,add_mul,g']
  have a₁ := mul_le_mul_of_nonneg_right z (mul_pos e s).le
  have a₂ := mul_le_mul_of_nonneg_right b₁ (mul_pos d e).le
  have a₃ := mul_le_mul_of_nonneg_right j' (mul_nonneg
    (by linarith : (0:ℝ) ≤ 1-δ) e.le)
  have a₄ := mul_nonneg (sq_nonneg δ) (mul_pos e c).le
  constructor <;> linarith only [q,t,a₁,a₂,a₃,a₄,sq_nonneg (μ (1-p i) D-1/2),
    mul_pos d (mul_pos e s)]
end Critical.TwoRow
