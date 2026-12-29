module
public import Critical.TransferGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n}
    {α ε η : ℝ}

def gapFactor (r : ℕ) (α : ℝ) := 20000*(1+factor r α)

theorem gapFactor_pos (r : ℕ) (ha : 0 < α) : 0 < gapFactor r α := by
  unfold gapFactor factor; positivity

theorem cost_nonneg (s : Small α ε) {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : 0 ≤ cost ε a :=
  mul_nonneg s.bp.le (H_nonneg (minor_mem h).1)

theorem tail_gap (hr : 3 ≤ r) (ha : 0 < α) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Avoid D → (∀ m, Right (D m)) → (∀ m, Downward (D m)) →
      failures p (One.rest i j) D ≤ √ε →
      (∀ a : Fin n, 2*threshold ε*ε ≤ allowance p (One.rest i j) D a) →
      cost ε (μ (1-p i) (D i))/(2*gapFactor r α) ≤
        1-μ (1-p i) (D i)-μ (1-p j) (D j)+η*failures p (One.rest i j) D := by
  let K := gapFactor r α
  have kp : 0 < K := gapFactor_pos _ ha
  let γ := min (1/(2*K)) (η/2)
  have gp : 0 < γ := lt_min (by positivity) (by positivity)
  have b : γ*K ≤ 1/2 := by
    have u := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_left (1/(2*K)) (η/2))
    unfold γ; linarith
  have b' : γ ≤ η/2 := min_le_right _ _
  have o : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).sqrt
  filter_upwards [small_B ha gp,small_eventually ha,
    (o.const_mul 11520).eventually (gt_mem_nhds (show 11520*(0:ℝ) < η*K/2 by simpa using
      (show 0 < η*K/2 by positivity)))] with ε f s g
  intro n p i j D hp ne e hx h u d z w
  let δ := failures p (One.rest i j) D
  let a := μ (1-p i) (D i)
  let y := μ (1-p j) (D j)
  let B := 1-a-y+γ*(cost ε a+δ)
  have l : 0 ≤ δ := fail_nonneg hp _ _
  have c : 0 ≤ cost ε a := cost_nonneg s (mass_mem (hp.omit i) _)
  have t : 1-a-y ≤ B := le_add_of_nonneg_right (mul_nonneg gp.le (add_nonneg c l))
  have q (m : Fin n) :
      μ (1-p i) (unlock m (D i))-a ≤ B ∧ μ (1-p j) (unlock m (D j))-y ≤ B := by
    have m' := f hp hr ne e hx h d z m (w m)
    change _+_-1 ≤ γ*(cost ε a+δ) at m'
    have x₁ : a ≤ μ (1-p i) (unlock m (D i)) := mass_mono (hp.omit i) (unlock_sub (d i) m)
    have x₂ : y ≤ μ (1-p j) (unlock m (D j)) := mass_mono (hp.omit j) (unlock_sub (d j) m)
    unfold B; constructor <;> linarith only [m',x₁,x₂]
  have b₀ : 0 ≤ B := by
    by_cases N : 0 < n
    · let m : Fin n := ⟨0,N⟩
      exact (sub_nonneg.mpr (mass_mono (hp.omit i) (unlock_sub (d i) m))).trans (q m).1
    have : n = 0 := by omega
    subst n
    obtain ⟨m,hm⟩ := avoid_zero h p
    apply le_trans _ t
    by_cases a' : m = i
    · subst m; unfold a y; linarith [(mass_mem (hp.omit j) (D j)).2]
    by_cases b'' : m = j
    · subst m; unfold a y; linarith [(mass_mem (hp.omit i) (D i)).2]
    have f' := single_le_sum (s := One.rest i j) (f := fun m => 1-μ (1-p m) (D m))
      (fun m _ => sub_nonneg.mpr (mass_mem (hp.omit m) _).2) (show m ∈ _ by simp [One.rest,a',b''])
    exact False.elim (by linarith [f'.trans z,s.root])
  have m : cost ε a ≤ K*B+11520*δ^2 := forced_gap hp hr ne h u d s e hx z b₀ t q
  change cost ε a/(2*K) ≤ 1-a-y+η*δ
  rw [div_le_iff₀ (by positivity)]
  have m' : 11520*δ ≤ η*K/2 := by change δ ≤ _ at z; linarith
  unfold B at m
  linarith only [m,mul_le_mul_of_nonneg_right b c,mul_le_mul_of_nonneg_right b' (mul_nonneg kp.le l),
    mul_le_mul_of_nonneg_right m' l]

theorem success_coord (hp : Parameters p) {S : Finset (Fin r)} (m) (v : m ∈ S)
    (D : Fin r → Family n) : success p S D ≤ μ (1-p m) (D m) := by
  induction n with
  | zero =>
    rw [success,zero_mass]
    split
    · rename_i h
      rw [ite_eq_left (h m v)]
    split <;> norm_num
  | succ n ih =>
    rw [success,← slice_mean hp D m]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hp.omit i).1.le

def conditionalSuccess (p : Fin r → ℝ) (S : Finset (Fin r)) (D : Fin r → Family n) (a : Fin n) :=
  (∑ m ∈ S, (1-p m)*success p S (conditioned D a m))/share p S

/-- Lemma 21 with the conditional success assumption and a uniform error multiplier. -/
theorem tailgap (hr : 3 ≤ r) (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Avoid D → (∀ m, Right (D m)) → (∀ m, Downward (D m)) →
      failures p (One.rest i j) D ≤ √ε →
      (∀ a : Fin n, 1/(2*√(√(scale ε))) ≤ conditionalSuccess p (One.rest i j) D a) →
      c*cost ε (μ (1-p i) (D i)) - η*failures p (One.rest i j) D ≤
        1-μ (1-p i) (D i)-μ (1-p j) (D j) := by
  have g := gapFactor_pos r ha
  refine ⟨1/(2*gapFactor r α),by positivity,fun η v => ?_⟩
  filter_upwards [tail_gap hr ha v,self_mem_nhdsWithin,scale_top.eventually
    (eventually_ge_atTop 256)] with ε h he z
  intro n p i j D hp ne e hx a u d f w
  have b : 2*threshold ε ≤ 1/(2*√(√(scale ε))) := by
    have l : 0 < scale ε := by linarith
    have t : 4 ≤ √(√(scale ε)) := by
      rw [le_sqrt (by norm_num) (sqrt_nonneg _),le_sqrt (by positivity) l.le]
      norm_num; exact z
    rw [threshold,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_sqrt (sqrt_nonneg (scale ε))]
  have k (j' : Fin n) : 2*threshold ε*ε ≤ allowance p (One.rest i j) D j' := by
    have m := b.trans (w j')
    rw [conditionalSuccess,rest_share hp ne e,le_div_iff₀ he] at m
    apply m.trans
    apply sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hp.omit t).1.le
    simpa [conditioned] using success_coord hp t ht (conditioned D j' t)
  rw [one_div,inv_mul_eq_div,sub_le_iff_le_add]
  exact h hp ne e hx a u d f k
end Critical.TwoRow
