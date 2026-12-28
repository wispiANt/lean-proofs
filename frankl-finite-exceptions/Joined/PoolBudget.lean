module

public import Joined.PoolReference
public import Joined.TraceEntropyComparison

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem finite_trace_nonnegative {Ω : Type*} [Fintype Ω]
    (K : ∀ n, (Fin n → Ω) → Ω → ℝ)
    (hK : ∀ n h, Window.IsFiniteLaw (univ : Finset Ω) (K n h)) (i : ℕ) (h : Fin i → Ω) :
    0 ≤ finiteTraceMass K i h := by
  induction i with
  | zero => exact zero_le_one
  | succ i ih =>
    rw [← Fin.snoc_init_self h, finiteTraceMass_snoc]
    exact mul_nonneg (ih _) ((hK i _).1 _ (mem_univ _))

theorem finite_trace_support {Ω : Type*} (K L : ∀ n, (Fin n → Ω) → Ω → ℝ)
    (hs : ∀ i h o, 0 < finiteTraceMass K i h → 0 < K i h o → 0 < L i h o)
    (hn : ∀ i h, 0 ≤ finiteTraceMass K i h) :
    ∀ i h, 0 < finiteTraceMass K i h → 0 < finiteTraceMass L i h := by
  intro i
  induction i with
  | zero => exact fun _ _ => zero_lt_one
  | succ i ih =>
    intro h hh
    rw [← Fin.snoc_init_self h, finiteTraceMass_snoc] at hh ⊢
    obtain ⟨ha,hb⟩ := (mul_pos_iff.mp hh).resolve_right
      (fun hc => (not_lt_of_ge (hn i (Fin.init h))) hc.1)
    exact mul_pos (ih _ ha) (hs _ _ _ ha hb)

noncomputable def poolUniformInput (M k : ℕ) (i : ℕ) (h : Fin i → Bool) : Bool → ℝ :=
  bitTransition (poolRate (k-membershipCount h) (M-i))

theorem pool_uniform_clipped (M k : ℕ) (hk : k ≤ M) (i : ℕ) (hi : i ≤ M)
    (h : Fin i → Bool) :
    finiteTraceMass (poolUniformInput M k) i h =
      finiteTraceMass (fun j g => bitTransition (((k-membershipCount g : ℕ) : ℝ) / (M-j : ℕ))) i h := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Fin.snoc_init_self h, finiteTraceMass_snoc, finiteTraceMass_snoc, ih (by omega)]
    by_cases hb : k-membershipCount (Fin.init h) ≤ M-i
    · rw [poolUniformInput, pool_rate_eq hb]
    · rw [uniform_trace_mass M k hk i (by omega)]
      have hzero : (M-i).choose (k-membershipCount (Fin.init h)) = 0 :=
        Nat.choose_eq_zero_of_lt (lt_of_not_ge hb)
      simp [hzero]

theorem pool_original_uniform_support {M k i : ℕ} (hk : k ≤ M) (hi : i ≤ M)
    (p : (Fin M → Bool) → ℝ) (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (h : Fin i → Bool) (hh : 0 < prefixLawMass p i h) :
    0 < finiteTraceMass (poolUniformInput M k) i h := by
  have hc := positive_prefix_count hi p hRank h hh
  rw [pool_uniform_clipped M k hk i hi, uniform_trace_mass M k hk i hi, ite_eq_left hc.1]
  exact div_pos (by exact_mod_cast Nat.choose_pos (show k-membershipCount h ≤ M-i by omega))
    (by exact_mod_cast Nat.choose_pos hk)

theorem pool_budget_step {M : ℕ} {initial : PoolCounts} {R : ℝ} {p : (Fin M → Bool) → ℝ}
    (hR : 1 < R) {i : ℕ} (hi : i < M) {h : Fin i → PoolStepOutcome}
    (hs : (poolHistoryState initial R i h).Valid (M-i))
    (hp : ∀ x, 0 ≤ p x) (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original)
    (hh : 0 < prefixLawMass p i (Prod.fst ∘ h)) :
    let c := poolInputProb p i (Prod.fst ∘ h)
    let a := poolUniformInput M initial.original i (Prod.fst ∘ h)
    (∀ o, 0 < poolProcess initial R p i h o → 0 < poolReference initial R p i h o) ∧
      relativeEntropy univ (poolProcess initial R p i h) (poolReference initial R p i h) ≤
        5 * relativeEntropy univ (bitTransition c) a := by
  let s := poolHistoryState initial R i h
  let m := M-i
  let g := Prod.fst ∘ h
  let c := poolInputProb p i g
  let a : ℝ := (s.original : ℝ) / m
  let b : ℝ := (s.selected : ℝ) / m
  let u : ℝ := (s.pool : ℝ) / m
  let v := s.selectionThreshold R m c
  have hm : (0 : ℝ) < m := by exact_mod_cast show 0 < m by dsimp [m]; omega
  have hc := pool_input_bounds p hp i g
  have he := pool_input_endpoints hi p hp hRank (fun _ _ => 0) g hh
  have hx : s.original = initial.original-membershipCount g := pool_history_original initial R i h
  have ha : 0 ≤ a := by positivity
  have ha₁ : a ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hs.1)
  have hb : 0 ≤ b := by positivity
  have hbu : b ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast hs.2.1) hm.le
  have hu : u ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hs.2.2.1)
  have h₀ : a = 0 → c = 0 := by
    intro ha₀
    apply he.1
    rw [← hx]
    exact_mod_cast (div_eq_zero_iff.mp ha₀).resolve_right hm.ne'
  have h₁ : a = 1 → c = 1 := by
    intro ha'
    apply he.2
    rw [← hx]
    have hn := (div_eq_iff hm.ne').mp ha'
    rw [one_mul] at hn
    exact_mod_cast hn
  have hua : poolUniformInput M initial.original i g = bitTransition a := by
    unfold poolUniformInput
    rw [← hx, pool_rate_eq hs.1]
  dsimp only
  rw [pool_process_transition hs, pool_reference_transition hs]
  change (∀ o, 0 < poolStepMass c v u o → 0 < poolStepReference c v u b o) ∧
    relativeEntropy univ (poolStepMass c v u) (poolStepReference c v u b) ≤
      5 * relativeEntropy univ (bitTransition c) (poolUniformInput M initial.original i g)
  rw [hua]
  have hself (hv : v = b) :
      (∀ o, 0 < poolStepMass c v u o → 0 < poolStepReference c v u b o) ∧
      relativeEntropy univ (poolStepMass c v u) (poolStepReference c v u b) ≤
        5 * relativeEntropy univ (bitTransition c) (bitTransition a) := by
    rw [hv, pool_step_reference_self hb hbu hu]
    refine ⟨fun _ h => h, ?_⟩
    simpa [relativeEntropy, Real.log_div_self] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (bit_entropy_nonnegative hc.1 hc.2 ha ha₁ h₀ h₁)
  by_cases hsw : s.switch R = true
  · exact hself (by simp [v, PoolCounts.selectionThreshold, hsw, b])
  have hstop : s.switch R = false := Bool.eq_false_of_not_eq_true hsw
  have hs' : s.switched = false ∧ (s.pool : ℝ) ≥ Real.sqrt R * s.original ∧
      (s.pool : ℝ) ≥ 2*s.selected := by
    simpa [PoolCounts.switch, Bool.or_eq_false_iff, not_lt, not_or] using hstop
  have hcut : Real.sqrt R * a ≤ u := by
    rw [show Real.sqrt R * a = (Real.sqrt R * s.original) / m by simp [a, mul_div_assoc]]
    exact div_le_div_of_nonneg_right hs'.2.1 hm.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hs.2.2.2 hs'.1) hm.le
  have hb₂ : b ≤ u/2 := by
    have h := div_le_div_of_nonneg_right hs'.2.2 hm.le
    change _ / (m : ℝ) ≤ u at h
    rw [mul_div_assoc] at h
    linarith
  have hv : v = coupledPoolThreshold a b u c := by
    simp [v, PoolCounts.selectionThreshold, hsw, a, b, u]
  rcases ha.eq_or_lt with ha₀ | ha₀
  · have hc₀ := h₀ ha₀.symm
    exact hself (by rw [hv, ← ha₀, hc₀]; simp [coupledPoolThreshold, min_eq_right hbu, max_eq_right hb])
  · have hroot : 1 < Real.sqrt R := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hR
    have ha' : a < 1 := by nlinarith [mul_pos (sub_pos.mpr hroot) ha₀]
    have hb₀ := ha₀.trans_le hab
    have hbu' : b < u := by linarith
    obtain ⟨hv₀,hvu⟩ := coupled_pool_threshold_bounds (a := a) (b := b) (p := c) (by linarith : 0 ≤ u)
    rw [hv, bit_entropy_eq]
    exact ⟨pool_step_reference_positive hv₀ hvu hu hb₀ hbu',
      pool_preswitch_entropy_budget ha₀ ha' hab hb₂ hu hc.1 hc.2⟩

end WindowCompare
