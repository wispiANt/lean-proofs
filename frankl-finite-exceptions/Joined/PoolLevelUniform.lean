module

public import Joined.PoolTraceBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def levelIsPool (j : PoolLevel) : Bool := decide (j ≠ 2)

noncomputable def levelReference (M k L : ℕ) (i : ℕ) (h : Fin i → PoolLevel) (j : PoolLevel) : ℝ :=
  let u := poolRate (L-membershipCount (levelIsPool ∘ h)) (M-i)
  let b := min u (poolRate (k-membershipCount (selectedMembership ∘ h)) (M-i))
  intervalUpper b u j - intervalLower b u j

theorem pool_reference_level_projection {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (p : (Fin M → Bool) → ℝ) (i : ℕ) (h : Fin i → PoolLevel) :
    (∑ x : Fin i → PoolStepOutcome,
      if Prod.snd ∘ x = h then finiteTraceMass (poolReference initial R p) i x else 0) =
      finiteTraceMass (levelReference M initial.selected initial.pool) i h := by
  apply trace_projection
  intro i g j
  rw [Fintype.sum_prod_type_right, sum_eq_single j]
  · rw [show (univ : Finset Bool) = {true,false} by decide]
    simp only [sum_insert, Bool.true_eq_false, mem_singleton, not_false_eq_true, sum_singleton,
      ite_true]
    dsimp only [poolReference, levelReference]
    rw [pool_step_reference_level, pool_history_selected, pool_history_count]
    rfl
  · intro x _ hx
    simp [hx]
  · simp

theorem level_count_bound {i : ℕ} (h : Fin i → PoolLevel) :
    membershipCount (selectedMembership ∘ h) ≤ membershipCount (levelIsPool ∘ h) := by
  apply sum_le_sum
  intro j _
  change (if selectedMembership (h j) then 1 else 0) ≤ (if levelIsPool (h j) then 1 else 0)
  generalize h j = x
  fin_cases x <;> simp [selectedMembership, levelIsPool]

def LevelPrefixValid (M k L i : ℕ) (h : Fin i → PoolLevel) : Prop :=
  let a := membershipCount (selectedMembership ∘ h)
  let d := membershipCount (levelIsPool ∘ h)
  a ≤ k ∧ d ≤ L ∧ d-a ≤ L-k ∧ i-d ≤ M-L

instance (M k L i : ℕ) (h : Fin i → PoolLevel) : Decidable (LevelPrefixValid M k L i h) := by
  unfold LevelPrefixValid
  infer_instance

theorem level_reference_valid_step {M k L i : ℕ} (hk : k ≤ L) (hL : L ≤ M) (hi : i < M)
    (h : Fin i → PoolLevel) (hv : LevelPrefixValid M k L i h) (j : PoolLevel) :
    let a := k - membershipCount (selectedMembership ∘ h)
    let d := L - membershipCount (levelIsPool ∘ h)
    let m := M-i
    a ≤ d ∧ d ≤ m ∧
      (levelReference M k L i h j =
        intervalUpper ((a : ℝ)/m) ((d : ℝ)/m) j - intervalLower ((a : ℝ)/m) ((d : ℝ)/m) j) := by
  have hc := level_count_bound h
  have hd := membershipCount_le (levelIsPool ∘ h)
  obtain ⟨ha,hd',hab,hout⟩ := hv
  dsimp only
  have hae : k-membershipCount (selectedMembership ∘ h) ≤ L-membershipCount (levelIsPool ∘ h) := by omega
  have hde : L-membershipCount (levelIsPool ∘ h) ≤ M-i := by omega
  refine ⟨hae,hde,?_⟩
  dsimp only [levelReference]
  rw [pool_rate_eq hde, pool_rate_eq (hae.trans hde),
    min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hae) (by positivity))]

theorem level_reference_transition_valid {M k L i : ℕ} (hk : k ≤ L) (hL : L ≤ M) (hi : i < M)
    (h : Fin i → PoolLevel) (hv : LevelPrefixValid M k L i h) (j : PoolLevel)
    (hj : 0 < levelReference M k L i h j) :
    LevelPrefixValid M k L (i+1) (Fin.snoc h j) := by
  have hcounts := level_count_bound h
  have htotal := membershipCount_le (levelIsPool ∘ h)
  obtain ⟨ha,hd,hab,hout⟩ := hv
  obtain ⟨ha',hd',hstep⟩ := level_reference_valid_step hk hL hi h ⟨ha,hd,hab,hout⟩ j
  have hm : (0 : ℝ) < (M-i : ℕ) := by exact_mod_cast (show 0 < M-i by omega)
  rw [hstep] at hj
  unfold LevelPrefixValid
  rw [membershipCount_comp_snoc, membershipCount_comp_snoc]
  fin_cases j
  · simp [intervalUpper, intervalLower] at hj
    have hj' := (div_pos_iff_of_pos_right hm).mp hj
    have hj'' : 0 < k-membershipCount (selectedMembership ∘ h) := by exact_mod_cast hj'
    simp [selectedMembership, levelIsPool]
    omega
  · simp [intervalUpper, intervalLower, ← sub_div] at hj
    have hj' := (div_pos_iff_of_pos_right hm).mp hj
    have hj'' : k-membershipCount (selectedMembership ∘ h) <
        L-membershipCount (levelIsPool ∘ h) := by exact_mod_cast (sub_pos.mp hj')
    simp [selectedMembership, levelIsPool]
    omega
  · simp only [intervalUpper, intervalLower] at hj
    have hj' : ((L-membershipCount (levelIsPool ∘ h) : ℕ) : ℝ) < (M-i : ℕ) :=
      (div_lt_one hm).mp (sub_pos.mp hj)
    have hj'' : L-membershipCount (levelIsPool ∘ h) < M-i := by exact_mod_cast hj'
    simp [selectedMembership, levelIsPool]
    omega

theorem level_reference_law (M k L i : ℕ) (h : Fin i → PoolLevel) :
    Window.IsFiniteLaw (univ : Finset PoolLevel) (levelReference M k L i h) := by
  have hu := pool_rate_bounds (L-membershipCount (levelIsPool ∘ h)) (M-i)
  have hb := pool_rate_bounds (k-membershipCount (selectedMembership ∘ h)) (M-i)
  refine ⟨fun j _ => pool_level_nonnegative (le_min hu.1 hb.1) (min_le_left _ _) hu.2 j, ?_⟩
  norm_num [levelReference, intervalUpper, intervalLower, Fin.sum_univ_succ]

theorem level_reference_support {M k L : ℕ} (hk : k ≤ L) (hL : L ≤ M) :
    ∀ i ≤ M, ∀ h, 0 < finiteTraceMass (levelReference M k L) i h → LevelPrefixValid M k L i h := by
  intro i
  induction i with
  | zero => simp [LevelPrefixValid, membershipCount]
  | succ i ih =>
    intro hi h hh
    rw [← Fin.snoc_init_self h, finiteTraceMass_snoc] at hh
    have hK := level_reference_law M k L
    obtain ⟨ha,hb⟩ := (mul_pos_iff.mp hh).resolve_right
      (fun hc => (not_lt_of_ge (finite_trace_nonnegative _ hK i _)) hc.1)
    rw [← Fin.snoc_init_self h]
    exact level_reference_transition_valid hk hL (by omega) _ (ih (by omega) _ ha) _ hb

end WindowCompare
