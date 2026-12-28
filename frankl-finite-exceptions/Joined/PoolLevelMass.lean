module

public import Joined.PoolLevelUniform

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

private theorem level_prefix_numbers {M k L i : ℕ} {h : Fin i → PoolLevel} {j : PoolLevel}
    (hv : LevelPrefixValid M k L (i+1) (Fin.snoc h j)) :
    LevelPrefixValid M k L i h ∧
    (j = 0 → 0 < k-membershipCount (selectedMembership ∘ h)) ∧
    (j = 1 → k-membershipCount (selectedMembership ∘ h) <
      L-membershipCount (levelIsPool ∘ h)) ∧
    (j = 2 → L-membershipCount (levelIsPool ∘ h) < M-i) := by
  have hcounts := level_count_bound h
  have htotal := membershipCount_le (levelIsPool ∘ h)
  unfold LevelPrefixValid at hv ⊢
  rw [membershipCount_comp_snoc, membershipCount_comp_snoc] at hv
  fin_cases j <;> simp [selectedMembership, levelIsPool] at hv ⊢ <;> omega

private theorem ternary_choose_update {m a d : ℕ} (hm : 0 < m) (ha : a ≤ d) (hd : d ≤ m)
    (j : PoolLevel) (h₀ : j = 0 → 0 < a) (h₁ : j = 1 → a < d) :
    let A := (a : ℝ)/m
    let D := (d : ℝ)/m
    ((m.choose d : ℝ) * d.choose a) * (intervalUpper A D j - intervalLower A D j) =
      (((m-1).choose (d - if levelIsPool j then 1 else 0) : ℕ) : ℝ) *
        ((d - if levelIsPool j then 1 else 0).choose (a - if selectedMembership j then 1 else 0) : ℕ) := by
  dsimp only
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  fin_cases j
  · have hap := h₀ rfl
    have hdp := hap.trans_le ha
    have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hdp.ne'
    simp [intervalUpper, intervalLower, levelIsPool, selectedMembership]
    calc
      _ = ((m.choose d : ℝ) * ((d : ℝ)/m)) * ((d.choose a : ℝ) * ((a : ℝ)/d)) := by
        field_simp
      _ = _ := by rw [choose_probability_true hm hdp hd, choose_probability_true hdp hap ha]
  · have hap := h₁ rfl
    have hdp := Nat.zero_le a |>.trans_lt hap
    have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hdp.ne'
    simp [intervalUpper, intervalLower, levelIsPool, selectedMembership]
    calc
      _ = ((m.choose d : ℝ) * ((d : ℝ)/m)) * ((d.choose a : ℝ) * (1-(a : ℝ)/d)) := by
        field_simp
      _ = _ := by rw [choose_probability_true hm hdp hd, choose_probability_false hdp ha]
  · simp [intervalUpper, intervalLower, levelIsPool, selectedMembership]
    rw [mul_right_comm, choose_probability_false hm hd]

/-- The reference law chooses the pool and then chooses a uniform row inside it. -/
theorem level_reference_mass {M k L : ℕ} (hk : k ≤ L) (hL : L ≤ M) :
    ∀ i ≤ M, ∀ h : Fin i → PoolLevel,
    finiteTraceMass (levelReference M k L) i h =
    if LevelPrefixValid M k L i h then
      let d := L - membershipCount (levelIsPool ∘ h)
      let a := k - membershipCount (selectedMembership ∘ h)
      (((M-i).choose d : ℝ) * d.choose a) / ((M.choose L : ℝ) * L.choose k)
    else 0 := by
  classical
  have hdenom : (M.choose L : ℝ) * L.choose k ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos hL).ne') (by exact_mod_cast (Nat.choose_pos hk).ne')
  intro i
  induction i with
  | zero => simp [finiteTraceMass, LevelPrefixValid, membershipCount, hdenom]
  | succ i ih =>
    intro hi h
    by_cases hh : LevelPrefixValid M k L (i+1) h
    · let g := Fin.init h
      let j := h (Fin.last i)
      have he : Fin.snoc g j = h := Fin.snoc_init_self h
      rw [← he] at hh ⊢
      obtain ⟨hg,h₀,h₁,_⟩ := level_prefix_numbers hh
      obtain ⟨ha,hd,hstep⟩ := level_reference_valid_step hk hL (by omega) g hg j
      rw [finiteTraceMass_snoc, ih (by omega), ite_eq_left hg, ite_eq_left hh]
      dsimp only
      rw [div_mul_eq_mul_div, hstep, ternary_choose_update (by omega) ha hd j h₀ h₁,
        show M-i-1 = M-(i+1) by omega,
        membershipCount_comp_snoc, membershipCount_comp_snoc]
      simp only [Nat.sub_add_eq]
    · rw [ite_eq_right hh]
      exact le_antisymm (le_of_not_gt fun hp => hh (level_reference_support hk hL _ hi h hp))
        (finite_trace_nonnegative _ (level_reference_law M k L) _ h)

theorem level_reference_full {M k L : ℕ} (hk : k ≤ L) (hL : L ≤ M) (h : Fin M → PoolLevel) :
    finiteTraceMass (levelReference M k L) M h =
    if membershipCount (selectedMembership ∘ h) = k ∧ membershipCount (levelIsPool ∘ h) = L
    then ((M.choose L : ℝ) * L.choose k)⁻¹ else 0 := by
  classical
  rw [level_reference_mass hk hL M le_rfl]
  have hc := membershipCount_le (levelIsPool ∘ h)
  have hb := level_count_bound h
  have he : LevelPrefixValid M k L M h ↔
      membershipCount (selectedMembership ∘ h) = k ∧ membershipCount (levelIsPool ∘ h) = L := by
    unfold LevelPrefixValid
    constructor
    · intro h
      omega
    · rintro ⟨ha,hd⟩
      omega
  by_cases hh : membershipCount (selectedMembership ∘ h) = k ∧ membershipCount (levelIsPool ∘ h) = L
  · simp only [ite_eq_left (he.mpr hh), ite_eq_left hh]
    simp [hh.1, hh.2, one_div]
  · rw [ite_eq_right (fun hv => hh (he.mp hv)), ite_eq_right hh]

end WindowCompare
