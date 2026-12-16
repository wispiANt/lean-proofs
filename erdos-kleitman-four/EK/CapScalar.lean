module

public import EK.Finite

@[expose] public section


namespace EK.Finite

private theorem large (k : ℚ) (hk : 64 ≤ k) :
    2 < beta k 3 ∧ 6*alpha k < xi k ∧
    gap k/(1-alpha k) < (k-1)/n k ∧
    cap k 3 < 1/20 ∧ cap k (67/100) < 30/1000 := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hk
  have p : 0 < 1-alpha (64+u) := by unfold alpha; field_simp; linarith
  have q : 0 < beta (64+u) 3-1 := by
    unfold beta alpha
    field_simp
    ring_nf
    positivity
  have r : 0 < beta (64+u) (67/100)-1 := by
    unfold beta alpha
    field_simp
    ring_nf
    positivity
  unfold alpha at p
  unfold beta alpha at q r
  unfold cap gap beta xi alpha A Cstar n
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    try rw [div_lt_iff₀ p]
    try rw [div_lt_iff₀ q]
    try rw [div_lt_iff₀ r]
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity

theorem cap_checks {k : ℕ} (hk : 4 ≤ k) :
    2 < beta k 3 ∧ 6*alpha k < xi k ∧
    gap k/(1-alpha k) < ((k:ℚ)-1)/n k ∧
    cap k 3 < 1/20 ∧ cap k (height k) ≤ bmax k := by
  by_cases h : k ≤ 63
  · obtain ⟨a,b,c,d,_,e,_⟩ := checks k hk h
    exact ⟨a,b,c,d,e⟩
  obtain ⟨a,b,c,d,e⟩ := large k (by exact_mod_cast (show 64 ≤ k by omega))
  refine ⟨a,b,c,d,?_⟩
  simpa [height,bmax,show k ≠ 4 by omega,show k ≠ 5 by omega,
    show ¬ k ≤ 8 by omega,show ¬ k ≤ 15 by omega] using e.le

theorem beta_height {k : ℕ} (hk : 4 ≤ k) : 2 < beta k (height k) := by
  refine (cap_checks hk).1.trans_le ?_
  have h : height k ≤ 3 := by unfold height; split <;> norm_num
  have h1 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold beta alpha
  gcongr

end EK.Finite
