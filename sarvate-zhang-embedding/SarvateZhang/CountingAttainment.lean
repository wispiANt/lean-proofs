module

public import SarvateZhang.Counting
public import SarvateZhang.ConsGlue

@[expose] public section

namespace SarvateZhang

variable {m n lam s : ℕ}

/-- Below the old-point threshold, the per-group budget is the half-size
rounded upwards by at most two. -/
theorem countingGroupPairs_below {n lam s : ℕ} (hs : s ≤ n - 1) :
    countingGroupPairs n lam s =
      s / 2 + (3 - (lam * (n.choose 2 + n * s) + s / 2) % 3) % 3 := by
  simp [countingGroupPairs, Nat.sub_eq_zero_of_le hs]

theorem countingBound_two_works (h : OpenClass m n lam)
    (hs : countingBound m n lam = 2) : Works m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  rw [hs] at hp ⊢
  obtain ⟨hm3, hm, hn, hlam⟩ := h
  have ha := hp.2.1
  rw [Nat.add_mod, Nat.mul_mod, hn] at ha
  apply works_two ⟨hm3, hm, hn, hlam⟩
  exact ⟨by rcases hm with hm | hm <;> simp [hm] at ha ⊢, hp.2.2.2.resolve_left (fun hn => hn rfl)⟩

theorem countingBound_four_works (h : OpenClass m n lam)
    (hs : countingBound m n lam = 4) : Works m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  rw [hs] at hp ⊢
  have he : 3 ≤ countingGroupPairs n lam 4 := by
    have hn := h.2.2.1
    have ht := congrArg (fun t => t % 3) (twice_choose n)
    have hc : n.choose 2 % 3 = 1 := by
      change (2 * n.choose 2) % 3 = (n * (n - 1)) % 3 at ht
      rw [Nat.mul_mod, Nat.mul_mod n, show n % 3 = 2 by omega,
        show (n - 1) % 3 = 1 by omega] at ht
      omega
    have hm : (n.choose 2 + n * 4) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hc, show n % 3 = 2 by omega]
    rw [countingGroupPairs_below (by omega)]
    have hzero : (lam * (n.choose 2 + n * 4)) % 3 = 0 := by
      rw [Nat.mul_mod, hm, mul_zero]
      rfl
    rw [Nat.add_mod, hzero]
  have hb := hp.2.2.1
  change m * countingGroupPairs n lam 4 ≤ lam * 6 at hb
  have hh := Nat.mul_le_mul_left m he
  apply works_four h
  omega

private theorem countingPred_polynomial (hlam : 0 < lam)
    (hn : 2 ≤ n) (hs : n - 1 ≤ s) (hp : CountingPred m n lam s) :
    0 ≤ extraPolynomial m n s := by
  have he : lam * n * (s - (n - 1)) ≤ 2 * countingGroupPairs n lam s := by
    simp only [countingGroupPairs]
    have hb := le_max_right (s / 2) ((lam * n * (s - (n - 1)) + 1) / 2)
    omega
  have hh := Nat.mul_le_mul_left m he
  have hb := Nat.mul_le_mul_left 2 hp.2.2.1
  have hprod : lam * (m * n * (s - (n - 1))) ≤ lam * (s * (s - 1)) := by
    calc
      _ = m * (lam * n * (s - (n - 1))) := by ring
      _ ≤ m * (2 * countingGroupPairs n lam s) := hh
      _ = 2 * (m * countingGroupPairs n lam s) := by ring
      _ ≤ 2 * (lam * s.choose 2) := hb
      _ = _ := by rw [show 2 * (lam * s.choose 2) = lam * (2 * s.choose 2) by ring,
        twice_choose]
  have hnat := Nat.le_of_mul_le_mul_left hprod hlam
  have hz : ((m * n * (s - (n - 1)) : ℕ) : ℤ) ≤ ↑(s * (s - 1)) := by
    exact_mod_cast hnat
  have hs1 : 1 ≤ s := by omega
  push_cast [Nat.cast_sub hs, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hs1] at hz
  unfold extraPolynomial
  linarith only [hz]

/-- If the first feasible size passes the old-point threshold, it is the
universal upper bound. The convex exclusion applies to the counting predicate. -/
theorem countingBound_eq_upper_of_large (h : OpenClass m n lam) (hn : 11 ≤ n)
    (hlam : 5 ≤ lam) (hlarge : n - 1 < countingBound m n lam) :
    countingBound m n lam = (m - 1) * n + 2 := by
  obtain ⟨hm3, hm, hn5, hlamResidue⟩ := h
  have h := (show OpenClass m n lam from ⟨hm3, hm, hn5, hlamResidue⟩)
  obtain ⟨hp, hpos, hupper, hleast⟩ := countingBound_spec h
  have hfail : lam * (n - 1).choose 2 < m * countingGroupPairs n lam (n - 1) := by
    by_contra! hb
    have had : (m * n + (n - 1)) % 6 = 1 ∨ (m * n + (n - 1)) % 6 = 3 := by
      rw [Nat.add_mod, Nat.mul_mod, hn5, show (n - 1) % 6 = 4 by omega]
      rcases hm with hm | hm <;> simp [hm]
    exact (not_le_of_gt hlarge) (hleast _ (by omega) ⟨by omega, had, hb, Or.inl (by omega)⟩)
  have he : 2 * countingGroupPairs n lam (n - 1) ≤ n + 3 := by
    rw [countingGroupPairs_below le_rfl]
    omega
  have hchoose : (n - 1) * (n - 2) = 2 * (n - 1).choose 2 := by
    rw [twice_choose, show n - 1 - 1 = n - 2 by omega]
  have hnsmall : n + 1 < 2 * m := by
    by_contra! hh
    have hbad : lam * ((n - 1) * (n - 2)) < (n + 1) * (n + 3) := by
      calc
        _ = 2 * (lam * (n - 1).choose 2) := by rw [hchoose]; ring
        _ < 2 * (m * countingGroupPairs n lam (n - 1)) := by omega
        _ = m * (2 * countingGroupPairs n lam (n - 1)) := by ring
        _ ≤ m * (n + 3) := Nat.mul_le_mul_left m he
        _ ≤ _ := by
          have hh' := Nat.mul_le_mul_right (n + 3) hh
          rw [Nat.mul_assoc] at hh'
          omega
    have hbudget : (n + 1) * (n + 3) ≤ lam * ((n - 1) * (n - 2)) := calc
      _ ≤ (n + 1) * (2 * (n - 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * (n + 1)) * (n - 2) := by ring
      _ ≤ (lam * (n - 1)) * (n - 2) := by
        apply Nat.mul_le_mul_right
        exact le_trans (show 2 * (n + 1) ≤ 5 * (n - 1) by omega)
          (Nat.mul_le_mul_right (n - 1) hlam)
      _ = _ := by ring
    exact (not_lt_of_ge hbudget) hbad
  by_contra hne
  have htop : ((countingBound m n lam : ℕ) : ℤ) ≤ ((m : ℤ) - 1) * n := by
    have hev := hp.1
    have heven : ((m - 1) * n) % 2 = 0 := by
      rw [Nat.mul_mod, show (m - 1) % 2 = 0 by omega, zero_mul]
      rfl
    have ht : countingBound m n lam ≤ (m - 1) * n := by omega
    have hcast : (countingBound m n lam : ℤ) ≤ ↑((m - 1) * n) := by exact_mod_cast ht
    simpa [Nat.cast_sub (show 1 ≤ m by omega)] using hcast
  have hlo : (n : ℤ) + 1 ≤ (countingBound m n lam : ℤ) := by
    have hev := hp.1
    omega
  have hneg : (n : ℤ) * (n + 1 - 2 * m) < 0 :=
    mul_neg_of_pos_of_neg (by omega) (by omega)
  have hleft : extraPolynomial m n ((n : ℤ) + 1) < 0 := by
    convert hneg using 1
    unfold extraPolynomial
    ring
  have hright : extraPolynomial m n (((m : ℤ) - 1) * n) < 0 := by
    rw [extra_polynomial_upper_endpoint]
    exact hneg
  exact (not_lt_of_ge (countingPred_polynomial (by omega) (by omega)
    (Nat.le_of_lt hlarge) hp)) (extra_polynomial_neg_between hlo htop hleft hright)

theorem countingBound_large_minimum (h : OpenClass m n lam) (hn : 11 ≤ n)
    (hlam : 5 ≤ lam) (hlarge : n - 1 < countingBound m n lam) :
    IsMinimum m n lam (countingBound m n lam) := by
  apply isMinimum_of_works h
  rw [countingBound_eq_upper_of_large h hn hlam hlarge]
  exact universal_upper_bound_from_inputs h

#print axioms countingBound_two_works
#print axioms countingBound_four_works
#print axioms countingBound_large_minimum

end SarvateZhang
