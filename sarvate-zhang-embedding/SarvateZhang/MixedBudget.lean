module

public import SarvateZhang.ShapeBudget

@[expose] public section

namespace SarvateZhang

/-- The last residue has a positive excess over lam * (s - 5). The failed
predecessor gives the strict lower bound, and feasibility at s gives the
upper bound needed by the doubled-edge allocation. -/
theorem mixedAllocation_budget {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 30 ≤ countingBound m n lam)
    (hwithin : countingBound m n lam ≤ n - 1)
    (hs0 : countingBound m n lam % 6 = 0) (hl : lam % 6 = 1) :
    let s := countingBound m n lam
    ∃ d : ℕ, m = lam * (s - 5) + d ∧ d % 6 = 2 ∧
      6 * lam < d * s ∧ d * (s / 2 + 2) ≤ 10 * lam := by
  obtain ⟨hp, _, _, hleast⟩ := countingBound_spec h
  set s := countingBound m n lam
  change 30 ≤ s at hlarge
  change s ≤ n - 1 at hwithin
  change s % 6 = 0 at hs0
  have hn5 := h.2.2.1
  have hm := h.2.1
  have ha := hp.2.1
  have hm3 : m % 6 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hn5, hs0] at ha
    rcases hm with hm | hm <;> simp_all
  let t := s - 2
  have ht4 : t % 6 = 4 := by omega
  have hprev : countingGroupPairs n lam t = s / 2 := by
    rw [countingGroupPairs_residue hn5 (by omega), show lam % 3 = 1 by omega,
      show t % 3 = 1 by omega, show t / 2 % 3 = 2 by omega]
    change t / 2 + 1 = s / 2
    omega
  have hfail : lam * t.choose 2 < m * (s / 2) := by
    by_contra! hcost
    have horder : (m * n + t) % 6 = 1 ∨ (m * n + t) % 6 = 3 := by
      rw [Nat.add_mod, Nat.mul_mod, hm3, hn5, ht4]
      decide
    have hpass : CountingPred m n lam t :=
      ⟨by omega, horder, by simpa [hprev] using hcost, Or.inl (by omega)⟩
    exact (by omega : ¬ s ≤ t) (hleast t (by omega) hpass)
  have heven := hp.1
  have hexpand : t * (t - 1) = (s - 5) * s + 6 := by
    unfold t
    zify [show 2 ≤ s by omega, show 1 ≤ s - 2 by omega, show 5 ≤ s by omega]
    ring
  have hfirst : lam * (s - 5) * s + 6 * lam < m * s := by
    have htwice := Nat.mul_lt_mul_of_pos_left hfail (by decide : 0 < 2)
    rw [show 2 * (lam * t.choose 2) = lam * (2 * t.choose 2) by ring,
      twice_choose, hexpand,
      show 2 * (m * (s / 2)) = m * (2 * (s / 2)) by ring,
      show 2 * (s / 2) = s by omega] at htwice
    convert htwice using 1 <;> ring
  have hmlo : lam * (s - 5) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < s)
    omega
  let d := m - lam * (s - 5)
  have hd : m = lam * (s - 5) + d := by dsimp [d]; omega
  have hdmod : d % 6 = 2 := by
    have hh : (lam * (s - 5)) % 6 = 1 := by
      rw [Nat.mul_mod, hl, show (s - 5) % 6 = 1 by omega]
    dsimp [d]
    omega
  have hstrict : 6 * lam < d * s := by
    rw [hd, Nat.add_mul] at hfirst
    omega
  have hchoose : s.choose 2 = (s / 2 + 2) * (s - 5) + 10 := by
    have htwice : 2 * ((s.choose 2 : ℕ) : ℤ) = s * ((s : ℤ) - 1) := by
      have hcast : 2 * ((s.choose 2 : ℕ) : ℤ) = ↑(s * (s - 1)) := by
        exact_mod_cast twice_choose s
      simpa [Nat.cast_sub (show 1 ≤ s by omega)] using hcast
    have hhalf : 2 * (s / 2) = s := by omega
    have hh : (2 : ℤ) * (↑(s / 2) : ℤ) = s := by exact_mod_cast hhalf
    have hh' := congrArg (fun z : ℤ => z * ((s : ℤ) - 5)) hh
    have hz : ((s.choose 2 : ℕ) : ℤ) = (↑(s / 2) + 2) * ((s : ℤ) - 5) + 10 := by
      nlinarith only [htwice, hh']
    have hz' : ((s.choose 2 : ℕ) : ℤ) = ↑((s / 2 + 2) * (s - 5) + 10) := by
      push_cast [Nat.cast_sub (show 5 ≤ s by omega)]
      exact hz
    exact_mod_cast hz'
  have hbudget := hp.2.2.1
  rw [countingGroupPairs_zero_mod_one hn5 hs0 hl hwithin, hchoose, hd, Nat.add_mul,
    Nat.mul_add lam ((s / 2 + 2) * (s - 5)) 10] at hbudget
  have hcancel : lam * (s - 5) * (s / 2 + 2) = lam * ((s / 2 + 2) * (s - 5)) := by ring
  rw [hcancel] at hbudget
  refine ⟨d, hd, hdmod, hstrict, ?_⟩
  omega

#print axioms mixedAllocation_budget

end SarvateZhang
