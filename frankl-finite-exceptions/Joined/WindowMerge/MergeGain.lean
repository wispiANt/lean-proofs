module

public import Joined.WindowMerge.Triple

@[expose] public section

namespace WindowMerge

/-- The rational finite-population correction in §15.1 is at most
order 1/N times the two cubic score parameters. -/
theorem triple_average_correction (N M J : ℝ) (hN : 4 ≤ N) :
    |N/(2*(N-1))*((N/(N-2))*M-J) - (M-J)/2| ≤
      (4*|M|+|J|)/N := by
  have h0 : 0 < N := by linarith
  have h1 : 0 < N-1 := by linarith
  have h2 : 0 < N-2 := by linarith
  let a := (3*N-2)/(2*(N-1)*(N-2))
  let b := 1/(2*(N-1))
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha' : a ≤ 4/N := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(N-1)*(N-2)) h0).2
    nlinarith [mul_nonneg (show 0 ≤ N-4 by linarith) (show 0 ≤ 5*N-2 by linarith)]
  have hb' : b ≤ 1/N := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(N-1)) h0).2
    nlinarith
  have he : N/(2*(N-1))*((N/(N-2))*M-J) - (M-J)/2 = a*M - b*J := by
    dsimp [a, b]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |a*M| + |b*J| := by simpa [sub_eq_add_neg] using abs_add_le (a*M) (-(b*J))
    _ = a*|M| + b*|J| := by simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (4/N)*|M|+(1/N)*|J| :=
      add_le_add (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
    _ = _ := by ring

end WindowMerge
