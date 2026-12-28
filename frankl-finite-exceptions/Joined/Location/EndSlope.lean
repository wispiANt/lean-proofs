module

public import Joined.Location.EndLikelihood

@[expose] public section

namespace Location

/-- The likelihoods in §19.8 on the original rank support. -/
noncomputable def leftEndLikelihood (L B d i k : ℕ) : ℝ :=
  ((B-i).choose k : ℝ) / (B.choose k : ℝ) *
    ((L.choose d : ℝ)/((L-i).choose d : ℝ))

noncomputable def rightEndLikelihood (L B d i k : ℕ) : ℝ :=
  ((B+i).choose k : ℝ) / (B.choose k : ℝ) *
    ((L.choose d : ℝ)/((L+i).choose d : ℝ))

/-- Single-rank slope of the left likelihood on the feasible portion,
with the decreasing sign made explicit. -/
theorem left_end_likelihood_step (L B d i k : ℕ) (h : k < B-i) :
    leftEndLikelihood L B d i k - leftEndLikelihood L B d i (k+1) =
      (i : ℝ)/((B : ℝ)-k) * leftEndLikelihood L B d i k := by
  have hk : k < B := h.trans_le (Nat.sub_le _ _)
  have hb : (0:ℝ) < (B.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hb' : (0:ℝ) < (B.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hk)
  have hNk : (k:ℝ) < B := by exact_mod_cast hk
  have hBk : (0:ℝ) < (B:ℝ)-k := sub_pos.mpr hNk
  have hi : i ≤ B := by omega
  have hsub : k ≤ B-i := h.le
  have he := congrArg (fun x : ℕ => (x:ℝ)) (end_likelihood_successive (B-i) B k)
  push_cast [Nat.cast_sub hk.le,Nat.cast_sub hsub,Nat.cast_sub hi] at he
  unfold leftEndLikelihood
  let c : ℝ := (L.choose d : ℝ) / ((L-i).choose d : ℝ)
  change ((B-i).choose k : ℝ)/(B.choose k : ℝ)*c -
    ((B-i).choose (k+1) : ℝ)/(B.choose (k+1) : ℝ)*c =
      (i:ℝ)/((B:ℝ)-k)*(((B-i).choose k : ℝ)/(B.choose k : ℝ)*c)
  field_simp
  linear_combination -c*he

/-- Single-rank slope of the right likelihood on the feasible portion. -/
theorem right_end_likelihood_step (L B d i k : ℕ) (hk : k < B) :
    rightEndLikelihood L B d i (k+1) - rightEndLikelihood L B d i k =
      (i : ℝ)/((B : ℝ)-k) * rightEndLikelihood L B d i k := by
  have hb : (0:ℝ) < (B.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hb' : (0:ℝ) < (B.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hk)
  have hNk : (k:ℝ) < B := by exact_mod_cast hk
  have hBk : (0:ℝ) < (B:ℝ)-k := sub_pos.mpr hNk
  have hsub : k ≤ B+i := by omega
  have he := congrArg (fun x : ℕ => (x:ℝ)) (end_likelihood_successive (B+i) B k)
  push_cast [Nat.cast_sub hk.le,Nat.cast_sub hsub] at he
  unfold rightEndLikelihood
  let c : ℝ := (L.choose d : ℝ) / ((L+i).choose d : ℝ)
  change ((B+i).choose (k+1) : ℝ)/(B.choose (k+1) : ℝ)*c -
    ((B+i).choose k : ℝ)/(B.choose k : ℝ)*c =
      (i:ℝ)/((B:ℝ)-k)*(((B+i).choose k : ℝ)/(B.choose k : ℝ)*c)
  field_simp
  linear_combination c*he

/-- Telescopes an explicit lower bound on the single-rank slope through
the central interval, for use with the finite covariance payment. -/
theorem rank_slope_telescope (R : ℕ → ℝ) (a : ℝ) (lo hi : ℕ)
    (h : ∀ k, lo ≤ k → k < hi → a ≤ R (k+1)-R k) :
    ∀ u v, lo ≤ u → u ≤ v → v ≤ hi → a*((v:ℝ)-u) ≤ R v-R u := by
  intro u v hu huv hv
  have h' (j : ℕ) (hj : u+j ≤ hi) : a*(j:ℝ) ≤ R (u+j)-R u := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      have hinc := h (u+j) (by omega) (by omega)
      push_cast
      rw [Nat.add_succ]
      linarith only [hh,hinc]
  have hq := h' (v-u) (by omega)
  rwa [Nat.add_sub_of_le huv, Nat.cast_sub huv] at hq

end Location
