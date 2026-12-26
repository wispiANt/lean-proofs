module

public import FourPSD.Entries
public import FourPSD.Path
public import FourPSD.Forms

@[expose] public section

noncomputable section
namespace Four.Cert
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Indices 0 to 17 and 32 to 49 are reflected pairs of vector names. -/
def v (P : Path E) (i : Idx) : E :=
  match i.val with
  | 0 => P.x
  | 1 => P.u
  | 2 => P.p
  | 3 => P.s
  | 4 => P.A (P.A (P.u))
  | 5 => P.A (P.B (P.p))
  | 6 => P.A (P.p)
  | 7 => P.A (P.u)
  | 8 => P.B (P.A (P.u))
  | 9 => P.B (P.B (P.p))
  | 10 => P.B (P.C (P.q))
  | 11 => P.B (P.D (P.v))
  | 12 => P.B (P.p)
  | 13 => P.B (P.r)
  | 14 => P.B (P.s)
  | 15 => P.B (P.v)
  | 16 => P.B (P.x)
  | 17 => P.B (P.y)
  | 32 => P.y
  | 33 => P.v
  | 34 => P.q
  | 35 => P.r
  | 36 => P.D (P.D (P.v))
  | 37 => P.D (P.C (P.q))
  | 38 => P.D (P.q)
  | 39 => P.D (P.v)
  | 40 => P.C (P.D (P.v))
  | 41 => P.C (P.C (P.q))
  | 42 => P.C (P.B (P.p))
  | 43 => P.C (P.A (P.u))
  | 44 => P.C (P.q)
  | 45 => P.C (P.s)
  | 46 => P.C (P.r)
  | 47 => P.C (P.u)
  | 48 => P.C (P.y)
  | 49 => P.C (P.x)
  | _ => 0

/-- The seventeen basic forms before reflection. -/
def raw (P : Path E) (k : ℕ) (i j : Idx) : ℝ :=
  match k with
  | 0 => ⟪v P i, v P j⟫
  | 1 => ‖P.A*P.A*P.A*P.A‖ * ⟪v P i, v P j⟫
  | 2 => ‖P.B*P.B*P.B*P.B‖ * ⟪v P i, v P j⟫
  | 3 => ‖P.A*P.A*P.A*P.B‖ * ⟪v P i, v P j⟫
  | 4 => ‖P.A*P.A*P.B*P.A‖ * ⟪v P i, v P j⟫
  | 5 => ‖P.A*P.A*P.B*P.B‖ * ⟪v P i, v P j⟫
  | 6 => ‖P.A*P.B*P.B*P.A‖ * ⟪v P i, v P j⟫
  | 7 => ‖P.A*P.B*P.A*P.B‖ * ⟪v P i, v P j⟫
  | 8 => ‖P.A*P.A*P.B*P.C‖ * ⟪v P i, v P j⟫
  | 9 => ‖P.A*P.A*P.B*P.D‖ * ⟪v P i, v P j⟫
  | 10 => ‖P.A*P.B*P.B*P.C‖ * ⟪v P i, v P j⟫
  | 11 => ‖P.A*P.B*P.B*P.D‖ * ⟪v P i, v P j⟫
  | 12 => ‖P.B*P.A*P.B*P.C‖ * ⟪v P i, v P j⟫
  | 13 => ‖P.A*P.B*P.C*P.A‖ * ⟪v P i, v P j⟫
  | 14 => P.z * ⟪v P i, v P j⟫
  | 15 => ⟪P.A (v P i), P.A (P.A (v P j))⟫
  | 16 => ⟪P.B (v P i), P.B (P.B (v P j))⟫
  | _ => 0

def env (P : Path E) (n : ℕ) : ℝ :=
  let k := n / 4096
  let i : Idx := ⟨n / 64 % 64, Nat.mod_lt _ (by decide)⟩
  let j : Idx := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  raw P k i j + raw P.rev k i j

set_option maxHeartbeats 1000000 in
theorem v_flip (P : Path E) (i : Idx) : v P (flip i) = v P.rev i := by
  fin_cases i <;> rfl

theorem raw_good (P : Path E) (k : ℕ) : Good (raw P k) := by
  match k with
  | 0 => exact Good.gram (v P)
  | 1 => exact Good.smul (norm_nonneg (P.A*P.A*P.A*P.A)) (Good.gram (v P))
  | 2 => exact Good.smul (norm_nonneg (P.B*P.B*P.B*P.B)) (Good.gram (v P))
  | 3 => exact Good.smul (norm_nonneg (P.A*P.A*P.A*P.B)) (Good.gram (v P))
  | 4 => exact Good.smul (norm_nonneg (P.A*P.A*P.B*P.A)) (Good.gram (v P))
  | 5 => exact Good.smul (norm_nonneg (P.A*P.A*P.B*P.B)) (Good.gram (v P))
  | 6 => exact Good.smul (norm_nonneg (P.A*P.B*P.B*P.A)) (Good.gram (v P))
  | 7 => exact Good.smul (norm_nonneg (P.A*P.B*P.A*P.B)) (Good.gram (v P))
  | 8 => exact Good.smul (norm_nonneg (P.A*P.A*P.B*P.C)) (Good.gram (v P))
  | 9 => exact Good.smul (norm_nonneg (P.A*P.A*P.B*P.D)) (Good.gram (v P))
  | 10 => exact Good.smul (norm_nonneg (P.A*P.B*P.B*P.C)) (Good.gram (v P))
  | 11 => exact Good.smul (norm_nonneg (P.A*P.B*P.B*P.D)) (Good.gram (v P))
  | 12 => exact Good.smul (norm_nonneg (P.B*P.A*P.B*P.C)) (Good.gram (v P))
  | 13 => exact Good.smul (norm_nonneg (P.A*P.B*P.C*P.A)) (Good.gram (v P))
  | 14 => exact Good.smul (P.zpos.le) (Good.gram (v P))
  | 15 => exact Good.J P.hA (v P)
  | 16 => exact Good.J P.hB (v P)
  | k + 17 =>
    have h := Good.smul (r := (0 : ℝ)) le_rfl (Good.gram (v P))
    simp only [zero_mul] at h
    exact h

private lemma raw_symm (P : Path E) (k : ℕ) (i j : Idx) :
    raw P k i j = raw P k j i := by
  obtain ⟨V, _, _, B, w, hs, -, he⟩ := raw_good P k
  rw [← he, ← he, hs]

private lemma env_key (P : Path E) (k : ℕ) (i j : Idx) :
    env P (key k i j) = raw P k i j + raw P.rev k i j := by
  have hk : key k i j / 4096 = k := by unfold key; omega
  have hi : (⟨key k i j / 64 % 64, Nat.mod_lt _ (by decide)⟩ : Idx) = i := by
    apply Fin.ext
    simp only [key]
    omega
  have hj : (⟨key k i j % 64, Nat.mod_lt _ (by decide)⟩ : Idx) = j := by
    apply Fin.ext
    simp only [key]
    omega
  simp only [env, hk, hi, hj]

private lemma env_code (P : Path E) (k : ℕ) (i j : Idx) :
    env P (code k i j) = raw P k i j + raw P.rev k i j := by
  unfold code
  rcases le_total i j with h|h
  · rw [min_eq_left h, max_eq_right h, env_key]
  · rw [min_eq_right h, max_eq_left h, env_key, raw_symm P k j i, raw_symm P.rev k j i]

theorem ev_e (P : Path E) (k : ℕ) (i j : Idx) :
    ev (env P) (e k i j) = raw P k i j + raw P.rev k i j := by
  rw [e, ev]
  split
  · subst k
    rcases le_total (code 0 i j) (code 0 (flip i) (flip j)) with h|h
    · rw [min_eq_left h, env_code]
    · rw [min_eq_right h, env_code]
      simp only [raw, v_flip, Path.rev_rev, add_comm]
  · rw [env_code]

end Four.Cert
