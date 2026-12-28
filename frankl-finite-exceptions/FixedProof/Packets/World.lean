module

public import FixedProof.Packets.Pair
public import FixedProof.Packets.Obs

@[expose] public section

/-!
# The product experiment

`World r` collects the scores of the packets, their size `τ` and the grid: step `η = 2 ^ (-e)` with `η ≤ τ ≤ 2 η`, horizon
`R = 2 ^ K` with `τ R ^ 8 ≤ 1 ≤ 256 τ R ^ 8`. `X.E` is the mean over the experiment, `X.Y i x y` the word of row `i` with the
left edges at time `x` and the right edges at time `y`.
-/

open Finset LastTools

namespace Packets

/-- scores and grid -/
structure World (r : ℕ) [NeZero r] where
  ι : Type*
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  v : ι → Fin r → ℝ
  τ : ℝ
  e : ℕ
  K : ℕ
  hr : 3 ≤ r
  v0 : ∀ p, ∑ j, v p j = 0
  v1 : ∑ p, ∑ j, v p j ^ 2 = r
  hτ : ∀ p j, |v p j| ≤ τ
  ητ : ((2 : ℝ) ^ e)⁻¹ ≤ τ
  τη : τ ≤ 2 * ((2 : ℝ) ^ e)⁻¹
  R1 : τ * ((2 : ℝ) ^ K) ^ 8 ≤ 1
  R2 : 1 ≤ 256 * (τ * ((2 : ℝ) ^ K) ^ 8)
  small : 100000 * r ^ 6 * r.factorial * (τ * ((2 : ℝ) ^ K) ^ 4) ≤ 1

namespace World
variable {r : ℕ} [NeZero r] (X : World r)

instance : Fintype X.ι := X.fin
instance : DecidableEq X.ι := X.dec

/-- the step of the grid -/
noncomputable def η : ℝ := ((2 : ℝ) ^ X.e)⁻¹
/-- the horizon -/
noncomputable def R : ℝ := (2 : ℝ) ^ X.K
/-- the horizon in steps -/
def L : ℕ := 2 ^ (X.e + X.K)
/-- range of all times -/
def N : ℕ := r * r * X.L
/-- outcomes -/
abbrev Ω := X.ι → Out r X.N
/-- size of a packet -/
noncomputable def a (p : X.ι) : ℝ := √(∑ j, X.v p j ^ 2)
/-- the mean -/
noncomputable def E (F : X.Ω → ℝ) : ℝ := EW X.N X.η X.v F
/-- the score of a word -/
noncomputable def V (w : X.ι → Fin r) : ℝ := ∑ p, X.v p (w p)
/-- the word of row `i`, left time `x`, right time `y` -/
def Y (i : Fin r) (x y : ℤ) (ω : X.Ω) : X.ι → Fin r := fun p => rd i x y (ω p)

/-- outcomes of positive weight -/
def Good (ω : X.Ω) : Prop := ∀ p, 0 < wt X.η (X.v p) (ω p)

lemma η_pos : 0 < X.η := by unfold η; positivity
lemma τ_pos : 0 < X.τ := X.η_pos.trans_le X.ητ
lemma R_ge : 1 ≤ X.R := one_le_pow₀ (by norm_num)
lemma ηL : X.η * X.L = X.R := by
  unfold η L R; push_cast; rw [pow_add]; field_simp
include X in
lemma r3 : (3 : ℝ) ≤ r := by exact_mod_cast X.hr
lemma η_le_one : X.η ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
lemma L_pos : 1 ≤ X.L := Nat.one_le_two_pow

lemma a_nonneg (p : X.ι) : 0 ≤ X.a p := Real.sqrt_nonneg _
lemma v_le (p : X.ι) (j : Fin r) : |X.v p j| ≤ X.a p :=
  Real.abs_le_sqrt (single_le_sum (f := fun j => X.v p j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
lemma a_sq (p : X.ι) : X.a p ^ 2 = ∑ j, X.v p j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
lemma sum_a_sq : ∑ p, X.a p ^ 2 = r := by simp only [a_sq, X.v1]
lemma a_le (p : X.ι) : X.a p ≤ r * X.τ := by
  have h3 := X.r3
  refine Real.sqrt_le_iff.2 ⟨by have := X.τ_pos; positivity, ?_⟩
  calc ∑ j, X.v p j ^ 2 ≤ ∑ _j : Fin r, X.τ ^ 2 := sum_le_sum fun j _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (X.hτ p j) 2
    _ = r * X.τ ^ 2 := by simp
    _ ≤ (r * X.τ) ^ 2 := by nlinarith [sq_nonneg X.τ, mul_nonneg (sq_nonneg X.τ) (by linarith : (0:ℝ) ≤ r)]

lemma small' : 100000 * r ^ 6 * r.factorial * (X.τ * X.R ^ 4) ≤ 1 := X.small

lemma small1 : 100000 * r ^ 6 * r.factorial * (X.τ * X.R) ≤ 1 := by
  refine le_trans ?_ X.small'
  have h1 := X.R_ge; have h2 := X.τ_pos
  gcongr
  exact le_self_pow₀ h1 (by norm_num)

lemma ηN : X.η * X.N = r ^ 2 * X.R := by rw [← X.ηL]; unfold N; push_cast; ring

lemma sm (p : X.ι) : Small r X.N X.η (X.a p) (X.v p) := by
  refine ⟨X.hr, X.η_pos.le, X.v0 p, X.v_le p, ?_⟩
  have h1 := X.a_le p
  have h2 := X.small1
  have h3 := X.r3
  have h4 := X.R_ge; have h5 := X.τ_pos
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have h6 : (r : ℝ) ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc 4 * r * X.η * X.N * X.a p * (2 * r.factorial) = 8 * r * (X.η * X.N) * X.a p * r.factorial := by ring
    _ ≤ 8 * r * (X.η * X.N) * (r * X.τ) * r.factorial := by rw [ηN]; gcongr
    _ = 8 * (r ^ 4 * r.factorial * (X.τ * X.R)) := by rw [ηN]; ring
    _ ≤ 8 * (r ^ 6 * r.factorial * (X.τ * X.R)) := by gcongr
    _ ≤ 1 / 100 := by nlinarith

lemma isProb : IsProb fun p => wt (N := X.N) X.η (X.v p) := ⟨fun p => (X.sm p).wt_nonneg, fun p => sum_wt_one _ _⟩

lemma weight_nonneg (ω : X.Ω) : 0 ≤ ∏ p, wt X.η (X.v p) (ω p) := prod_nonneg fun p _ => (X.sm p).wt_nonneg _

lemma weight_zero {ω : X.Ω} (h : ¬ X.Good ω) : ∏ p, wt X.η (X.v p) (ω p) = 0 := by
  unfold Good at h; push Not at h
  obtain ⟨p, hp⟩ := h
  exact prod_eq_zero (mem_univ p) (le_antisymm hp ((X.sm p).wt_nonneg _))

/-! ### the mean -/

lemma E_mono {F G : X.Ω → ℝ} (h : ∀ ω, X.Good ω → F ω ≤ G ω) : X.E F ≤ X.E G := by
  refine sum_le_sum fun ω _ => ?_
  by_cases hg : X.Good ω
  · exact mul_le_mul_of_nonneg_left (h ω hg) (X.weight_nonneg ω)
  · rw [X.weight_zero hg]; simp

lemma E_congr {F G : X.Ω → ℝ} (h : ∀ ω, X.Good ω → F ω = G ω) : X.E F = X.E G :=
  le_antisymm (X.E_mono fun ω hω => (h ω hω).le) (X.E_mono fun ω hω => (h ω hω).ge)

lemma E_const (c : ℝ) : X.E (fun _ => c) = c := by
  unfold E EW imean; rw [← sum_mul, X.isProb.sum_weight, one_mul]

lemma E_nonneg {F : X.Ω → ℝ} (h : ∀ ω, X.Good ω → 0 ≤ F ω) : 0 ≤ X.E F := by
  rw [← X.E_const 0]; exact X.E_mono h

lemma E_add (F G : X.Ω → ℝ) : X.E (fun ω => F ω + G ω) = X.E F + X.E G := imean_add F G
lemma E_mul (c : ℝ) (F : X.Ω → ℝ) : X.E (fun ω => c * F ω) = c * X.E F := imean_mul_left c F
lemma E_sub (F G : X.Ω → ℝ) : X.E (fun ω => F ω - G ω) = X.E F - X.E G := by
  have := X.E_add F fun ω => -1 * G ω
  rw [E_mul] at this
  simp only [sub_eq_add_neg]; rw [← neg_one_mul (X.E G), ← this]; congr 1; funext ω; ring
lemma E_neg (F : X.Ω → ℝ) : X.E (fun ω => -F ω) = -X.E F := by simpa using X.E_mul (-1) F
lemma E_sum {κ : Type*} (s : Finset κ) (F : κ → X.Ω → ℝ) : X.E (fun ω => ∑ k ∈ s, F k ω) = ∑ k ∈ s, X.E (F k) :=
  imean_sum s F

lemma E_abs (F : X.Ω → ℝ) : |X.E F| ≤ X.E fun ω => |F ω| := by
  rw [abs_le, ← E_neg]
  exact ⟨X.E_mono fun ω _ => neg_abs_le _, X.E_mono fun ω _ => le_abs_self _⟩

/-- Cauchy–Schwarz -/
lemma E_cs (F G : X.Ω → ℝ) : X.E (fun ω => F ω * G ω) ≤ √(X.E fun ω => F ω ^ 2) * √(X.E fun ω => G ω ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_ |>.trans (Real.sqrt_mul (X.E_nonneg fun ω _ => sq_nonneg _) _).le
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ω _ => mul_nonneg (X.weight_nonneg ω) (sq_nonneg _))
    (fun ω _ => mul_nonneg (X.weight_nonneg ω) (sq_nonneg _)) fun ω _ => le_of_eq (by ring)

lemma E_cs_abs (F G : X.Ω → ℝ) : |X.E (fun ω => F ω * G ω)| ≤ √(X.E fun ω => F ω ^ 2) * √(X.E fun ω => G ω ^ 2) := by
  refine (X.E_abs _).trans ?_
  simp only [abs_mul]
  refine (X.E_cs _ _).trans ?_
  simp only [sq_abs]; exact le_rfl

/-! ### comparisons -/

/-- constant of the comparisons -/
noncomputable def cC (r : ℕ) : ℝ := 2 * r ^ 2 * cmpC r r

lemma cC_pos : 0 < cC r := by
  have : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have h : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  unfold cC cmpC; positivity

/-- `F` depends on the observation only -/
def Dep (S : Finset (Fin r)) (z : Fin r → ℤ) (Ed : Finset (Fin r)) (F : X.Ω → ℝ) : Prop :=
  ∀ ω ω' : X.Ω, (∀ p, see S z Ed (ω p) = see S z Ed (ω' p)) → F ω = F ω'

/-- the score of row `m` at time `0`, as a function of the outcome -/
noncomputable def V0 (m : Fin r) (ω : X.Ω) : ℝ := X.V (X.Y m 0 0 ω)

lemma V0_eq (m : Fin r) (ω : X.Ω) : X.V0 m ω = ∑ p, X.v p ((ω p).1 m) := by simp [V0, V, Y]

lemma ηdist {H : ℝ} (hH : H ≤ 5 * X.N) : 1600 * r ^ 2 * r.factorial * X.τ * (X.η * H) ≤ 1 / 8 := by
  have h3 := X.r3
  have h4 := X.R_ge; have h5 := X.τ_pos; have h7 := X.η_pos
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have h6 : (r : ℝ) ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc 1600 * r ^ 2 * r.factorial * X.τ * (X.η * H) ≤ 1600 * r ^ 2 * r.factorial * X.τ * (X.η * (5 * X.N)) := by gcongr
    _ = 8000 * (r ^ 4 * r.factorial * (X.τ * X.R)) := by
        rw [show X.η * (5 * X.N) = 5 * (X.η * X.N) by ring, ηN]; ring
    _ ≤ 8000 * (r ^ 6 * r.factorial * (X.τ * X.R)) := by gcongr
    _ ≤ 1 / 8 := by have := X.small1; nlinarith

/-- **(A)** -/
theorem cmpA {S : Finset (Fin r)} {z : Fin r → ℤ} {Ed : Finset (Fin r)} {i l : Fin r} (ho : Obs S z Ed i l)
    {x y x' y' : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) (hx' : |x'| ≤ X.N) (hy' : |y'| ≤ X.N) (hd : y' - x' = y - x)
    {H : ℝ} (hH : ((x - x').natAbs + (y - y').natAbs : ℝ) ≤ H) {F : X.Ω → ℝ} (hF : X.Dep S z Ed F)
    (β : (X.ι → Fin r) → ℝ) :
    |X.E fun ω => F ω * (β (X.Y i x' y' ω) - β (X.Y i x y ω))| ≤
        cC r * (X.τ * X.η * H) * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) ∧
      ∀ m, |X.E fun ω => X.V0 m ω * (F ω * (β (X.Y i x' y' ω) - β (X.Y i x y ω)))| ≤
        cC r * (X.τ * X.η * H) * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) := by
  set H' : ℝ := (x - x').natAbs + (y - y').natAbs with hH'
  have p1 := X.τ_pos; have p2 := X.η_pos; have p3 := cC_pos (r := r)
  have hr := X.r3
  have mono : cC r * (X.τ * X.η * H') * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) ≤
      cC r * (X.τ * X.η * H) * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) := by gcongr
  rcases eq_or_ne H' 0 with h0 | h0
  · have q1 : (0 : ℝ) ≤ (x - x').natAbs := by positivity
    have q2 : (0 : ℝ) ≤ (y - y').natAbs := by positivity
    have e1 : ((x - x').natAbs : ℝ) = 0 := by linarith
    have e2 : ((y - y').natAbs : ℝ) = 0 := by linarith
    have e1' : x = x' := by have : (x - x').natAbs = 0 := by exact_mod_cast e1
                            omega
    have e2' : y = y' := by have : (y - y').natAbs = 0 := by exact_mod_cast e2
                            omega
    subst e1' e2'
    simp only [sub_self, mul_zero, X.E_const, abs_zero]
    have : 0 ≤ cC r * (X.τ * X.η * H) * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) :=
      le_trans (by positivity) mono
    exact ⟨this, fun _ => this⟩
  have hH0 : 0 < H' := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have hb : ∀ t : ℤ, |t| ≤ X.N → (t.natAbs : ℝ) ≤ X.N := fun t ht => by
    have : (t.natAbs : ℤ) ≤ X.N := by rwa [Int.natCast_natAbs]
    exact_mod_cast this
  have hH2 : H' ≤ 5 * X.N := by
    have : (x - x').natAbs + (y - y').natAbs ≤ 5 * X.N := by rw [abs_le] at *; omega
    rw [hH']; exact_mod_cast this
  have hdist := X.ηdist hH2
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  -- factor through the observation
  obtain ⟨α, hα⟩ : ∃ α : (X.ι → (Fin r → Fin r) × Option (Fin r × Slot X.N)) → ℝ, ∀ ω, F ω = α fun p => see S z Ed (ω p) := by
    classical
    refine ⟨fun s => if h : ∃ ω : X.Ω, (fun p => see S z Ed (ω p)) = s then F h.choose else 0, fun ω => ?_⟩
    have h : ∃ ω' : X.Ω, (fun p => see S z Ed (ω' p)) = fun p => see S z Ed (ω p) := ⟨ω, rfl⟩
    beta_reduce
    rw [dite_cond_eq_true (by simpa using h)]
    exact hF _ _ fun p => (congrFun h.choose_spec p).symm
  have key : ∀ m, _ := fun m => compare (N := X.N) (η := X.η) (a0 := r * X.τ) (S := r) (a := X.a) (v := X.v) X.sm X.a_le
    (by have h1 := X.small1; have h2 := X.R_ge
        have : (r : ℝ) * X.τ ≤ r ^ 6 * r.factorial * (X.τ * X.R) := by
          calc (r : ℝ) * X.τ = r * 1 * (X.τ * 1) := by ring
            _ ≤ r ^ 6 * r.factorial * (X.τ * X.R) := by
                gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
        nlinarith)
    X.sum_a_sq.le (ho.adm (by have := X.hr; omega)) hx hy hx' hy' hd (H := H') le_rfl (by positivity)
    (by have h9 : (r : ℝ) ≤ r ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
        have h10 : r * (r.factorial * X.τ * (X.η * H')) ≤ (r : ℝ) ^ 2 * (r.factorial * X.τ * (X.η * H')) :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
        have h11 : 0 < (r : ℝ) * (r.factorial * X.τ * (X.η * H')) := by positivity
        nlinarith)
    α β (U := fun p ω => X.v p (ω.1 m)) (fun p ω => X.v_le p _)
    (fun p => by
      have := rd_zero_zero (X.sm p) m (X.v p)
      rw [this]; simp [← mul_sum, X.v0 p])
  have cc : cmpC r r * (r * X.τ * X.η * H') ≤ cC r * (X.τ * X.η * H') := by
    have h0 : 0 ≤ cmpC r r := by unfold cmpC; positivity
    unfold cC
    calc cmpC r r * (r * X.τ * X.η * H') = r * (cmpC r r * (X.τ * X.η * H')) := by ring
      _ ≤ (2 * r ^ 2) * (cmpC r r * (X.τ * X.η * H')) := by gcongr; nlinarith
      _ = _ := by ring
  have fin : cmpC r r * (r * X.τ * X.η * H') * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) ≤
      cC r * (X.τ * X.η * H) * (√(X.E fun ω => F ω ^ 2) * √(X.E fun ω => β (X.Y i x y ω) ^ 2)) :=
    le_trans (by gcongr) mono
  simp only [hα] at fin ⊢
  refine ⟨le_trans (key 0).1 fin, fun m => ?_⟩
  simp only [V0_eq]
  exact le_trans (key m).2 fin

end World
end Packets
