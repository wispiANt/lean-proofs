module

public import FixedProof.Packets.Grid
public import FixedProof.Packets.Cross

@[expose] public section

/-!
# One row: cutoffs against acceptance, first part of step (7)

`B0` is the test `V ≥ 0`, `df D` the difference of the indicators.
-/

open Finset LastTools

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ} {D : Finset (X.ι → Fin r)}

/-- the test `V ≥ 0` -/
noncomputable def B0 (X : World r) : Finset (X.ι → Fin r) := univ.filter fun x => 0 ≤ X.V x

lemma test0 : X.Test 0 X.B0 := by
  refine ⟨le_rfl, zero_le_one, fun x y h hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [B0, mem_filter, mem_univ, true_and] at hx ⊢
    refine hx.trans (sum_le_sum fun p _ => ?_)
    rcases h p with h | h
    · rw [h]
    · exact h.le
  · simp only [B0, mem_filter, mem_univ, true_and] at hx; simpa using hx
  · simp only [B0, mem_filter, mem_univ, true_and, not_le] at hx; exact hx.le

/-- the difference of the indicators -/
noncomputable def df (X : World r) (D : Finset (X.ι → Fin r)) (x : X.ι → Fin r) : ℝ := ind (x ∈ D) - ind (x ∈ X.B0)

lemma df_abs (x : X.ι → Fin r) : |X.df D x| ≤ 1 := by unfold df ind; split_ifs <;> norm_num
lemma df_sq (x : X.ι → Fin r) : X.df D x ^ 2 = |X.df D x| := by unfold df ind; split_ifs <;> norm_num

lemma Test.df_supp (h : X.Test ϑ D) {x : X.ι → Fin r} (hx : X.df D x ≠ 0) : |X.V x| ≤ ϑ := by
  unfold df ind at hx
  have m : x ∈ X.B0 ↔ 0 ≤ X.V x := by simp [B0]
  have h0 := h.h0
  by_cases h1 : x ∈ D <;> by_cases h2 : 0 ≤ X.V x <;> simp [h1, m, h2] at hx
  · push Not at h2; rw [abs_le]; exact ⟨h.acc x h1, by linarith⟩
  · rw [abs_of_nonneg h2]; exact h.rej x h1

/-- mean of `|d| |V|` -/
noncomputable def Dm (X : World r) (D : Finset (X.ι → Fin r)) : ℝ := um fun x => |X.df D x| * |X.V x|

lemma Dm_nonneg : 0 ≤ X.Dm D := um_nonneg fun _ => by positivity

lemma um_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → Fin r) → ℝ} (h : ∀ x, f x ≤ g x) : um f ≤ um g := by
  rw [← sub_nonneg, ← um_sub]; exact um_nonneg fun x => sub_nonneg.2 (h x)

lemma um_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Fin r) → ℝ) : |um f| ≤ um fun x => |f x| := by
  rw [abs_le]
  have h1 := um_mono fun x => neg_abs_le (f x)
  have h2 := um_mono fun x => le_abs_self (f x)
  have e : um (fun x => -|f x|) = -um fun x => |f x| := by
    have := um_mul (-1) fun x => |f x|
    simp only [neg_mul, one_mul] at this; exact this
  rw [e] at h1; exact ⟨h1, h2⟩

lemma law0 (j : Fin r) {u : ℤ} (hu : |u| ≤ X.N) (g : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => g (X.Y j 0 u ω)) = um fun x => X.A (X.η * u) x * g x := by
  rw [X.word_law j (by simp) hu]; simp only [Int.cast_zero, sub_zero]; rfl

/-- sums over the window become sums with the density -/
lemma law_sum (j : Fin r) (g : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => X.η * ∑ u ∈ X.win, g (X.Y j 0 u ω)) = um fun x => X.hA x * g x := by
  rw [X.E_mul, X.E_sum, sum_congr rfl fun u hu => law0 j (win_N hu) g, ← um_sum, ← um_mul]
  congr 1; funext x; unfold hA; rw [← sum_mul]; ring

lemma t_sub (j : Fin r) (ω : X.Ω) : X.t D j ω - X.t X.B0 j ω = X.η * ∑ u ∈ X.win, X.df D (X.Y j 0 u ω) := by
  unfold t; rw [X.T_eq, X.T_eq, ← mul_sub, ← sum_sub_distrib]
  simp only [zero_add]; congr 1
  exact sum_congr rfl fun u _ => by unfold bet df; ring

lemma um_Er : um X.Er ≤ √(cE r) * X.τ := by
  have h1 := um_cs (fun x => X.Er x) (fun _ => 1)
  simp only [mul_one, one_pow, um_one, Real.sqrt_one] at h1
  refine (le_abs_self _).trans (h1.trans ?_)
  refine (Real.sqrt_le_sqrt X.Er_sq).trans (le_of_eq ?_)
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq X.τ_pos.le]

/-- constant of the first comparison -/
noncomputable def cA (r : ℕ) : ℝ := cK + 5 * cG * √(cE r)

/-- first moments of the cutoffs, relative to the test `V ≥ 0` -/
lemma Test.mean_sub (h : X.Test ϑ D) (j : Fin r) :
    |X.E (fun ω => X.t D j ω - X.t X.B0 j ω) - X.h0 0 * um (X.df D)| ≤ cA r * (ϑ * X.Dm D + X.τ) := by
  have hK := cK_ge; have hG := cG_ge; have hτ := X.τ_pos; have hϑ := h.h0
  simp only [t_sub]
  rw [law_sum, ← um_mul, ← um_sub]
  refine (um_abs _).trans ?_
  have p : ∀ x, |X.hA x * X.df D x - X.h0 0 * X.df D x| ≤ cK * ϑ * (|X.df D x| * |X.V x|) + (cK * X.τ + 5 * cG * X.Er x) := by
    intro x
    have hE := X.Er_nonneg x
    by_cases hd : X.df D x = 0
    · rw [hd]; simp only [mul_zero, sub_zero, abs_zero, zero_mul, zero_add]; positivity
    · have hV := h.df_supp hd
      have hV1 := hV.trans h.h1
      rw [← sub_mul, abs_mul]
      have h1 := (X.hA_sub x hV1).1; have h2 := X.h0_sub hV1
      have h3 : |X.hA x - X.h0 0| ≤ 5 * cG * X.Er x + cK * (X.V x ^ 2 + X.τ) := by
        have := abs_add_le (X.hA x - X.h0 (X.V x)) (X.h0 (X.V x) - X.h0 0)
        rw [sub_add_sub_cancel] at this; linarith
      have h4 := df_abs (D := D) x
      have h5 : X.V x ^ 2 ≤ ϑ * |X.V x| := by rw [← sq_abs, sq]; gcongr
      have a0 := abs_nonneg (X.df D x)
      calc _ ≤ (5 * cG * X.Er x + cK * (ϑ * |X.V x| + X.τ)) * |X.df D x| := by
            refine mul_le_mul_of_nonneg_right (h3.trans ?_) a0; gcongr
        _ = cK * ϑ * (|X.df D x| * |X.V x|) + (cK * X.τ + 5 * cG * X.Er x) * |X.df D x| := by ring
        _ ≤ _ := by gcongr; exact mul_le_of_le_one_right (by positivity) h4
  refine (um_mono p).trans ?_
  rw [um_add, um_mul, um_add, um_one, um_mul]
  have h1 := um_Er (X := X)
  have h2 := Dm_nonneg (X := X) (D := D)
  have h3 : 5 * cG * um X.Er ≤ 5 * cG * (√(cE r) * X.τ) := by gcongr
  have h4 : 0 ≤ 5 * cG * √(cE r) * (ϑ * X.Dm D) := by positivity
  have h5 : X.Dm D = um fun x => |X.df D x| * |X.V x| := rfl
  rw [← h5]; unfold cA
  linarith

/-- cubic moment of a cutoff -/
lemma cub_T (h : X.Test ϑ D) (j : Fin r) : X.E (fun ω => X.cub (X.T D j 0 ω)) ≤ c3 r := by
  have h1 := cH_ge (r := r)
  have hBN := M_le (X := X) (k := 0) (by have := X.hr; omega)
  have hBL := X.B_ge
  refine mom3 (M := X.B) (fun ω => ?_) (by linarith) fun s hs => ?_
  · have g1 := cnt_ge (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ D)
    have g2 := cnt_le (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ D)
    unfold T; rw [abs_le]; omega
  · have hw := w_pos (X.η * s)
    have key : ∀ ω, X.Good ω → (ind (s ≤ X.T D j 0 ω) - ind (s ≤ 0)) ^ 2 ≤ X.bet D s (X.Y j 0 s ω) ^ 2 := by
      intro ω hω
      have g1 := cnt_ge (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ D)
      have g2 := cnt_le (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ D)
      by_cases c1 : -(X.B : ℤ) < s ∧ s ≤ X.L
      · have := cnt_iff (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ D)
          (fun _ _ hu => h.mono _ _ fun p => rd_right X.η_pos X.r2 (hω p) j 0 (by omega)) c1.1 c1.2
        simp only [zero_add] at this
        unfold bet T; simp only [zero_add]; rw [ind_congr this]
      · have : (s ≤ X.T D j 0 ω) ↔ s ≤ 0 := by unfold T; omega
        rw [ind_congr this, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    refine (X.E_mono key).trans ?_
    have := h.tail j (x := 0) (y := s) (by simp) (by omega)
    simp only [sub_zero, Int.cast_zero] at this
    refine this.trans ?_
    have h2 : cW ≤ cH r := by
      have hr := X.r3
      have : (1 : ℝ) ≤ (4 * r ^ 2) ^ 8 := one_le_pow₀ (by nlinarith)
      have h3 := cW_pos
      have h4 : cW ≤ r * cW + 1 := by nlinarith
      unfold cH; exact h4.trans (le_mul_of_one_le_left (by positivity) this)
    gcongr

/-- constant of the one-row estimate -/
noncomputable def cT (r : ℕ) : ℝ := 3 * (1 + c7 r + 256 * (2 * Nat.factorial 10 * Real.exp 2))

lemma cT_nonneg : 0 ≤ cT r := by have := c7_nonneg (r := r); unfold cT; positivity

/-- the cutoff of `V ≥ 0` is close to the score -/
lemma t0_sub (j : Fin r) : X.E (fun ω => (X.t X.B0 j ω - X.V0 j ω) ^ 2) ≤ cT r * X.τ := by
  obtain ⟨Q, hQ⟩ := X.dev
  replace hQ : X.IsDev Q := hQ
  have hη := X.η_pos; have hτ := X.τ_pos; have hR := X.R_ge
  have p : ∀ ω, X.Good ω → (X.t X.B0 j ω - X.V0 j ω) ^ 2 ≤ 3 * (X.η ^ 2 + X.md Q 0 (X.T X.B0 j 0 ω) ω ^ 2 + 256 * X.τ * X.V0 j ω ^ 10) := by
    intro ω hω
    have hr := room (X := X) (k := 0) (by have := X.hr; omega)
    have h1 := T_dev test0 hQ j (x := 0) hω (by simpa using hr)
    rw [zero_add, zero_add] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have a4 : (|X.V0 j ω| ^ 5 / X.R ^ 4) ^ 2 ≤ 256 * X.τ * X.V0 j ω ^ 10 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : (|X.V0 j ω| ^ 5) ^ 2 = X.V0 j ω ^ 10 := by
        rw [show (|X.V0 j ω| ^ 5) ^ 2 = (|X.V0 j ω| ^ 2) ^ 5 by ring, sq_abs]; ring
      rw [this]
      have h2 := X.R2
      change 1 ≤ 256 * (X.τ * X.R ^ 8) at h2
      have h3 : 0 ≤ X.V0 j ω ^ 10 := (by decide : Even 10).pow_nonneg _
      nlinarith
    refine h2.trans ?_
    have := (fun a b c : ℝ => by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)] :
      ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2))
    refine (this _ _ _).trans ?_
    gcongr
  refine (X.E_mono p).trans ?_
  rw [X.E_mul, X.E_add, X.E_add, X.E_const, X.E_mul]
  have b2 : X.E (fun ω => X.md Q 0 (X.T X.B0 j 0 ω) ω ^ 2) ≤ c7 r * X.τ :=
    md_sq hQ (x := fun _ => 0) c3_nonneg (by simp only [X.E_const]; unfold cub c3; have := cH_ge (r := r); simp; linarith) (cub_T test0 j)
  have b3 := mom10 (X := X) j
  have b4 : X.η ^ 2 ≤ X.τ := by have := X.η_le_one; have h1 : X.η ≤ X.τ := X.ητ; nlinarith
  calc _ ≤ 3 * (X.τ + c7 r * X.τ + 256 * X.τ * (2 * Nat.factorial 10 * Real.exp 2)) := by gcongr
    _ = _ := by unfold cT; ring

/-- constant of the lower bound -/
noncomputable def cL (r : ℕ) : ℝ := 5 * (5 * cG * √(cE r) + 4 * cT r + c7 r)

/-- **Lower bound of the second moment** -/
theorem Test.lower (h : X.Test ϑ D) (j : Fin r) : X.Dm D ≤ 15 * X.E (fun ω => X.Zj D j ω ^ 2) + cL r * X.τ := by
  obtain ⟨Q, hQ⟩ := X.dev
  replace hQ : X.IsDev Q := hQ
  have hη := X.η_pos; have hτ := X.τ_pos; have hG := cG_ge
  set S : X.Ω → ℝ := fun ω => X.t D j ω - X.t X.B0 j ω with hS
  set M : X.Ω → ℝ := fun ω => |X.t X.B0 j ω - X.V0 j ω| + X.md Q (X.T D j 0 ω) (X.T X.B0 j 0 ω) ω with hM
  have p : ∀ ω, X.Good ω → X.η * ∑ u ∈ X.win, |X.df D (X.Y j 0 u ω)| * |X.V (X.Y j 0 u ω)| ≤ 3 / 2 * S ω ^ 2 + 1 / 2 * M ω ^ 2 := by
    intro ω hω
    set T1 := X.T D j 0 ω with hT1
    set T0 := X.T X.B0 j 0 ω with hT0
    have i1 : ∀ u ∈ X.win, (X.Y j 0 u ω ∈ D ↔ u ≤ T1) := fun u hu => by
      rw [mem_Ioc] at hu
      have := cnt_iff (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ D)
        (fun _ _ hu => h.mono _ _ fun p => rd_right X.η_pos X.r2 (hω p) j 0 (by omega)) hu.1 hu.2
      rw [show (0 : ℤ) + u = u from zero_add u] at this; exact this
    have i0 : ∀ u ∈ X.win, (X.Y j 0 u ω ∈ X.B0 ↔ u ≤ T0) := fun u hu => by
      rw [mem_Ioc] at hu
      have := cnt_iff (B := X.B) (L := X.L) (ψ := fun u => X.Y j 0 (0 + u) ω ∈ X.B0)
        (fun _ _ hu => test0.mono _ _ fun p => rd_right X.η_pos X.r2 (hω p) j 0 (by omega)) hu.1 hu.2
      rw [show (0 : ℤ) + u = u from zero_add u] at this; exact this
    have S1 : S ω = X.η * T1 - X.η * T0 := rfl
    have tot : X.η * ∑ u ∈ X.win, |X.df D (X.Y j 0 u ω)| = |S ω| := by
      have e1 : S ω = X.η * ∑ u ∈ X.win, X.df D (X.Y j 0 u ω) := t_sub j ω
      rw [e1, abs_mul, abs_of_pos hη]; congr 1
      rcases le_total T0 T1 with hc | hc
      · have : ∀ u ∈ X.win, 0 ≤ X.df D (X.Y j 0 u ω) := fun u hu => by
          unfold df; rw [ind_congr (i1 u hu), ind_congr (i0 u hu)]; unfold ind; split_ifs <;> first | omega | norm_num
        rw [abs_of_nonneg (sum_nonneg this)]; exact sum_congr rfl fun u hu => abs_of_nonneg (this u hu)
      · have : ∀ u ∈ X.win, X.df D (X.Y j 0 u ω) ≤ 0 := fun u hu => by
          unfold df; rw [ind_congr (i1 u hu), ind_congr (i0 u hu)]; unfold ind; split_ifs <;> first | omega | norm_num
        rw [abs_of_nonpos (sum_nonpos this), ← sum_neg_distrib]; exact sum_congr rfl fun u hu => abs_of_nonpos (this u hu)
    have b : ∀ u ∈ X.win, |X.df D (X.Y j 0 u ω)| * |X.V (X.Y j 0 u ω)| ≤ |X.df D (X.Y j 0 u ω)| * (|S ω| + M ω) := by
      intro u hu
      by_cases hd : X.df D (X.Y j 0 u ω) = 0
      · rw [hd]; simp
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have btw : (T0 < u ∧ u ≤ T1) ∨ (T1 < u ∧ u ≤ T0) := by
        unfold df at hd; rw [ind_congr (i1 u hu), ind_congr (i0 u hu)] at hd; unfold ind at hd
        by_contra hc; apply hd; split_ifs <;> first | omega | norm_num
      have a1 : |X.η * T0 - X.η * u| ≤ |S ω| := by
        rw [S1, ← mul_sub, ← mul_sub, abs_mul, abs_mul]
        have : |T0 - u| ≤ |T1 - T0| := by rcases btw with h | h <;> [rw [abs_of_neg (by omega), abs_of_pos (by omega)]; rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]] <;> omega
        have : |(T0 : ℝ) - u| ≤ |(T1 : ℝ) - T0| := by exact_mod_cast this
        gcongr
      have a2 : X.cub u ≤ X.cub T1 + 8 * X.cub T0 := by
        have c1 := cub_ge (X := X) T1; have c0 := cub_ge (X := X) T0
        have : |u| ≤ |T1| ∨ |u| ≤ |T0| := by
          rcases le_total 0 u with h0 | h0
          · rw [abs_of_nonneg h0]; have := le_abs_self T1; have := le_abs_self T0; omega
          · rw [abs_of_nonpos h0]; have := neg_abs_le T1; have := neg_abs_le T0; omega
        have mono : ∀ a b : ℤ, |a| ≤ |b| → X.cub a ≤ X.cub b := fun a b hab => by
          have : |(a : ℝ)| ≤ |(b : ℝ)| := by exact_mod_cast hab
          unfold cub; gcongr
        rcases this with h | h
        · linarith [mono _ _ h]
        · linarith [mono _ _ h]
      have a3 := hQ.le (ω := ω) (e := j) (win_N hu) a2
      rw [X.V_Y, F_zero]
      have e : X.V0 j ω + 0 - X.F j u ω = -(X.t X.B0 j ω - X.V0 j ω) + (X.η * T0 - X.η * u) + -(X.F j u ω - X.η * u) := by
        unfold t; rw [← hT0]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_neg, abs_neg]
      have a4 : X.md Q T1 T0 ω = 2 * √√((X.cub T1 + 8 * X.cub T0) * Q ω) := rfl
      have a5 := Real.sqrt_nonneg √((X.cub T1 + 8 * X.cub T0) * Q ω)
      simp only [hM]; rw [← hT0, ← hT1, a4]; linarith
    refine (mul_le_mul_of_nonneg_left (sum_le_sum b) hη.le).trans ?_
    rw [← sum_mul, ← mul_assoc, tot, ← sq_abs (S ω)]
    nlinarith [sq_nonneg (|S ω| - M ω)]
  have e1 := X.E_mono p
  rw [law_sum j fun x => |X.df D x| * |X.V x|, X.E_add, X.E_mul, X.E_mul] at e1
  -- the density is bounded below
  have e2 : 1 / 5 * X.Dm D ≤ um (fun x => X.hA x * (|X.df D x| * |X.V x|)) + 5 * cG * (√(cE r) * X.τ) := by
    have q : ∀ x, 1 / 5 * (|X.df D x| * |X.V x|) ≤ X.hA x * (|X.df D x| * |X.V x|) + 5 * cG * X.Er x := by
      intro x
      have hE := X.Er_nonneg x
      by_cases hd : X.df D x = 0
      · rw [hd]; simp only [abs_zero, zero_mul, mul_zero, zero_add]; positivity
      · have hV := (h.df_supp hd).trans h.h1
        have k1 := (abs_le.1 (X.hA_sub x hV).1).1; have k2 := X.h0_ge hV
        have k3 : |X.df D x| * |X.V x| ≤ 1 := mul_le_one₀ (df_abs x) (abs_nonneg _) hV
        have k4 : 0 ≤ |X.df D x| * |X.V x| := by positivity
        have k5 : 0 ≤ 5 * cG * X.Er x := by positivity
        nlinarith [mul_le_mul_of_nonneg_left k3 k5]
    have := um_mono q
    rw [um_mul, um_add, um_mul] at this
    refine this.trans ?_
    have := um_Er (X := X); gcongr
  have e3 : X.E (fun ω => S ω ^ 2) ≤ 2 * X.E (fun ω => X.Zj D j ω ^ 2) + 2 * (cT r * X.τ) := by
    have : ∀ ω, S ω ^ 2 ≤ 2 * X.Zj D j ω ^ 2 + 2 * (X.t X.B0 j ω - X.V0 j ω) ^ 2 := fun ω => by
      simp only [hS]; unfold Zj; nlinarith [sq_nonneg (X.t D j ω - X.V0 j ω + (X.t X.B0 j ω - X.V0 j ω))]
    refine (X.E_mono fun ω _ => this ω).trans ?_
    rw [X.E_add, X.E_mul, X.E_mul]
    have := t0_sub (X := X) j; gcongr
  have e4 : X.E (fun ω => M ω ^ 2) ≤ 2 * (cT r * X.τ) + 2 * (c7 r * X.τ) := by
    have : ∀ ω, M ω ^ 2 ≤ 2 * (X.t X.B0 j ω - X.V0 j ω) ^ 2 + 2 * X.md Q (X.T D j 0 ω) (X.T X.B0 j 0 ω) ω ^ 2 := fun ω => by
      simp only [hM]; rw [← sq_abs (X.t X.B0 j ω - X.V0 j ω)]
      nlinarith [sq_nonneg (|X.t X.B0 j ω - X.V0 j ω| - X.md Q (X.T D j 0 ω) (X.T X.B0 j 0 ω) ω)]
    refine (X.E_mono fun ω _ => this ω).trans ?_
    rw [X.E_add, X.E_mul, X.E_mul]
    have b1 := t0_sub (X := X) j
    have b2 : X.E (fun ω => X.md Q (X.T D j 0 ω) (X.T X.B0 j 0 ω) ω ^ 2) ≤ c7 r * X.τ := md_sq hQ c3_nonneg (cub_T h j) (cub_T test0 j)
    gcongr
  unfold cL; linarith

end World
end Packets
