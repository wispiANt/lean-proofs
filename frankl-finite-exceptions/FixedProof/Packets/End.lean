module

public import FixedProof.Packets.Cut

@[expose] public section

/-!
# The end of the chain, step (6)

The composition of the cutoffs of `r - 1` rows stays below the backward cutoff of the last row. In second moments:
`endpoint`.
-/

open Finset LastTools
open scoped Fin.NatCast Fin.CommRing

namespace Packets

lemma sum_rows {r : ℕ} [NeZero r] {M : Type*} [AddCommGroup M] (c : Fin r) (f : Fin r → M) :
    ∑ n ∈ range (r - 1), f (c + (n : Fin r)) = ∑ j ∈ univ.erase (c - 1), f j := by
  have h1 : ∑ j, f j = ∑ n ∈ range r, f (c + (n : Fin r)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft c) f, ← Fin.sum_univ_eq_sum_range (fun n => f (c + (n : Fin r)))]
    exact sum_congr rfl fun j _ => by simp
  have hr : r = r - 1 + 1 := by have := Nat.pos_of_ne_zero (NeZero.ne r); omega
  have h2 : ∑ n ∈ range r, f (c + (n : Fin r)) = ∑ n ∈ range (r - 1), f (c + (n : Fin r)) + f (c + ((r - 1 : ℕ) : Fin r)) := by
    rw [← sum_range_succ (fun n => f (c + (n : Fin r))), ← hr]
  have h3 : c + ((r - 1 : ℕ) : Fin r) = c - 1 := by
    have : c + ((r - 1 : ℕ) : Fin r) + 1 = c := by rw [off_succ, ← hr]; simp
    exact eq_sub_of_add_eq this
  rw [h3] at h2
  have h4 := add_sum_erase univ f (mem_univ (c - 1))
  rw [h1, h2, add_comm] at h4
  exact (add_right_cancel h4).symm

namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ} {D : Fin r → Finset (X.ι → Fin r)}

lemma sum_V0 (ω : X.Ω) : ∑ j, X.V0 j ω = 0 := by
  simp only [V0_eq]; rw [sum_comm]
  refine sum_eq_zero fun p _ => ?_
  rw [Equiv.sum_comp (ω p).1 (X.v p)]; exact X.v0 p

/-- constant of the cubic moments -/
noncomputable def c3 (r : ℕ) : ℝ := 1 + 400 * cH r

lemma cub_H (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {k : ℕ} (hk : k < r) : X.E (fun ω => X.cub (X.H D c k ω)) ≤ c3 r := by
  have h1 := cH_ge (r := r)
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp only [H_zero, X.E_const]; unfold cub c3; simp; linarith
  · refine mom3 (H_abs c k) (by linarith) fun s hs => H_tail h c h0 hk.le (hs.trans ?_)
    exact_mod_cast (Nat.mul_le_mul_right _ (by omega : k ≤ r - 1)).trans X.B_N

lemma cub_J {D : Finset (X.ι → Fin r)} (h : X.Test ϑ D) (j : Fin r) : X.E (fun ω => X.cub (X.J D j ω)) ≤ c3 r := by
  have h1 := cH_ge (r := r)
  have hBN := M_le (X := X) (k := 0) (by have := X.hr; omega)
  have hBL := X.B_ge
  have e : ∀ ω, X.cub (X.J D j ω) = X.cub (-X.J D j ω) := fun ω => by unfold cub; push_cast; rw [abs_neg]
  simp only [e]
  refine mom3 (M := X.B) (fun ω => ?_) (by linarith) fun s hs => ?_
  · have g1 := cnt_ge (B := X.B) (L := X.L) (ψ := fun u => X.Y j (-u) 0 ω ∈ D)
    have g2 := cnt_le (B := X.B) (L := X.L) (ψ := fun u => X.Y j (-u) 0 ω ∈ D)
    unfold J; rw [neg_neg, abs_le]; omega
  · have hw := w_pos (X.η * s)
    have hψ : ∀ ω, X.Good ω → ∀ u u', u ≤ u' → X.Y j (-u') 0 ω ∈ D → X.Y j (-u) 0 ω ∈ D :=
      fun ω hω _ _ hu => h.mono _ _ fun p => rd_left X.η_pos X.r2 (hω p) j (by omega) 0
    have key : ∀ ω, X.Good ω → (ind (s ≤ -X.J D j ω) - ind (s ≤ 0)) ^ 2 ≤ X.bet D s (X.Y j (-s) 0 ω) ^ 2 := by
      intro ω hω
      have g1 := cnt_ge (B := X.B) (L := X.L) (ψ := fun u => X.Y j (-u) 0 ω ∈ D)
      have g2 := cnt_le (B := X.B) (L := X.L) (ψ := fun u => X.Y j (-u) 0 ω ∈ D)
      by_cases c1 : -(X.B : ℤ) < s ∧ s ≤ X.L
      · have := cnt_iff (B := X.B) (L := X.L) (hψ ω hω) c1.1 c1.2
        unfold bet J; rw [neg_neg, ind_congr this]
      · have : (s ≤ -X.J D j ω) ↔ s ≤ 0 := by unfold J; rw [neg_neg]; omega
        rw [ind_congr this, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    refine (X.E_mono key).trans ?_
    have := h.tail j (x := -s) (y := 0) (by rw [abs_neg]; omega) (by simp)
    simp only [zero_sub, neg_neg, Int.cast_zero, Int.cast_neg] at this
    refine this.trans ?_
    have h2 : cW ≤ cH r := by
      have hr := X.r3
      have : (1 : ℝ) ≤ (4 * r ^ 2) ^ 8 := one_le_pow₀ (by nlinarith)
      have h3 := cW_pos
      have h4 : cW ≤ r * cW + 1 := by nlinarith
      unfold cH; exact h4.trans (le_mul_of_one_le_left (by positivity) this)
    gcongr

lemma room {k : ℕ} (hk : k + 1 < r) : ((k * X.B : ℕ) : ℤ) + X.B + 1 ≤ X.N := by
  have h1 := M_le (X := X) hk
  have h2 : (r - 1) * X.B + 1 ≤ X.N := by
    have hr := X.hr; have hL := X.L_pos
    have key : ∀ b : ℕ, b * (b * X.L) + 1 ≤ (b + 1) * (b + 1) * X.L := fun b => by nlinarith
    have := key (r - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h3 : k * X.B + X.B ≤ (r - 1) * X.B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have : k * X.B + X.B + 1 ≤ X.N := by omega
  exact_mod_cast this

/-- constants of step (6) -/
noncomputable def c7 (r : ℕ) : ℝ := 4 * √(9 * c3 r * cQ r)
noncomputable def c8 (r : ℕ) : ℝ := 4 * (r ^ 2 + r ^ 2 * c7 r + c7 r + 256 * r ^ 2 * (2 * Nat.factorial 10 * Real.exp 2))
noncomputable def c6 (r : ℕ) : ℝ := (4 * r + 8 * r ^ 2) * c5 r + 16 * c8 r

lemma c7_nonneg : 0 ≤ c7 r := by unfold c7; positivity
lemma c3_nonneg : 0 ≤ c3 r := by have := cH_ge (r := r); unfold c3; linarith

lemma step_le_c5 : cS r * cH r ≤ c5 r := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have := cS_pos (r := r); have := cH_ge (r := r); have h3 := cW_ge
  unfold c5
  calc cS r * cH r = 1 * (cS r * (1 * cH r)) := by ring
    _ ≤ 10 * r ^ 2 * (cS r * (cW * cH r)) := by gcongr; nlinarith

/-- the error of one outcome -/
noncomputable def Zf (X : World r) (D : Fin r → Finset (X.ι → Fin r)) (Q : X.Ω → ℝ) (c : Fin r) (ω : X.Ω) : ℝ :=
  r * X.η + ∑ n ∈ range (r - 1), X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω +
    X.md Q 0 (X.J (D (c - 1)) (c - 1) ω) ω + ∑ j, |X.V0 j ω| ^ 5 / X.R ^ 4

lemma md0 (Q : X.Ω → ℝ) (x y : ℤ) (ω : X.Ω) : 0 ≤ X.md Q x y ω := by unfold md; positivity

lemma v5 (j : Fin r) (ω : X.Ω) : 0 ≤ |X.V0 j ω| ^ 5 / X.R ^ 4 := by have := X.R_ge; positivity

lemma Zf_nonneg (Q : X.Ω → ℝ) (c : Fin r) (ω : X.Ω) : 0 ≤ X.Zf D Q c ω := by
  have := sum_nonneg fun n (_ : n ∈ range (r - 1)) => md0 Q (X.H D c n ω) (X.H D c (n + 1) ω) ω
  have := sum_nonneg fun j (_ : j ∈ univ) => v5 (X := X) j ω
  have := md0 Q 0 (X.J (D (c - 1)) (c - 1) ω) ω
  have := X.η_pos
  unfold Zf; positivity

lemma E_Zf (h : ∀ j, X.Test ϑ (D j)) {Q : X.Ω → ℝ} (hQ : X.IsDev Q) (c : Fin r) :
    X.E (fun ω => X.Zf D Q c ω ^ 2) ≤ c8 r * X.τ := by
  have hη := X.η_pos; have hτ := X.τ_pos; have hr := X.r3; have hr3 := X.hr
  have hc7 := c7_nonneg (r := r)
  have hR := X.R_ge
  set s := c - 1 with hs
  set JJ : X.Ω → ℤ := X.J (D s) s with hJJ
  have p : ∀ ω, X.Zf D Q c ω ^ 2 ≤ 4 * (r ^ 2 * X.η ^ 2 + r * ∑ n ∈ range (r - 1), X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω ^ 2 +
      X.md Q 0 (JJ ω) ω ^ 2 + r * ∑ j, X.V0 j ω ^ 10 * (256 * X.τ)) := by
    intro ω
    have a1 := sq_sum_le_card_mul_sum_sq (s := range (r - 1)) (f := fun n => X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω)
    have a2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => |X.V0 j ω| ^ 5 / X.R ^ 4)
    rw [card_range] at a1; rw [card_univ, Fintype.card_fin] at a2
    have a3 : ((r - 1 : ℕ) : ℝ) * ∑ n ∈ range (r - 1), X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω ^ 2 ≤
        r * ∑ n ∈ range (r - 1), X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω ^ 2 := by
      gcongr; omega
    have a4 : ∀ j, (|X.V0 j ω| ^ 5 / X.R ^ 4) ^ 2 ≤ X.V0 j ω ^ 10 * (256 * X.τ) := fun j => by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : (|X.V0 j ω| ^ 5) ^ 2 = X.V0 j ω ^ 10 := by
        rw [show (|X.V0 j ω| ^ 5) ^ 2 = (|X.V0 j ω| ^ 2) ^ 5 by ring, sq_abs]; ring
      rw [this]
      have h2 := X.R2
      change 1 ≤ 256 * (X.τ * X.R ^ 8) at h2
      have h3 : 0 ≤ X.V0 j ω ^ 10 := (by decide : Even 10).pow_nonneg _
      nlinarith
    have a5 : r * ∑ j, (|X.V0 j ω| ^ 5 / X.R ^ 4) ^ 2 ≤ r * ∑ j, X.V0 j ω ^ 10 * (256 * X.τ) := by gcongr with j; exact a4 j
    have a6 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    refine (a6 _ _ _ _).trans ?_
    rw [mul_pow]; linarith
  refine (X.E_mono fun ω _ => p ω).trans ?_
  rw [X.E_mul, X.E_add, X.E_add, X.E_add, X.E_const, X.E_mul, X.E_mul, X.E_sum, X.E_sum]
  have b1 : ∑ n ∈ range (r - 1), X.E (fun ω => X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω ^ 2) ≤ r * (c7 r * X.τ) := by
    refine (sum_le_sum fun n hn => md_sq hQ c3_nonneg (cub_H h c (by rw [mem_range] at hn; omega))
      (cub_H h c (by rw [mem_range] at hn; omega))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    change ((r - 1 : ℕ) : ℝ) * (c7 r * X.τ) ≤ _
    gcongr; omega
  have b2 : X.E (fun ω => X.md Q 0 (JJ ω) ω ^ 2) ≤ c7 r * X.τ :=
    md_sq hQ (x := fun _ => 0) c3_nonneg (by simp only [X.E_const]; unfold cub c3; have := cH_ge (r := r); simp; linarith) (cub_J (h s) s)
  have b3 : ∑ j, X.E (fun ω => X.V0 j ω ^ 10 * (256 * X.τ)) ≤ r * (256 * X.τ * (2 * Nat.factorial 10 * Real.exp 2)) := by
    refine (sum_le_sum fun j _ => ?_).trans (b := ∑ _j : Fin r, 256 * X.τ * (2 * Nat.factorial 10 * Real.exp 2)) ?_
    · have := mom10 (X := X) j
      simp only [mul_comm _ (256 * X.τ)]; rw [X.E_mul]; gcongr
    · simp
  have b4 : X.η ^ 2 ≤ X.τ := by have := X.η_le_one; have h1 : X.η ≤ X.τ := X.ητ; nlinarith
  calc _ ≤ 4 * (r ^ 2 * X.τ + r * (r * (c7 r * X.τ)) + c7 r * X.τ + r * (r * (256 * X.τ * (2 * Nat.factorial 10 * Real.exp 2)))) := by
        gcongr
    _ = _ := by unfold c8; ring
lemma dD (h : ∀ j, X.Test ϑ (D j)) {Q : X.Ω → ℝ} (hQ : X.IsDev Q) (c : Fin r) {ω : X.Ω} (hω : X.Good ω) :
    |X.η * X.H D c (r - 1) ω + X.V0 (c - 1) ω| ≤ r * ϑ + X.Zf D Q c ω := by
  have hη := X.η_pos; have hr3 := X.hr; have hϑ := (h 0).h0
  set s := c - 1 with hs
  have V_sum : ∀ ω, X.V0 s ω = -∑ n ∈ range (r - 1), X.V0 (c + (n : Fin r)) ω := fun ω => by
    have := sum_V0 (X := X) ω
    rw [← add_sum_erase univ (fun j => X.V0 j ω) (mem_univ s), ← sum_rows c (fun j => X.V0 j ω)] at this
    linarith
  have e : ∀ k, X.η * (X.H D c k ω : ℝ) = ∑ n ∈ range k, X.η * X.T (D (c + (n : Fin r))) (c + (n : Fin r)) (X.H D c n ω) ω := by
    intro k
    induction k with
    | zero => simp [H_zero]
    | succ k ih => rw [sum_range_succ, ← ih, H_succ]; push_cast; ring
  rw [V_sum, e (r - 1), ← sub_eq_add_neg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have a : ∀ n ∈ range (r - 1), |X.η * X.T (D (c + (n : Fin r))) (c + (n : Fin r)) (X.H D c n ω) ω - X.V0 (c + (n : Fin r)) ω| ≤
      ϑ + X.η + X.md Q (X.H D c n ω) (X.H D c (n + 1) ω) ω + |X.V0 (c + (n : Fin r)) ω| ^ 5 / X.R ^ 4 := fun n hn => by
    rw [mem_range] at hn
    refine T_dev (h _) hQ _ hω ?_
    have h1 := H_abs (D := D) c n ω; have h2 := room (X := X) (k := n) (by omega)
    linarith
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have a1 : ((r - 1 : ℕ) : ℝ) * (ϑ + X.η) ≤ r * (ϑ + X.η) := by gcongr; omega
  have a2 : ∑ n ∈ range (r - 1), |X.V0 (c + (n : Fin r)) ω| ^ 5 / X.R ^ 4 ≤ ∑ j, |X.V0 j ω| ^ 5 / X.R ^ 4 := by
    rw [sum_rows c fun j => |X.V0 j ω| ^ 5 / X.R ^ 4]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => v5 j ω
  have a3 := md0 Q 0 (X.J (D s) s ω) ω
  unfold Zf; linarith

lemma dK (h : ∀ j, X.Test ϑ (D j)) {Q : X.Ω → ℝ} (hQ : X.IsDev Q) (c : Fin r) {ω : X.Ω} (hω : X.Good ω) :
    |X.η * X.J (D (c - 1)) (c - 1) ω + X.V0 (c - 1) ω| ≤ r * ϑ + X.Zf D Q c ω := by
  have hη := X.η_pos; have hr := X.r3; have hϑ := (h 0).h0
  set s := c - 1 with hs
  have a := J_dev (h s) hQ s hω
  have a1 : |X.V0 s ω| ^ 5 / X.R ^ 4 ≤ ∑ j, |X.V0 j ω| ^ 5 / X.R ^ 4 :=
    single_le_sum (f := fun j => |X.V0 j ω| ^ 5 / X.R ^ 4) (fun j _ => v5 j ω) (mem_univ s)
  have a2 := sum_nonneg fun n (_ : n ∈ range (r - 1)) => md0 Q (X.H D c n ω) (X.H D c (n + 1) ω) ω
  have a3 : ϑ + X.η ≤ r * ϑ + r * X.η := by nlinarith
  unfold Zf; linarith

/-- **Step (6).** `*` is the row `c - 1`. -/
theorem endpoint (h : ∀ j, X.Test ϑ (D j)) (hf : X.Forbidden D) (c : Fin r) :
    X.E (fun ω => (∑ j ∈ univ.erase (c - 1), X.t (D j) j ω + X.V0 (c - 1) ω) ^ 2) ≤
      X.E (fun ω => (X.t (D (c - 1)) (c - 1) ω - X.V0 (c - 1) ω) ^ 2) + 4 * r * ϑ * (-∑ j, X.E (X.t (D j) j)) + c6 r * X.τ := by
  have hη := X.η_pos; have hτ := X.τ_pos; have hr := X.r3; have hr3 := X.hr
  have hϑ := (h 0).h0; have hϑ1 := (h 0).h1
  have hc5 := c5_pos (r := r); have hc7 := c7_nonneg (r := r)
  obtain ⟨Q, hQ⟩ := X.dev
  replace hQ : X.IsDev Q := hQ
  set s := c - 1 with hs
  set HH : X.Ω → ℤ := X.H D c (r - 1) with hHH
  set JJ : X.Ω → ℤ := X.J (D s) s with hJJ
  set Z : X.Ω → ℝ := X.Zf D Q c with hZ
  have Z0 : ∀ ω, 0 ≤ Z ω := Zf_nonneg Q c
  have EZ : X.E (fun ω => Z ω ^ 2) ≤ c8 r * X.τ := E_Zf h hQ c
  have le : ∀ ω, X.Good ω → HH ω ≤ JJ ω := fun ω hω =>
    pos_le_back (Test.phi h hω) rfl X.r2 c (hf.phi ω)
  have sumt : ∀ ω, ∑ n ∈ range (r - 1), X.t (D (rw' c n)) (rw' c n) ω = ∑ j ∈ univ.erase s, X.t (D j) j ω :=
    fun ω => sum_rows c fun j => X.t (D j) j ω
  have pt : ∀ ω, X.Good ω → (X.η * HH ω + X.V0 s ω) ^ 2 ≤
      (X.η * JJ ω + X.V0 s ω) ^ 2 + 4 * r * ϑ * (X.η * JJ ω - X.η * HH ω) + 16 * Z ω ^ 2 := by
    intro ω hω
    have a1 := abs_le.1 (dD h hQ c hω); have a2 := abs_le.1 (dK h hQ c hω); have a3 := Z0 ω
    have a4 : X.η * (HH ω : ℝ) ≤ X.η * JJ ω := by gcongr; exact_mod_cast le ω hω
    set A := X.η * HH ω + X.V0 s ω
    set B' := X.η * JJ ω + X.V0 s ω
    have a5 : X.η * JJ ω - X.η * HH ω = B' - A := by simp only [A, B']; ring
    have a6 : 0 ≤ B' - A := by linarith
    rw [a5]
    have a7 : 0 ≤ (r : ℝ) * ϑ := by positivity
    rcases le_total (Z ω) (r * ϑ) with hc | hc
    · have := mul_nonneg a6 (by linarith : 0 ≤ 4 * (r * ϑ) + (A + B'))
      have := sq_nonneg (Z ω); linarith
    · have := mul_nonneg a6 a7
      have := mul_nonneg a6 (by linarith : 0 ≤ 4 * Z ω + (A + B'))
      have := mul_nonneg a3 (by linarith : 0 ≤ 4 * Z ω - (B' - A)); linarith
  have E1 := X.E_mono pt
  rw [X.E_add, X.E_add, X.E_mul, X.E_mul] at E1
  -- the moments of step (5)
  have hW : X.V0 s = 1 ∨ ∃ m, X.V0 s = X.V0 m := Or.inr ⟨s, rfl⟩
  have s1 := abs_le.1 (sq_H h c (k := r - 1) (by omega))
  have s2 := abs_le.1 (mean_H h c hW (k := r - 1) (by omega))
  have s3 := abs_le.1 (mean_H h c (W := 1) (Or.inl rfl) (k := r - 1) (by omega))
  have s4 := (h s).J_sq s
  have s5 := abs_le.1 ((h s).J_mean s hW)
  have s6 := abs_le.1 ((h s).J_mean s (W := 1) (Or.inl rfl))
  simp only [Pi.one_apply, one_mul] at s3 s6
  have eA : X.E (fun ω => (X.η * HH ω + X.V0 s ω) ^ 2) = X.η ^ 2 * X.E (fun ω => (HH ω : ℝ) ^ 2) +
      2 * (X.η * X.E fun ω => X.V0 s ω * HH ω) + X.E fun ω => X.V0 s ω ^ 2 := by
    simp only [← X.E_mul, ← X.E_add]; congr 1; funext ω; ring
  have eB : X.E (fun ω => (X.η * JJ ω + X.V0 s ω) ^ 2) = X.η ^ 2 * X.E (fun ω => (JJ ω : ℝ) ^ 2) +
      2 * (X.η * X.E fun ω => X.V0 s ω * JJ ω) + X.E fun ω => X.V0 s ω ^ 2 := by
    simp only [← X.E_mul, ← X.E_add]; congr 1; funext ω; ring
  have eC : X.E (fun ω => (∑ j ∈ univ.erase s, X.t (D j) j ω + X.V0 s ω) ^ 2) =
      X.E (fun ω => (∑ n ∈ range (r - 1), X.t (D (rw' c n)) (rw' c n) ω) ^ 2) +
      2 * (∑ n ∈ range (r - 1), X.E fun ω => X.V0 s ω * X.t (D (rw' c n)) (rw' c n) ω) + X.E fun ω => X.V0 s ω ^ 2 := by
    simp only [← X.E_sum, ← X.E_mul, ← X.E_add]; congr 1; funext ω
    rw [← mul_sum, sumt]; ring
  have eD : X.E (fun ω => (X.t (D s) s ω - X.V0 s ω) ^ 2) = X.η ^ 2 * X.E (fun ω => (X.T (D s) s 0 ω : ℝ) ^ 2) -
      2 * (X.E fun ω => X.V0 s ω * X.t (D s) s ω) + X.E fun ω => X.V0 s ω ^ 2 := by
    simp only [← X.E_mul, ← X.E_sub, ← X.E_add]; congr 1; funext ω; unfold t; ring
  have eF : ∑ j, X.E (X.t (D j) j) = X.E (X.t (D s) s) + ∑ n ∈ range (r - 1), X.E fun ω => X.t (D (rw' c n)) (rw' c n) ω := by
    rw [← add_sum_erase univ _ (mem_univ s), ← sum_rows c fun j => X.E (X.t (D j) j)]
  have eG : X.E (fun ω => X.η * (JJ ω : ℝ) - X.η * HH ω) = X.η * X.E (fun ω => (JJ ω : ℝ)) - X.η * X.E fun ω => (HH ω : ℝ) := by
    rw [X.E_sub, X.E_mul, X.E_mul]
  have hb : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
  have u1 : ((r - 1 : ℕ) : ℝ) * (2 * c5 r * X.τ) ≤ r * (2 * c5 r * X.τ) := by gcongr
  have u2 : ((r - 1 : ℕ) : ℝ) * (cS r * cH r * X.τ) ≤ (r - 1) * (c5 r * X.τ) := by
    have h1 := step_le_c5 (r := r)
    rw [Nat.cast_sub (by omega)]; push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hτ.le) (by linarith)
  have u3 : X.E (fun ω => X.η * (JJ ω : ℝ) - X.η * HH ω) ≤ -∑ j, X.E (X.t (D j) j) + r * (c5 r * X.τ) := by
    rw [eG, eF]; linarith [s3.1, s6.2]
  have u4 : 4 * r * ϑ * X.E (fun ω => X.η * (JJ ω : ℝ) - X.η * HH ω) ≤
      4 * r * ϑ * (-∑ j, X.E (X.t (D j) j)) + 4 * r * 1 * (r * (c5 r * X.τ)) := by
    refine (mul_le_mul_of_nonneg_left u3 (by positivity)).trans ?_
    rw [mul_add]; gcongr
  rw [eC, eD]
  rw [eA, eB, s4] at E1
  have fin : c6 r * X.τ = 4 * r * (c5 r * X.τ) + 8 * r ^ 2 * (c5 r * X.τ) + 16 * (c8 r * X.τ) := by unfold c6; ring
  have pc : 0 ≤ c5 r * X.τ := by positivity
  rw [fin]
  have v1 : 2 * c5 r * X.τ = 2 * (c5 r * X.τ) := by ring
  rw [v1] at u1 s1
  have pc2 : 0 ≤ (r : ℝ) ^ 2 * (c5 r * X.τ) := by positivity
  linarith [s1.1, s1.2, s2.1, s2.2, s5.1, s5.2]

end World
end Packets
