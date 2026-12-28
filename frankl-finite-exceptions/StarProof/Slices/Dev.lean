module

public import StarProof.Slices.Tools
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Finset
namespace Slices
open StarProofLastStretch
variable {V U P : Finset ℕ} {F : Finset ℕ → ℝ} {a b c n : ℕ}

/-! ### indicators (copied from earlier work on this problem, `Stars.Color`) -/
open Classical in
/-- indicator -/
noncomputable def ind (A : Prop) : ℝ := if A then 1 else 0

theorem ind_nonneg (A : Prop) : 0 ≤ ind A := by unfold ind; split_ifs <;> norm_num
theorem ind_le (A : Prop) : ind A ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_of {A : Prop} (h : A) : ind A = 1 := by unfold ind; rw [ite_eq_left h]
theorem ind_not {A : Prop} (h : ¬ A) : ind A = 0 := by unfold ind; rw [ite_eq_right h]
theorem of_ind {A : Prop} (h : 0 < ind A) : A := by
  by_contra hn; rw [ind_not hn] at h; exact lt_irrefl _ h

/-- some set gives a positive value -/
theorem exists_pos {f : Finset ℕ → ℝ} (h : 0 < avg V a f) : ∃ A ⊆ V, A.card = a ∧ 0 < f A := by
  by_contra hn
  push Not at hn
  have h1 : avg V a f ≤ avg V a (fun _ => 0) := avg_mono hn
  have h2 : avg V a (fun _ => (0:ℝ)) = 0 := by unfold avg; simp
  linarith

/-- Chebyshev -/
theorem cheb {X : Finset ℕ → ℝ} {m t s : ℝ} (ht : 0 < t) {A : Finset ℕ → Prop}
    (hA : ∀ B ⊆ V, B.card = b → A B → t ≤ |X B - m|)
    (h : avg V b (fun B => (X B - m) ^ 2) ≤ s) : avg V b (fun B => ind (A B)) ≤ s / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← avg_mul_right]
  refine (avg_mono fun B hB hc => ?_).trans h
  by_cases h1 : A B
  · rw [ind_of h1, one_mul, ← sq_abs (X B - m)]
    exact pow_le_pow_left₀ ht.le (hA B hB hc h1) 2
  · rw [ind_not h1, zero_mul]; exact sq_nonneg _

/-- conditioning on an event raises a mean by at most a multiple of the standard deviation -/
theorem cov (h : a ≤ V.card) {S X : Finset ℕ → ℝ} (hS : ∀ P, 0 ≤ S P) (hS1 : ∀ P, S P ≤ 1)
    (hX : avg V a X = 0) :
    avg V a (fun P => S P * X P) ^ 2 ≤ (avg V a S - avg V a S ^ 2) * avg V a (fun P => X P ^ 2) := by
  have e : avg V a (fun P => S P * X P) = avg V a (fun P => (S P - avg V a S) * X P) := by
    rw [avg_congr (f := fun P => (S P - avg V a S) * X P) (g := fun P => S P * X P - avg V a S * X P)
      (fun _ _ _ => by ring), avg_sub, avg_mul_left]
    rw [hX]; ring
  rw [e]
  refine avg_mul_sq.trans (mul_le_mul_of_nonneg_right ?_ (avg_nonneg fun _ _ _ => sq_nonneg _))
  rw [avg_var h rfl]
  linarith [avg_sq_le (V := V) (a := a) ⟨hS, hS1⟩]

/-! ### exponential tails -/
theorem exp_chord {θ y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp (θ * y) ≤ 1 + (Real.exp θ - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ θ) (by linarith : 0 ≤ 1 - y) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm θ y]; linarith

/-- exponential moment of a mean over a random ground set, by `n` disjoint blocks -/
theorem moment (bounds : UnitBounds F) (hinc : Inc V F) (hc : c ≤ V.card)
    (hn : n * a ≤ c) (ha : a ≤ V.card) {θ : ℝ} (hθ : 0 ≤ θ) :
    avg V c (fun C => Real.exp (θ * n * avg C a F)) ≤ (1 + (Real.exp θ - 1) * avg V a F) ^ n := by
  have h := exp_moment (V := V) (c := c) (d := a) (l := List.replicate n ()) (φ := fun _ A => θ * F A) hc
    (by simpa using hn) (fun _ _ A hA x hx y hy hyA hxy =>
      mul_le_mul_of_nonneg_left (hinc A hA x hx y hy hyA hxy) hθ)
  simp only [List.map_replicate, List.sum_replicate, List.prod_replicate, nsmul_eq_mul, avg_mul_left] at h
  rw [avg_congr (g := fun C => Real.exp (n * (θ * avg C a F))) fun _ _ _ => by congr 1; ring]
  refine h.trans (pow_le_pow_left₀ (avg_nonneg fun _ _ _ => (Real.exp_pos _).le) ?_ n)
  have h2 : avg V a (fun A => 1 + (Real.exp θ - 1) * F A) = 1 + (Real.exp θ - 1) * avg V a F := by
    rw [avg_add, avg_const ha, avg_mul_left]
  rw [← h2]
  exact avg_mono fun A _ _ => exp_chord (bounds.lo A) (bounds.hi A)

/-- the mean missing degree of the last point does not increase when the last point is deleted -/
theorem ld_step (ha : 1 ≤ a) (hV : a + 1 ≤ V.card) (hF : Inc V F) : ld (V.erase (top V)) a F ≤ ld V a F := by
  have h := two (V := V) (by omega)
  set v := top V
  set w := top (V.erase v) with hw
  have hc1 := card_erase_add_one h.v_mem
  have hc2 := card_erase_add_one h.w_mem
  have hwV := mem_of_mem_erase h.w_mem
  have hle : ∀ A ⊆ (V.erase v).erase w, F (insert w A) ≤ F (insert v A) := by
    intro A hA
    have hwA : w ∉ A := fun e => (mem_erase.mp (hA e)).1 rfl
    have hvA : v ∉ A := fun e => (mem_erase.mp (mem_of_mem_erase (hA e))).1 rfl
    have := hF (insert w A) (insert_subset hwV (hA.trans ((erase_subset _ _).trans (erase_subset _ _))))
      w (mem_insert_self _ _) v h.v_mem (by rw [mem_insert]; exact fun e => e.elim h.wv.ne' hvA) h.wv
    rwa [erase_insert hwA] at this
  change avg ((V.erase v).erase w) (a-1) (fun A => F (insert w A)) ≤ avg (V.erase v) (a-1) (fun A => F (insert v A))
  rcases hu : a - 1 with _ | b
  · simpa [avg_zero] using hle ∅ (empty_subset _)
  · rw [avg_split h.w_mem (by omega)]
    have h5 : avg ((V.erase v).erase w) (b+1) (fun A => F (insert w A)) ≤
        avg ((V.erase v).erase w) b (fun A => F (insert v (insert w A))) := by
      have hi := hF.ins hwV
      have hm : ∀ x ∈ (V.erase v).erase w, x < v := fun x hx =>
        (h.w_top ▸ le_top (mem_of_mem_erase hx)).trans_lt h.wv
      have := inc_last (V := (V.erase v).erase w) (m := v) (a := b) hm
        (fun e => (mem_erase.mp (mem_of_mem_erase e)).1 rfl)
        (hi.mono (insert_subset (mem_erase.mpr ⟨h.wv.ne', h.v_mem⟩)
          (by rw [erase_right_comm]; exact erase_subset _ _))) (by omega)
      refine this.trans (le_of_eq (avg_congr fun A _ _ => by rw [insert_comm]))
    have h6 := avg_mono (V := (V.erase v).erase w) (a := b+1) fun A hA _ => hle A hA
    set q := ((b:ℝ)+1) / (V.erase v).card
    have q0 : 0 ≤ q := by positivity
    have q1 : q ≤ 1 := by
      simp only [q]
      rw [div_le_one (by exact_mod_cast (by omega : 0 < (V.erase v).card))]
      exact_mod_cast (by omega : b + 1 ≤ (V.erase v).card)
    have := mul_le_mul_of_nonneg_left h5 q0
    have := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 1 - q)
    linarith

end Slices
