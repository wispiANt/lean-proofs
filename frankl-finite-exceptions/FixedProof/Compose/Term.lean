module

public import FixedProof.Compose.Core

@[expose] public section

/-! One step of a list on one side: the effect of one new label, with a smooth weight of all the scores. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N M : ℕ} {ι : Type*} [Fintype ι]

/-- the L⁴ norm -/
noncomputable def n4 (f : Equiv.Perm (Fin N) → ℝ) : ℝ := √√(avg N 0 fun π => f π ^ 4)

theorem sqrt_mul4 (f g : Equiv.Perm (Fin N) → ℝ) : √(avg N 0 fun π => (f π * g π) ^ 2) ≤ n4 f * n4 g := by
  unfold n4
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have := avg_mul_le_sqrt (n := N) (m := 0) (fun π => f π ^ 2) fun π => g π ^ 2
  simpa only [mul_pow, ← pow_mul] using this

theorem n4_nonneg (f : Equiv.Perm (Fin N) → ℝ) : 0 ≤ n4 f := Real.sqrt_nonneg _

theorem n4_le {f : Equiv.Perm (Fin N) → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : (avg N 0 fun π => f π ^ 4) ≤ s ^ 4) : n4 f ≤ s := by
  unfold n4
  rw [Real.sqrt_le_left hs, Real.sqrt_le_left (by positivity)]
  exact h.trans_eq (by ring)

theorem n2_le_n4 (f : Equiv.Perm (Fin N) → ℝ) : √(avg N 0 fun π => f π ^ 2) ≤ n4 f := by
  refine Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le ((avg_sq_le _).trans_eq ?_))
  congr 1; funext π; ring

/-- the scores of any set have fourth moment at most `s⁴` -/
def Mom (d : Fin N → ℝ) (s : ℝ) : Prop := ∀ Z : Finset (Fin N), (avg N 0 fun π => sc d (π • Z) ^ 4) ≤ s ^ 4

variable {d : Fin N → ℝ} {s a : ℝ}

theorem hold (hs : 0 ≤ s) (hm : Mom d s) (f : Equiv.Perm (Fin N) → ℝ) {k1 k2 : ℝ} (h1 : 0 ≤ k1) (h2 : 0 ≤ k2) (Z : Finset (Fin N)) :
    √(avg N 0 fun π => (f π * (k1 + k2 * |sc d (π • Z)|)) ^ 2) ≤ 2 * (k1 + k2 * s) * n4 f := by
  refine (sqrt_mul4 _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (n4_le (by positivity) ?_) (n4_nonneg _)
  calc _ ≤ avg N 0 fun π => 8 * k1 ^ 4 + 8 * k2 ^ 4 * sc d (π • Z) ^ 4 := avg_mono fun π _ => by
        have e : sc d (π • Z) ^ 4 = |sc d (π • Z)| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
        rw [e]
        set y := |sc d (π • Z)|
        have := add_pow_le h1 (mul_nonneg h2 (abs_nonneg (sc d (π • Z)))) 4
        norm_num at this; rw [mul_pow] at this; linarith
    _ = 8 * k1 ^ 4 + 8 * k2 ^ 4 * avg N 0 fun π => sc d (π • Z) ^ 4 := by rw [avg_add, avg_const, avg_mul]
    _ ≤ 8 * k1 ^ 4 + 8 * k2 ^ 4 * s ^ 4 := by gcongr; exact hm Z
    _ ≤ (2 * (k1 + k2 * s)) ^ 4 := by
        have : 0 ≤ k2 * s := mul_nonneg h2 hs
        have e : 8 * k1 ^ 4 + 8 * k2 ^ 4 * s ^ 4 = 8 * (k1 ^ 4 + (k2 * s) ^ 4) := by ring
        have := pow_add_pow_le h1 this (n := 4) (by norm_num)
        rw [e, mul_pow]
        nlinarith [pow_nonneg (add_nonneg h1 (mul_nonneg h2 hs)) 4]

variable {κ : Fin N → ι → ℝ} {H : (ι → ℝ) → ℝ} {C : ℝ} {P R : Finset (Fin N)} {φ ψ : Finset (Fin N) → ℝ} {p : ℝ}

theorem swap_smul {q w : Fin N} (h : q ∈ P ↔ w ∈ P) (π : Equiv.Perm (Fin N)) : (π * Equiv.swap q w) • P = π • P := by
  rw [mul_smul]; congr 1
  ext z
  rw [mem_smul_iff, Equiv.swap_inv]
  by_cases h1 : z = q
  · subst h1; rw [Equiv.swap_apply_left, h]
  · by_cases h2 : z = w
    · subst h2; rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- one label with a class of positions of the same kind, as a factor -/
theorem lin (hs : 0 ≤ s) (hm : Mom d s) (ha : ∀ z, |d z| ≤ a) (hN : 0 < N) (hp : 0 < p) (hH : Bw 2 H C) {Xf : Equiv.Perm (Fin N) → ι → ℝ} {q : Fin N} {Z : Finset (Fin N)}
    (hZ : p * N ≤ Z.card) (hP : ∀ w ∈ Z, (q ∈ P ↔ w ∈ P)) (hR : ∀ w ∈ Z, (q ∈ R ↔ w ∈ R))
    (hX : ∀ w ∈ Z, ∀ π : Equiv.Perm (Fin N), ‖Xf (π * Equiv.swap q w) - Xf π‖ ≤ 8 * a) :
    |avg N 0 fun π => φ (π • P) * ψ (π • R) * (H (Xf π) * d (π q))| ≤
      C * (2 * (8 * a ^ 2 + 1 / (p * N) * s)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R)) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < Z.card := lt_of_lt_of_le (by positivity) hZ
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha q)
  have C0 := hH.C0
  have h1 := swap_avg (N := N) (Θ := fun π => φ (π • P) * ψ (π • R)) (X := Xf) (f := H) (d := d) (q := q) (Z := Z) (card_pos.mp (by exact_mod_cast hc))
    (fun w hw π => by simp only [swap_smul (hP w hw), swap_smul (hR w hw)]) (G := C) (L := C) hH.le (fun x y => hH.lip x y) C0 hX ha
  refine h1.trans ?_
  have h2 := avg_mul_le_sqrt (n := N) (m := 0) (fun π => |φ (π • P)|) fun π => C * (|ψ (π • R)| * (8 * a ^ 2 + 1 / (p * N) * |sc d (π • Z)|))
  have h3 := hold hs hm (fun π : Equiv.Perm (Fin N) => |ψ (π • R)|) (k1 := 8 * a ^ 2) (k2 := 1 / (p * N)) (by positivity) (by positivity) Z
  have h4 : (n4 fun π : Equiv.Perm (Fin N) => |ψ (π • R)|) = n4 fun π : Equiv.Perm (Fin N) => ψ (π • R) := by
    unfold n4; congr 3; funext π; rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h4] at h3
  have h5 : √(avg N 0 fun π => (C * (|ψ (π • R)| * (8 * a ^ 2 + 1 / (p * N) * |sc d (π • Z)|))) ^ 2) =
      C * √(avg N 0 fun π => (|ψ (π • R)| * (8 * a ^ 2 + 1 / (p * N) * |sc d (π • Z)|)) ^ 2) := by
    simp only [mul_pow C]
    rw [avg_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq C0]
  rw [h5] at h2
  simp only [sq_abs] at h2
  refine (avg_mono fun π _ => ?_).trans (h2.trans ?_)
  · have g1 : C / Z.card ≤ C * (1 / (p * N)) := by rw [mul_one_div]; exact div_le_div_of_nonneg_left C0 (by positivity) hZ
    have g2 := mul_le_mul_of_nonneg_right g1 (abs_nonneg (sc d (π • Z)))
    have g3 : C / Z.card * |sc d (π • Z)| + C * (8 * a) * a ≤ C * (8 * a ^ 2 + 1 / (p * N) * |sc d (π • Z)|) := by
      calc _ ≤ C * (1 / (p * N)) * |sc d (π • Z)| + C * (8 * a) * a := by linarith
        _ = _ := by ring
    calc _ = |φ (π • P)| * |ψ (π • R)| * (C / Z.card * |sc d (π • Z)| + C * (8 * a) * a) := by rw [abs_mul]
      _ ≤ |φ (π • P)| * |ψ (π • R)| * (C * (8 * a ^ 2 + 1 / (p * N) * |sc d (π • Z)|)) := mul_le_mul_of_nonneg_left g3 (by positivity)
      _ = _ := by ring
  · calc _ ≤ √(avg N 0 fun π => φ (π • P) ^ 2) * (C * (2 * (8 * a ^ 2 + 1 / (p * N) * s) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R))) := by
          gcongr
      _ = _ := by ring

/-- the same with the derivative of a weight in a direction of norm at most three -/
theorem dlin (hs : 0 ≤ s) (hm : Mom d s) (ha : ∀ z, |d z| ≤ a) (hN : 0 < N) (hp : 0 < p) (hH : Bw 3 H C) {Xf : Equiv.Perm (Fin N) → ι → ℝ} {q : Fin N} {Z : Finset (Fin N)}
    (hZ : p * N ≤ Z.card) (hP : ∀ w ∈ Z, (q ∈ P ↔ w ∈ P)) (hR : ∀ w ∈ Z, (q ∈ R ↔ w ∈ R))
    (hX : ∀ w ∈ Z, ∀ π : Equiv.Perm (Fin N), ‖Xf (π * Equiv.swap q w) - Xf π‖ ≤ 8 * a) {ν : ι → ℝ} (hν : ‖ν‖ ≤ 3) :
    |avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (Xf π) (d (π q) • ν))| ≤
      3 * (C * (2 * (8 * a ^ 2 + 1 / (p * N) * s)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R))) := by
  have := lin (φ := φ) (ψ := ψ) hs hm ha hN hp (hH.2.2 ((3 : ℝ)⁻¹ • ν) (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)) hZ hP hR hX
  rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 3 by norm_num)] at this
  refine le_trans (le_of_eq ?_) this
  rw [← abs_of_pos (show (0 : ℝ) < 3 by norm_num), ← abs_mul, ← avg_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  congr 1; congr 1; funext π
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

end Last.Comp
