module

public import FixedProof.Scores.ExC

@[expose] public section

/-! # The step of `H(X_j)` at a stopping rank -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {κ e B : ℤ}
variable {g : Equiv.Perm (Fin U.card)} {g' : Equiv.Perm (Fin V.card)} {A : Finset (Fin U.card)} {A' : Finset (Fin V.card)}
variable {H : Finset α → Finset α → ℝ} {A₄ a s : ℝ}

/-- `H(X_j) - H(X_{j-1})` -/
noncomputable def dd (κ e : ℤ) (H : Finset α → Finset α → ℝ) (j : ℤ) (w : Od U) (w' : Od V) : ℝ := atR κ e j H w w' - atR κ e (j - 1) H w w'

/-- the bound for the drift that sees some labels -/
noncomputable def rfr (a s x y : ℝ) : ℝ := √(4 * a ^ 2 + 5 * (1 / x + 1 / y) * s)

/-- `E ω (H(X_j) - H(X_{j-1}))²` is almost monotone in `j`, if `0 ≤ ω ≤ 1` sees only ranks `≥ j` -/
theorem Ste.one_step (h : Ste U V κ e B H A₄ a s) (f : Fre U V κ e B g g' A A') {j : ℤ} (h1 : -B + 2 ≤ j) (h2 : j ≤ B) {ω : Od U → Od V → ℝ} (hω : Sees κ e j g g' ω)
    (ω0 : ∀ w w', 0 ≤ ω w w') (ω1 : ∀ w w', ω w w' ≤ 1) :
    E2 U V (fun w w' => ω w w' * dd κ e H j w w' ^ 2) ≤ E2 U V (fun w w' => ω w w' * dd κ e H (j - 1) w w' ^ 2) + 4 * √s * rfr a s A.card A'.card := by
  obtain ⟨x₀, y₀, vx₀, vy₀, gx₀, gy₀, hx₀, hy₀, e1, e2⟩ := step_pos f (by linarith : -B ≤ j) h2
  obtain ⟨x₁, y₁, vx₁, vy₁, gx₁, gy₁, hx₁, hy₁, e3, e4⟩ := step_pos f (by linarith : -B ≤ j - 1) (by linarith)
  have hj : |j| ≤ B ∧ |j - 1| ≤ B := ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have d0 : ∀ (w : Od U) (w' : Od V), dE H (pI U κ j) (pO V e j) x₀ y₀ w w' = dd κ e H j w w' := fun w w' => by unfold dE dd atR; rw [e1, e2]
  have d1 : ∀ (w : Od U) (w' : Od V), dE H (pI U κ (j - 1)) (pO V e (j - 1)) x₁ y₁ w w' = dd κ e H (j - 1) w w' := fun w w' => by unfold dE dd atR; rw [e3, e4]
  have nx : x₀ ≠ x₁ := fun h => by rw [h] at vx₀; linarith
  have ny : y₀ ≠ y₁ := fun h => by rw [h] at vy₀; linarith
  have x1j : x₁ ∈ pI U κ j := by rw [mem_pI]; linarith
  have y1j : y₁ ∉ pO V e j := by rw [mem_pO]; linarith
  set σ := Equiv.swap x₀ x₁
  set σ' := Equiv.swap y₀ y₁
  -- after the exchange
  have ex : ∀ (w : Od U) (w' : Od V), dd κ e H (j - 1) (σ.trans w) (σ'.trans w') =
      dd κ e H j w w' - dE H (pI U κ j) (pO V e j) x₁ y₁ w w' + dd κ e H (j - 1) w w' := by
    intro w w'
    have i1 : (pI U κ (j - 1)).image σ = (pI U κ j).erase x₁ := by
      rw [← e1, image_erase σ.injective, swap_image (iff_of_true hx₀ x1j), Equiv.swap_apply_left]
    have i2 : (pO V e (j - 1)).image σ' = insert y₁ (pO V e j) := by
      rw [← e2, image_insert, swap_image (iff_of_false hy₀ y1j), Equiv.swap_apply_left]
    have i3 : (pI U κ (j - 1 - 1)).image σ = pI U κ (j - 1 - 1) := swap_image (by rw [mem_pI, mem_pI]; constructor <;> intro <;> linarith)
    have i4 : (pO V e (j - 1 - 1)).image σ' = pO V e (j - 1 - 1) := swap_image (by rw [mem_pO, mem_pO]; constructor <;> intro <;> linarith)
    unfold dd dE atR
    rw [im_act, im_act, im_act, im_act, i1, i2, i3, i4]; ring
  have eq : E2 U V (fun w w' => ω w w' * dd κ e H (j - 1) w w' ^ 2) =
      E2 U V fun w w' => ω w w' * (dd κ e H j w w' - dE H (pI U κ j) (pO V e j) x₁ y₁ w w' + dd κ e H (j - 1) w w') ^ 2 := by
    rw [← E2_act σ σ']
    congr 1; funext w w'
    rw [ex, hω.swap (by linarith) (by linarith) (by linarith) (by linarith) gx₀ gx₁ gy₀ gy₁]
  -- the two drift terms
  set φ : Od U → Od V → ℝ := fun w w' => ω w w' * dd κ e H j w w' with hφ
  have nφ : n2 U V φ ≤ √s := by
    refine Real.sqrt_le_sqrt ((E2_mono fun w w' => ?_).trans (h.sq j hj))
    rw [hφ]; simp only [mul_pow]
    have := pow_le_one₀ (n := 2) (ω0 w w') (ω1 w w')
    have k := mul_le_mul_of_nonneg_right this (sq_nonneg (dd κ e H j w w'))
    rw [one_mul] at k; exact k
  have := f.k0; have := f.k1; have := f.e0; have := f.e1; have := f.B0
  have seesd : ∀ (z : Fin U.card), (z : ℤ) < κ - B - 1 → g z = z → ∀ w w', φ ((Equiv.swap x₁ z).trans w) w' = φ w w' := by
    intro z hz gz w w'
    have t : ω ((Equiv.swap x₁ z).trans w) w' = ω w w' := by
      have := hω.swap (b := y₀) (y := y₀) (by linarith : (x₁ : ℤ) < κ + j) (by linarith : (z : ℤ) < κ + j) (by linarith) (by linarith) gx₁ gz gy₀ gy₀ w w'
      rwa [Equiv.swap_self, Equiv.refl_trans] at this
    have nz : x₀ ≠ z := fun h => by rw [← h] at hz; linarith
    have t2 := dE_act (H := H) (P := pI U κ j) (P' := pO V e j) (g := Equiv.swap x₁ z) (g' := Equiv.refl _)
      (swap_image (iff_of_true x1j (by rw [mem_pI]; linarith))) (by simp) x₀ y₀ w w'
    rw [Equiv.swap_apply_of_ne_of_ne nx nz, Equiv.refl_trans, Equiv.refl_apply, d0, d0] at t2
    simp only [hφ]; rw [t, t2]
  have seesd' : ∀ (z : Fin V.card), e + B + 1 ≤ (z : ℤ) → g' z = z → ∀ w w', φ w ((Equiv.swap y₁ z).trans w') = φ w w' := by
    intro z hz gz w w'
    have t : ω w ((Equiv.swap y₁ z).trans w') = ω w w' := by
      have := hω.swap (a := x₀) (x := x₀) (by linarith) (by linarith) (by linarith : e - j ≤ (y₁ : ℤ)) (by linarith : e - j ≤ (z : ℤ)) gx₀ gx₀ gy₁ gz w w'
      rwa [Equiv.swap_self, Equiv.refl_trans] at this
    have nz : y₀ ≠ z := fun h => by rw [← h] at hz; linarith
    have t2 := dE_act (H := H) (P := pI U κ j) (P' := pO V e j) (g := Equiv.refl _) (g' := Equiv.swap y₁ z)
      (by simp) (swap_image (iff_of_false y1j (by rw [mem_pO]; linarith))) x₀ y₀ w w'
    rw [Equiv.swap_apply_of_ne_of_ne ny nz, Equiv.refl_trans, Equiv.refl_apply, d0, d0] at t2
    simp only [hφ]; rw [t, t2]
  have b1 := h.free f (by linarith : -B < j) h2 x1j y1j (φ := φ) (fun z hz => seesd z (f.hA z hz).1 (f.hA z hz).2) (fun z hz => seesd' z (f.hA' z hz).1 (f.hA' z hz).2)
  have b2 := h.free f (by linarith : -B < j - 1) (by linarith) hx₁ hy₁ (φ := φ) (fun z hz => seesd z (f.hA z hz).1 (f.hA z hz).2)
    (fun z hz => seesd' z (f.hA' z hz).1 (f.hA' z hz).2)
  simp only [d1] at b2
  have ρ0 : 0 ≤ rfr a s A.card A'.card := Real.sqrt_nonneg _
  have c1 := (abs_le.1 (b1.trans (mul_le_mul_of_nonneg_right nφ ρ0))).2
  have c2 := (abs_le.1 (b2.trans (mul_le_mul_of_nonneg_right nφ ρ0))).1
  have low : E2 U V (fun w w' => ω w w' * dd κ e H j w w' ^ 2 + (2 * (φ w w' * dd κ e H (j - 1) w w') - 2 * (φ w w' * dE H (pI U κ j) (pO V e j) x₁ y₁ w w'))) ≤
      E2 U V fun w w' => ω w w' * (dd κ e H j w w' - dE H (pI U κ j) (pO V e j) x₁ y₁ w w' + dd κ e H (j - 1) w w') ^ 2 := by
    refine E2_mono fun w w' => ?_
    have := mul_nonneg (ω0 w w') (sq_nonneg (dd κ e H (j - 1) w w' - dE H (pI U κ j) (pO V e j) x₁ y₁ w w'))
    simp only [hφ]; nlinarith
  rw [E2_add, E2_sub, E2_mul, E2_mul] at low
  rw [eq]
  unfold rfr
  linarith

theorem tele_max (φ : ℤ → ℝ) {lo hi J : ℤ} (h1 : lo ≤ J) (h2 : J ≤ hi) : φ J = φ lo + ∑ j ∈ Ioc lo hi, (if j ≤ J then (1 : ℝ) else 0) * (φ j - φ (j - 1)) := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  have e : (Ioc lo hi).filter (fun j => j ≤ J) = Ioc lo J := by ext j; simp only [mem_filter, mem_Ioc]; omega
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, J = lo + k := ⟨(J - lo).toNat, by omega⟩
  clear h1 h2 e
  induction k with
  | zero => simp
  | succ k ih =>
    have : Ioc lo (lo + ((k + 1 : ℕ) : ℤ)) = insert (lo + ((k + 1 : ℕ) : ℤ)) (Ioc lo (lo + k)) := by ext j; simp only [mem_insert, mem_Ioc]; push_cast; omega
    rw [this, sum_insert (by simp only [mem_Ioc]; push_cast; omega)]
    have e2 : lo + ((k + 1 : ℕ) : ℤ) - 1 = lo + k := by push_cast; ring
    rw [e2]; linarith

/-- the step at the rank `max (τ - k) (-B + 1)`, for a stopping rank `τ` -/
theorem Ste.stopped (h : Ste U V κ e B H A₄ a s) (f : Fre U V κ e B g g' A A') (B1 : 1 ≤ B) {τ : Od U → Od V → ℤ} (hτ : ∀ w w', τ w w' ≤ B)
    (st : ∀ j, -B + 2 ≤ j → j ≤ B → Sees κ e j g g' fun w w' => if j ≤ τ w w' then 1 else 0) (k : ℕ) :
    E2 U V (fun w w' => dd κ e H (max (τ w w' - k) (-B + 1)) w w' ^ 2) ≤ s + 2 * B * (4 * √s * rfr a s A.card A'.card) := by
  have tel : ∀ (w : Od U) (w' : Od V), dd κ e H (max (τ w w' - k) (-B + 1)) w w' ^ 2 = dd κ e H (-B + 1) w w' ^ 2 +
      ∑ j ∈ Ioc (-B + 1) B, (if j + k ≤ τ w w' then (1 : ℝ) else 0) * (dd κ e H j w w' ^ 2 - dd κ e H (j - 1) w w' ^ 2) := by
    intro w w'
    have t := tele_max (fun j => dd κ e H j w w' ^ 2) (lo := -B + 1) (hi := B) (J := max (τ w w' - k) (-B + 1)) (le_max_right _ _)
      (max_le (by have := hτ w w'; have := k.cast_nonneg (α := ℤ); linarith) (by linarith))
    rw [t]; congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_Ioc.1 hj
    congr 1
    exact if_congr (by rw [le_max_iff]; constructor
                       · rintro (h | h) <;> linarith
                       · intro h; left; linarith) rfl rfl
  simp only [tel]
  rw [E2_add, E2_sum]
  have b0 := h.sq (-B + 1) ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have ρ0 : 0 ≤ rfr a s A.card A'.card := Real.sqrt_nonneg _
  have b1 : ∀ j ∈ Ioc (-B + 1) B, E2 U V (fun w w' => (if j + k ≤ τ w w' then (1 : ℝ) else 0) * (dd κ e H j w w' ^ 2 - dd κ e H (j - 1) w w' ^ 2)) ≤
      4 * √s * rfr a s A.card A'.card := by
    intro j hj
    have hj' := mem_Ioc.1 hj
    by_cases hk : j + k ≤ B
    · have kk : (0 : ℤ) ≤ k := by positivity
      have := h.one_step f (by linarith : -B + 2 ≤ j) hj'.2 ((st (j + k) (by linarith) hk).mono (by linarith)) (fun w w' => by split_ifs <;> norm_num) (fun w w' => by split_ifs <;> norm_num)
      simp only [mul_sub]
      rw [E2_sub]; linarith
    · have : ∀ w w', ¬ (j + k ≤ τ w w') := fun w w' h => hk (h.trans (hτ w w'))
      simp only [this, ite_false, zero_mul, E2_const]; positivity
  have b2 := sum_le_sum b1
  rw [sum_const, nsmul_eq_mul] at b2
  have cB : (((Ioc (-B + 1) B).card : ℕ) : ℝ) ≤ 2 * B := by
    have : (((Ioc (-B + 1) B).card : ℕ) : ℤ) ≤ 2 * B := by rw [Int.card_Ioc]; omega
    exact_mod_cast this
  have b3 := mul_le_mul_of_nonneg_right cB (by positivity : 0 ≤ 4 * √s * rfr a s A.card A'.card)
  have b0' : E2 U V (fun w w' => dd κ e H (-B + 1) w w' ^ 2) ≤ s := b0
  linarith

end Last
