module

public import Joined.Short.CubicErrors
public import Joined.Short.CubicScales
public import Joined.Short.CubicTilt

@[expose] public section

/-! §27.1(a) for one index: the contribution of one part to the cubic budget. -/

open Finset Window WindowRanks WindowFull WindowTree LastTools
open scoped BigOperators

namespace WindowShort

/-- The contribution of the part `P`, over the coefficients of the unbounded sign. -/
noncomputable def partCubic {n : ℕ} (P : Row n) (y : Fin n → ℝ) (r κ : ℝ) : ℝ :=
  (∑ x ∈ P, (negPart y x)^3) / (r * κ)

/-- The conclusion of `core_index_J` at one index, with `D₀ = 1` and `T₀ = 1`. -/
def TiltedMean {a : Parameters} (b : Split a) (z : ℕ) (μ : ℝ) (c₀ : Fin a.n → ℝ)
    (RHS : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (w : Fin a.n → ℝ) (N₁ N₂ : ℕ) (τ : ℝ), N₁ ≤ a.t - z → N₂ ≤ a.t + a.u.toNat - z →
    PartTilt (initialSegment a.n b.m) a.r w N₁ 1 τ →
    PartTilt (initialSegment a.n b.m)ᶜ a.r w N₂ 1 τ →
    Real.sqrt (tiltConstant 1 * τ^2 + tiltConstant 1 * τ^2) ≤ 1 →
      μ - (∑ x, signedCoeff b.m c₀ x * partInclusion b w N₁ N₂ x) / a.r ≤ RHS N₁ N₂ τ

theorem wincl_other {n : ℕ} (P : Row n) (y : Fin n → ℝ) (w : Fin n → ℝ) (N : ℕ) :
    ∑ x ∈ P, (if x ∈ P then y x else 0) * wincl P w N {x} = ∑ x ∈ P, y x * wincl P w N {x} :=
  sum_congr rfl fun x hx => by rw [if_pos hx]

/-- The part `P` with `k` labels per row: the tilt of `cubic_tilt` in the tilted mean bound.
`side` selects the inside or the outside. -/
theorem part_cubic_bound {a : Parameters} {b : Split a} {z : ℕ} {μ : ℝ} {c₀ : Fin a.n → ℝ}
    {RHS : ℕ → ℕ → ℝ → ℝ} (hcore : TiltedMean b z μ c₀ RHS) (side : Bool) {A κ U V X : ℝ}
    (hA : 1 ≤ A) (hκ : 1 ≤ κ) (hU : 1 ≤ U) (hr : 2000 ≤ a.r)
    (hz : a.r / 1000 ≤ a.t - z) (hcen : CenteredOnParts b c₀)
    (hyU : ∀ x, |c₀ x| ≤ U) (hsq : ∑ x, (c₀ x)^2 ≤ V) (hV : A * V ≤ a.r * κ)
    (hUκ : 6 * A * U^2 ≤ κ) {k : ℕ} (hk : 1 ≤ k)
    (P : Row a.n) (hP : P = if side then initialSegment a.n b.m else (initialSegment a.n b.m)ᶜ)
    (hm₁ : (a.r : ℝ) * k ≤ 3 * P.card) (hm₂ : (P.card : ℝ) ≤ 4 * a.r * k)
    (hsmall : tiltConstant 1 * (36 * A^2 * U * (U * V / (a.r * κ)) / κ) ≤ 1/2)
    (hX : ∀ N₁ N₂ τ, N₁ ≤ a.t → N₂ ≤ a.t + a.u.toNat →
      tiltConstant 1 * τ^2 ≤ 1/2 →
      τ^2 = 36 * A^2 * U * partCubic P (signedCoeff b.m c₀) a.r κ / κ → RHS N₁ N₂ τ ≤ X) :
    A * partCubic P (signedCoeff b.m c₀) a.r κ / 16000 ≤ X - μ := by
  let y := signedCoeff b.m c₀
  let y' x := if x ∈ P then y x else 0
  let N := a.r / 1000
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hκ₀ : 0 < κ := by linarith
  have hT := tiltConstant_pos (D := 1) one_pos
  have hyabs x : |y x| = |c₀ x| := by
    change |signedCoeff b.m c₀ x| = _
    unfold signedCoeff; split_ifs
    · rfl
    · exact abs_neg _
  have hy'abs x : |y' x| ≤ |y x| := by
    dsimp only [y']; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hy'U x : -U ≤ y' x := (abs_le.mp ((hy'abs x).trans ((hyabs x).le.trans (hyU x)))).1
  have hPc : ∑ x ∈ P, y x = 0 := by
    have h := signedCoeff_centred hcen
    rw [hP]; cases side
    · exact h.2
    · exact h.1
  have hy'c : ∑ x ∈ P, y' x = 0 := (sum_congr rfl fun x hx => if_pos hx).trans hPc
  have hsq' : ∑ x ∈ P, (y' x)^2 ≤ V := by
    refine le_trans ?_ hsq
    refine (sum_le_sum fun x _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ P)
      fun x _ _ => sq_nonneg _)
    rw [← sq_abs (y' x), ← sq_abs (c₀ x), ← hyabs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy'abs x) 2
  have hcard : (0 : ℝ) < P.card := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hPne : P.Nonempty := card_pos.mp (by exact_mod_cast hcard)
  have hN : (N : ℝ) ≤ a.r / 1000 := by
    have := Nat.cast_div_le (α := ℝ) (m := a.r) (n := 1000)
    exact_mod_cast this
  have hN' : (a.r : ℝ) / 2000 ≤ N := by
    have h : a.r ≤ 2000 * N := by dsimp only [N]; omega
    rw [div_le_iff₀ (by norm_num)]
    have : (a.r : ℝ) ≤ 2000 * N := by exact_mod_cast h
    linarith
  have hNP : N ≤ P.card := by
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (N : ℝ) ≤ P.card := by nlinarith
    exact_mod_cast this
  obtain ⟨hPT, hgain⟩ := cubic_tilt P hPne y' hy'c (r := a.r) (k := k) (N := N) hA hκ hU hk
    (by omega) hm₁ hm₂ hy'U hsq' hV hUκ (by dsimp only [N]; omega) hNP hN hN'
  let w x := 1 + A * k / κ * (negPart y' x)^2
  let Q := partCubic P y a.r κ
  have hQe : (∑ x ∈ P, (negPart y' x)^3) / (a.r * κ) = Q := by
    dsimp only [Q, partCubic]
    congr 1
    exact sum_congr rfl fun x hx => by simp only [negPart, y', if_pos hx]
  rw [hQe] at hPT hgain
  have hneg x : 0 ≤ negPart y x := le_max_left _ _
  have hQ₀ : 0 ≤ Q := div_nonneg (sum_nonneg fun x _ => pow_nonneg (hneg x) 3) (by positivity)
  have hQV : Q ≤ U * V / (a.r * κ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ x ∈ P, (negPart y x)^3 ≤ ∑ x ∈ P, U * (y' x)^2 := by
          refine sum_le_sum fun x hx => ?_
          have hx' : y' x = y x := if_pos hx
          have f := negPart_facts (by linarith : 0 ≤ U) y x (by rw [← hx']; exact hy'U x)
          rw [hx']
          calc _ = negPart y x * (negPart y x)^2 := by ring
            _ ≤ _ := mul_le_mul f.2.1 f.2.2.1 (sq_nonneg _) (by linarith)
      _ = U * ∑ x ∈ P, (y' x)^2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq' (by linarith)
  set τ := Real.sqrt (36 * A^2 * U * Q / κ)
  have hτ : τ^2 = 36 * A^2 * U * Q / κ := Real.sq_sqrt (by positivity)
  have hG : tiltConstant 1 * τ^2 ≤ 1/2 := by
    refine le_trans ?_ hsmall
    rw [hτ]; gcongr
  have hroot : Real.sqrt (tiltConstant 1 * τ^2 + tiltConstant 1 * τ^2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith)
  have hw₁ x (hx : x ∉ P) : w x = 1 := by
    simp [w, y', negPart, hx]
  have hNt : N ≤ a.t - z := hz
  cases side
  · have hP' : P = (initialSegment a.n b.m)ᶜ := hP
    have key := hcore w 0 N τ (Nat.zero_le _) (by omega)
      (partTilt_trivial _ _ 0 le_rfl fun x hx => hw₁ x (by rw [hP', mem_compl, not_not]; exact hx))
      (hP' ▸ hPT) hroot
    rw [sum_partInclusion, ← hP'] at key
    simp only [wincl_zero, mul_zero, sum_const_zero, zero_add] at key
    have h₂ := hX 0 N τ (Nat.zero_le _) (by omega) hG hτ
    rw [wincl_other] at hgain
    rw [neg_div] at hgain
    change A * Q / 16000 ≤ -((∑ x ∈ P, y x * wincl P w N {x}) / a.r) at hgain
    change μ - (∑ x ∈ P, y x * wincl P w N {x}) / a.r ≤ _ at key
    change A * Q / 16000 ≤ _
    linarith
  · have hP' : P = initialSegment a.n b.m := hP
    have key := hcore w N 0 τ hNt (Nat.zero_le _) (hP' ▸ hPT)
      (partTilt_trivial _ _ 0 le_rfl fun x hx => hw₁ x (by rw [hP']; exact mem_compl.mp hx)) hroot
    rw [sum_partInclusion, ← hP'] at key
    simp only [wincl_zero, mul_zero, sum_const_zero, add_zero] at key
    have h₂ := hX N 0 τ (by omega) (Nat.zero_le _) hG hτ
    rw [wincl_other] at hgain
    rw [neg_div] at hgain
    change A * Q / 16000 ≤ -((∑ x ∈ P, y x * wincl P w N {x}) / a.r) at hgain
    change μ - (∑ x ∈ P, y x * wincl P w N {x}) / a.r ≤ _ at key
    change A * Q / 16000 ≤ _
    linarith

/-- The cubic budget is the sum of the two parts and a term `Σ c²/(rκ)`, since the
coefficients of the other sign are at most one. -/
theorem cubic_split {a : Parameters} {b : Split a} {c₀ : Fin a.n → ℝ} {V κ : ℝ} (hr : 0 < a.r)
    (hκ : 0 < κ) (hle : ∀ x, signedCoeff b.m c₀ x ≤ 1) (hsq : ∑ x, (c₀ x)^2 ≤ V) :
    (∑ x, |c₀ x|^3) / (a.r * κ) ≤
      partCubic (initialSegment a.n b.m) (signedCoeff b.m c₀) a.r κ +
        partCubic (initialSegment a.n b.m)ᶜ (signedCoeff b.m c₀) a.r κ + V / (a.r * κ) := by
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  unfold partCubic
  rw [← add_div, ← add_div, sum_add_sum_compl]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (add_le_add_right hsq _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hyabs : |signedCoeff b.m c₀ x| = |c₀ x| := by
    unfold signedCoeff; split_ifs
    · rfl
    · exact abs_neg _
  rw [← sq_abs (c₀ x), ← hyabs]
  have h := hle x
  unfold negPart
  rcases le_total 0 (signedCoeff b.m c₀ x) with h₀ | h₀
  · rw [abs_of_nonneg h₀, max_eq_left (by linarith)]
    nlinarith [sq_nonneg (signedCoeff b.m c₀ x)]
  · rw [abs_of_nonpos h₀, max_eq_right (by linarith)]
    linarith [sq_nonneg (-signedCoeff b.m c₀ x)]

end WindowShort
