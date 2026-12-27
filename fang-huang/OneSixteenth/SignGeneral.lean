module
public import OneSixteenth.SignOff
public import OneSixteenth.Koegler.RegimeL

@[expose] public section


/-! The sign inequality at length two in general, E(|Σ εᵢaᵢ| − 3)₊ ≤ 1/8 whenever |aᵢ| ≤ 1 and
Σ aᵢ² = 4, checked by the kernel throughout (no compiled evaluation).

Some four coordinates carrying mass at least 23/6 are handled by Koegler's near-extremal regime
`FangHuang.Koegler.regimeL` (backported in `OneSixteenth/Koegler/`). Otherwise every four
coordinates leave mass more than 1/6 > 0.16 outside, and `sign_off` applies to |a|. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-! ### Bridge to Koegler's definitions -/

/-- Our linear form is minus Koegler's Rademacher sum, on the same sign vectors. -/
theorem lin_eq_neg_rsum (b : Fin n → ℝ) (x : Vertex n) : lin b x = -Koegler.rsum b x := by
  unfold lin Koegler.rsum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chi_single]
  cases x i <;> simp [Koegler.sgn]

/-- Bridge: the truncated moment `exc θ` is Koegler's average over signs. -/
theorem exc_eq_Esign (θ : ℝ) (b : Fin n → ℝ) :
    exc θ b = Koegler.Esign (fun ε => max (|Koegler.rsum b ε| - θ) 0) := by
  unfold exc ex Koegler.Esign
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [lin_eq_neg_rsum, abs_neg]

/-- Bridge at the threshold three: `exc 3` is Koegler's `Esign (hinge ∘ rsum)`. -/
theorem exc_three_eq_Esign (b : Fin n → ℝ) :
    exc 3 b = Koegler.Esign (fun ε => Koegler.hinge (Koegler.rsum b ε)) :=
  exc_eq_Esign 3 b

/-- `exc` depends only on the moduli of the weights. -/
theorem exc_three_abs (a : Fin n → ℝ) : exc 3 (fun i => |a i|) = exc 3 a := by
  rw [exc_three_eq_Esign, exc_three_eq_Esign]
  exact Koegler.Esign_abs a Koegler.hinge

/-! ### The general sign inequality -/

/-- Away from Koegler's near-extremal regime, `sign_off` applied to |a| gives room below 3/2. -/
theorem sign_off_general {n : ℕ} (a : Fin n → ℝ) (h1 : ∀ i, |a i| ≤ 1)
    (hs : ∑ i, a i ^ 2 = 4)
    (hT : ¬ ∃ T : Finset (Fin n), T.card = 4 ∧ 23 / 6 ≤ ∑ i ∈ T, a i ^ 2) :
    12 * exc 3 a ≤ 14849 / 10000 := by
  have hT' (B : Finset (Fin n)) (hB : B.card = 4) : ∑ i ∈ B, a i ^ 2 < 23 / 6 :=
    lt_of_not_ge fun h => hT ⟨B, hB, h⟩
  have hoff : ∀ B : Finset (Fin n), B.card = 4 → 16 / 100 ≤ ∑ i ∈ univ \ B, |a i| ^ 2 := by
    intro B hB
    have hB' := hT' B hB
    have hsplit := sum_sdiff (subset_univ B) (f := fun i => a i ^ 2)
    simp only [sq_abs]
    linarith
  have hb1 (i : Fin n) : |a i| ^ 2 ≤ 10104 / 10000 := by
    have := h1 i
    have := abs_nonneg (a i)
    nlinarith
  have key := sign_off (fun i => |a i|) (fun i => abs_nonneg (a i)) hb1
    (by simp only [sq_abs]; exact hs) hoff
  rwa [exc_three_abs] at key

/-- **The sign inequality at length two.** For |aᵢ| ≤ 1 and Σ aᵢ² = 4,
E(|Σ εᵢaᵢ| − 3)₊ ≤ 1/8. -/
theorem sign_general {n : ℕ} (a : Fin n → ℝ) (h1 : ∀ i, |a i| ≤ 1)
    (hs : ∑ i, a i ^ 2 = 4) : exc 3 a ≤ 1 / 8 := by
  by_cases hT : ∃ T : Finset (Fin n), T.card = 4 ∧ 23 / 6 ≤ ∑ i ∈ T, a i ^ 2
  · obtain ⟨T, hT4, hTs⟩ := hT
    rw [exc_three_eq_Esign]
    exact (Koegler.regimeL a h1 hs T hT4 hTs).1
  · have := sign_off_general a h1 hs hT
    linarith

/-- The same inequality in Koegler's notation: his statement `FHIneq`. -/
theorem fhIneq : Koegler.FHIneq := fun _ a h1 hs => by
  rw [← exc_three_eq_Esign]
  exact sign_general a h1 hs

/-- The equality case in Koegler's notation, his statement `FHEq`: equality holds exactly when four
weights have modulus one and the rest vanish. -/
theorem fhEq : Koegler.FHEq := by
  intro n a h1 hs
  constructor
  · intro heq
    by_cases hT : ∃ T : Finset (Fin n), T.card = 4 ∧ 23 / 6 ≤ ∑ i ∈ T, a i ^ 2
    · obtain ⟨T, hT4, hTs⟩ := hT
      exact ⟨T, hT4, (Koegler.regimeL a h1 hs T hT4 hTs).2 heq⟩
    · have key := sign_off_general a h1 hs hT
      rw [exc_three_eq_Esign, heq] at key
      norm_num at key
  · rintro ⟨S, hS, hon, hoff⟩
    exact Koegler.extremal_eq a S hS hon hoff

/-! ### The section bound -/

/-- **Section sign bound**. Let `u = 8·1_G`, let
`v = 𝔼u − τ_u/8` with `τ_u = 𝔼 u(x)u(−x)`, let `s = √W₁(u)`, and let `M` bound every first-level
coefficient of `u` in modulus. Then `s ≤ max(2M, 1/4 + 3v/2)`. -/
theorem section_sign_bound (G : Finset (Vertex n)) (M : ℝ)
    (hM : ∀ i, |ft (ind 8 G) {i}| ≤ M) :
    Real.sqrt (∑ i, ft (ind 8 G) {i} ^ 2) ≤
      max (2 * M)
        (1 / 4 + 3 * (ex (ind 8 G) - ex (fun x => ind 8 G x * ind 8 G (anti x)) / 8) / 2) := by
  classical
  have hv : ex (ind 8 G) - ex (fun x => ind 8 G x * ind 8 G (anti x)) / 8 =
      8 * ((G.card : ℝ) - (G.filter fun x => anti x ∈ G).card) / 2^n := by
    rw [ex_ind, ex_anti_ind]; ring
  have hDG : ((G.filter fun x => anti x ∈ G).card : ℝ) ≤ G.card := by
    exact_mod_cast card_filter_le _ _
  have hv0 : 0 ≤ 8 * ((G.card : ℝ) - (G.filter fun x => anti x ∈ G).card) / 2^n :=
    div_nonneg (by linarith) two_pow_pos'.le
  rw [hv]
  have hW0 : 0 ≤ ∑ i, ft (ind 8 G) {i} ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (∑ i, ft (ind 8 G) {i} ^ 2) := ⟨_, rfl⟩
  rw [← hsdef]
  have hss : ∑ i, ft (ind 8 G) {i} ^ 2 = s ^ 2 := by rw [hsdef, Real.sq_sqrt hW0]
  have hs0 : 0 ≤ s := hsdef ▸ Real.sqrt_nonneg _
  by_cases h2 : s ≤ 2 * M
  · exact le_max_of_le_left h2
  apply le_max_of_le_right
  have h2' : 2 * M < s := lt_of_not_ge h2
  rcases hs0.lt_or_eq with hs0 | hs0
  · have hb1 (i : Fin n) : |2 / s * ft (ind 8 G) {i}| ≤ 1 := by
      rw [abs_mul, abs_of_pos (div_pos two_pos hs0), div_mul_eq_mul_div, div_le_one hs0]
      have := hM i
      linarith
    have hbs : ∑ i, (2 / s * ft (ind 8 G) {i}) ^ 2 = 4 := by
      simp_rw [mul_pow, ← mul_sum, hss]
      field_simp
      ring
    have hB := sign_general (fun i => 2 / s * ft (ind 8 G) {i}) hb1 hbs
    have key := first_of_exc 8 3 2 (1 / 8) s G (by norm_num) (by norm_num) (by norm_num) hs0 hss hB
    linarith
  · rw [← hs0]
    linarith

end FangHuang
