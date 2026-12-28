module

public import Joined.HiddenExchangeAggregate
public import Joined.HiddenPartAdditionBound
public import Joined.HiddenProductStepDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem abs_expect_le_one_of_abs {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ)
    (hf : ∀ x ∈ S, |f x| ≤ 1) : |𝔼 x ∈ S, f x| ≤ 1 := by
  by_cases h : S.Nonempty
  · refine (abs_expect_le _ _).trans ?_
    rw [← expect_const h (1 : ℝ)]
    exact expect_le_expect hf
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem expect_square_le_one_of_abs {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ)
    (hf : ∀ x ∈ S, |f x| ≤ 1) : (𝔼 x ∈ S, (f x)^2) ≤ 1 := by
  by_cases h : S.Nonempty
  · rw [← expect_const h (1 : ℝ)]
    exact expect_le_expect fun x hx => by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (f x)) (hf x hx) 2
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- One conditional mixed step has an exchange-square contribution
from deletion and an addition contribution at the actual unobserved
margin of the other part. -/
theorem hidden_product_mixed_step_square {n m d e : ℕ}
    (mode : HiddenFieldMode) (U : Row n) (V : Row m) (he : e ≤ m)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (U.card ≤ d) (U.card+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (V.card+2 ≤ e) (V.card+e+2 ≤ m) mode)
    (g : Row n → Row m → ℝ) (hg : ∀ A B, |g A B| ≤ 1) :
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    let δ : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ)
      ((e-V.card : ℕ) : ℝ) ((m-V.card-e : ℕ) : ℝ) mode
    (𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, (F (U.erase x) (insert y V)-F U V)^2) ≤
      2*(hiddenExchangeSquares (fun X => F X V) U /
        (2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1)))+2/δ := by
  intro F δ
  let E := hiddenExchangeSquares (fun X => F X V) U /
    (2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1))
  have hδ : 0 < δ := by
    cases mode with
    | contains =>
      change 0 < ((e-V.card : ℕ) : ℝ)
      change V.card+2 ≤ e at hO
      exact_mod_cast (show 0 < e-V.card by omega)
    | avoids =>
      change 0 < ((m-V.card-e : ℕ) : ℝ)
      change V.card+e+2 ≤ m at hO
      exact_mod_cast (show 0 < m-V.card-e by omega)
  have hV : Vᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin]
    cases mode <;> simp only [HiddenFieldMode.rec] at hO <;> omega
  have hDel : (𝔼 x ∈ U, (F (U.erase x) V-F U V)^2) ≤ E := by
    let G (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
    have hPoint (x : Fin n) (hx : x ∈ U) : (𝔼 y ∈ (U.erase x)ᶜ,
        F (insert y (U.erase x)) V) = F (U.erase x) V := by
      change (𝔼 y ∈ (U.erase x)ᶜ, 𝔼 A ∈ hiddenPartRows mode d (insert y (U.erase x)), G A) = _
      apply hidden_add_label_average mode (U.erase x) _ G
      rw [card_erase_add_one hx]
      exact hI
    exact (le_of_eq (expect_congr rfl fun x hx => by rw [hPoint x hx])).trans
      (field_deletion_gamma (fun X => F X V) U)
  have hAdd (X : Row n) :
      (𝔼 y ∈ Vᶜ, (F X (insert y V)-F X V)^2) ≤ 1/δ := by
    let G (B : Row m) := 𝔼 A ∈ hiddenPartRows mode d X, g A B
    have hF (Y : Row m) : F X Y = 𝔼 B ∈ hiddenPartRows mode e Y, G B :=
      expect_comm _ _ _
    simp only [hF]
    have H := hidden_part_addition_square_bound mode V G he hO
    refine H.trans ?_
    exact div_le_div_of_nonneg_right (expect_square_le_one_of_abs _ _ (fun B _ =>
      abs_expect_le_one_of_abs _ _ (fun A _ => hg A B))) hδ.le
  have hTerm (x : Fin n) (y : Fin m) :
      (F (U.erase x) (insert y V)-F U V)^2 ≤
        2*(F (U.erase x) V-F U V)^2+2*(F (U.erase x) (insert y V)-F (U.erase x) V)^2 := by
    nlinarith only [sq_nonneg ((F (U.erase x) V-F U V)-
      (F (U.erase x) (insert y V)-F (U.erase x) V))]
  have hBound : (𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, (2*(F (U.erase x) V-F U V)^2+
      2*(F (U.erase x) (insert y V)-F (U.erase x) V)^2)) ≤ 2*E+2/δ := by
    simp only [expect_add_distrib,expect_const hV,← mul_expect]
    by_cases hU : U.Nonempty
    · refine add_le_add (mul_le_mul_of_nonneg_left hDel (by norm_num)) ?_
      rw [show 2/δ = 2*(1/δ) by ring,← expect_const hU (1/δ)]
      exact mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => hAdd (U.erase x)) (by norm_num)
    · simp only [not_nonempty_iff_eq_empty.mp hU,expect_empty,mul_zero,zero_add]
      have hE : 0 ≤ E := by
        unfold E hiddenExchangeSquares
        exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      positivity
  exact (expect_le_expect (fun x _ => expect_le_expect (fun y _ => hTerm x y))).trans hBound

end WindowRanks
