module

public import FixedProof.Scores.ExA

@[expose] public section

/-! # The drift against functions that see some of the labels -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {H : Finset α → Finset α → ℝ} {P : Finset (Fin U.card)} {P' : Finset (Fin V.card)}

/-- the full drift as a function of the row -/
noncomputable def fullDr (V : Finset α) (H : Finset α → Finset α → ℝ) (X Y : Finset α) : ℝ := ∑ x ∈ X, ∑ y ∈ V \ Y, (H X Y - H (X.erase x) (insert y Y))

theorem fullDr_row (w : Od U) (w' : Od V) : fullDr V H (w.im P) (w'.im P') = ∑ p ∈ P ×ˢ P'ᶜ, dE H P P' p.1 p.2 w w' := by
  have e1 : V \ w'.im P' = w'.im P'ᶜ := by
    have := w'.im_sdiff univ P'
    rw [w'.im_univ] at this
    rw [compl_eq_univ_sdiff, this]
  unfold fullDr
  rw [e1, sum_product]
  have g : ∀ (φ : α → ℝ), ∑ x ∈ w.im P, φ x = ∑ i ∈ P, φ (w i) := fun φ => sum_image fun a _ b _ h => w.inj h
  have g' : ∀ (φ : α → ℝ), ∑ x ∈ w'.im P'ᶜ, φ x = ∑ i ∈ P'ᶜ, φ (w' i) := fun φ => sum_image fun a _ b _ h => w'.inj h
  rw [g]
  refine sum_congr rfl fun a _ => ?_
  rw [g']
  refine sum_congr rfl fun b _ => ?_
  unfold dE Od.im
  rw [image_erase w.inj, image_insert]

/-- **The drift against a function `φ` of the orders** that does not change if the label at `a₀` is exchanged with a label at a position in `A`,
or the label at `b₀` with one in `B`. `a` bounds the drift against functions of the row, `s` the second moment. -/
theorem drift_free {a₀ : Fin U.card} {b₀ : Fin V.card} (ha₀ : a₀ ∈ P) (hb₀ : b₀ ∉ P') {a s : ℝ} (a0 : 0 ≤ a) (s0 : 0 ≤ s)
    (hs : E2 U V (fun w w' => dE H P P' a₀ b₀ w w' ^ 2) ≤ s)
    (hd : ∀ φ : Finset α → Finset α → ℝ, |E2 U V fun w w' => φ (w.im P) (w'.im P') * dE H P P' a₀ b₀ w w'| ≤ n2 U V (fun w w' => φ (w.im P) (w'.im P')) * a)
    (cP : 2 ≤ P.card) (cP' : 2 ≤ P'ᶜ.card) {A : Finset (Fin U.card)} {B : Finset (Fin V.card)} (hA : A ⊆ P) (hB : ∀ b ∈ B, b ∉ P') (A0 : A.Nonempty) (B0 : B.Nonempty)
    {φ : Od U → Od V → ℝ} (f1 : ∀ x ∈ A, ∀ w w', φ ((Equiv.swap a₀ x).trans w) w' = φ w w') (f2 : ∀ y ∈ B, ∀ w w', φ w ((Equiv.swap b₀ y).trans w') = φ w w') :
    |E2 U V fun w w' => φ w w' * dE H P P' a₀ b₀ w w'| ≤ n2 U V φ * √(4 * a ^ 2 + 5 * (1 / A.card + 1 / B.card) * s) := by
  have allsq : ∀ x ∈ P, ∀ y ∉ P', E2 U V (fun w w' => dE H P P' x y w w' ^ 2) ≤ s := by
    intro x hx y hy
    have := dE_one (H := H) hx ha₀ hy hb₀ (fun _ _ => 1) fun z => z ^ 2
    simp only [one_mul] at this
    rw [this]; exact hs
  -- the common value
  obtain ⟨c, hc⟩ : ∃ c, ∀ a ∈ P, ∀ a' ∈ P, ∀ b ∉ P', ∀ b' ∉ P', a ≠ a' → b ≠ b' → E2 U V (fun w w' => dE H P P' a b w w' * dE H P P' a' b' w w') = c := by
    obtain ⟨x, hx, x', hx', hxx⟩ := one_lt_card.1 (by omega : 1 < P.card)
    obtain ⟨y, hy, y', hy', hyy⟩ := one_lt_card.1 (by omega : 1 < P'ᶜ.card)
    exact ⟨_, fun a ha a' ha' b hb b' hb' n1 n2 => dE_two ha ha' hx hx' hb hb' (mem_compl.1 hy) (mem_compl.1 hy') n1 hxx n2 hyy⟩
  have p0 : (2 : ℝ) ≤ P.card := by exact_mod_cast cP
  have p0' : (2 : ℝ) ≤ P'ᶜ.card := by exact_mod_cast cP'
  have aA : (1 : ℝ) ≤ A.card := by exact_mod_cast A0.card_pos
  have aB : (1 : ℝ) ≤ B.card := by exact_mod_cast B0.card_pos
  have lA : (A.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hA
  have lB : (B.card : ℝ) ≤ P'ᶜ.card := by exact_mod_cast card_le_card fun b hb => mem_compl.2 (hB b hb)
  set p : ℝ := (P.card : ℝ)
  set q : ℝ := (P'ᶜ.card : ℝ)
  set x : ℝ := (A.card : ℝ)
  set y : ℝ := (B.card : ℝ)
  set τ := (1 / x + 1 / y) * s with hτ
  have τ0 : 0 ≤ τ := by positivity
  -- the full drift
  have full : E2 U V (fun w w' => fullDr V H (w.im P) (w'.im P') ^ 2) ≤ (p * q * a) ^ 2 := by
    have e : E2 U V (fun w w' => fullDr V H (w.im P) (w'.im P') * fullDr V H (w.im P) (w'.im P')) =
        p * q * E2 U V fun w w' => fullDr V H (w.im P) (w'.im P') * dE H P P' a₀ b₀ w w' := by
      have e1 : (fun w w' => fullDr V H (w.im P) (w'.im P') * fullDr V H (w.im P) (w'.im P')) =
          fun (w : Od U) (w' : Od V) => ∑ z ∈ P ×ˢ P'ᶜ, fullDr V H (w.im P) (w'.im P') * dE H P P' z.1 z.2 w w' := by
        funext w w'; rw [← mul_sum, ← fullDr_row]
      have e2 : ∀ z ∈ P ×ˢ P'ᶜ, E2 U V (fun w w' => fullDr V H (w.im P) (w'.im P') * dE H P P' z.1 z.2 w w') =
          E2 U V fun w w' => fullDr V H (w.im P) (w'.im P') * dE H P P' a₀ b₀ w w' := fun z hz =>
        dE_one (H := H) (mem_product.1 hz).1 ha₀ (mem_compl.1 (mem_product.1 hz).2) hb₀ (fullDr V H) fun t => t
      rw [e1, E2_sum, sum_congr rfl e2, sum_const, card_product, nsmul_eq_mul]
      push_cast; rfl
    have n := n2_le_of (U := U) (V := V) (F := fun w w' => fullDr V H (w.im P) (w'.im P')) (a := p * q * a) (by positivity) (by
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p * q)]
      have := mul_le_mul_of_nonneg_left (hd (fullDr V H)) (by positivity : 0 ≤ p * q)
      linarith)
    rw [← n2_sq]; exact pow_le_pow_left₀ (n2_nonneg _) n 2
  have cb : c ≤ 4 * a ^ 2 + 4 * τ := by
    by_contra hcon
    push_neg at hcon
    have c0 : 0 < c := lt_of_le_of_lt (by positivity) hcon
    have e := (abs_le.1 (sq_expand (U := U) (V := V) (H := H) (P := P) (P' := P') (B := P'ᶜ) subset_rfl (fun b hb => mem_compl.1 hb) s0 allsq hc)).1
    simp only [← fullDr_row] at e
    have g1 : p * q / 4 * (p * q) * c ≤ p * (p - 1) * (q * (q - 1)) * c := by
      refine mul_le_mul_of_nonneg_right ?_ c0.le
      have u1 : p / 2 ≤ p - 1 := by linarith
      have u2 : q / 2 ≤ q - 1 := by linarith
      calc p * q / 4 * (p * q) = p * (p / 2) * (q * (q / 2)) := by ring
        _ ≤ p * (p - 1) * (q * (q - 1)) := mul_le_mul (mul_le_mul_of_nonneg_left u1 (by linarith)) (mul_le_mul_of_nonneg_left u2 (by linarith)) (by positivity) (mul_nonneg (by linarith) (by linarith))
    have g2 : p * q * (p + q) * s ≤ (p * q) ^ 2 * τ := by
      have : p + q ≤ p * q * (1 / x + 1 / y) := by
        have v1 : q ≤ p * q * (1 / x) := by rw [mul_one_div, le_div_iff₀ (by linarith)]; nlinarith
        have v2 : p ≤ p * q * (1 / y) := by rw [mul_one_div, le_div_iff₀ (by linarith)]; nlinarith
        rw [mul_add]; linarith
      calc p * q * (p + q) * s ≤ p * q * (p * q * (1 / x + 1 / y)) * s := by gcongr
        _ = _ := by rw [hτ]; ring
    have pq : 0 < (p * q) ^ 2 := by positivity
    have : (p * q) ^ 2 * c ≤ (p * q) ^ 2 * (4 * a ^ 2 + 4 * τ) := by nlinarith
    have := le_of_mul_le_mul_left this pq
    linarith
  -- the mean over `A × B`
  have key : E2 U V (fun w w' => (∑ z ∈ A ×ˢ B, dE H P P' z.1 z.2 w w') ^ 2) ≤ (x * y) ^ 2 * (4 * a ^ 2 + 5 * τ) := by
    have e := (abs_le.1 (sq_expand (U := U) (V := V) (H := H) hA hB s0 allsq hc)).2
    have g1 : x * (x - 1) * (y * (y - 1)) * c ≤ (x * y) ^ 2 * (4 * a ^ 2 + 4 * τ) := by
      have w0 : 0 ≤ x * (x - 1) * (y * (y - 1)) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
      have w1 : x * (x - 1) * (y * (y - 1)) ≤ (x * y) ^ 2 := by
        calc _ ≤ x * x * (y * y) := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
              (mul_nonneg (by linarith) (by linarith)) (by positivity)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left cb w0).trans (mul_le_mul_of_nonneg_right w1 (by positivity))
    have g2 : x * y * (x + y) * s = (x * y) ^ 2 * τ := by rw [hτ]; field_simp; ring
    rw [g2] at e
    linarith
  have ex : x * y * E2 U V (fun w w' => φ w w' * dE H P P' a₀ b₀ w w') = E2 U V fun w w' => φ w w' * ∑ z ∈ A ×ˢ B, dE H P P' z.1 z.2 w w' := by
    simp only [mul_sum]
    rw [E2_sum]
    have : ∀ z ∈ A ×ˢ B, E2 U V (fun w w' => φ w w' * dE H P P' z.1 z.2 w w') = E2 U V fun w w' => φ w w' * dE H P P' a₀ b₀ w w' := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_product.1 hz
      rw [← E2_act (Equiv.swap a₀ z.1) (Equiv.swap b₀ z.2) fun w w' => φ w w' * dE H P P' a₀ b₀ w w']
      congr 1; funext w w'
      rw [dE_act (swap_image (iff_of_true ha₀ (hA z1))) (swap_image (iff_of_false hb₀ (hB _ z2))), Equiv.swap_apply_left, Equiv.swap_apply_left, f1 _ z1, f2 _ z2]
    rw [sum_congr rfl this, sum_const, card_product, nsmul_eq_mul]; push_cast; rfl
  have xy : 0 < x * y := by positivity
  have fin := n2_cs (U := U) (V := V) φ fun w w' => ∑ z ∈ A ×ˢ B, dE H P P' z.1 z.2 w w'
  rw [← ex, abs_mul, abs_of_pos xy] at fin
  have n : n2 U V (fun w w' => ∑ z ∈ A ×ˢ B, dE H P P' z.1 z.2 w w') ≤ x * y * √(4 * a ^ 2 + 5 * τ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact key
  have fin2 := fin.trans (mul_le_mul_of_nonneg_left n (n2_nonneg _))
  have e5 : 4 * a ^ 2 + 5 * (1 / x + 1 / y) * s = 4 * a ^ 2 + 5 * τ := by rw [hτ]; ring
  rw [e5]
  refine le_of_mul_le_mul_left ?_ xy
  linarith

end Last
