module

public import FixedProof.Scores.GreedyC

@[expose] public section

/-!
# Means over a partner disjoint from a row

`dis2 U V q q' ψ X Y` is the mean of `ψ A B` over uniform `A`, `B` of sizes `q`, `q'` on the two sides, disjoint from `X`, `Y`. The change
of this mean under one step of the chain has small correlation with every function of the row.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α}

/-- the mean of `ψ` over a partner disjoint from `X`, `Y` -/
noncomputable def dis2 (U V : Finset α) (q q' : ℕ) (ψ : Finset α → Finset α → ℝ) (X Y : Finset α) : ℝ :=
  𝔼 A ∈ powersetCard q (U \ X), 𝔼 B ∈ powersetCard q' (V \ Y), ψ A B

theorem expect_compl (w : Od U) (P : Finset (Fin U.card)) (q : ℕ) (g : Finset α → ℝ) :
    𝔼 A ∈ powersetCard q (U \ w.im P), g A = 𝔼 Q ∈ powersetCard q Pᶜ, g (w.im Q) := by
  symm
  refine expect_nbij (fun Q => w.im Q) ?_ (fun _ _ => rfl) ?_ ?_
  · intro Q hQ
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hQ
    refine mem_powersetCard.2 ⟨?_, by rw [w.card_im, h2]⟩
    have := image_subset_image (f := fun i => (w i : α)) h1
    have e : w.im Pᶜ = U \ w.im P := by
      rw [compl_eq_univ_sdiff, w.im_sdiff]; exact congrArg (· \ w.im P) w.im_univ
    exact this.trans e.le
  · intro Q _ Q' _ h
    exact image_injective w.inj h
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_coe.1 hA)
    refine ⟨univ.filter fun i => (w i : α) ∈ A, ?_, ?_⟩
    all_goals
      have e : w.im (univ.filter fun i => (w i : α) ∈ A) = A := by
        ext x
        simp only [Od.im, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, h, rfl⟩; exact h
        · intro hx
          refine ⟨w.symm ⟨x, (mem_sdiff.1 (h1 hx)).1⟩, ?_, ?_⟩ <;> simp [hx]
    · refine mem_coe.2 (mem_powersetCard.2 ⟨?_, by rw [← w.card_im, e, h2]⟩)
      intro i hi
      rw [mem_compl]; intro hP
      exact (mem_sdiff.1 (h1 (mem_filter.1 hi).2)).2 (w.mem_im.2 hP)
    · exact e

theorem dis2_im (w : Od U) (w' : Od V) (P : Finset (Fin U.card)) (S : Finset (Fin V.card)) (q q' : ℕ) (ψ : Finset α → Finset α → ℝ) :
    dis2 U V q q' ψ (w.im P) (w'.im S) = 𝔼 Q ∈ powersetCard q Pᶜ, 𝔼 T ∈ powersetCard q' Sᶜ, ψ (w.im Q) (w'.im T) := by
  unfold dis2
  rw [expect_compl w P q fun A => 𝔼 B ∈ powersetCard q' (V \ w'.im S), ψ A B]
  exact expect_congr rfl fun Q _ => expect_compl w' S q' fun B => ψ (w.im Q) B

theorem E2_congr_law {P Q Q₀ : Finset (Fin U.card)} {S T T₀ : Finset (Fin V.card)} (hq : Q.card = Q₀.card) (ht : T.card = T₀.card)
    (dT : Disjoint S T) (dT₀ : Disjoint S T₀) (φ ψ : Finset α → Finset α → ℝ) :
    E2 U V (fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T)) = E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T₀) := by
  unfold E2
  refine expect_congr rfl fun w _ => ?_
  rw [expect_dis dT fun X Y => φ (w.im P) X * ψ (w.im Q) Y, expect_dis dT₀ fun X Y => φ (w.im P) X * ψ (w.im Q) Y, ht]

/-- one common label on the first side -/
theorem pair_change {p₁ : ℝ} (hp : 0 < p₁) (hU : 0 < U.card) {P Q Q₀ : Finset (Fin U.card)} {S T T₀ : Finset (Fin V.card)}
    (hq : Q.card = Q₀.card) (ht : T.card = T₀.card) (dT : Disjoint S T) (dT₀ : Disjoint S T₀) (dQ₀ : Disjoint P Q₀) (hQ : (P ∩ Q).card ≤ 1)
    (hP1 : p₁ * U.card ≤ P.card) (hQ1 : p₁ * U.card ≤ Q₀.card) (hPQ : (P.card : ℝ) + Q₀.card + p₁ * U.card ≤ U.card)
    (φ ψ : Finset α → Finset α → ℝ) :
    |E2 U V (fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T)) - E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)| ≤
      1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2)) := by
  have hC : 0 ≤ 1 / (p₁ ^ 4 * U.card) := by positivity
  rw [E2_congr_law hq ht dT dT₀ φ ψ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hQ with h0 | h1
  · have dQ : Disjoint P Q := disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h0)
    have : E2 U V (fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T₀)) = E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀) := by
      rw [E2_comm, E2_comm]
      refine expect_congr rfl fun w' _ => ?_
      rw [expect_dis dQ fun X Y => φ X (w'.im S) * ψ Y (w'.im T₀), expect_dis dQ₀ fun X Y => φ X (w'.im S) * ψ Y (w'.im T₀), hq]
    rw [this, sub_self, abs_zero]
    positivity
  rw [← E2_sub, E2_comm]
  set C := 1 / (p₁ ^ 4 * U.card)
  have step : ∀ w' : Od V, |𝔼 w : Od U, (φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T₀) - φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀))| ≤
      C * (√(𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2) * √(𝔼 w : Od U, ψ (w.im Q₀) (w'.im T₀) ^ 2)) := fun w' => by
    simp only [← mul_sub]
    exact decor hp hU dQ₀ h1 hq hP1 hQ1 hPQ (fun X => φ X (w'.im S)) fun Y => ψ Y (w'.im T₀)
  refine (abs_expect_le _ _).trans ((expect_le_expect fun w' _ => step w').trans ?_)
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have cs := abs_expect_mul_le (univ : Finset (Od V)) (fun w' => √(𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2))
    fun w' => √(𝔼 w : Od U, ψ (w.im Q₀) (w'.im T₀) ^ 2)
  refine (le_abs_self _).trans (cs.trans (le_of_eq ?_))
  have q1 : ∀ w' : Od V, √(𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2) ^ 2 = 𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2 := fun w' =>
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have q2 : ∀ w' : Od V, √(𝔼 w : Od U, ψ (w.im Q₀) (w'.im T₀) ^ 2) ^ 2 = 𝔼 w : Od U, ψ (w.im Q₀) (w'.im T₀) ^ 2 := fun w' =>
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  simp only [q1, q2]
  rw [← E2_comm fun w w' => φ (w.im P) (w'.im S) ^ 2, ← E2_comm fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2]

/-- the mean over a disjoint partner, against a function of a row whose sets contain the sets of the mean up to one inside label -/
theorem dis2_near {p₁ : ℝ} (hp : 0 < p₁) (hU : 0 < U.card) {P P' Q₀ : Finset (Fin U.card)} {S S' T₀ : Finset (Fin V.card)}
    (hP' : (P \ P').card ≤ 1) (hS' : S ⊆ S') (dT₀ : Disjoint S T₀) (dQ₀ : Disjoint P Q₀) (hP'P : P' ⊆ P) (hcS : T₀.card + S'.card ≤ V.card)
    (hP1 : p₁ * U.card ≤ P.card) (hQ1 : p₁ * U.card ≤ Q₀.card) (hPQ : (P.card : ℝ) + Q₀.card + p₁ * U.card ≤ U.card)
    (φ ψ : Finset α → Finset α → ℝ) :
    |E2 U V (fun w w' => φ (w.im P) (w'.im S) * dis2 U V Q₀.card T₀.card ψ (w.im P') (w'.im S')) -
        E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)| ≤
      1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2)) := by
  set C := 1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2))
  set A := E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)
  have n1 : (powersetCard Q₀.card P'ᶜ).Nonempty := powersetCard_nonempty.2 (card_le_card fun x hx => by
    rw [mem_compl]; intro h; exact disjoint_left.1 dQ₀ (hP'P h) hx)
  have n2 : (powersetCard T₀.card S'ᶜ).Nonempty := powersetCard_nonempty.2 (by rw [card_compl, Fintype.card_fin]; omega)
  have e : E2 U V (fun w w' => φ (w.im P) (w'.im S) * dis2 U V Q₀.card T₀.card ψ (w.im P') (w'.im S')) =
      𝔼 Q ∈ powersetCard Q₀.card P'ᶜ, 𝔼 T ∈ powersetCard T₀.card S'ᶜ, E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T) := by
    simp only [dis2_im, mul_expect, E2]
    rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
    refine expect_congr rfl fun Q _ => ?_
    rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
  have e2 : A = 𝔼 Q ∈ powersetCard Q₀.card P'ᶜ, 𝔼 T ∈ powersetCard T₀.card S'ᶜ, A := by rw [expect_const n2, expect_const n1]
  have e3 : C = 𝔼 Q ∈ powersetCard Q₀.card P'ᶜ, 𝔼 T ∈ powersetCard T₀.card S'ᶜ, C := by rw [expect_const n2, expect_const n1]
  rw [e, e2, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  rw [e3]
  refine (abs_expect_le _ _).trans (expect_le_expect fun Q hQ => (abs_expect_le _ _).trans (expect_le_expect fun T hT => ?_))
  obtain ⟨q1, q2⟩ := mem_powersetCard.1 hQ
  obtain ⟨t1, t2⟩ := mem_powersetCard.1 hT
  refine pair_change hp hU q2 t2 ?_ dT₀ dQ₀ ?_ hP1 hQ1 hPQ φ ψ
  · exact disjoint_left.2 fun x hx hxT => mem_compl.1 (t1 hxT) (hS' hx)
  · refine (card_le_card fun x hx => ?_).trans hP'
    obtain ⟨x1, x2⟩ := mem_inter.1 hx
    exact mem_sdiff.2 ⟨x1, mem_compl.1 (q1 x2)⟩

end Last
