module

public import FixedProof.Scores.Cross

@[expose] public section

/-!
# A function of a row at its cutoff and a disjoint partner

`co` is the clipped cutoff `T` of a chain, `XT`, `YT` the row at the cutoff. `Ev ω X Y` is the mean of `Σ_l ω_l (f_l - s_l)` over a partner
chain disjoint from `X`, `Y`. By `cross` its mean at the row `X_T` is the mean at the rank zero, up to `O(1/M)`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop}

/-- the positions of a row of offset `l`, inside and outside -/
def pI (U : Finset α) (κ l : ℤ) : Finset (Fin U.card) := iv _ 0 (κ + l)
def pO (V : Finset α) (e l : ℤ) : Finset (Fin V.card) := iv _ 0 (e - l)

theorem Pre_zero {l : ℤ} {w : Od U} {w' : Od V} : Pre f κ e 0 l w w' ↔ f l (w.im (pI U κ l)) (w'.im (pO V e l)) := by
  simp [Pre, G, pI, pO]

/-- the clipped cutoff of a chain -/
noncomputable def co (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) (w : Od U) (w' : Od V) : ℤ :=
  cut (fun l => f l (w.im (pI U κ l)) (w'.im (pO V e l))) (-B) L

theorem mT_co : mT U V f κ e B L = E2 U V fun w w' => (co f κ e B L w w' : ℝ) := by
  unfold mT co; simp only [Pre_zero]

theorem co_step (h : Nest V B L f) {p₁ : ℝ} {R : ℤ} (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (w : Od U) (w' : Od V) :
    ∀ j, -B < j - 1 → j ≤ L → f j (w.im (pI U κ j)) (w'.im (pO V e j)) → f (j - 1) (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))) := by
  intro j h1 h2 h3
  have := pre_step h hr (c := 0) (by omega) w w' j (by push_cast; linarith) (by push_cast; linarith [hr.hLB]) (Pre_zero.2 h3)
  exact Pre_zero.1 this

variable {p₁ : ℝ} {R : ℤ}

/-- the numbers used below -/
theorem Room.one (hr : Room 1 U.card V.card B L κ e 0 p₁ R) {j l : ℤ} (hj : |j| ≤ B + 1) (hl : |l| ≤ B + 1) :
    0 ≤ κ + j ∧ 0 ≤ e - j ∧ 0 ≤ κ + l ∧ 0 ≤ e - l ∧ κ + j + κ + l + 1 ≤ U.card ∧ e - j + e - l + 1 ≤ V.card ∧
      p₁ * U.card ≤ (κ : ℝ) + j ∧ p₁ * U.card ≤ (κ : ℝ) + l ∧ ((κ : ℝ) + j) + (κ + l) + p₁ * U.card ≤ U.card := by
  obtain ⟨hB, hL, hLB, hR, hp, k1, k2, e1, e2⟩ := hr
  rw [abs_zero] at hR
  push_cast at hR k2 e2
  obtain ⟨j1, j2⟩ := abs_le.1 hj
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hM : 0 ≤ p₁ * U.card := by positivity
  have hκR : R ≤ κ := by have : (R : ℝ) ≤ κ := by linarith
                         exact_mod_cast this
  have hU2 : 2 * κ + R ≤ U.card := by
    have : (2 : ℝ) * κ + R ≤ U.card := by linarith
    exact_mod_cast this
  have r1 : -(R : ℝ) ≤ j ∧ -(R : ℝ) ≤ l ∧ (j : ℝ) + l ≤ R := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> linarith
  obtain ⟨r1, r2, r3⟩ := r1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- the mean of `f_l - s_l` over a partner disjoint from `X`, `Y` -/
noncomputable def ev (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e l : ℤ) (X Y : Finset α) : ℝ :=
  dis2 U V (pI U κ l).card (pO V e l).card (fun A A' => ii (f l A A') - st l) X Y

theorem E2_pc (P : Finset (Fin U.card)) (Q : Finset (Fin V.card)) (F : Finset α → Finset α → ℝ) :
    E2 U V (fun w w' => F (w.im P) (w'.im Q)) = 𝔼 X ∈ powersetCard P.card U, 𝔼 Y ∈ powersetCard Q.card V, F X Y := by
  unfold E2
  rw [← expect_im P fun X => 𝔼 Y ∈ powersetCard Q.card V, F X Y]
  exact expect_congr rfl fun w _ => expect_im Q fun Y => F (w.im P) Y

theorem err_def (l : ℤ) : err U V f κ e l = E2 U V fun w w' => (ii (f l (w.im (pI U κ l)) (w'.im (pO V e l))) - st l) ^ 2 := rfl

/-- the partner, averaged over the row, is uniform -/
theorem dis2_mean {P : Finset (Fin U.card)} {S : Finset (Fin V.card)} {Q₀ : Finset (Fin U.card)} {T₀ : Finset (Fin V.card)}
    (h1 : Q₀.card + P.card ≤ U.card) (h2 : T₀.card + S.card ≤ V.card) (ψ : Finset α → Finset α → ℝ) :
    E2 U V (fun w w' => dis2 U V Q₀.card T₀.card ψ (w.im P) (w'.im S)) = E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) := by
  have n1 : (powersetCard Q₀.card Pᶜ).Nonempty := powersetCard_nonempty.2 (by rw [card_compl, Fintype.card_fin]; omega)
  have n2 : (powersetCard T₀.card Sᶜ).Nonempty := powersetCard_nonempty.2 (by rw [card_compl, Fintype.card_fin]; omega)
  have e : E2 U V (fun w w' => dis2 U V Q₀.card T₀.card ψ (w.im P) (w'.im S)) =
      𝔼 Q ∈ powersetCard Q₀.card Pᶜ, 𝔼 T ∈ powersetCard T₀.card Sᶜ, E2 U V fun w w' => ψ (w.im Q) (w'.im T) := by
    simp only [dis2_im, E2]
    rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
    refine expect_congr rfl fun Q _ => ?_
    rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
  rw [e, expect_congr rfl fun Q hQ => expect_congr rfl fun T hT =>
    E2_row (mem_powersetCard.1 hQ).2 (mem_powersetCard.1 hT).2 ψ, expect_const n2, expect_const n1]

/-- one step of the row against one layer of the partner -/
theorem cross_step (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (hU : 0 < U.card) {j l : ℤ} (hj : |j| ≤ B) (hl : |l| ≤ B) (φ : Finset α → Finset α → ℝ) :
    |E2 U V fun w w' => φ (w.im (pI U κ j)) (w'.im (pO V e j)) *
        (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))))| ≤
      2 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im (pI U κ j)) (w'.im (pO V e j)) ^ 2) * √(err U V f κ e l)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hr.one (j := j) (l := l) (by linarith) (by linarith)
  have a1' := (hr.one (j := j - 1) (l := l) (by have := abs_sub j 1; simp only [abs_one] at this; linarith) (by linarith)).1
  set Q₀ := iv U.card (κ + j) (κ + j + κ + l) with hQ₀
  set T₀ := iv V.card (e - j) (e - j + e - l) with hT₀
  set P := pI U κ j with hP
  set S := pO V e j with hS
  have cP : (P.card : ℤ) = κ + j := by rw [hP, pI, card_iv le_rfl a1 (by linarith)]; ring
  have cS : (S.card : ℤ) = e - j := by rw [hS, pO, card_iv le_rfl a2 (by linarith)]; ring
  have cS' : ((pO V e (j - 1)).card : ℤ) = e - j + 1 := by rw [pO, card_iv le_rfl (by linarith) (by linarith)]; ring
  have cQ : (Q₀.card : ℤ) = κ + l := by rw [hQ₀, card_iv a1 (by linarith) (by linarith)]; ring
  have cT : (T₀.card : ℤ) = e - l := by rw [hT₀, card_iv a2 (by linarith) (by linarith)]; ring
  have cQ' : (pI U κ l).card = Q₀.card := by zify; rw [cQ, pI, card_iv le_rfl a3 (by linarith)]; ring
  have cT' : (pO V e l).card = T₀.card := by zify; rw [cT, pO, card_iv le_rfl a4 (by linarith)]; ring
  have dPQ : Disjoint P Q₀ := iv_disj le_rfl
  have dST : Disjoint S T₀ := iv_disj le_rfl
  let ψ : Finset α → Finset α → ℝ := fun A A' => ii (f l A A') - st l
  have hψ : E2 U V (fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2) = err U V f κ e l :=
    err_eq (f := f) (κ := κ) (e := e) (l := l) (s := κ + j) (s' := e - j) a1 a2 a3 a4 (by linarith) (by linarith)
  have cPr : (P.card : ℝ) = κ + j := by exact_mod_cast cP
  have cQr : (Q₀.card : ℝ) = κ + l := by exact_mod_cast cQ
  have near : ∀ (P' : Finset (Fin U.card)) (S' : Finset (Fin V.card)), P' ⊆ P → (P \ P').card ≤ 1 → S ⊆ S' → T₀.card + S'.card ≤ V.card →
      |E2 U V (fun w w' => φ (w.im P) (w'.im S) * ev U V f κ e l (w.im P') (w'.im S')) -
        E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)| ≤
      1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(err U V f κ e l)) := by
    intro P' S' h1 h2 h3 h4
    have := dis2_near hr.hp hU h2 h3 dST dPQ h1 h4 (by rw [cPr]; linarith) (by rw [cQr]; linarith) (by rw [cPr, cQr]; linarith) φ ψ
    rw [hψ] at this
    unfold ev
    rwa [cQ', cT']
  have n1 := near P S subset_rfl (by simp) subset_rfl (by omega)
  have n2 := near (pI U κ (j - 1)) (pO V e (j - 1)) (iv_sub (by linarith))
    (by
      have : P \ pI U κ (j - 1) = iv U.card (κ + j - 1) (κ + j) := by
        rw [hP, pI, pI, iv_sdiff (by linarith)]; congr 1; ring
      have c := card_iv (N := U.card) (lo := κ + j - 1) (hi := κ + j) (by linarith) (by linarith) (by linarith)
      rw [this]; omega) (iv_sub (by linarith)) (by omega)
  simp only [mul_sub, E2_sub]
  refine (abs_sub_le _ (E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)) _).trans ?_
  rw [abs_sub_comm] at n2
  refine (add_le_add n1 n2).trans (le_of_eq ?_)
  ring

/-- the mean of `Σ_l ω_l (f_l - s_l)` over a partner disjoint from `X`, `Y` -/
noncomputable def Ev (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) (ω : ℤ → ℝ) (X Y : Finset α) : ℝ :=
  ∑ l ∈ Ioc (-B) L, ω l * ev U V f κ e l X Y

/-- `Ev` at the row given by the cutoff of its chain -/
theorem cross (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (hU : 0 < U.card) (ω : ℤ → ℝ) :
    |E2 U V (fun w w' => Ev U V f κ e B L ω (w.im (pI U κ (co f κ e B L w w'))) (w'.im (pO V e (co f κ e B L w w')))) -
        ∑ l ∈ Ioc (-B) L, ω l * E2 U V fun w w' => ii (f l (w.im (pI U κ l)) (w'.im (pO V e l))) - st l| ≤
      2 / (p₁ ^ 4 * U.card) * (∑ j ∈ Ioc (-B) L, √(err U V f κ e j)) * ∑ l ∈ Ioc (-B) L, |ω l| * √(err U V f κ e l) := by
  have hB := hr.hB
  have hl : ∀ l ∈ Ioc (-B) L, |l| ≤ B := by
    intro l hl
    have := mem_Ioc.1 hl
    exact abs_le.2 ⟨by linarith, by linarith [hr.hLB]⟩
  let g : ℤ → Od U → Od V → ℝ := fun j w w' => Ev U V f κ e B L ω (w.im (pI U κ j)) (w'.im (pO V e j))
  have base : E2 U V (g 0) = ∑ l ∈ Ioc (-B) L, ω l * E2 U V fun w w' => ii (f l (w.im (pI U κ l)) (w'.im (pO V e l))) - st l := by
    simp only [g, Ev]
    rw [E2_sum]
    refine sum_congr rfl fun l hl' => ?_
    rw [E2_mul]
    congr 1
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hr.one (j := 0) (l := l) (by simpa using by linarith) (by linarith [hl l hl'])
    refine dis2_mean (ψ := fun A A' => ii (f l A A') - st l) ?_ ?_
    · zify; rw [pI, pI, card_iv le_rfl a3 (by linarith), card_iv le_rfl a1 (by linarith)]; linarith
    · zify; rw [pO, pO, card_iv le_rfl a4 (by linarith), card_iv le_rfl a2 (by linarith)]; linarith
  have tel : ∀ w w', g (co f κ e B L w w') w w' = g 0 w w' + ∑ j ∈ Ioc (-B) L, ∑ l ∈ Ioc (-B) L, ω l *
      ((ii (f j (w.im (pI U κ j)) (w'.im (pO V e j))) - st j) *
        (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))))) := by
    intro w w'
    have := telesc (J := co f κ e B L w w') hB hr.hL (cut_ge _ _ _) (cut_le _ (by linarith [hr.hL])) fun j => g j w w'
    rw [sub_eq_iff_eq_add'] at this
    refine this.trans ?_
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_Ioc.1 hj
    have e1 : (if j ≤ co f κ e B L w w' then (1 : ℝ) else 0) = ii (f j (w.im (pI U κ j)) (w'.im (pO V e j))) := by
      unfold ii; exact if_congr (le_cut (co_step h hr w w') hj'.1 hj'.2) rfl rfl
    rw [e1]
    simp only [g, Ev]
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have : (fun w w' => Ev U V f κ e B L ω (w.im (pI U κ (co f κ e B L w w'))) (w'.im (pO V e (co f κ e B L w w')))) =
      fun w w' => g (co f κ e B L w w') w w' := rfl
  rw [this]
  simp only [tel]
  rw [E2_add, base, add_sub_cancel_left, E2_sum, mul_assoc, sum_mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [E2_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl' => ?_)
  rw [E2_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (cross_step hr hU (hl j hj) (hl l hl') fun X Y => ii (f j X Y) - st j) (abs_nonneg _)).trans (le_of_eq ?_)
  rw [← err_def]; ring

end Last
