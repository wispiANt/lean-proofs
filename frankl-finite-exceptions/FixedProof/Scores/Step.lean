module

public import FixedProof.Scores.L39D

@[expose] public section

/-!
# One step of the chain: second moments

For 43(a) no maximal inequality is needed: the plain second moment of `F(X_j) - F(X_{j-1})` follows from Lemma 24(c) on both sides.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

/-- the numbers with room on the outside too -/
structure NumO (r M N : ℕ) (B L κ e : ℤ) (p₁ : ℝ) (R : ℤ) : Prop extends Num r M N B L κ e p₁ R where
  k1' : p₁ * N + R + B ≤ e
  k2' : (r - 1) * e + p₁ * N + R + B ≤ N

theorem E2_swap (F : Od U → Od V → ℝ) : E2 V U (fun w' w => F w w') = E2 U V F := (E2_comm F).symm

theorem dis2_swap (q q' : ℕ) (ψ : Finset α → Finset α → ℝ) (X Y : Finset α) : dis2 V U q' q (fun B A => ψ A B) Y X = dis2 U V q q' ψ X Y :=
  expect_comm _ _ _

/-- a function of a row against the mean over a disjoint partner -/
theorem dis2_exact {P Q₀ : Finset (Fin U.card)} {S T₀ : Finset (Fin V.card)} (dQ : Disjoint P Q₀) (dT : Disjoint S T₀) (φ ψ : Finset α → Finset α → ℝ) :
    E2 U V (fun w w' => φ (w.im P) (w'.im S) * dis2 U V Q₀.card T₀.card ψ (w.im P) (w'.im S)) =
      E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀) := by
  have n1 : (powersetCard Q₀.card Pᶜ).Nonempty := ⟨Q₀, mem_powersetCard.2 ⟨fun x hx => mem_compl.2 fun h => disjoint_left.1 dQ h hx, rfl⟩⟩
  have n2 : (powersetCard T₀.card Sᶜ).Nonempty := ⟨T₀, mem_powersetCard.2 ⟨fun x hx => mem_compl.2 fun h => disjoint_left.1 dT h hx, rfl⟩⟩
  have e : E2 U V (fun w w' => φ (w.im P) (w'.im S) * dis2 U V Q₀.card T₀.card ψ (w.im P) (w'.im S)) =
      𝔼 Q ∈ powersetCard Q₀.card Pᶜ, 𝔼 T ∈ powersetCard T₀.card Sᶜ, E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T) := by
    simp only [dis2_im, mul_expect, E2]
    rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
    refine expect_congr rfl fun Q _ => ?_
    rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
  rw [e, ← expect_const n1 (E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀))]
  refine expect_congr rfl fun Q hQ => ?_
  rw [← expect_const n2 (E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀))]
  refine expect_congr rfl fun T hT => ?_
  obtain ⟨q1, q2⟩ := mem_powersetCard.1 hQ
  obtain ⟨t1, t2⟩ := mem_powersetCard.1 hT
  have dQ' : Disjoint P Q := disjoint_left.2 fun x h hx => mem_compl.1 (q1 hx) h
  have dT' : Disjoint S T := disjoint_left.2 fun x h hx => mem_compl.1 (t1 hx) h
  rw [E2_congr_law q2 t2 dT' dT φ ψ, E2_comm, E2_comm]
  refine expect_congr rfl fun w' _ => ?_
  rw [expect_dis dQ' fun X Y => φ X (w'.im S) * ψ Y (w'.im T₀), expect_dis dQ fun X Y => φ X (w'.im S) * ψ Y (w'.im T₀), q2]

theorem expect_sq_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) : (𝔼 i ∈ s, g i) ^ 2 ≤ 𝔼 i ∈ s, g i ^ 2 := by
  have := expect_mul_sq_le s g fun _ => 1
  simpa [expect_const hs] using this

/-- Jensen for the mean over a partner -/
theorem dis2_sq {q q' : ℕ} {X Y : Finset α} (h1 : q ≤ (U \ X).card) (h2 : q' ≤ (V \ Y).card) (ψ : Finset α → Finset α → ℝ) :
    dis2 U V q q' ψ X Y ^ 2 ≤ dis2 U V q q' (fun A A' => ψ A A' ^ 2) X Y :=
  (expect_sq_le (powersetCard_nonempty.2 h1) _).trans (expect_le_expect fun _ _ => expect_sq_le (powersetCard_nonempty.2 h2) _)

/-- the position data used for a row of offset `j` and a partner of offset `l` -/
theorem Num.pos (hn : Num r U.card V.card B L κ e p₁ R) {j l : ℤ} (hj : |j| ≤ B + 1) (hl : |l| ≤ B) :
    ∃ (Q₀ : Finset (Fin U.card)) (T₀ : Finset (Fin V.card)), Disjoint (pI U κ j) Q₀ ∧ Disjoint (pO V e j) T₀ ∧
      Q₀.card = (pI U κ l).card ∧ T₀.card = (pO V e l).card ∧ ((pI U κ j).card : ℤ) = κ + j ∧ ((pO V e j).card : ℤ) = e - j ∧
      (Q₀.card : ℤ) = κ + l ∧ (T₀.card : ℤ) = e - l := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hn.room.one hj (by linarith : |l| ≤ B + 1)
  have cQ : ((iv U.card (κ + j) (κ + j + κ + l)).card : ℤ) = κ + l := by rw [card_iv a1 (by linarith) (by linarith)]; ring
  have cT : ((iv V.card (e - j) (e - j + e - l)).card : ℤ) = e - l := by rw [card_iv a2 (by linarith) (by linarith)]; ring
  refine ⟨iv U.card (κ + j) (κ + j + κ + l), iv V.card (e - j) (e - j + e - l), iv_disj le_rfl, iv_disj le_rfl, ?_, ?_, ?_, ?_, cQ, cT⟩
  · zify; rw [cQ, pI, card_iv le_rfl a3 (by linarith)]; ring
  · zify; rw [cT, pO, card_iv le_rfl a4 (by linarith)]; ring
  · rw [pI, card_iv le_rfl a1 (by linarith)]; ring
  · rw [pO, card_iv le_rfl a2 (by linarith)]; ring

theorem ev_sq (hn : Num r U.card V.card B L κ e p₁ R) {j l : ℤ} (hj : |j| ≤ B + 1) (hl : |l| ≤ B) :
    E2 U V (fun w w' => ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) ^ 2) ≤ err U V f κ e l := by
  obtain ⟨Q₀, T₀, dQ, dT, q, t, c1, c2, c3, c4⟩ := hn.pos hj hl
  have s1 := card_union_of_disjoint dQ
  have s2 := card_union_of_disjoint dT
  have s3 := card_le_univ (pI U κ j ∪ Q₀)
  have s4 := card_le_univ (pO V e j ∪ T₀)
  rw [Fintype.card_fin] at s3 s4
  have := dis2_mean (U := U) (V := V) (P := pI U κ j) (S := pO V e j) (Q₀ := Q₀) (T₀ := T₀) (by omega) (by omega)
    fun A A' => (ii (f l A A') - st l) ^ 2
  have e2 : E2 U V (fun w w' => (ii (f l (w.im Q₀) (w'.im T₀)) - st l) ^ 2) = err U V f κ e l := by
    rw [err_def]; exact E2_row q t fun X Y => (ii (f l X Y) - st l) ^ 2
  rw [← e2, ← this]
  refine E2_mono fun w w' => ?_
  unfold ev
  rw [← q, ← t]
  refine dis2_sq ?_ ?_ _
  · have := card_sdiff_add_card_eq_card (w.im_sub (pI U κ j)); have := w.card_im (pI U κ j); omega
  · have := card_sdiff_add_card_eq_card (w'.im_sub (pO V e j)); have := w'.card_im (pO V e j); omega

set_option maxHeartbeats 1000000 in
/-- one step of the row downwards, tested by functions of the lower row -/
theorem cross_step' (hn : NumO r U.card V.card B L κ e p₁ R) {j l : ℤ} (hj : |j| ≤ B) (hl : |l| ≤ B) (φ : Finset α → Finset α → ℝ) :
    |E2 U V fun w w' => φ (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))) *
        (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))))| ≤
      2 / (p₁ ^ 4 * V.card) * (√(E2 U V fun w w' => φ (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))) ^ 2) * √(err U V f κ e l)) := by
  have hB := hn.LB.1
  have hj1 : |j - 1| ≤ B + 1 := by have := abs_sub j 1; simp only [abs_one] at this; linarith
  obtain ⟨Q₀, T₀, dQ, dT, q, t, c1, c2, c3, c4⟩ := hn.toNum.pos hj1 hl
  obtain ⟨-, -, -, -, -, -, d1, d2, -⟩ := hn.toNum.pos (show |j| ≤ B + 1 by linarith) hl
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hn.toNum.room.one (show |j| ≤ B + 1 by linarith) (by linarith : |l| ≤ B + 1)
  obtain ⟨j1, j2⟩ := abs_le.1 hj
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hr3 : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
  have hR := hn.hR
  have k1' := hn.k1'
  have k2' := hn.k2'
  have rB : 0 ≤ (r : ℤ) * B := by positivity
  have pV : 0 ≤ p₁ * V.card := by have := hn.hp; positivity
  have hBr : B ≤ r * B := by nlinarith
  have e0 : 0 ≤ e := by linarith [hn.e1]
  have V0 : 0 < V.card := by omega
  set P := pI U κ (j - 1) with hP
  set S := pO V e (j - 1) with hS
  let ψ : Finset α → Finset α → ℝ := fun A A' => ii (f l A A') - st l
  have hψ : E2 V U (fun w' w => ψ (w.im Q₀) (w'.im T₀) ^ 2) = err U V f κ e l := by
    rw [E2_swap fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2, err_def]; exact E2_row q t fun X Y => (ii (f l X Y) - st l) ^ 2
  have cS : (S.card : ℝ) = e - j + 1 := by have : (S.card : ℤ) = e - j + 1 := by rw [c2]; ring
                                           exact_mod_cast this
  have cT : (T₀.card : ℝ) = e - l := by exact_mod_cast c4
  have r1 : -(R : ℝ) ≤ -j + 1 ∧ -(R : ℝ) ≤ -l ∧ -(j : ℝ) - l + 1 ≤ R := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> linarith
  obtain ⟨r1, r2, r3⟩ := r1
  have eR : (2 : ℝ) * e ≤ (r - 1) * e := by exact_mod_cast (by nlinarith : 2 * e ≤ ((r : ℤ) - 1) * e)
  have BR : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have near : ∀ (P' : Finset (Fin U.card)) (S' : Finset (Fin V.card)), S' ⊆ S → (S \ S').card ≤ 1 → P ⊆ P' → Q₀.card + P'.card ≤ U.card →
      |E2 U V (fun w w' => φ (w.im P) (w'.im S) * ev U V f κ e l (w.im P') (w'.im S')) -
        E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)| ≤
      1 / (p₁ ^ 4 * V.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(err U V f κ e l)) := by
    intro P' S' h1 h2 h3 h4
    have := dis2_near (U := V) (V := U) hn.hp V0 h2 h3 dQ dT h1 h4 (by rw [cS]; linarith) (by rw [cT]; linarith) (by rw [cS, cT]; linarith)
      (fun Y X => φ X Y) fun Y X => ψ X Y
    rw [hψ, E2_swap fun w w' => φ (w.im P) (w'.im S) ^ 2, E2_swap fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)] at this
    simp only [dis2_swap] at this
    rw [E2_swap fun w w' => φ (w.im P) (w'.im S) * dis2 U V Q₀.card T₀.card ψ (w.im P') (w'.im S')] at this
    unfold ev
    rwa [q, t] at this
  have n1 := near P S subset_rfl (by simp) subset_rfl (by zify; rw [c3, c1]; linarith)
  have n2 := near (pI U κ j) (pO V e j) (iv_sub (by linarith))
    (by
      have : S \ pO V e j = iv V.card (e - j) (e - j + 1) := by
        rw [hS, pO, pO, iv_sdiff (by linarith)]; congr 1; ring
      have c := card_iv (N := V.card) (lo := e - j) (hi := e - j + 1) a2 (by linarith) (by linarith)
      rw [this]; omega) (iv_sub (by linarith)) (by zify; rw [c3, d1]; linarith)
  simp only [mul_sub, E2_sub]
  refine (abs_sub_le _ (E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)) _).trans ?_
  rw [abs_sub_comm] at n1
  refine (add_le_add n2 n1).trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
/-- the second moment of one step -/
theorem ev_step_sq (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) {j l : ℤ} (hj : |j| ≤ B) (hl : |l| ≤ B) :
    E2 U V (fun w w' => (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1)))) ^ 2) ≤
      6 / (p₁ ^ 4 * U.card) * err U V f κ e l := by
  have hB := hn.LB.1
  have hj1 : |j - 1| ≤ B + 1 := by have := abs_sub j 1; simp only [abs_one] at this; linarith
  have hR := hn.hR
  have k2 := hn.k2
  have hp := hn.hp
  have U0 : 0 < U.card := by
    by_contra hcon
    have h0 : U.card = 0 := by omega
    have k1 := hn.k1
    rw [h0] at k1 k2
    have rB : 0 ≤ (r : ℤ) * B := by positivity
    have : (0 : ℤ) ≤ κ := by
      have : R + B ≤ κ := by have : (R : ℝ) + B ≤ κ := by simpa using k1
                             exact_mod_cast this
      linarith
    have : 0 ≤ (r : ℤ) * κ := by positivity
    push_cast at k2; linarith
  have V0 : 0 < V.card := by omega
  set E := err U V f κ e l
  have E0 : 0 ≤ E := err_nonneg l
  have s1 := (abs_le.1 (cross_step (f := f) hn.room U0 hj hl fun X Y => ev U V f κ e l X Y)).2
  have s2 := (abs_le.1 (cross_step' (f := f) hn hj hl fun X Y => ev U V f κ e l X Y)).1
  have q1 : √(E2 U V fun w w' => ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) ^ 2) * √E ≤ E := by
    calc _ ≤ √E * √E := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ev_sq hn.toNum (by linarith) hl)) (Real.sqrt_nonneg _)
      _ = E := Real.mul_self_sqrt E0
  have q2 : √(E2 U V fun w w' => ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))) ^ 2) * √E ≤ E := by
    calc _ ≤ √E * √E := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ev_sq hn.toNum hj1 hl)) (Real.sqrt_nonneg _)
      _ = E := Real.mul_self_sqrt E0
  have Ur : (0 : ℝ) < U.card := by exact_mod_cast U0
  have Vr : (0 : ℝ) < V.card := by exact_mod_cast V0
  have t1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 2 / (p₁ ^ 4 * (U.card : ℝ)) by positivity)
  have t2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 / (p₁ ^ 4 * (V.card : ℝ)) by positivity)
  have t3 : 2 / (p₁ ^ 4 * (V.card : ℝ)) ≤ 4 / (p₁ ^ 4 * U.card) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hUV
    have : 0 < p₁ ^ 4 := by positivity
    nlinarith
  have t4 := mul_le_mul_of_nonneg_right t3 E0
  have e : (fun (w : Od U) (w' : Od V) => (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1)))) ^ 2) =
      fun (w : Od U) (w' : Od V) => ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) *
          (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1)))) -
        ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1))) *
          (ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j)) - ev U V f κ e l (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1)))) := by
    funext w w'; ring
  rw [e, E2_sub]
  have : 6 / (p₁ ^ 4 * (U.card : ℝ)) * E = 2 / (p₁ ^ 4 * U.card) * E + 4 / (p₁ ^ 4 * U.card) * E := by ring
  linarith

end Last
