module

public import FixedProof.Scores.Tail

@[expose] public section

/-!
# The greedy comparison for `a + 2` equal rows on two label sets

`greedy`: if two complementary groups of rows with the total offset `τ + 1` are accepted with probability at most `ε`, the mean cutoff `E T` of
a row satisfies `(a + 2) E T ≤ τ + O(θ (θ + |τ|) / |U|)`, up to terms with `ε`. The first `a + 1` rows are read from the left, the last one
from the right, so no labels have to be set aside.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop}

theorem im_right (w : Od U) {lo hi : ℤ} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi < U.card) :
    ∃ x ∈ U, x ∉ w.im (iv _ lo hi) ∧ x ∈ w.im (iv _ lo (hi + 1)) ∧ w.im (iv _ lo (hi + 1)) = insert x (w.im (iv _ lo hi)) ∧
      (w.im (iv _ lo (hi + 1))).erase x = w.im (iv _ lo hi) := by
  let i : Fin U.card := ⟨hi.toNat, by omega⟩
  have hi' : ((i : ℕ) : ℤ) = hi := Int.toNat_of_nonneg (by omega)
  have a1 : (w i : α) ∉ w.im (iv _ lo hi) := by rw [w.mem_im, mem_iv]; omega
  have a2 : w.im (iv _ lo (hi + 1)) = insert (w i : α) (w.im (iv _ lo hi)) := by
    have : iv U.card lo (hi + 1) = insert i (iv _ lo hi) := by
      ext j; simp only [mem_insert, mem_iv, Fin.ext_iff]; omega
    rw [this, Od.im, image_insert]; rfl
  exact ⟨w i, (w i).2, a1, by rw [a2]; exact mem_insert_self _ _, a2, by rw [a2, erase_insert a1]⟩

theorem im_left (w : Od U) {lo hi : ℤ} (h0 : 0 < lo) (h1 : lo ≤ hi) (h2 : hi ≤ U.card) :
    ∃ x ∈ U, x ∉ w.im (iv _ lo hi) ∧ x ∈ w.im (iv _ (lo - 1) hi) ∧ w.im (iv _ (lo - 1) hi) = insert x (w.im (iv _ lo hi)) ∧
      (w.im (iv _ (lo - 1) hi)).erase x = w.im (iv _ lo hi) := by
  let i : Fin U.card := ⟨(lo - 1).toNat, by omega⟩
  have hi' : ((i : ℕ) : ℤ) = lo - 1 := Int.toNat_of_nonneg (by omega)
  have a1 : (w i : α) ∉ w.im (iv _ lo hi) := by rw [w.mem_im, mem_iv]; omega
  have a2 : w.im (iv _ (lo - 1) hi) = insert (w i : α) (w.im (iv _ lo hi)) := by
    have : iv U.card (lo - 1) hi = insert i (iv _ lo hi) := by
      ext j; simp only [mem_insert, mem_iv, Fin.ext_iff]; omega
    rw [this, Od.im, image_insert]; rfl
  exact ⟨w i, (w i).2, a1, by rw [a2]; exact mem_insert_self _ _, a2, by rw [a2, erase_insert a1]⟩

/-- acceptance from the left is inherited by smaller offsets -/
theorem left_step (h : Nest V B L f) (a : ℕ) (w : Od U) (w' : Od V) {z p s s' p' : ℤ} (h0 : 0 ≤ s) (h0' : 0 ≤ s') (h1 : s < p) (h2 : p ≤ U.card)
    (h1' : s' ≤ p') (h2' : p' < V.card) (hG : G f κ e a z (w.im (iv _ s p)) (w'.im (iv _ s' p'))) :
    G f κ e a (z - 1) (w.im (iv _ s (p - 1))) (w'.im (iv _ s' (p' + 1))) := by
  obtain ⟨x, -, -, x2, -, x4⟩ := im_right w (lo := s) (hi := p - 1) h0 (by omega) (by omega)
  obtain ⟨y, y0, y1, -, y3, -⟩ := im_right w' (lo := s') (hi := p') h0' h1' h2'
  rw [sub_add_cancel] at x2 x4
  have := G_step h a z _ _ x y x2 y0 y1 hG
  rwa [x4, ← y3] at this

theorem right_step (h : Nest V B L f) (w : Od U) (w' : Od V) {z p s s' p' : ℤ} (h0 : 0 ≤ s) (h0' : 0 < s') (h1 : s < p) (h2 : p ≤ U.card)
    (h1' : s' ≤ p') (h2' : p' ≤ V.card) (hG : f z (w.im (iv _ s p)) (w'.im (iv _ s' p'))) :
    f (z - 1) (w.im (iv _ (s + 1) p)) (w'.im (iv _ (s' - 1) p')) := by
  obtain ⟨x, -, -, x2, -, x4⟩ := im_left w (lo := s + 1) (hi := p) (by omega) (by omega) (by omega)
  obtain ⟨y, y0, y1, -, y3, -⟩ := im_left w' (lo := s') (hi := p') h0' h1' h2'
  rw [add_sub_cancel_right] at x2 x4
  have := h.step z _ _ x y x2 y0 y1 hG
  rwa [x4, ← y3] at this

theorem down_closed {P : ℤ → Prop} {lo hi : ℤ} (h : ∀ j, lo < j - 1 → j ≤ hi → P j → P (j - 1)) :
    ∀ i j, lo < i → i ≤ j → j ≤ hi → P j → P i := by
  intro i j h1 h2 h3 h4
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  induction k with
  | zero => simpa using h4
  | succ k ih =>
    refine ih (by omega) (by push_cast at h3; omega) ?_
    have := h (i + ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) h3 h4
    rwa [show i + ((k + 1 : ℕ) : ℤ) - 1 = i + k by push_cast; ring] at this

/-- the largest accepted value in `(lo, hi]`, and `lo` if there is none -/
noncomputable def cut (P : ℤ → Prop) (lo hi : ℤ) : ℤ := lo + ((Ioc lo hi).filter P).card

theorem cut_ge (P : ℤ → Prop) (lo hi : ℤ) : lo ≤ cut P lo hi := le_add_of_nonneg_right (Nat.cast_nonneg _)
theorem cut_le (P : ℤ → Prop) {lo hi : ℤ} (h : lo ≤ hi) : cut P lo hi ≤ hi := by
  have := card_filter_le (Ioc lo hi) P
  rw [Int.card_Ioc] at this; unfold cut; omega
theorem le_cut {P : ℤ → Prop} {lo hi : ℤ} (h : ∀ j, lo < j - 1 → j ≤ hi → P j → P (j - 1)) {j : ℤ} (h1 : lo < j) (h2 : j ≤ hi) :
    j ≤ cut P lo hi ↔ P j := down_card P (down_closed h) h1 h2
theorem cut_cast (P : ℤ → Prop) (lo hi : ℤ) : (cut P lo hi : ℝ) = lo + ∑ l ∈ Ioc lo hi, ii (P l) := by
  unfold cut; push_cast; simp [ii]
theorem cut_self {P : ℤ → Prop} {lo hi : ℤ} (h : ∀ j, lo < j - 1 → j ≤ hi → P j → P (j - 1)) (h0 : lo ≤ hi) (hP : P lo) :
    P (cut P lo hi) := by
  rcases (cut_ge P lo hi).eq_or_lt with h1 | h1
  · rwa [← h1]
  · exact (le_cut h h1 (cut_le P h0)).1 le_rfl

/-- the space needed by the rows. `R` bounds all offsets. -/
structure Room (a : ℕ) (M N : ℕ) (B L κ e τ : ℤ) (p₁ : ℝ) (R : ℤ) : Prop where
  hB : 0 ≤ B
  hL : 0 ≤ L
  hLB : L ≤ B
  hR : 2 * (a + 2) * B + |τ| + a + 2 ≤ R
  hp : 0 < p₁
  k1 : p₁ * M + R ≤ κ
  k2 : (a + 1) * κ + R + p₁ * M ≤ M
  e1 : R ≤ e
  e2 : (a + 1) * e + R ≤ N

variable {a : ℕ} {τ R : ℤ} {p₁ : ℝ}

/-- a prefix of `c + 1` rows is accepted at the total offset `z` -/
def Pre (f : ℤ → Finset α → Finset α → Prop) (κ e : ℤ) (c : ℕ) (z : ℤ) (w : Od U) (w' : Od V) : Prop :=
  G f κ e c z (w.im (iv _ 0 ((c + 1) * κ + z))) (w'.im (iv _ 0 ((c + 1) * e - z)))

/-- a suffix of `c + 1` rows is accepted at the total offset `z` -/
def Suf (f : ℤ → Finset α → Finset α → Prop) (κ e : ℤ) (c : ℕ) (z : ℤ) (w : Od U) (w' : Od V) : Prop :=
  G f κ e c z (w.im (iv _ (U.card - (c + 1) * κ - z) U.card)) (w'.im (iv _ (V.card - (c + 1) * e + z) V.card))

/-- the row after a prefix of `c + 1` rows of offset `z`, at the offset `l` -/
def Row (f : ℤ → Finset α → Finset α → Prop) (κ e : ℤ) (c : ℕ) (z l : ℤ) (w : Od U) (w' : Od V) : Prop :=
  f l (w.im (iv _ ((c + 1) * κ + z) ((c + 1) * κ + z + κ + l))) (w'.im (iv _ ((c + 1) * e - z) ((c + 1) * e - z + e - l)))

/-- the mean cutoff of one row -/
noncomputable def mT (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) : ℝ :=
  E2 U V fun w w' => (cut (fun l => Pre f κ e 0 l w w') (-B) L : ℝ)

set_option maxHeartbeats 1000000 in
/-- the error of one change of the start -/
theorem start_change (hr : Room a U.card V.card B L κ e τ p₁ R) (hU : 0 < U.card) {c : ℕ} (hc : c + 1 ≤ a) {z l : ℤ} (hz : |z| ≤ (a + 1) * B)
    (hl : |l| ≤ B) :
    |E2 U V fun w w' => (ii (Pre f κ e c z w w') - st z) * (ii (Row f κ e c z l w w') - ii (Row f κ e c (z - 1) l w w'))| ≤
      1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => (ii (Pre f κ e c z w w') - st z) ^ 2) * √(err U V f κ e l)) := by
  obtain ⟨hB, hL, hLB, hR, hp, k1, k2, e1, e2⟩ := hr
  have hτ := abs_nonneg τ
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hc' : (c : ℤ) + 1 ≤ a := by exact_mod_cast hc
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hM : 0 < p₁ * U.card := by positivity
  have hκR : R ≤ κ := by have : (R : ℝ) ≤ κ := by linarith
                         exact_mod_cast this
  have hU2 : (a + 1) * κ + R ≤ U.card := by
    have : ((a : ℝ) + 1) * κ + R ≤ U.card := by linarith
    exact_mod_cast this
  have hRB : 2 * (a + 2) * B + a + 2 ≤ R := by linarith
  have haB : 0 ≤ (a : ℤ) * B := by positivity
  have hck : (c + 1) * κ ≤ a * κ := by nlinarith
  have hcκ : κ ≤ (c + 1) * κ := by nlinarith
  have hce : (c + 1) * e ≤ a * e := by nlinarith
  have hce' : e ≤ (c + 1) * e := by nlinarith
  -- the position sets
  set P := iv U.card 0 ((c + 1) * κ + z) with hP
  set Q := iv U.card ((c + 1) * κ + z) ((c + 1) * κ + z + κ + l) with hQ
  set Q' := iv U.card ((c + 1) * κ + (z - 1)) ((c + 1) * κ + (z - 1) + κ + l) with hQ'
  set S := iv V.card 0 ((c + 1) * e - z) with hS
  set T := iv V.card ((c + 1) * e - z) ((c + 1) * e - z + e - l) with hT
  set T' := iv V.card ((c + 1) * e - (z - 1)) ((c + 1) * e - (z - 1) + e - l) with hT'
  have cP : (P.card : ℤ) = (c + 1) * κ + z := by rw [hP, card_iv le_rfl (by linarith) (by linarith)]; ring
  have cQ : (Q.card : ℤ) = κ + l := by rw [hQ, card_iv (by linarith) (by linarith) (by linarith)]; ring
  have cQ' : (Q'.card : ℤ) = κ + l := by rw [hQ', card_iv (by linarith) (by linarith) (by linarith)]; ring
  have cT : (T.card : ℤ) = e - l := by rw [hT, card_iv (by linarith) (by linarith) (by linarith)]; ring
  have cT' : (T'.card : ℤ) = e - l := by rw [hT', card_iv (by linarith) (by linarith) (by linarith)]; ring
  have dPQ : Disjoint P Q := iv_disj le_rfl
  have dST : Disjoint S T := iv_disj le_rfl
  have dST' : Disjoint S T' := iv_disj (by linarith)
  have oPQ : (P ∩ Q').card = 1 := by
    have := iv_one (N := U.card) (lo := 0) (z := (c + 1) * κ + z) (hi := (c + 1) * κ + (z - 1) + κ + l) le_rfl (by linarith) (by linarith)
      (by linarith)
    rwa [show (c + 1) * κ + z - 1 = (c + 1) * κ + (z - 1) by ring] at this
  let φ : Finset α → Finset α → ℝ := fun X Y => ii (G f κ e c z X Y) - st z
  let ψ : Finset α → Finset α → ℝ := fun X Y => ii (f l X Y) - st l
  -- move the outside part of the second row back
  have m1 : E2 U V (fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q') (w'.im T')) =
      E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q') (w'.im T) := by
    unfold E2
    refine expect_congr rfl fun w _ => ?_
    rw [expect_dis dST' fun X Y => φ (w.im P) X * ψ (w.im Q') Y, expect_dis dST fun X Y => φ (w.im P) X * ψ (w.im Q') Y,
      show T'.card = T.card by omega]
  have m2 : E2 U V (fun w w' => (ii (Pre f κ e c z w w') - st z) * (ii (Row f κ e c z l w w') - ii (Row f κ e c (z - 1) l w w'))) =
      -E2 U V fun w w' => φ (w.im P) (w'.im S) * (ψ (w.im Q') (w'.im T) - ψ (w.im Q) (w'.im T)) := by
    have : (fun w w' => (ii (Pre f κ e c z w w') - st z) * (ii (Row f κ e c z l w w') - ii (Row f κ e c (z - 1) l w w'))) =
        fun (w : Od U) (w' : Od V) => φ (w.im P) (w'.im S) * ψ (w.im Q) (w'.im T) - φ (w.im P) (w'.im S) * ψ (w.im Q') (w'.im T') := by
      funext w w'
      simp only [φ, ψ, Pre, Row]; ring
    rw [this, E2_sub, m1, ← E2_sub, ← neg_one_mul, ← E2_mul]
    congr 1; funext w w'; ring
  rw [m2, abs_neg, E2_comm]
  set C := 1 / (p₁ ^ 4 * U.card)
  have hC : 0 ≤ C := by positivity
  have cPr : (P.card : ℝ) = (c + 1) * κ + z := by exact_mod_cast cP
  have cQr : (Q.card : ℝ) = κ + l := by exact_mod_cast cQ
  have b1 : (-(R : ℝ) + a + 2 ≤ z) ∧ (z : ℝ) + l + a + 1 ≤ R ∧ -(R : ℝ) ≤ l := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> nlinarith
  have hcκr : ((c : ℝ) + 1) * κ ≤ a * κ := by exact_mod_cast hck
  have hcκr' : (κ : ℝ) ≤ (c + 1) * κ := by exact_mod_cast hcκ
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have step : ∀ w' : Od V, |𝔼 w : Od U, φ (w.im P) (w'.im S) * (ψ (w.im Q') (w'.im T) - ψ (w.im Q) (w'.im T))| ≤
      C * (√(𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2) * √(𝔼 w : Od U, ψ (w.im Q) (w'.im T) ^ 2)) := fun w' =>
    decor hp hU dPQ oPQ (by omega) (by rw [cPr]; linarith) (by rw [cQr]; linarith) (by rw [cPr, cQr]; linarith)
      (fun X => φ X (w'.im S)) fun Y => ψ Y (w'.im T)
  refine (abs_expect_le _ _).trans ((expect_le_expect fun w' _ => step w').trans ?_)
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have cs := abs_expect_mul_le (univ : Finset (Od V)) (fun w' => √(𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2))
    fun w' => √(𝔼 w : Od U, ψ (w.im Q) (w'.im T) ^ 2)
  refine (le_abs_self _).trans (cs.trans (le_of_eq ?_))
  have q1 : ∀ w' : Od V, √(𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2) ^ 2 = 𝔼 w : Od U, φ (w.im P) (w'.im S) ^ 2 := fun w' =>
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have q2 : ∀ w' : Od V, √(𝔼 w : Od U, ψ (w.im Q) (w'.im T) ^ 2) ^ 2 = 𝔼 w : Od U, ψ (w.im Q) (w'.im T) ^ 2 := fun w' =>
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  simp only [q1, q2]
  congr 2
  · exact (E2_comm fun w w' => φ (w.im P) (w'.im S) ^ 2).symm
  · rw [← E2_comm fun w w' => ψ (w.im Q) (w'.im T) ^ 2]
    exact err_eq (f := f) (κ := κ) (e := e) (l := l) (s := (c + 1) * κ + z) (s' := (c + 1) * e - z) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)

end Last
