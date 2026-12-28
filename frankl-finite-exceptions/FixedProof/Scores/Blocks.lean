module

public import FixedProof.Scores.Orders
public import FixedProof.Last.Cutoff
public import FixedProof.Last.Mean

@[expose] public section

/-!
# Tests, groups of rows, and intervals of positions

A test on two label sets: `f l X Y` says that the row with inside part `X` and outside part `Y` is accepted at the offset `l`.
`G f κ e a z X Y` says that `X`, `Y` split into `a + 1` accepted rows whose offsets have the sum `z`.
-/

open Finset
open scoped BigOperators

namespace Last

variable {α : Type*} [DecidableEq α]

/-- a test on the label sets `U` (inside) and `V` (outside): right shifts keep acceptance, all offsets `≤ -B` are accepted, no offset
`> L` is accepted -/
structure Nest (V : Finset α) (B L : ℤ) (f : ℤ → Finset α → Finset α → Prop) : Prop where
  step : ∀ l X Y x y, x ∈ X → y ∈ V → y ∉ Y → f l X Y → f (l - 1) (X.erase x) (insert y Y)
  bot : ∀ l X Y, l ≤ -B → f l X Y
  top : ∀ l X Y, L < l → ¬ f l X Y

/-- `X`, `Y` split into `a + 1` accepted rows of offsets with sum `z` -/
def G (f : ℤ → Finset α → Finset α → Prop) (κ e : ℤ) : ℕ → ℤ → Finset α → Finset α → Prop
  | 0, z, X, Y => f z X Y
  | a + 1, z, X, Y => ∃ i l : ℤ, ∃ X' Y' : Finset α, i + l = z ∧ X' ⊆ X ∧ Y' ⊆ Y ∧ (X'.card : ℤ) = (a + 1) * κ + i ∧
      (Y'.card : ℤ) = (a + 1) * e - i ∧ G f κ e a i X' Y' ∧ f l (X \ X') (Y \ Y')

variable {V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop}

theorem G_step (h : Nest V B L f) (a : ℕ) : ∀ (z : ℤ) (X Y : Finset α) (x y : α), x ∈ X → y ∈ V → y ∉ Y → G f κ e a z X Y →
    G f κ e a (z - 1) (X.erase x) (insert y Y) := by
  induction a with
  | zero => exact h.step
  | succ a ih =>
    rintro z X Y x y hx hy hyY ⟨i, l, X', Y', hz, hX, hY, c1, c2, hG, hf⟩
    have hyY' : y ∉ Y' := fun h => hyY (hY h)
    by_cases hxX : x ∈ X'
    · refine ⟨i - 1, l, X'.erase x, insert y Y', by omega, erase_subset_erase _ hX, insert_subset_insert _ hY, ?_, ?_,
        ih _ _ _ _ _ hxX hy hyY' hG, ?_⟩
      · have := card_erase_add_one hxX
        push_cast [← this] at c1 ⊢; linarith
      · rw [card_insert_of_notMem hyY']; push_cast; linarith
      · have e1 : X.erase x \ X'.erase x = X \ X' := by
          ext u; simp only [mem_sdiff, mem_erase]; by_cases hu : u = x
          · subst hu; tauto
          · tauto
        have e2 : insert y Y \ insert y Y' = Y \ Y' := by
          ext u; simp only [mem_sdiff, mem_insert]; by_cases hu : u = y
          · subst hu; tauto
          · tauto
        rwa [e1, e2]
    · refine ⟨i, l - 1, X', Y', by omega, ?_, hY.trans (subset_insert _ _), c1, c2, hG, ?_⟩
      · intro u hu
        exact mem_erase.2 ⟨fun h => hxX (h ▸ hu), hX hu⟩
      · have := h.step l _ _ x y (mem_sdiff.2 ⟨hx, hxX⟩) hy (fun h => hyY (mem_sdiff.1 h).1) hf
        have e1 : X.erase x \ X' = (X \ X').erase x := by
          ext u; simp only [mem_sdiff, mem_erase]; tauto
        have e2 : insert y Y \ Y' = insert y (Y \ Y') := by
          ext u; simp only [mem_sdiff, mem_insert]; by_cases hu : u = y
          · subst hu; tauto
          · tauto
        rwa [e1, e2]

theorem G_le (h : Nest V B L f) (a : ℕ) : ∀ (z : ℤ) (X Y : Finset α), G f κ e a z X Y → z ≤ (a + 1) * L := by
  induction a with
  | zero => intro z X Y hG; by_contra hc; exact h.top z X Y (by push_cast at hc; linarith) hG
  | succ a ih =>
    rintro z X Y ⟨i, l, X', Y', hz, -, -, -, -, hG, hf⟩
    have h1 := ih _ _ _ hG
    have h2 : l ≤ L := by by_contra hc; exact h.top l _ _ (by linarith) hf
    push_cast; linarith

/-- the rows of a group -/
theorem G_rows (a : ℕ) : ∀ (z : ℤ) (X Y : Finset α), G f κ e a z X Y → (X.card : ℤ) = (a + 1) * κ + z → (Y.card : ℤ) = (a + 1) * e - z →
    ∃ (l : Fin (a + 1) → ℤ) (R S : Fin (a + 1) → Finset α), (∑ i, l i = z) ∧ univ.biUnion R = X ∧ univ.biUnion S = Y ∧
      ∀ i, f (l i) (R i) (S i) ∧ ((R i).card : ℤ) = κ + l i ∧ ((S i).card : ℤ) = e - l i := by
  induction a with
  | zero =>
    intro z X Y hG c1 c2
    refine ⟨fun _ => z, fun _ => X, fun _ => Y, by simp, by ext; simp, by ext; simp, fun _ => ⟨hG, by simpa using c1, by simpa using c2⟩⟩
  | succ a ih =>
    rintro z X Y ⟨i, l, X', Y', hz, hX, hY, d1, d2, hG, hf⟩ c1 c2
    obtain ⟨l', R, S, h1, h2, h3, h4⟩ := ih _ _ _ hG d1 d2
    have s1 := card_sdiff_add_card_eq_card hX
    have s2 := card_sdiff_add_card_eq_card hY
    refine ⟨Fin.snoc l' l, Fin.snoc R (X \ X'), Fin.snoc S (Y \ Y'), ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
    · ext u
      simp only [mem_biUnion, mem_univ, true_and]
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have : (∃ i, u ∈ R i) ↔ u ∈ X' := by rw [← h2]; simp
      rw [this, mem_sdiff]; have := @hX u; tauto
    · ext u
      simp only [mem_biUnion, mem_univ, true_and]
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have : (∃ i, u ∈ S i) ↔ u ∈ Y' := by rw [← h3]; simp
      rw [this, mem_sdiff]; have := @hY u; tauto
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        refine ⟨hf, ?_, ?_⟩ <;> push_cast at c1 c2 ⊢ <;> zify at s1 s2 <;> linarith
      · simpa only [Fin.snoc_castSucc] using h4 i

/-! ## Intervals of positions -/

/-- the positions `i` with `lo ≤ i < hi` -/
def iv (N : ℕ) (lo hi : ℤ) : Finset (Fin N) := univ.filter fun i => lo ≤ (i : ℤ) ∧ (i : ℤ) < hi

theorem mem_iv {N : ℕ} {lo hi : ℤ} {i : Fin N} : i ∈ iv N lo hi ↔ lo ≤ (i : ℤ) ∧ (i : ℤ) < hi := by simp [iv]

theorem card_iv {N : ℕ} {lo hi : ℤ} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ N) : ((iv N lo hi).card : ℤ) = hi - lo := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (h0.trans h1)
  have := card_seg' (n := N) (lo := a) (hi := b) (by exact_mod_cast h2)
  have e : iv N a b = univ.filter fun x : Fin N => a ≤ x.val ∧ x.val < b := by
    ext i; simp [iv]
  rw [e, this]
  push_cast [Nat.cast_sub (show a ≤ b by exact_mod_cast h1)]; rfl

theorem iv_sdiff {N : ℕ} {lo mid hi : ℤ} (h1 : lo ≤ mid) : iv N lo hi \ iv N lo mid = iv N mid hi := by
  ext i; simp only [mem_sdiff, mem_iv]; omega

theorem iv_sub {N : ℕ} {lo mid hi : ℤ} (h1 : mid ≤ hi) : iv N lo mid ⊆ iv N lo hi := by
  intro i; simp only [mem_iv]; omega

theorem iv_disj {N : ℕ} {lo hi lo' hi' : ℤ} (h : hi ≤ lo') : Disjoint (iv N lo hi) (iv N lo' hi') := by
  rw [disjoint_left]; intro i; simp only [mem_iv]; omega

theorem iv_one {N : ℕ} {lo z hi : ℤ} (h0 : 0 ≤ lo) (h1 : lo < z) (h2 : z ≤ hi) (h3 : hi ≤ N) : (iv N lo z ∩ iv N (z - 1) hi).card = 1 := by
  have e : iv N lo z ∩ iv N (z - 1) hi = iv N (z - 1) z := by
    ext i; simp only [mem_inter, mem_iv]; omega
  have := card_iv (N := N) (lo := z - 1) (hi := z) (by omega) (by omega) (by omega)
  rw [e]; omega

/-- consecutive accepted rows make a group -/
theorem G_consec {U : Finset α} (w : Od U) (w' : Od V) (l : ℕ → ℤ) (s s' : ℤ) (h0 : 0 ≤ s) (h0' : 0 ≤ s') (a : ℕ)
    (b1 : ∀ c ≤ a, 0 ≤ κ + l c ∧ 0 ≤ e - l c)
    (h1 : s + (a + 1) * κ + ∑ i ∈ range (a + 1), l i ≤ U.card) (h2 : s' + (a + 1) * e - ∑ i ∈ range (a + 1), l i ≤ V.card)
    (hf : ∀ c ≤ a, f (l c) (w.im (iv _ (s + c * κ + ∑ i ∈ range c, l i) (s + (c + 1) * κ + ∑ i ∈ range (c + 1), l i)))
      (w'.im (iv _ (s' + c * e - ∑ i ∈ range c, l i) (s' + (c + 1) * e - ∑ i ∈ range (c + 1), l i)))) :
    G f κ e a (∑ i ∈ range (a + 1), l i) (w.im (iv _ s (s + (a + 1) * κ + ∑ i ∈ range (a + 1), l i)))
      (w'.im (iv _ s' (s' + (a + 1) * e - ∑ i ∈ range (a + 1), l i))) := by
  have mono : ∀ c ≤ a + 1, 0 ≤ c * κ + ∑ i ∈ range c, l i ∧ 0 ≤ c * e - ∑ i ∈ range c, l i := by
    intro c
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      have := ih (by omega)
      have := b1 c (by omega)
      rw [sum_range_succ]; push_cast; constructor <;> nlinarith
  induction a with
  | zero =>
    have := hf 0 le_rfl
    simpa [G] using this
  | succ a ih =>
    have m1 := mono (a + 1) (by omega)
    have b2 := b1 (a + 1) le_rfl
    have e1 := sum_range_succ l (a + 1)
    push_cast at h1 h2 m1 ⊢
    have i1 : s + ((a : ℤ) + 1) * κ + ∑ i ∈ range (a + 1), l i ≤ s + (a + 1 + 1) * κ + ∑ i ∈ range (a + 1 + 1), l i := by
      rw [e1]; linarith
    have i2 : s' + ((a : ℤ) + 1) * e - ∑ i ∈ range (a + 1), l i ≤ s' + (a + 1 + 1) * e - ∑ i ∈ range (a + 1 + 1), l i := by
      rw [e1]; linarith
    refine ⟨∑ i ∈ range (a + 1), l i, l (a + 1), _, _, (sum_range_succ _ _).symm, image_subset_image (iv_sub i1),
      image_subset_image (iv_sub i2), ?_, ?_, ih (fun c hc => b1 c (by omega)) (by linarith) (by linarith) (fun c hc => hf c (by omega))
        (fun c hc => mono c (by omega)), ?_⟩
    · have := card_iv (N := U.card) (lo := s) (hi := s + (a + 1) * κ + ∑ i ∈ range (a + 1), l i) h0 (by linarith) (by linarith)
      have h := w.card_im (iv U.card s (s + (a + 1) * κ + ∑ i ∈ range (a + 1), l i))
      rw [Od.im] at h; rw [h, this]; ring
    · have := card_iv (N := V.card) (lo := s') (hi := s' + (a + 1) * e - ∑ i ∈ range (a + 1), l i) h0' (by linarith) (by linarith)
      have h := w'.card_im (iv V.card s' (s' + (a + 1) * e - ∑ i ∈ range (a + 1), l i))
      rw [Od.im] at h; rw [h, this]; ring
    · have := hf (a + 1) le_rfl
      push_cast at this
      have r1 := w.im_sdiff (iv U.card s (s + (a + 1 + 1) * κ + ∑ i ∈ range (a + 1 + 1), l i)) (iv U.card s (s + (a + 1) * κ + ∑ i ∈ range (a + 1), l i))
      have r2 := w'.im_sdiff (iv V.card s' (s' + (a + 1 + 1) * e - ∑ i ∈ range (a + 1 + 1), l i)) (iv V.card s' (s' + (a + 1) * e - ∑ i ∈ range (a + 1), l i))
      rw [iv_sdiff (by linarith)] at r1 r2
      rw [r1, r2] at this
      exact this

/-! ## Summation by parts over a cutoff -/

/-- the step: `1` for `j ≤ 0` -/
def st (j : ℤ) : ℝ := if j ≤ 0 then 1 else 0

theorem telesc {A A' : ℤ} (h0 : 0 ≤ A) (h0' : 0 ≤ A') {J : ℤ} (h1 : -A ≤ J) (h2 : J ≤ A') (g : ℤ → ℝ) :
    g J - g 0 = ∑ j ∈ Ioc (-A) A', ((if j ≤ J then 1 else 0) - st j) * (g j - g (j - 1)) := by
  have key : ∀ J, -A ≤ J → J ≤ A' → ∑ j ∈ Ioc (-A) A', (if j ≤ J then (1 : ℝ) else 0) * (g j - g (j - 1)) = g J - g (-A) := by
    intro J h1 h2
    have e : ∑ j ∈ Ioc (-A) A', (if j ≤ J then (1 : ℝ) else 0) * (g j - g (j - 1)) = ∑ j ∈ Ioc (-A) J, (g j - g (j - 1)) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      congr 1
      ext j; simp only [mem_filter, mem_Ioc]; omega
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, J = -A + k := ⟨(J + A).toNat, by omega⟩
    clear e h1 h2
    induction k with
    | zero => simp
    | succ k ih =>
      have : Ioc (-A) (-A + ((k + 1 : ℕ) : ℤ)) = insert (-A + ((k + 1 : ℕ) : ℤ)) (Ioc (-A) (-A + (k : ℤ))) := by
        ext j; simp only [mem_insert, mem_Ioc]; push_cast; omega
      rw [this, sum_insert (by simp), ih]
      rw [show -A + ((k + 1 : ℕ) : ℤ) - 1 = -A + (k : ℤ) by push_cast; ring]; ring
  simp only [sub_mul, sum_sub_distrib, st]
  rw [key J h1 h2, key 0 (by omega) h0']; ring

end Last
