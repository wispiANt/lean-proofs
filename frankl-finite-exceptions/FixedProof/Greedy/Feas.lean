module

public import FixedProof.Last.Cutoff

@[expose] public section

/-! Lemma 31, counting part. Rows are filled one after another. `Feas a j X Y`: the sets `X` (inside) and `Y` (outside) can be
divided among the first `a` rows with accepted offsets of sum `j`. Every offset at most `-B` is accepted. -/
open Finset
open scoped BigOperators

namespace Last.Greedy
variable {M M' : ℕ}

/-- the positions `p ≤ x < q` -/
def iv (M : ℕ) (p q : ℤ) : Finset (Fin M) := univ.filter fun x => p ≤ (x.val : ℤ) ∧ (x.val : ℤ) < q

theorem mem_iv {p q : ℤ} {x : Fin M} : x ∈ iv M p q ↔ p ≤ (x.val : ℤ) ∧ (x.val : ℤ) < q := by simp [iv]

theorem card_iv {p q : ℤ} (h0 : 0 ≤ p) (h1 : p ≤ q) (h2 : q ≤ M) : ((iv M p q).card : ℤ) = q - p := by
  have : iv M p q = univ.filter fun x : Fin M => p.toNat ≤ x.val ∧ x.val < q.toNat := by
    ext x; rw [mem_iv]; simp only [mem_filter, mem_univ, true_and]; omega
  rw [this, card_seg' (by omega)]; omega

/-- the sum of the first `a` outside sizes -/
def E (e : ℕ → ℕ) (a : ℕ) : ℤ := ∑ i ∈ range a, (e i : ℤ)

theorem E_succ (e : ℕ → ℕ) (a : ℕ) : E e (a + 1) = E e a + e a := sum_range_succ _ _
theorem E_zero (e : ℕ → ℕ) : E e 0 = 0 := rfl
theorem E_mono (e : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : E e a ≤ E e b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [E_succ]; omega
theorem E_nonneg (e : ℕ → ℕ) (a : ℕ) : 0 ≤ E e a := sum_nonneg fun _ _ => by positivity

/-- acceptance: row, offset, inside set, outside set -/
abbrev Acc (M M' : ℕ) := ℕ → ℤ → Finset (Fin M) → Finset (Fin M') → Prop

/-- `X`, `Y` can be divided among the rows `0, …, a - 1` with accepted offsets of sum `j`. The offsets may be arbitrarily low. -/
def Feas (K : ℕ) (e : ℕ → ℕ) (G : Acc M M') : ℕ → ℤ → Finset (Fin M) → Finset (Fin M') → Prop
  | 0, j, X, Y => j = 0 ∧ X = ∅ ∧ Y = ∅
  | a + 1, j, X, Y => ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, ∃ l : ℤ, G a l X₁ Y₁ ∧ (X₁.card : ℤ) = K + l ∧ (Y₁.card : ℤ) = e a - l ∧
      Feas K e G a (j - l) (X \ X₁) (Y \ Y₁)

/-- the sizes -/
structure Sizes (M M' r K B L : ℕ) (e : ℕ → ℕ) : Prop where
  hr : 3 ≤ r
  hL : 1 ≤ L
  hB : B = (r - 1) * L
  hM : M = r * K + 1
  hM' : (M' : ℤ) + 1 = E e r
  hK : (r + 2) * (B + r) ≤ K
  he : ∀ i < r, (r + 2) * (B + r) ≤ e i

/-- the rules for acceptance -/
structure Rules (B L : ℕ) (G : Acc M M') : Prop where
  low : ∀ i l X Y, l ≤ -(B : ℤ) → G i l X Y
  high : ∀ i l X Y, (L : ℤ) < l → ¬ G i l X Y
  step : ∀ i l X Y x y, G i l X Y → x ∈ X → y ∉ Y → G i (l - 1) (X.erase x) (insert y Y)

variable {r K B L : ℕ} {e : ℕ → ℕ} {G : Acc M M'}

/-- one label less inside, one more outside -/
theorem Feas.step (g : Rules B L G) : ∀ (a : ℕ) {j : ℤ} {X : Finset (Fin M)} {Y : Finset (Fin M')} {x : Fin M} {y : Fin M'},
    Feas K e G a j X Y → x ∈ X → y ∉ Y → Feas K e G a (j - 1) (X.erase x) (insert y Y)
  | 0, j, X, Y, x, y, h, hx, _ => by rw [h.2.1] at hx; simp at hx
  | a + 1, j, X, Y, x, y, ⟨X₁, hX, Y₁, hY, l, h1, h2, h3, h4⟩, hx, hy => by
    by_cases hx1 : x ∈ X₁
    · refine ⟨X₁.erase x, erase_subset_erase _ hX, insert y Y₁, insert_subset_insert _ hY, l - 1,
        g.step _ _ _ _ _ _ h1 hx1 fun h => hy (hY h), ?_, ?_, ?_⟩
      · have := card_erase_of_mem hx1; have := card_pos.mpr ⟨x, hx1⟩; omega
      · rw [card_insert_of_notMem fun h => hy (hY h)]; push_cast; omega
      · have e1 : X.erase x \ X₁.erase x = X \ X₁ := by
          ext z; simp only [mem_sdiff, mem_erase]
          constructor
          · rintro ⟨⟨h5, h6⟩, h7⟩; exact ⟨h6, fun h => h7 ⟨h5, h⟩⟩
          · rintro ⟨h6, h7⟩; exact ⟨⟨fun h => h7 (h ▸ hx1), h6⟩, fun h => h7 h.2⟩
        have e2 : insert y Y \ insert y Y₁ = Y \ Y₁ := by
          ext z; simp only [mem_sdiff, mem_insert, not_or]
          constructor
          · rintro ⟨h5, h6, h7⟩; exact ⟨h5.resolve_left h6, h7⟩
          · rintro ⟨h6, h7⟩; exact ⟨.inr h6, fun h => hy (h ▸ h6), h7⟩
        rw [e1, e2, show j - 1 - (l - 1) = j - l by ring]; exact h4
    · refine ⟨X₁, fun z hz => mem_erase.mpr ⟨fun h => hx1 (h ▸ hz), hX hz⟩, Y₁, hY.trans (subset_insert _ _), l, h1, h2, h3, ?_⟩
      have e1 : X.erase x \ X₁ = (X \ X₁).erase x := by
        ext z; simp only [mem_sdiff, mem_erase]; tauto
      have e2 : insert y Y \ Y₁ = insert y (Y \ Y₁) := by
        ext z; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h5, h6⟩; exact h5.imp_right fun h => ⟨h, h6⟩
        · rintro (rfl | h5)
          · exact ⟨.inl rfl, fun h => hy (hY h)⟩
          · exact ⟨.inr h5.1, h5.2⟩
      rw [e1, e2, show j - 1 - l = j - l - 1 by ring]
      exact h4.step g a (mem_sdiff.mpr ⟨hx, hx1⟩) fun h => hy (mem_sdiff.mp h).1

/-- the first `a` rows can be filled with the prefixes that belong to the sum `j` -/
def Pre (K : ℕ) (e : ℕ → ℕ) (G : Acc M M') (a : ℕ) (j : ℤ) : Prop := Feas K e G a j (iv M 0 (a * K + j)) (iv M' 0 (E e a - j))

/-- row `i` is accepted at offset `l` if it starts at the positions `p`, `p'` -/
def At (K : ℕ) (e : ℕ → ℕ) (G : Acc M M') (i : ℕ) (p p' l : ℤ) : Prop := G i l (iv M p (p + K + l)) (iv M' p' (p' + e i - l))

/-- a further row after a prefix -/
theorem Pre.join {a : ℕ} {j l : ℤ} (h : Pre K e G a j) (hl : At K e G a (a * K + j) (E e a - j) l) (h0 : 0 ≤ a * K + j)
    (h1 : 0 ≤ K + l) (h2 : a * K + j + K + l ≤ M) (h0' : 0 ≤ E e a - j) (h1' : 0 ≤ e a - l) (h2' : E e a - j + e a - l ≤ M') :
    Pre K e G (a + 1) (j + l) := by
  refine ⟨iv M (a * K + j) (a * K + j + K + l), fun x hx => ?_, iv M' (E e a - j) (E e a - j + e a - l), fun x hx => ?_, l, hl, ?_, ?_, ?_⟩
  · rw [mem_iv] at hx ⊢; push_cast; constructor
    · omega
    · linarith
  · rw [mem_iv] at hx ⊢; rw [E_succ]; omega
  · rw [card_iv h0 (by omega) h2]; ring
  · rw [card_iv h0' (by omega) h2']; ring
  · have e1 : iv M 0 ((a + 1 : ℕ) * K + (j + l)) \ iv M (a * K + j) (a * K + j + K + l) = iv M 0 (a * K + j) := by
      ext x; simp only [mem_sdiff, mem_iv]; push_cast
      have : ((a : ℤ) + 1) * K = a * K + K := by ring
      rw [this]; omega
    have e2 : iv M' 0 (E e (a + 1) - (j + l)) \ iv M' (E e a - j) (E e a - j + e a - l) = iv M' 0 (E e a - j) := by
      ext x; simp only [mem_sdiff, mem_iv]; rw [E_succ]; omega
    rw [e1, e2, show j + l - l = j by ring]; exact h

theorem Pre.zero : Pre K e G 0 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> ext x <;> simp only [mem_iv, E_zero, notMem_empty, iff_false] <;> push_cast <;> omega

/-- the cutoff of row `i` with the start `p`, `p'` -/
noncomputable def Tc (K B L : ℕ) (e : ℕ → ℕ) (G : Acc M M') (i : ℕ) (p p' : ℤ) : ℤ := by
  classical exact -(B : ℤ) + ((Ioc (-(B : ℤ)) L).filter fun l => At K e G i p p' l).card

/-- the start leaves room for the whole clip -/
structure Room (M M' K B L : ℕ) (e : ℕ → ℕ) (i : ℕ) (p p' : ℤ) : Prop where
  h1 : 0 ≤ p
  h2 : p + K + L ≤ M
  h3 : 0 ≤ p'
  h4 : p' + e i + B ≤ M'

theorem At.pred (g : Rules B L G) (hBK : B ≤ K) {i : ℕ} {p p' : ℤ} (hr : Room M M' K B L e i p p') (hLe : L ≤ e i) {l : ℤ} (h1 : -(B : ℤ) < l)
    (h2 : l ≤ L) (h : At K e G i p p' l) : At K e G i p p' (l - 1) := by
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have key := g.step _ _ _ _ (⟨(p + K + l - 1).toNat, by omega⟩ : Fin M) (⟨(p' + e i - l).toNat, by omega⟩ : Fin M') h
    (by rw [mem_iv]; dsimp only; omega) (by rw [mem_iv]; dsimp only; omega)
  unfold At
  convert key using 1
  · ext x; rw [mem_erase, mem_iv, mem_iv, Ne, Fin.ext_iff]; dsimp only; omega
  · ext x; rw [mem_insert, mem_iv, mem_iv, Fin.ext_iff]; dsimp only; omega

theorem At.mono (g : Rules B L G) (hBK : B ≤ K) {i : ℕ} {p p' : ℤ} (hr : Room M M' K B L e i p p') (hLe : L ≤ e i) {l l' : ℤ} (hll : l' ≤ l)
    (h : At K e G i p p' l) : At K e G i p p' l' := by
  by_cases hb : l' ≤ -(B : ℤ)
  · exact g.low _ _ _ _ hb
  have hL : l ≤ L := by by_contra h'; exact g.high _ _ _ _ (by omega) h
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hll)
  have : ∀ k : ℕ, k ≤ s → At K e G i p p' (l - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using h
    | succ k ih =>
      intro hk
      have := (ih (by omega)).pred g hBK hr hLe (by omega) (by omega)
      rwa [show l - ((k + 1 : ℕ) : ℤ) = l - k - 1 by push_cast; ring]
  have := this s le_rfl
  rwa [show l - (s : ℤ) = l' by omega] at this

theorem Tc_ge (i : ℕ) (p p' : ℤ) : -(B : ℤ) ≤ Tc K B L e G i p p' := by unfold Tc; omega

theorem Tc_le (i : ℕ) (p p' : ℤ) : Tc K B L e G i p p' ≤ L := by
  classical
  unfold Tc
  have := card_filter_le (Ioc (-(B : ℤ)) L) fun l => At K e G i p p' l
  rw [Int.card_Ioc] at this; omega

/-- the cutoff is the largest accepted offset -/
theorem le_Tc (g : Rules B L G) (hBK : B ≤ K) {i : ℕ} {p p' : ℤ} (hr : Room M M' K B L e i p p') (hLe : L ≤ e i) {l : ℤ} :
    l ≤ Tc K B L e G i p p' ↔ At K e G i p p' l := by
  classical
  by_cases h1 : l ≤ -(B : ℤ)
  · exact ⟨fun _ => g.low _ _ _ _ h1, fun _ => h1.trans (Tc_ge _ _ _)⟩
  by_cases h2 : (L : ℤ) < l
  · exact ⟨fun h => absurd (h.trans (Tc_le _ _ _)) (by omega), fun h => absurd h (g.high _ _ _ _ h2)⟩
  unfold Tc
  exact down_card (fun l => At K e G i p p' l) (fun a b _ hab _ h => h.mono g hBK hr hLe hab) (by omega) (by omega)

end Last.Greedy
