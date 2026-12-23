module

public import NCK.Connect

@[expose] public section

/-! The definition by two enumerations agrees with the description by consecutive exchanges. -/

namespace NecklaceCuts

variable {n m : ℕ}

theorem flipRow_last {a b : Fin m → Fin n} (h : Function.Bijective (Sum.elim a b)) (x : Fin n) :
    flipRow a b m x = !flipRow a b 0 x := by
  rcases bead_cases h x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [flipRow_a h, flipRow_a h]; simp
  · rw [flipRow_b h, flipRow_b h]; simp

theorem rows_iff (r : ℕ → Fin n → Bool) :
    (∃ a b : Fin m → Fin n, Function.Bijective (Sum.elim a b) ∧ ∀ t ≤ m, r t = flipRow a b t) ↔
      (∀ t < m, ∃ x y, r t x = true ∧ r t y = false ∧ r (t + 1) x = false ∧ r (t + 1) y = true ∧
        ∀ z, z ≠ x → z ≠ y → r (t + 1) z = r t z) ∧
      ∀ x, ∃! t, t < m ∧ r t x ≠ r (t + 1) x := by
  constructor
  · rintro ⟨a, b, h, hr⟩
    refine ⟨fun t ht => ⟨a ⟨t, ht⟩, b ⟨t, ht⟩, ?_⟩, fun x => ?_⟩
    · rw [hr t ht.le, hr (t + 1) ht]
      simp only [flipRow_a h, flipRow_b h]
      refine ⟨by simp, by simp, by simp, by simp, fun z h1 h2 => ?_⟩
      rcases bead_cases h z with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have : i.val ≠ t := fun e => h1 (congrArg a (Fin.ext e))
        rw [flipRow_a h, flipRow_a h, decide_eq_decide]; omega
      · have : i.val ≠ t := fun e => h2 (congrArg b (Fin.ext e))
        rw [flipRow_b h, flipRow_b h, decide_eq_decide]; omega
    · rcases bead_cases h x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨i, ⟨i.isLt, ?_⟩, fun t ⟨ht, e⟩ => ?_⟩
        · rw [hr _ i.isLt.le, hr _ i.isLt, flipRow_a h, flipRow_a h]; simp
        · rw [hr _ ht.le, hr _ ht, flipRow_a h, flipRow_a h, ne_eq, decide_eq_decide] at e
          omega
      · refine ⟨i, ⟨i.isLt, ?_⟩, fun t ⟨ht, e⟩ => ?_⟩
        · rw [hr _ i.isLt.le, hr _ i.isLt, flipRow_b h, flipRow_b h]; simp
        · rw [hr _ ht.le, hr _ ht, flipRow_b h, flipRow_b h, ne_eq, decide_eq_decide] at e
          omega
  · rintro ⟨h1, h2⟩
    choose a b ha hb ha' hb' hz using h1
    have cha : ∀ t ht, r t (a t ht) ≠ r (t + 1) (a t ht) := fun t ht => by
      rw [ha, ha']; decide
    have chb : ∀ t ht, r t (b t ht) ≠ r (t + 1) (b t ht) := fun t ht => by
      rw [hb, hb']; decide
    have uniq : ∀ x s t, s < m → t < m → r s x ≠ r (s + 1) x → r t x ≠ r (t + 1) x → s = t :=
      fun x s t hs ht e e' => (h2 x).unique ⟨hs, e⟩ ⟨ht, e'⟩
    have hab : ∀ s t hs ht, a s hs ≠ b t ht := fun s t hs ht e => by
      obtain rfl := uniq (a s hs) s t hs ht (cha s hs) (by rw [e]; exact chb t ht)
      have := ha s hs
      rw [e, hb] at this
      exact absurd this (by decide)
    -- away from its own step a bead is constant
    have const : ∀ x s, s < m → r s x ≠ r (s + 1) x → ∀ t ≤ m,
        r t x = if t ≤ s then r s x else r (s + 1) x := by
      intro x s hs e
      have stay : ∀ t, t < m → t ≠ s → r (t + 1) x = r t x := fun t ht hts => by
        by_contra e'
        exact hts (uniq x t s ht hs (Ne.symm e') e)
      have low : ∀ j, j ≤ s → r (s - j) x = r s x := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          rw [← ih (by omega), ← stay (s - (j + 1)) (by omega) (by omega)]
          congr 1; omega
      have high : ∀ j, s + 1 + j ≤ m → r (s + 1 + j) x = r (s + 1) x := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          rw [← ih (by omega), ← stay (s + 1 + j) (by omega) (by omega)]
          rfl
      intro t ht
      split_ifs with hts
      · have := low (s - t) (by omega)
        rwa [show s - (s - t) = t by omega] at this
      · have := high (t - (s + 1)) (by omega)
        rwa [show s + 1 + (t - (s + 1)) = t by omega] at this
    have bij : Function.Bijective
        (Sum.elim (fun i : Fin m => a i i.isLt) (fun i : Fin m => b i i.isLt)) := by
      constructor
      · rintro (i | i) (j | j) e
        · exact congrArg _ (Fin.ext (uniq (a i i.isLt) i j i.isLt j.isLt (cha _ _)
            (by rw [show a i i.isLt = a j j.isLt from e]; exact cha _ _)))
        · exact absurd e (hab _ _ _ _)
        · exact absurd e.symm (hab _ _ _ _)
        · exact congrArg _ (Fin.ext (uniq (b i i.isLt) i j i.isLt j.isLt (chb _ _)
            (by rw [show b i i.isLt = b j j.isLt from e]; exact chb _ _)))
      · intro x
        obtain ⟨t, ⟨ht, e⟩, _⟩ := h2 x
        by_cases e1 : x = a t ht
        · exact ⟨.inl ⟨t, ht⟩, e1.symm⟩
        · by_cases e2 : x = b t ht
          · exact ⟨.inr ⟨t, ht⟩, e2.symm⟩
          · exact absurd (hz t ht x e1 e2).symm e
    refine ⟨_, _, bij, fun t ht => funext fun x => ?_⟩
    rcases bead_cases bij x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [flipRow_a bij, const _ i i.isLt (cha _ _) t ht, ha, ha']
      by_cases h : t ≤ i.val <;> simp [h]
    · rw [flipRow_b bij, const _ i i.isLt (chb _ _) t ht, hb, hb']
      by_cases h : t ≤ i.val
      · simp [h]
      · simp [h]; omega

end NecklaceCuts
