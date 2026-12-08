module

public import FracTT4.Eight

@[expose] public section

/-! The upper bound `ν₄*(T) ≤ C(n,2) - t₇(n)` for the blow-up of the quadratic-residue
tournament on 7 vertices (`upper_exact`), and the exact values for `n ≤ 8`. -/

namespace FracTT4.Exact
open Finset

private def residue {n : ℕ} (i : Fin n) : Fin 7 := ⟨i.val % 7, Nat.mod_lt _ (by decide)⟩

private def qr (i j : Fin 7) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  d == 1 || d == 2 || d == 4

private theorem qr_asymm : ∀ i j, i ≠ j → (qr i j = true ↔ qr j i ≠ true) := by
  decide +kernel

private def qrTournament : Tournament 7 where
  adj i j := qr i j = true
  irrefl := by decide +kernel
  tour := qr_asymm

private instance qrDec (Q : Finset (Fin 7)) : Decidable (IsTT4 qrTournament Q) := by
  unfold IsTT4
  change Decidable (Q.card = 4 ∧ ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
    qr a b = true → qr b c = true → qr a c = true)
  infer_instance

private theorem qr_no4 : ∀ Q, ¬ IsTT4 qrTournament Q := by
  decide +kernel

private def blowup (n : ℕ) : Tournament n where
  adj i j := if residue i = residue j then i < j else qr (residue i) (residue j) = true
  irrefl i := by simp
  tour i j h := by
    by_cases e : residue i = residue j
    · rw [ite_eq_left e, ite_eq_left e.symm, not_lt]
      exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle h⟩
    · simpa [e, Ne.symm e] using qr_asymm (residue i) (residue j) e

private def internal (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ residue p.1 = residue p.2

private theorem hit {n : ℕ} {Q : Finset (Fin n)} (h : IsTT4 (blowup n) Q) :
    ∃ e ∈ internal n, e ∈ arcsIn (blowup n) Q := by
  classical
  by_contra! miss
  have inj : Set.InjOn residue (↑Q : Set (Fin n)) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with hab | same | hba
    · exfalso
      apply miss (a,b) (by simp [internal, hab, eq])
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, ?_⟩
      change (if residue a = residue b then a < b else _)
      rwa [ite_eq_left eq]
    · exact same
    · exfalso
      apply miss (b,a) (by simp [internal, hba, eq.symm])
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩, ?_⟩
      change (if residue b = residue a then b < a else _)
      rwa [ite_eq_left eq.symm]
  apply qr_no4 (Q.image residue)
  refine ⟨(card_image_of_injOn inj).trans h.1, ?_⟩
  intro a ha b hb c hc hab hbc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  change qr (residue x) (residue y) = true at hab
  change qr (residue y) (residue z) = true at hbc
  have adj_of {i j : Fin n} (hh : qr (residue i) (residue j) = true) : (blowup n).adj i j := by
    have ne : residue i ≠ residue j := fun eq => qrTournament.irrefl _ (eq ▸ hh)
    simpa [blowup, ne] using hh
  have trans := h.2 x hx y hy z hz (adj_of hab) (adj_of hbc)
  have ne : residue x ≠ residue z := by
    intro eq
    have same := inj hx hz eq
    exact (blowup n).irrefl x (same ▸ trans)
  simpa [blowup, ne, qrTournament] using trans

private theorem value_le_internal {n : ℕ} {w : Finset (Fin n) → ℝ}
    (h : IsPacking (blowup n) w) : value (blowup n) w ≤ (internal n).card := by
  classical
  calc
    value (blowup n) w ≤ ∑ Q ∈ tt4 (blowup n), ∑ e ∈ internal n,
        if e ∈ arcsIn (blowup n) Q then w Q else 0 := by
      apply sum_le_sum
      intro Q hQ
      have ht : IsTT4 (blowup n) Q := (mem_filter.mp hQ).2
      obtain ⟨e, he, hQe⟩ := hit ht
      simpa only [ite_eq_left hQe] using
        (single_le_sum (f := fun e => if e ∈ arcsIn (blowup n) Q then w Q else 0)
          (fun p _ => by split <;> simp [h.1 Q]) he)
    _ = ∑ e ∈ internal n, load (blowup n) w e := sum_comm
    _ ≤ ∑ _e ∈ internal n, (1 : ℝ) := by
      apply sum_le_sum
      intro e he
      rcases (mem_filter.mp he).2 with ⟨hlt, heq⟩
      apply h.2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
      change (if residue e.1 = residue e.2 then e.1 < e.2 else _)
      rwa [ite_eq_left heq]
    _ = _ := by simp

private theorem count_internal {n : ℕ} (hn : n ≤ 16) :
    n.choose 2 = turan7 n + (internal n).card := by
  interval_cases n <;> decide +kernel

theorem upper_exact {n : ℕ} (hn : n ≤ 16) :
    ∃ T : Tournament n, nu4Star T ≤ (n.choose 2 : ℝ) - turan7 n := by
  refine ⟨blowup n, csSup_le ?_ ?_⟩
  · exact ⟨0, fun _ => 0, ⟨by simp, by simp [load]⟩, by simp [value]⟩
  · rintro x ⟨w, hw, rfl⟩
    have hcount : (n.choose 2 : ℝ) = (turan7 n : ℝ) + (internal n).card := by
      exact_mod_cast count_internal hn
    linarith [value_le_internal hw]

private theorem zero_packing {n : ℕ} (T : Tournament n) : IsPacking T (fun _ => 0) := by
  classical
  exact ⟨by simp, by simp [load]⟩

private theorem packing_bdd {n : ℕ} (T : Tournament n) :
    BddAbove {x : ℝ | ∃ w, IsPacking T w ∧ value T w = x} := by
  classical
  refine ⟨(tt4 T).card, ?_⟩
  rintro x ⟨w, hw, rfl⟩
  unfold value
  rw [show ((tt4 T).card : ℝ) = ∑ _Q ∈ tt4 T, (1 : ℝ) by simp]
  apply sum_le_sum
  intro Q hQ
  have hcard := (mem_filter.mp hQ).2.1
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (Q.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨hne, hbQ⟩ := mem_erase.mp hb
  have arc_exists : ∃ e ∈ arcsIn T Q, True := by
    by_cases hadj : T.adj b a
    · exact ⟨(b,a), by simp [arcsIn, hbQ, ha, hadj], trivial⟩
    · have hadj' := (T.tour a b hne.symm).mpr hadj
      exact ⟨(a,b), by simp [arcsIn, ha, hbQ, hadj'], trivial⟩
  obtain ⟨e, he, _⟩ := arc_exists
  have he' : e ∈ arcsIn T univ := by
    simp only [arcsIn, mem_filter] at he ⊢
    exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, he.2⟩
  apply le_trans _ (hw.2 e he')
  simpa only [load, ite_eq_left he] using
    (single_le_sum (f := fun R => if e ∈ arcsIn T R then w R else 0)
      (fun R _ => by split <;> simp [hw.1 R]) hQ)

private theorem nonneg {n : ℕ} (T : Tournament n) : 0 ≤ nu4Star T := by
  exact le_csSup (packing_bdd T) ⟨_, zero_packing T, by simp [value]⟩

private theorem one_le_of_copy {n : ℕ} (T : Tournament n) {Q : Finset (Fin n)}
    (hQ : IsTT4 T Q) : 1 ≤ nu4Star T := by
  classical
  have hcopy : Q ∈ tt4 T := mem_filter.mpr ⟨mem_univ _, hQ⟩
  let w : Finset (Fin n) → ℝ := fun R => if R = Q then 1 else 0
  have hw : IsPacking T w := by
    refine ⟨fun R => by by_cases h : R = Q <;> simp [w, h], ?_⟩
    intro e _
    unfold load
    rw [sum_eq_single Q]
    · by_cases he : e ∈ arcsIn T Q <;> simp [he, w]
    · intro R _ hR
      simp [w, hR]
    · simp [hcopy]
  have hv : value T w = 1 := by simp [value, w, hcopy]
  exact le_csSup (packing_bdd T) ⟨w, hw, hv⟩

theorem nu4Star_ge_exact {n : ℕ} (hn : n ≤ 8) (T : Tournament n) :
    (n.choose 2 : ℝ) - turan7 n ≤ nu4Star T := by
  by_cases h : n ≤ 7
  · have hc : n.choose 2 = turan7 n := by interval_cases n <;> decide +kernel
    rw [hc, sub_self]
    exact nonneg T
  · have hn' : n = 8 := by omega
    subst n
    obtain ⟨Q, hQ⟩ := exists_TT4 (by decide : 8 ≤ 8) T
    have hc : (8 : ℕ).choose 2 = turan7 8 + 1 := by decide +kernel
    have hc' : ((8 : ℕ).choose 2 : ℝ) = (turan7 8 : ℝ) + 1 := by exact_mod_cast hc
    linarith [one_le_of_copy T hQ]

theorem nu4Star_exact_attained {n : ℕ} (hn : n ≤ 8) :
    ∃ T : Tournament n, nu4Star T = (n.choose 2 : ℝ) - turan7 n := by
  obtain ⟨T, hT⟩ := upper_exact (by omega : n ≤ 16)
  exact ⟨T, le_antisymm hT (nu4Star_ge_exact hn T)⟩

theorem f_exact {n : ℕ} (hn : n ≤ 8) : f n = (n.choose 2 : ℝ) - turan7 n := by
  obtain ⟨T, hT⟩ := nu4Star_exact_attained hn
  have : Nonempty (Tournament n) := ⟨T⟩
  have hl := nu4Star_ge_exact hn
  unfold f
  exact le_antisymm (hT ▸ ciInf_le ⟨_, by rintro _ ⟨U, rfl⟩; exact hl U⟩ T) (le_ciInf hl)


end FracTT4.Exact
