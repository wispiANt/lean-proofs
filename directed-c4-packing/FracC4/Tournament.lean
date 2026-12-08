module

public import FracC4.Defs

@[expose] public section

/-!
# Fractional packings of directed 4-cycles in regular tournaments (part B)

Proof of `FracC4.Tournament.fractional_c4_regular_tournament`. The definitions are in
`FracC4/Defs.lean`.

Weights: with `d = (n - 1) / 2` and `N(u, v) = #{x : u → x → v}`, the tuple
`(u, x, v, y)` gets `1 / (2 d N(v, u))` when `u → v` and `u → x → v → y → u`, else `0`.
-/

namespace FracC4

namespace Tournament

variable {n : ℕ}

/-! ## Proof -/

open Finset

/-- Number of 2-paths `u → x → v`. -/
def twoPaths (adj : Fin n → Fin n → Prop) [DecidableRel adj] (u v : Fin n) : ℕ :=
  (univ.filter (fun x => adj u x ∧ adj x v)).card

/-- The weight of `(u, x, v, y)`: `1 / (2 d N(v, u))` on `u → x → v → y → u` with `u → v`. -/
noncomputable def wB (adj : Fin n → Fin n → Prop) [DecidableRel adj] (d : ℕ)
    (t : Fin n × Fin n × Fin n × Fin n) : ℝ :=
  if (adj t.1 t.2.2.1 ∧ adj t.1 t.2.1 ∧ adj t.2.1 t.2.2.1) ∧
      (adj t.2.2.1 t.2.2.2 ∧ adj t.2.2.2 t.1)
  then 1 / (2 * (d : ℝ) * (twoPaths adj t.2.2.1 t.1 : ℝ)) else 0

theorem wB_apply {adj : Fin n → Fin n → Prop} [DecidableRel adj] (d : ℕ) (a b c e : Fin n) :
    wB adj d (a, b, c, e) =
      if (adj a c ∧ adj a b ∧ adj b c) ∧ (adj c e ∧ adj e a)
      then 1 / (2 * (d : ℝ) * (twoPaths adj c a : ℝ)) else 0 := rfl

theorem asymm_of {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) {a b : Fin n} (h : adj a b) : ¬ adj b a := by
  have hab : a ≠ b := by rintro rfl; exact hT.1 a h
  exact (hT.2.1 a b hab).mp h

theorem adj_or {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) {a b : Fin n} (hab : a ≠ b) (h : ¬ adj a b) : adj b a := by
  by_contra h'
  exact h ((hT.2.1 a b hab).mpr h')

/-- B1: every in-degree is `d`. -/
theorem indeg {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) (d : ℕ) (hn : n = 2 * d + 1) (u : Fin n) :
    (univ.filter (fun z => adj z u)).card = d := by
  have key : ∀ z, (if adj z u then 1 else 0) + (if adj u z then 1 else 0) +
      (if u = z then 1 else 0) = (1 : ℕ) := by
    intro z
    by_cases hz : u = z
    · subst hz; simp [hT.1 u]
    · by_cases h : adj u z
      · simp [h, hz, asymm_of hT h]
      · simp [h, hz, adj_or hT hz h]
  have hsum : ∑ z, ((if adj z u then 1 else 0) + (if adj u z then 1 else 0) +
      (if u = z then 1 else 0)) = ∑ _z : Fin n, (1 : ℕ) :=
    Finset.sum_congr rfl fun z _ => key z
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hout := hT.2.2 u
  rw [Finset.card_filter] at hout ⊢
  omega

/-- B2: for `u → v`, `N(v, u) = N(u, v) + 1`. -/
theorem twoPaths_succ {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) (d : ℕ) (hn : n = 2 * d + 1) {u v : Fin n}
    (huv : adj u v) : twoPaths adj v u = twoPaths adj u v + 1 := by
  have k1 : ∀ x, (if adj v x ∧ adj x u then 1 else 0) + (if adj u x ∧ adj v x then 1 else 0) =
      (if adj v x then 1 else 0 : ℕ) := by
    intro x
    by_cases h1 : adj v x
    · have hxu : x ≠ u := by rintro rfl; exact asymm_of hT huv h1
      by_cases h2 : adj x u
      · simp [h1, h2, asymm_of hT h2]
      · simp [h1, h2, adj_or hT hxu h2]
    · simp [h1]
  have k2 : ∀ x, (if adj u x ∧ adj x v then 1 else 0) + (if adj u x ∧ adj v x then 1 else 0) +
      (if v = x then 1 else 0) = (if adj u x then 1 else 0 : ℕ) := by
    intro x
    by_cases hx : v = x
    · subst hx; simp [huv, hT.1 v]
    · by_cases h1 : adj u x
      · by_cases h2 : adj x v
        · simp [h1, h2, hx, asymm_of hT h2]
        · simp [h1, h2, hx, adj_or hT (Ne.symm hx) h2]
      · simp [h1, hx]
  have s1 := Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (Fin n))) => k1 x)
  have s2 := Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (Fin n))) => k2 x)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at s1 s2
  have o1 := hT.2.2 u
  have o2 := hT.2.2 v
  simp only [Finset.card_filter] at o1 o2
  simp only [twoPaths, Finset.card_filter]
  omega

theorem wB_nonneg {adj : Fin n → Fin n → Prop} [DecidableRel adj] (d : ℕ)
    (t : Fin n × Fin n × Fin n × Fin n) : 0 ≤ wB adj d t := by
  unfold wB; split_ifs <;> positivity

/-- B3: the weight vanishes off directed 4-cycles. -/
theorem wB_off {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) (d : ℕ) (t : Fin n × Fin n × Fin n × Fin n)
    (ht : ¬ IsC4 adj t) : wB adj d t = 0 := by
  obtain ⟨a, b, c, e⟩ := t
  rw [wB_apply, if_neg]
  rintro ⟨⟨hac, hab, hbc⟩, hce, hea⟩
  apply ht
  show adj a b ∧ adj b c ∧ adj c e ∧ adj e a ∧ a ≠ c ∧ b ≠ e
  refine ⟨hab, hbc, hce, hea, ?_, ?_⟩
  · intro h; subst h; exact hT.1 _ hac
  · intro h; subst h; exact asymm_of hT hab hea

/-- The load of the arc `(p, q)`, split by the position of the arc in the tuple. -/
theorem load_eq (f : Fin n × Fin n × Fin n × Fin n → ℝ) (p q : Fin n) :
    ∑ t, f t * arcInd t (p, q) =
      (∑ c, ∑ e, f (p, q, c, e)) + (∑ a, ∑ e, f (a, p, q, e)) + (∑ a, ∑ b, f (a, b, p, q)) +
        ∑ b, ∑ c, f (q, b, c, p) := by
  simp only [arcInd, mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type, Prod.mk.injEq,
    mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have t1 : ∀ g : Fin n → Fin n → Fin n → ℝ,
      ∑ x, ∑ y, ∑ z, (if q = x then g x y z else 0) = ∑ y, ∑ z, g q y z := by
    intro g
    rw [Fintype.sum_eq_single q (fun x hx => by simp [Ne.symm hx])]
    simp
  have t2 : ∀ g : Fin n → Fin n → Fin n → ℝ,
      ∑ x, ∑ y, ∑ z, (if q = y then g x y z else 0) = ∑ x, ∑ z, g x q z := fun g =>
    Finset.sum_congr rfl fun x _ => by
      rw [Fintype.sum_eq_single q (fun y hy => by simp [Ne.symm hy])]
      simp
  rw [t1 (fun x y z => f (p, x, y, z)), t2 (fun x y z => f (x, p, y, z)),
    t1 (fun x y z => f (x, y, z, p))]

theorem and_reorder {A B C X Y : Prop} :
    ((A ∧ X ∧ Y) ∧ (B ∧ C)) ↔ ((A ∧ B ∧ C) ∧ (X ∧ Y)) :=
  ⟨fun h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, h.1.2.1, h.1.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, h.1.2.1, h.1.2.2⟩⟩

/-- One 2-path carries at most `1 / D`: summing `1 / (D N)` over at most `N` completions. -/
theorem sum_ite_le_aux {α : Type*} [Fintype α] (R : α → Prop) [DecidablePred R] (P : Prop)
    [Decidable P] (Q : α → Prop) [DecidablePred Q] (hR : ∀ e, R e ↔ P ∧ Q e) (D : ℝ)
    (hD : 0 ≤ D) (N : ℕ) (hN : P → (univ.filter Q).card ≤ N) :
    ∑ e, (if R e then 1 / (D * N) else 0) ≤ (if P then 1 else 0) / D := by
  simp only [hR]
  by_cases hP : P
  · have hc := hN hP
    simp only [hP, true_and, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc' : ((univ.filter Q).card : ℝ) ≤ N := by exact_mod_cast hc
    have h0 : (0 : ℝ) ≤ 1 / (D * N) :=
      div_nonneg zero_le_one (mul_nonneg hD (Nat.cast_nonneg _))
    calc ((univ.filter Q).card : ℝ) * (1 / (D * N)) ≤ N * (1 / (D * N)) :=
          mul_le_mul_of_nonneg_right hc' h0
      _ ≤ 1 / D := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h
          simp only [Nat.cast_zero, mul_zero, div_zero]
          exact div_nonneg zero_le_one hD
        · rcases hD.eq_or_lt with h' | h'
          · rw [← h']; simp
          · apply le_of_eq
            rw [mul_one_div, mul_comm D, ← div_div, div_self (Nat.cast_ne_zero.mpr h.ne')]
  · simp [hP]

/-- Exact version: `N` completions, each `1 / (D N)`. -/
theorem sum_ite_eq_aux {α : Type*} [Fintype α] (R : α → Prop) [DecidablePred R] (P : Prop)
    [Decidable P] (Q : α → Prop) [DecidablePred Q] (hR : ∀ e, R e ↔ P ∧ Q e) (D : ℝ) (N : ℕ)
    (hN : P → (univ.filter Q).card = N ∧ 0 < N) :
    ∑ e, (if R e then 1 / (D * N) else 0) = (if P then 1 else 0) / D := by
  simp only [hR]
  by_cases hP : P
  · obtain ⟨hc, hpos⟩ := hN hP
    simp only [hP, true_and, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]
    rw [mul_one_div, mul_comm D, ← div_div, div_self (Nat.cast_ne_zero.mpr hpos.ne')]
  · simp [hP]

theorem ind_le (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (hA : A → C)
    (hB : B → C) (hAB : ¬ (A ∧ B)) :
    (if A then (1 : ℝ) else 0) + (if B then 1 else 0) ≤ if C then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a, b, c] <;> tauto

/-- B4: the load of every arc is at most `1`. -/
theorem load_le {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) (d : ℕ) (hn : n = 2 * d + 1) (p q : Fin n) :
    ∑ t, wB adj d t * arcInd t (p, q) ≤ 1 := by
  have hD : (0 : ℝ) ≤ 2 * d := by positivity
  rw [load_eq]
  simp only [wB_apply]
  have h1 := Finset.sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin n))) =>
    sum_ite_le_aux _ (adj p c ∧ adj p q ∧ adj q c) (fun e => adj c e ∧ adj e p)
      (fun e => Iff.rfl) (2 * (d : ℝ)) hD (twoPaths adj c p) (fun _ => le_rfl)
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin n))) =>
    sum_ite_le_aux _ (adj a q ∧ adj a p ∧ adj p q) (fun e => adj q e ∧ adj e a)
      (fun e => Iff.rfl) (2 * (d : ℝ)) hD (twoPaths adj q a) (fun _ => le_rfl)
  have h3 := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin n))) =>
    sum_ite_le_aux (fun b => (adj a p ∧ adj a b ∧ adj b p) ∧ (adj p q ∧ adj q a))
      (adj a p ∧ adj p q ∧ adj q a) (fun b => adj a b ∧ adj b p) (fun b => and_reorder)
      (2 * (d : ℝ)) hD (twoPaths adj p a)
      (fun hP => by
        have := twoPaths_succ hT d hn hP.1
        show twoPaths adj a p ≤ twoPaths adj p a
        omega)
  have h4 := Finset.sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin n))) =>
    sum_ite_le_aux (fun b => (adj q c ∧ adj q b ∧ adj b c) ∧ (adj c p ∧ adj p q))
      (adj q c ∧ adj c p ∧ adj p q) (fun b => adj q b ∧ adj b c) (fun b => and_reorder)
      (2 * (d : ℝ)) hD (twoPaths adj c q)
      (fun hP => by
        have := twoPaths_succ hT d hn hP.1
        show twoPaths adj q c ≤ twoPaths adj c q
        omega)
  rw [Finset.sum_comm] at h4
  rw [← Finset.sum_div] at h1 h2 h3 h4
  have e1 : ∑ z, (if adj q z then (1 : ℝ) else 0) = d := by
    rw [Finset.sum_boole]
    have := hT.2.2 q
    have h : (univ.filter (adj q)).card = d := by omega
    exact_mod_cast h
  have e2 : ∑ z, (if adj z p then (1 : ℝ) else 0) = d := by
    rw [Finset.sum_boole]
    exact_mod_cast indeg hT d hn p
  have A1 : ∑ z, (if adj p z ∧ adj p q ∧ adj q z then (1 : ℝ) else 0) +
      ∑ z, (if adj q z ∧ adj z p ∧ adj p q then (1 : ℝ) else 0) ≤ d := by
    rw [← Finset.sum_add_distrib, ← e1]
    exact Finset.sum_le_sum fun z _ => ind_le _ _ _ (fun h => h.2.2) (fun h => h.1)
      (fun h => asymm_of hT h.1.1 h.2.2.1)
  have A2 : ∑ z, (if adj z q ∧ adj z p ∧ adj p q then (1 : ℝ) else 0) +
      ∑ z, (if adj z p ∧ adj p q ∧ adj q z then (1 : ℝ) else 0) ≤ d := by
    rw [← Finset.sum_add_distrib, ← e2]
    exact Finset.sum_le_sum fun z _ => ind_le _ _ _ (fun h => h.2.1) (fun h => h.1)
      (fun h => asymm_of hT h.1.1 h.2.2.2)
  have hfin : (∑ z, (if adj p z ∧ adj p q ∧ adj q z then (1 : ℝ) else 0) +
      ∑ z, (if adj z q ∧ adj z p ∧ adj p q then (1 : ℝ) else 0) +
      ∑ z, (if adj z p ∧ adj p q ∧ adj q z then (1 : ℝ) else 0) +
      ∑ z, (if adj q z ∧ adj z p ∧ adj p q then (1 : ℝ) else 0)) / (2 * (d : ℝ)) ≤ 1 := by
    calc _ ≤ (2 * (d : ℝ)) / (2 * d) := by gcongr; linarith
      _ ≤ 1 := div_self_le_one _
  have hsplit : (∑ z, (if adj p z ∧ adj p q ∧ adj q z then (1 : ℝ) else 0) +
      ∑ z, (if adj z q ∧ adj z p ∧ adj p q then (1 : ℝ) else 0) +
      ∑ z, (if adj z p ∧ adj p q ∧ adj q z then (1 : ℝ) else 0) +
      ∑ z, (if adj q z ∧ adj z p ∧ adj p q then (1 : ℝ) else 0)) / (2 * (d : ℝ)) =
      (∑ z, (if adj p z ∧ adj p q ∧ adj q z then (1 : ℝ) else 0)) / (2 * (d : ℝ)) +
      (∑ z, (if adj z q ∧ adj z p ∧ adj p q then (1 : ℝ) else 0)) / (2 * (d : ℝ)) +
      (∑ z, (if adj z p ∧ adj p q ∧ adj q z then (1 : ℝ) else 0)) / (2 * (d : ℝ)) +
      (∑ z, (if adj q z ∧ adj z p ∧ adj p q then (1 : ℝ) else 0)) / (2 * (d : ℝ)) := by
    simp only [add_div]
  linarith

/-- Transitive triples with source `a`: `d (d - 1) / 2`. -/
theorem trans_count {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) (d : ℕ) (hn : n = 2 * d + 1) (a : Fin n) :
    ∑ b, ∑ c, (if adj a c ∧ adj a b ∧ adj b c then (1 : ℝ) else 0) = ((d : ℝ) * d - d) / 2 := by
  have hd : ∑ b, (if adj a b then (1 : ℝ) else 0) = d := by
    rw [Finset.sum_boole]
    have := hT.2.2 a
    have h : (univ.filter (adj a)).card = d := by omega
    exact_mod_cast h
  have key : ∀ b c, (if adj a c ∧ adj a b ∧ adj b c then (1 : ℝ) else 0) +
      (if adj a b ∧ adj a c ∧ adj c b then 1 else 0) + (if adj a b ∧ b = c then 1 else 0) =
      (if adj a b then 1 else 0) * (if adj a c then 1 else 0) := by
    intro b c
    by_cases hbc : b = c
    · subst hbc
      by_cases hb : adj a b <;> simp [hb, hT.1 b]
    · by_cases hb : adj a b <;> by_cases hc : adj a c
      · by_cases h : adj b c
        · simp [hb, hc, h, hbc, asymm_of hT h]
        · simp [hb, hc, h, hbc, adj_or hT hbc h]
      all_goals simp [hb, hc, hbc]
  have hsym : ∑ b, ∑ c, (if adj a b ∧ adj a c ∧ adj c b then (1 : ℝ) else 0) =
      ∑ b, ∑ c, (if adj a c ∧ adj a b ∧ adj b c then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
  have hdiag : ∑ b, ∑ c, (if adj a b ∧ b = c then (1 : ℝ) else 0) = d := by
    rw [← hd]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero]
  have hsum : ∑ b, ∑ c, ((if adj a c ∧ adj a b ∧ adj b c then (1 : ℝ) else 0) +
      (if adj a b ∧ adj a c ∧ adj c b then 1 else 0) + (if adj a b ∧ b = c then 1 else 0)) =
      (d : ℝ) * d := by
    rw [← hd, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => key b c
  simp only [Finset.sum_add_distrib] at hsum
  rw [hsym, hdiag] at hsum
  linarith

/-- B5: the total weight is at least `n (n - 3) / 8`. -/
theorem total_ge {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hT : IsRegularTournament adj) (d : ℕ) (hn : n = 2 * d + 1) :
    (n : ℝ) * (n - 3) / 8 ≤ ∑ t, wB adj d t := by
  have tot : ∑ t, wB adj d t =
      ∑ a, (∑ b, ∑ c, (if adj a c ∧ adj a b ∧ adj b c then (1 : ℝ) else 0)) / (2 * d) := by
    simp only [Fintype.sum_prod_type, wB_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact sum_ite_eq_aux _ (adj a c ∧ adj a b ∧ adj b c) (fun e => adj c e ∧ adj e a)
      (fun e => Iff.rfl) _ (twoPaths adj c a)
      (fun hP => ⟨rfl, by have := twoPaths_succ hT d hn hP.1; omega⟩)
  rw [tot]
  simp only [trans_count hT d hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hnR : (n : ℝ) = 2 * d + 1 := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [hnR]
    norm_num
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h : ((d : ℝ) * d - d) / 2 / (2 * d) = (d - 1) / 4 := by
      rw [div_div, div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hd0))
        (by norm_num)]
      ring
    rw [h, hnR]
    apply le_of_eq
    ring

/-- **Regular tournaments.** Every regular tournament on `n` vertices has a fractional
`C₄`-packing of total weight at least `n (n - 3) / 8`. -/
theorem fractional_c4_regular_tournament_proof (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hT : IsRegularTournament adj) :
    ∃ w, IsFracPacking adj w ∧ (n : ℝ) * (n - 3) / 8 ≤ ∑ t, w t := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    refine ⟨fun _ => 0, ?_, by simp⟩
    unfold IsFracPacking
    exact ⟨fun _ => le_rfl, fun _ _ => rfl, fun u => u.elim0⟩
  · obtain ⟨d, hn⟩ : ∃ d, n = 2 * d + 1 :=
      ⟨(n - 1) / 2, by have := hT.2.2 ⟨0, hnpos⟩; omega⟩
    refine ⟨wB adj d, ?_, total_ge hT d hn⟩
    unfold IsFracPacking
    exact ⟨fun t => wB_nonneg d t, fun t ht => wB_off hT d t ht,
      fun u v _ => load_le hT d hn u v⟩

end Tournament

end FracC4
