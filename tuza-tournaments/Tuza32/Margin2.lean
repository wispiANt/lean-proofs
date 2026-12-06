module

public import Tuza32.MarginCert2

@[expose] public section

/-!
# Tuza 32: `P(n)` for every `n ≡ 2 (mod 12)`, `n ≥ 14`, given a design (Lemma D end to end)

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), the family `F(n)`
and the weak-duality certificate (tuza32-w6-opus-general/RESULT.md §1-2; tuza32-w7-sol-read/REVIEW.md),
Lemma B and the type-count argument (tuza32-w11-opus-lower/RESULT.md §1-2; tuza32-w12-sol-read/REVIEW.md).

`Design2 t` is the hypothesis: on the labels `Lbl (3t)` (anchor `x`, `u`, and `3t` dipoles of two
`M`-pairs each), a family of `24t² - 2t` triangles avoiding `x`, pairwise sharing at most one label, each
a `u`-triangle on two different dipoles, a diagonal triangle (one label from each pair of a dipole plus a
label of another dipole) or a triangle on three different dipoles, with exactly `6t` of the first two
kinds. These are the triangle-type counts of an S-structured design with no special group (w11 §2);
the schedule job supplies the designs.

`P_class2`: every tournament on `12t + 2` vertices, `t ≥ 1`, has an arc-disjoint packing of at least
`g(n) = ⌈⌊(n-1)²/4⌋/2⌉` transitive triangles, given `Design2 t`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin

open Tuza32

/-- The design hypothesis for `n = 12t + 2` (see the module docstring). -/
structure Design2 (t : ℕ) where
  tris : Finset (Finset (Lbl (3 * t)))
  inter : ∀ B ∈ tris, ∀ B' ∈ tris, B ≠ B' → (B ∩ B').card ≤ 1
  kind : ∀ B ∈ tris, IsU B ∨ IsDiag B ∨ IsGen B
  cardU : (tris.filter IsU).card = 6 * t
  cardDiag : (tris.filter IsDiag).card = 6 * t
  card : tris.card = 24 * t ^ 2 - 2 * t

/-- `g(n) = ⌈⌊(n-1)²/4⌋/2⌉`. -/
def gN (n : ℕ) : ℕ := ((n - 1) ^ 2 / 4 + 1) / 2

lemma gN_class2 (t : ℕ) : gN (12 * t + 2) = 3 * t * (6 * t + 1) := by
  unfold gN
  have h1 : (12 * t + 2 - 1) ^ 2 = 4 * (36 * t ^ 2 + 6 * t) + 1 := by
    rw [show 12 * t + 2 - 1 = 12 * t + 1 by omega]; ring
  rw [h1, show 3 * t * (6 * t + 1) = 18 * t ^ 2 + 3 * t by ring]
  generalize t ^ 2 = T
  omega

variable {d : ℕ}

/-! ## Triangle kinds -/

lemma kind_none {B : Finset (Lbl d)} (h : IsU B ∨ IsDiag B ∨ IsGen B) : (none : Lbl d) ∉ B := by
  rcases h with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> simp [lu, lp]

lemma kind_card {B : Finset (Lbl d)} (h : IsU B ∨ IsDiag B ∨ IsGen B) : B.card = 3 := by
  rcases h with ⟨j₁, j₂, r₁, e₁, r₂, e₂, h12, rfl⟩ | ⟨j, j', e₁, e₂, r', e', hj, rfl⟩ |
    ⟨j₁, j₂, j₃, r₁, e₁, r₂, e₂, r₃, e₃, h12, h13, h23, rfl⟩
  · exact card_three (by simp [lu, lp]) (by simp [lu, lp]) (by simp [lp, h12])
  · exact card_three (by simp [lp]) (by simp [lp, hj]) (by simp [lp, hj])
  · exact card_three (by simp [lp, h12]) (by simp [lp, h13]) (by simp [lp, h23])

/-- No triangle contains an `M`-pair. -/
lemma kind_noM {B : Finset (Lbl d)} (hk : IsU B ∨ IsDiag B ∨ IsGen B) (j : Fin d) (r : Bool) :
    ¬ (lp j r false ∈ B ∧ lp j r true ∈ B) := by
  rintro ⟨h1, h2⟩
  rcases hk with ⟨j₁, j₂, r₁, e₁, r₂, e₂, h12, rfl⟩ | ⟨j₀, j', e₁, e₂, r', e', hj, rfl⟩ |
    ⟨j₁, j₂, j₃, r₁, e₁, r₂, e₂, r₃, e₃, h12, h13, h23, rfl⟩ <;>
  simp only [mem_insert, mem_singleton, lu, lp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    false_or] at h1 h2 <;>
  aesop

lemma U_not_diag {B : Finset (Lbl d)} (hU : IsU B) (hD : IsDiag B) : False := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hU
  obtain ⟨_, _, _, _, _, _, _, h⟩ := hD
  have := congrArg (fun S : Finset (Lbl d) => (lu : Lbl d) ∈ S) h
  simp [lu, lp] at this

lemma U_not_gen {B : Finset (Lbl d)} (hU : IsU B) (hG : IsGen B) : False := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hG
  have := congrArg (fun S : Finset (Lbl d) => (lu : Lbl d) ∈ S) h
  simp [lu, lp] at this

lemma X_inter_kind {B : Finset (Lbl d)} (hk : IsU B ∨ IsDiag B ∨ IsGen B) (j : Fin d) (r : Bool) :
    (B ∩ {none, lp j r false, lp j r true}).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_inter, mem_insert, mem_singleton] at ha hb
  have hn := kind_none hk
  have hM := kind_noM hk j r
  rcases ha with ⟨ha, rfl | rfl | rfl⟩ <;> rcases hb with ⟨hb, rfl | rfl | rfl⟩ <;>
    first | rfl | exact absurd ha hn | exact absurd hb hn |
      exact (hM ⟨by assumption, by assumption⟩).elim

lemma X_inter_X {p q : Fin d × Bool} (hpq : p ≠ q) :
    (({none, lp p.1 p.2 false, lp p.1 p.2 true} : Finset (Lbl d)) ∩
      {none, lp q.1 q.2 false, lp q.1 q.2 true}).card ≤ 1 := by
  rw [card_le_one]
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  intro a ha b hb
  simp only [mem_inter, mem_insert, mem_singleton, lp] at ha hb
  aesop

/-! ## Label classes -/

lemma card_split3 {α : Type*} [DecidableEq α] (f : α → Fin 3) (S : Finset α) :
    S.card = (S.filter fun v => f v = 0).card + (S.filter fun v => f v = 1).card +
      (S.filter fun v => f v = 2).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_three]

lemma labC_zero {uO : Bool} {Z : Finset (Fin d)} {o : Fin d → Bool} {v : Lbl d} :
    labC uO Z o v = 0 ↔ v = none := by
  cases v with
  | none => simp [labC]
  | some w => simp only [labC]; split_ifs <;> simp

lemma card_Lbl : Fintype.card (Lbl d) = 4 * d + 2 := by
  simp only [Lbl, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

lemma card_lab_one (uO : Bool) (Z : Finset (Fin d)) (o : Fin d → Bool) :
    (univ.filter fun v : Lbl d => labC uO Z o v = 1).card = 2 * d + 2 * Z.card + (if uO then 1 else 0) := by
  rw [card_filter, Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
  have h : ∀ j : Fin d, ∑ y : Bool × Bool, (if labC uO Z o (some (some (j, y))) = 1 then 1 else 0) =
      2 + 2 * (if j ∈ Z then 1 else 0) := by
    intro j
    rw [Fintype.sum_prod_type]
    by_cases hj : j ∈ Z <;> cases hoj : o j <;> simp [labC, sideW, hj, hoj]
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, filter_mem_eq_inter, univ_inter]
  cases uO <;> simp [labC, sideW] <;> ring

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] :
    (univ.filter fun a => p (e a)).card = (univ.filter p).card := by
  rw [← card_map e.toEmbedding]
  congr 1
  ext b
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, h, rfl⟩; exact h
  · intro h; exact ⟨e.symm b, by simpa using h, by simp⟩

lemma map_filter_card {N : ℕ} (e : Fin N ≃ Lbl d) (B : Finset (Lbl d)) (f : Lbl d → Fin 3) (k : Fin 3) :
    ((B.map e.symm.toEmbedding).filter fun v => f (e v) = k).card = (B.filter fun v => f v = k).card := by
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro v _
  simp

/-! ## Type fractions of the blocks -/

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

lemma col_eq_two (hT : IsTournament adj) {x v : Fin n} : col adj x v = 2 ↔ adj v x := by
  unfold col
  split_ifs with h1 h2
  · subst h1; simp [hT.irrefl]
  · simp [hT.asymm h2]
  · simp only [true_iff]; exact (hT.tour v x h1).2 h2

lemma typeFrac_D (x : Fin n) (lab : Fin n → Fin 3) (B' : Finset (Fin n)) (i : ℕ)
    (h0 : (B'.filter fun v => lab v = 0).card = 0) (h1 : (B'.filter fun v => lab v = 1).card = i)
    (h2 : (B'.filter fun v => lab v = 2).card = 3 - i) :
    typeFrac adj (col adj x) lab B' = ff adj x i := by
  have : typeSets (col adj x) lab B' = TS adj x i (3 - i) := by
    ext S
    simp only [TS, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have h' : ∀ k : Fin 3, (S.filter fun v => col adj x v = k).card =
          (B'.filter fun v => lab v = k).card := (Finset.mem_filter.1 h).2
      exact ⟨(h' 0).trans h0, (h' 1).trans h1, (h' 2).trans h2⟩
    · rintro ⟨g0, g1, g2⟩
      have key : ∀ k : Fin 3, (S.filter fun v => col adj x v = k).card =
          (B'.filter fun v => lab v = k).card := by
        intro k
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl
        · exact g0.trans h0.symm
        · exact g1.trans h1.symm
        · exact g2.trans h2.symm
      exact Finset.mem_filter.2 ⟨mem_univ _, key⟩
  unfold typeFrac ff
  rw [this]

lemma eq_three_of {S : Finset (Fin n)} {x v w : Fin n} (hS : S.card = 3) (hx : x ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (hxv : x ≠ v) (hxw : x ≠ w) (hvw : v ≠ w) : S = {x, v, w} := by
  have hsub : ({x, v, w} : Finset (Fin n)) ⊆ S := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  exact (eq_of_subset_of_card_le hsub (by rw [card_three hxv hxw hvw]; omega)).symm

lemma typeFrac_X (hT : IsTournament adj) (x : Fin n) (lab : Fin n → Fin 3) (B' : Finset (Fin n))
    (hne : (typeSets (col adj x) lab B').Nonempty) (h0 : (B'.filter fun v => lab v = 0).card = 1)
    (h12 : ((B'.filter fun v => lab v = 1).card = 2 ∧ (B'.filter fun v => lab v = 2).card = 0) ∨
      ((B'.filter fun v => lab v = 1).card = 0 ∧ (B'.filter fun v => lab v = 2).card = 2)) :
    typeFrac adj (col adj x) lab B' = 1 := by
  unfold typeFrac
  have hall : (typeSets (col adj x) lab B').filter (· ∈ transSets adj) = typeSets (col adj x) lab B' := by
    apply filter_true_of_mem
    intro S hS
    replace hS : ∀ k : Fin 3, (S.filter fun v => col adj x v = k).card =
        (B'.filter fun v => lab v = k).card := (Finset.mem_filter.1 hS).2
    have g0 := (hS 0).trans h0
    have g1 := hS 1
    have g2 := hS 2
    have hc := card_three_split (adj := adj) x S
    obtain ⟨y, hy⟩ := card_eq_one.1 g0
    have hyS : y ∈ S.filter fun v => col adj x v = 0 := by rw [hy]; exact mem_singleton_self y
    have hxS : x ∈ S := (col_eq_zero.1 (mem_filter.1 hyS).2) ▸ (mem_filter.1 hyS).1
    rcases h12 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [k1] at g1; rw [k2] at g2
      obtain ⟨v, w, hvw, hvw'⟩ := card_eq_two.1 g1
      have hv : v ∈ S.filter fun v => col adj x v = 1 := by rw [hvw']; simp
      have hw : w ∈ S.filter fun v => col adj x v = 1 := by rw [hvw']; simp
      have hxv : adj x v := (col_eq_one hT).1 (mem_filter.1 hv).2
      have hxw : adj x w := (col_eq_one hT).1 (mem_filter.1 hw).2
      rw [eq_three_of (by omega) hxS (mem_filter.1 hv).1 (mem_filter.1 hw).1
        (by rintro rfl; exact hT.irrefl _ hxv) (by rintro rfl; exact hT.irrefl _ hxw) hvw]
      exact trans_of_source hT hvw hxv hxw
    · rw [k1] at g1; rw [k2] at g2
      obtain ⟨v, w, hvw, hvw'⟩ := card_eq_two.1 g2
      have hv : v ∈ S.filter fun v => col adj x v = 2 := by rw [hvw']; simp
      have hw : w ∈ S.filter fun v => col adj x v = 2 := by rw [hvw']; simp
      have hvx : adj v x := (col_eq_two hT).1 (mem_filter.1 hv).2
      have hwx : adj w x := (col_eq_two hT).1 (mem_filter.1 hw).2
      rw [eq_three_of (by omega) hxS (mem_filter.1 hv).1 (mem_filter.1 hw).1
        (by rintro rfl; exact hT.irrefl _ hvx) (by rintro rfl; exact hT.irrefl _ hwx) hvw]
      exact trans_of_sink hT hvw hvx hwx
  rw [hall, div_self]
  exact_mod_cast (card_pos.2 hne).ne'

/-! ## Averaging over the states -/

/-- The state sum of `φ(#labels on O)` over all design triangles. -/
theorem sum_all (t : ℕ) (ht : 1 ≤ t) (D : Design2 t) (φ : ℕ → ℚ) (uO : Bool) (κ : ℕ) :
    ∑ s ∈ St (3 * t) κ, ∑ B ∈ D.tris, φ ((B.filter fun v => labC uO s.1 s.2 v = 1).card) =
      ((St (3 * t) κ).card : ℚ) * ∑ i ∈ range 4, R2.WW t κ uO i * φ i := by
  rw [sum_comm]
  have hd3 : 3 ≤ 3 * t := by omega
  set G := fun B : Finset (Lbl (3 * t)) =>
    ∑ s ∈ St (3 * t) κ, φ ((B.filter fun v => labC uO s.1 s.2 v = 1).card)
  have hU : ∀ B ∈ D.tris.filter IsU, G B = ((3 * t).choose κ : ℚ) * 2 ^ (3 * t) *
      ∑ i ∈ range 4, wU ((3 * t : ℕ) : ℚ) κ uO i * φ i := by
    intro B hB
    obtain ⟨j₁, j₂, r₁, e₁, r₂, e₂, h12, rfl⟩ := (mem_filter.1 hB).2
    exact sumU φ uO (by omega) h12 r₁ e₁ r₂ e₂
  have hDg : ∀ B ∈ (D.tris.filter fun B => ¬ IsU B).filter IsDiag, G B =
      ((3 * t).choose κ : ℚ) * 2 ^ (3 * t) * ∑ i ∈ range 4, wD ((3 * t : ℕ) : ℚ) κ i * φ i := by
    intro B hB
    obtain ⟨j, j', e₁, e₂, r', e', hj, rfl⟩ := (mem_filter.1 hB).2
    exact sumDiag φ uO (by omega) hj e₁ e₂ r' e'
  have hG : ∀ B ∈ (D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B, G B =
      ((3 * t).choose κ : ℚ) * 2 ^ (3 * t) * ∑ i ∈ range 4, wG ((3 * t : ℕ) : ℚ) κ i * φ i := by
    intro B hB
    obtain ⟨h1, h3⟩ := mem_filter.1 hB
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    rcases D.kind B h1 with h | h | h
    · exact absurd h h2
    · exact absurd h h3
    obtain ⟨j₁, j₂, j₃, r₁, e₁, r₂, e₂, r₃, e₃, h12, h13, h23, rfl⟩ := h
    exact sumGen φ uO hd3 h12 h13 h23 r₁ e₁ r₂ e₂ r₃ e₃
  have hcD : ((D.tris.filter fun B => ¬ IsU B).filter IsDiag).card = 6 * t := by
    rw [filter_filter, ← D.cardDiag]
    congr 1
    apply filter_congr
    intro B _
    exact ⟨fun h => h.2, fun h => ⟨fun hU => U_not_diag hU h, h⟩⟩
  have hc1 := card_filter_add_card_filter_not (s := D.tris) (p := IsU)
  have hc2 := card_filter_add_card_filter_not (s := D.tris.filter fun B => ¬ IsU B) (p := IsDiag)
  have hcard := D.card
  have hcU := D.cardU
  have h2t : 2 * t ≤ 24 * t ^ 2 := by nlinarith
  have hcG : ((((D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B).card : ℕ) : ℚ) =
      24 * (t : ℚ) ^ 2 - 14 * t := by
    have e : ((D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B).card + 12 * t + 2 * t =
        24 * t ^ 2 := by omega
    have e' : ((((D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B).card : ℕ) : ℚ) +
        12 * t + 2 * t = 24 * (t : ℚ) ^ 2 := by exact_mod_cast e
    linarith
  rw [← sum_filter_add_sum_filter_not D.tris IsU,
    ← sum_filter_add_sum_filter_not (D.tris.filter fun B => ¬ IsU B) IsDiag,
    sum_congr rfl hU, sum_congr rfl hDg, sum_congr rfl hG, sum_const, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, hcU, hcD, hcG, card_St]
  simp only [sum_range_succ, sum_range_zero, zero_add, R2.WW]
  push_cast
  ring

/-! ## The main estimate -/

lemma cast_choose_three (a : ℕ) : (a.choose 3 : ℚ) = a * (a - 1) * (a - 2) / 6 := by
  rcases a with _ | a
  · simp
  · have h : (a + 1) * a.choose 2 = (a + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq a 2
    have h2 : (a.choose 2 : ℚ) = a * (a - 1) / 2 := Nat.cast_choose_two ℚ a
    have h' : ((a + 1 : ℕ) : ℚ) * (a.choose 2 : ℚ) = ((a + 1).choose 3 : ℚ) * 3 := by exact_mod_cast h
    rw [h2] at h'
    push_cast at h' ⊢
    linear_combination (-1 / 3 : ℚ) * h'

lemma tMin_ge (a : ℕ) : (a : ℚ) * (a - 1) * (a - 3) / 8 ≤ tMin a := by
  rcases Nat.even_or_odd a with h | h
  · rw [tMin_even h]; nlinarith [(Nat.cast_nonneg a : (0 : ℚ) ≤ a)]
  · rw [tMin_odd h]

lemma lo_div {tr N lo : ℚ} (hN : 0 < N) (h : lo * N ≤ tr) : lo ≤ tr / N := by
  rw [le_div_iff₀ hN]; exact h

/-- **Lemma D, residue 2, for a most balanced anchor with `2a ≥ n`.** -/
theorem core2 (t : ℕ) (ht : 1 ≤ t) (D : Design2 t) {adj : Fin (12 * t + 2) → Fin (12 * t + 2) → Prop}
    (hT : IsTournament adj) (x : Fin (12 * t + 2))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 2 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 2 : ℕ) - 1)|)
    (hx : 12 * t + 2 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ 3 * t * (6 * t + 1) ≤ P.card := by
  have hB := lemmaB hT x hbal hx
  have hxr := outdeg_add_rev hT x
  set a := outdeg adj x with ha_def
  generalize huO : decide (a % 2 = 1) = uO
  set κ := a / 2 - 3 * t with hκ
  have haκ : a = 6 * t + 2 * κ + (if uO then 1 else 0) := by
    subst huO
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega
  have hκd : κ ≤ 3 * t := by omega
  have hcL : Fintype.card (Lbl (3 * t)) = 12 * t + 2 := by rw [card_Lbl]; ring
  let eqv : Fin (12 * t + 2) ≃ Lbl (3 * t) := (Fintype.equivFinOfCardEq hcL).symm
  let val : Finset (Fin (3 * t)) × (Fin (3 * t) → Bool) → ℚ := fun s =>
    ∑ B ∈ D.tris, ff adj x ((B.filter fun v => labC uO s.1 s.2 v = 1).card)
  -- class sizes of the anchor's neighbourhoods
  have c0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adj x v = 1).card = a := card_Oset (adj := adj) x hT
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 2 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1
    omega
  /- One state: Theorem A averaged over class-respecting relabelings. -/
  have hpack : ∀ s ∈ St (3 * t) κ, ∃ P, IsPacking adj P ∧ ⌈(6 * (t : ℚ)) + val s⌉ ≤ (P.card : ℤ) := by
    intro s hs
    have hZ : s.1.card = κ := (mem_powersetCard.1 (mem_product.1 hs).1).2
    let lab : Fin (12 * t + 2) → Fin 3 := fun v => labC uO s.1 s.2 (eqv v)
    let X : Fin (3 * t) × Bool → Finset (Lbl (3 * t)) := fun p => {none, lp p.1 p.2 false, lp p.1 p.2 true}
    let blk : ({B // B ∈ D.tris} ⊕ (Fin (3 * t) × Bool)) → Finset (Fin (12 * t + 2)) :=
      Sum.elim (fun B => B.1.map eqv.symm.toEmbedding) (fun p => (X p).map eqv.symm.toEmbedding)
    have hm : ∀ A C : Finset (Lbl (3 * t)),
        (A.map eqv.symm.toEmbedding ∩ C.map eqv.symm.toEmbedding).card = (A ∩ C).card := fun A C => by
      rw [← map_inter, card_map]
    have hblk : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 1 := by
      rintro (B | p) (B' | q) hij
      · exact (hm _ _).le.trans (D.inter B.1 B.2 B'.1 B'.2
          (fun h => hij (congrArg Sum.inl (Subtype.ext h))))
      · exact (hm _ _).le.trans (X_inter_kind (D.kind B.1 B.2) q.1 q.2)
      · show ((X p).map _ ∩ B'.1.map _).card ≤ 1
        rw [inter_comm]; exact (hm _ _).le.trans (X_inter_kind (D.kind B'.1 B'.2) p.1 p.2)
      · exact (hm _ _).le.trans (X_inter_X (fun h => hij (congrArg Sum.inr h)))
    have hcnt : ∀ k, (univ.filter fun v => lab v = k).card = (univ.filter fun v => col adj x v = k).card := by
      have hL : ∀ k, (univ.filter fun v => lab v = k).card =
          (univ.filter fun v : Lbl (3 * t) => labC uO s.1 s.2 v = k).card := fun k =>
        card_filter_equiv eqv (fun w => labC uO s.1 s.2 w = k)
      have h0 : (univ.filter fun v : Lbl (3 * t) => labC uO s.1 s.2 v = 0).card = 1 := by
        rw [card_eq_one]; exact ⟨none, by ext v; simp [labC_zero]⟩
      have h1 := card_lab_one uO s.1 s.2
      have htot := card_split3 (labC uO s.1 s.2) (univ : Finset (Lbl (3 * t)))
      rw [card_univ, card_Lbl] at htot
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [hL, h0, c0]
      · rw [hL, h1, c1, hZ]; omega
      · rw [hL]; omega
    obtain ⟨σ0, hσ0⟩ := exists_perm_fibers lab (col adj x) hcnt
    obtain ⟨σ, -, P, hP, -, hcard⟩ := theoremP hT blk hblk univ (fun _ => 0)
      (fun i hi => (hi (mem_univ i)).elim) (col adj x) lab ⟨σ0, hσ0⟩
    refine ⟨P, hP, ?_⟩
    simp only [compl_univ, sum_empty, zero_add] at hcard
    have hD : ∀ B : {B // B ∈ D.tris}, typeFrac adj (col adj x) lab (blk (Sum.inl B)) =
        ff adj x ((B.1.filter fun v => labC uO s.1 s.2 v = 1).card) := by
      intro B
      have hk := D.kind B.1 B.2
      have hsp := card_split3 (labC uO s.1 s.2) B.1
      have hb0 : (B.1.filter fun v => labC uO s.1 s.2 v = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv h; rw [labC_zero] at h; subst h; exact kind_none hk hv
      rw [kind_card hk] at hsp
      apply typeFrac_D x lab
      · exact (map_filter_card eqv B.1 (labC uO s.1 s.2) 0).trans hb0
      · exact map_filter_card eqv B.1 (labC uO s.1 s.2) 1
      · exact (map_filter_card eqv B.1 (labC uO s.1 s.2) 2).trans (by omega)
    have hXv : ∀ p : Fin (3 * t) × Bool, typeFrac adj (col adj x) lab (blk (Sum.inr p)) = 1 := by
      intro p
      have hne : (typeSets (col adj x) lab (blk (Sum.inr p))).Nonempty :=
        ⟨(blk (Sum.inr p)).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
      have q1 : (none : Lbl (3 * t)) ≠ lp p.1 p.2 false := by simp [lp]
      have q2 : (none : Lbl (3 * t)) ≠ lp p.1 p.2 true := by simp [lp]
      have q3 : (lp p.1 p.2 false : Lbl (3 * t)) ≠ lp p.1 p.2 true := by simp [lp]
      have hf : ∀ k, ((blk (Sum.inr p)).filter fun v => lab v = k).card =
          (if labC uO s.1 s.2 none = k then 1 else 0) +
          (if labC uO s.1 s.2 (lp p.1 p.2 false) = k then 1 else 0) +
          (if labC uO s.1 s.2 (lp p.1 p.2 true) = k then 1 else 0) := fun k => by
        exact (map_filter_card eqv (X p) (labC uO s.1 s.2) k).trans (card_filter_three q1 q2 q3 _)
      apply typeFrac_X hT x lab _ hne
      · rw [hf]
        cases hc : (decide (p.1 ∈ s.1) || (s.2 p.1 == p.2)) <;> simp [labC, sideW, lp, hc]
      · rw [hf, hf]
        cases hc : (decide (p.1 ∈ s.1) || (s.2 p.1 == p.2)) <;> simp [labC, sideW, lp, hc]
    have hsum : ∑ i, typeFrac adj (col adj x) lab (blk i) = 6 * (t : ℚ) + val s := by
      rw [Fintype.sum_sum_type, sum_congr rfl fun B _ => hD B, sum_congr rfl fun p _ => hXv p,
        sum_coe_sort D.tris (fun B => ff adj x ((B.filter fun v => labC uO s.1 s.2 v = 1).card)),
        sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring
    rw [← hsum]; exact hcard
  /- Average over the states. -/
  have hSt : (St (3 * t) κ).Nonempty := by
    rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos hκd) (by positivity)
  obtain ⟨s, hs, hmax⟩ := exists_max_image (St (3 * t) κ) val hSt
  have hStq : (0 : ℚ) < (St (3 * t) κ).card := by exact_mod_cast card_pos.2 hSt
  have hbest : ∑ i ∈ range 4, R2.WW t κ uO i * ff adj x i ≤ val s := by
    have h1 : ∑ s' ∈ St (3 * t) κ, val s' ≤ ∑ _s' ∈ St (3 * t) κ, val s := sum_le_sum fun s' hs' => hmax s' hs'
    rw [sum_const, nsmul_eq_mul, sum_all t ht D (ff adj x) uO κ] at h1
    exact le_of_mul_le_mul_left h1 hStq
  /- The LP bounds on the transitive fractions. -/
  have hb_nat := c2
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = R2.aa (t : ℚ) (κ : ℚ) uO := by
    have : (a : ℚ) = 6 * (t : ℚ) + 2 * (κ : ℚ) + (if uO then 1 else 0) := by
      rw [haκ]; push_cast; split_ifs <;> simp
    cases uO <;> simp only [R2.aa] at this ⊢ <;> simpa using this
  have hb_q : (b : ℚ) = R2.bb (t : ℚ) (κ : ℚ) uO := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 2 := by exact_mod_cast hb_nat
    have : (b : ℚ) = 12 * (t : ℚ) + 1 - a := by linarith
    rw [this, ha_q]; cases uO <;> simp only [R2.aa, R2.bb] <;> ring
  have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  have hb3 : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hOa : (Oset adj x).card = a := card_Oset (adj := adj) x hT
  have hIb : (Iset adj x).card = b := rfl
  have hNq : ∀ i ∈ range 4, ((TS adj x i (3 - i)).card : ℚ) = R2.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [card_TS (adj := adj) x i (3 - i), hOa, hIb]
    push_cast
    rw [mem_range] at hi
    interval_cases i
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 3 - 0 = 3 from rfl,
        cast_choose_three, hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = R2.aa (t : ℚ) (κ : ℚ) uO * R2.bb (t : ℚ) (κ : ℚ) uO * (R2.bb (t : ℚ) (κ : ℚ) uO - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = R2.aa (t : ℚ) (κ : ℚ) uO * (R2.aa (t : ℚ) (κ : ℚ) uO - 1) * R2.bb (t : ℚ) (κ : ℚ) uO / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three, ha_q]
      rfl
  have hNpos : ∀ i ∈ range 4, (0 : ℚ) < R2.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [← hNq i hi, card_TS (adj := adj) x i (3 - i), hOa, hIb]
    rw [mem_range] at hi
    have : 0 < a.choose i * b.choose (3 - i) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  have hff : ∀ i ∈ range 4, ff adj x i = (tr adj x i : ℚ) / R2.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi; unfold ff tr; rw [hNq i hi]
  have htrle : ∀ i, (tr adj x i : ℚ) ≤ (TS adj x i (3 - i)).card := fun i => by
    unfold tr; exact_mod_cast card_filter_le _ _
  have hlo : ∀ i ∈ range 4, 1 - R2.UU (t : ℚ) (κ : ℚ) uO i ≤ ff adj x i := by
    intro i hi
    rw [hff i hi]
    apply lo_div (hNpos i hi)
    have hA := ha3
    have hBb := hb3
    rw [mem_range] at hi
    interval_cases i
    · -- inside `I`
      have h1 : tMin b ≤ (tr adj x 0 : ℚ) := by
        have := tMin_le_inside hT (Iset adj x)
        unfold tr; rw [show 3 - 0 = 3 from rfl, TS_zero hT x]; exact this
      have h2 := tMin_ge b
      have e : (1 - R2.UU (t : ℚ) (κ : ℚ) uO 0) * R2.NN (t : ℚ) (κ : ℚ) uO 0 = (b : ℚ) * (b - 1) * (b - 3) / 8 := by
        show (1 - (R2.bb (t : ℚ) (κ : ℚ) uO + 1) / (4 * (R2.bb (t : ℚ) (κ : ℚ) uO - 2))) *
          (R2.bb (t : ℚ) (κ : ℚ) uO * (R2.bb (t : ℚ) (κ : ℚ) uO - 1) * (R2.bb (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← hb_q]
        have : (b : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · -- one in `O`, two in `I`
      have h1 := cyc12 hT x
      have hN1 : ((TS adj x 1 2).card : ℚ) = R2.NN (t : ℚ) (κ : ℚ) uO 1 := hNq 1 (by simp)
      rw [hOa, hIb, hN1] at h1
      have e : (1 - R2.UU (t : ℚ) (κ : ℚ) uO 1) * R2.NN (t : ℚ) (κ : ℚ) uO 1 =
          R2.NN (t : ℚ) (κ : ℚ) uO 1 - (a : ℚ) * (b : ℚ) ^ 2 / 4 := by
        show (1 - R2.bb (t : ℚ) (κ : ℚ) uO / (2 * (R2.bb (t : ℚ) (κ : ℚ) uO - 1))) *
          (R2.aa (t : ℚ) (κ : ℚ) uO * R2.bb (t : ℚ) (κ : ℚ) uO * (R2.bb (t : ℚ) (κ : ℚ) uO - 1) / 2) =
          R2.aa (t : ℚ) (κ : ℚ) uO * R2.bb (t : ℚ) (κ : ℚ) uO * (R2.bb (t : ℚ) (κ : ℚ) uO - 1) / 2 - _
        rw [← ha_q, ← hb_q]
        have : (b : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · -- two in `O`, one in `I`
      have h1 := cyc21 hT x
      have hN2 : ((TS adj x 2 1).card : ℚ) = R2.NN (t : ℚ) (κ : ℚ) uO 2 := hNq 2 (by simp)
      rw [hOa, hIb, hN2] at h1
      have e : (1 - R2.UU (t : ℚ) (κ : ℚ) uO 2) * R2.NN (t : ℚ) (κ : ℚ) uO 2 =
          R2.NN (t : ℚ) (κ : ℚ) uO 2 - (b : ℚ) * (a : ℚ) ^ 2 / 4 := by
        show (1 - R2.aa (t : ℚ) (κ : ℚ) uO / (2 * (R2.aa (t : ℚ) (κ : ℚ) uO - 1))) *
          (R2.aa (t : ℚ) (κ : ℚ) uO * (R2.aa (t : ℚ) (κ : ℚ) uO - 1) * R2.bb (t : ℚ) (κ : ℚ) uO / 2) =
          R2.aa (t : ℚ) (κ : ℚ) uO * (R2.aa (t : ℚ) (κ : ℚ) uO - 1) * R2.bb (t : ℚ) (κ : ℚ) uO / 2 - _
        rw [← ha_q, ← hb_q]
        have : (a : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · -- inside `O`
      have h1 : tMin a ≤ (tr adj x 3 : ℚ) := by
        have := tMin_le_inside hT (Oset adj x)
        rw [hOa] at this
        unfold tr; rw [show 3 - 3 = 0 from rfl, TS_three hT x]; exact this
      have h2 := tMin_ge a
      have e : (1 - R2.UU (t : ℚ) (κ : ℚ) uO 3) * R2.NN (t : ℚ) (κ : ℚ) uO 3 = (a : ℚ) * (a - 1) * (a - 3) / 8 := by
        show (1 - (R2.aa (t : ℚ) (κ : ℚ) uO + 1) / (4 * (R2.aa (t : ℚ) (κ : ℚ) uO - 2))) *
          (R2.aa (t : ℚ) (κ : ℚ) uO * (R2.aa (t : ℚ) (κ : ℚ) uO - 1) * (R2.aa (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← ha_q]
        have : (a : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
  have hhi : ∀ i ∈ range 4, ff adj x i ≤ 1 := by
    intro i hi
    rw [hff i hi, div_le_one (hNpos i hi), ← hNq i hi]
    exact htrle i
  have hL : R2.LL (t : ℚ) (κ : ℚ) uO ≤ ∑ i ∈ range 4, R2.NN (t : ℚ) (κ : ℚ) uO i * ff adj x i := by
    have e1 : ∑ i ∈ range 4, R2.NN (t : ℚ) (κ : ℚ) uO i * ff adj x i = ∑ i ∈ range 4, (tr adj x i : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hff i hi]; field_simp [(hNpos i hi).ne']
    rw [e1, ← Nat.cast_sum, ← sum_tr hT x]
    have hv : ∀ v, v ≠ x → 6 * t + 1 + (a - (6 * t + 1)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 1)) ≤ 6 * t := by
      intro v _
      have h := hbal v
      have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - ((12 * t + 2 : ℕ) - 1) := by push_cast; omega
      rw [abs_of_nonneg hpos] at h
      rcases le_abs'.1 h with h | h <;> push_cast at h <;> omega
    have := trans_avoid_ge hT x (6 * t) (a - (6 * t + 1)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 1) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [R2.LL, R2.mm]
    push_cast; ring
  have hLP := lp_bound (ff adj x) (R2.NN (t : ℚ) (κ : ℚ) uO) (R2.WW (t : ℚ) (κ : ℚ) uO) (R2.UU (t : ℚ) (κ : ℚ) uO) (R2.rho (t : ℚ))
    (R2.LL (t : ℚ) (κ : ℚ) uO) hlo hhi (R2.rho_nonneg (t : ℚ) (by exact_mod_cast ht)) hL (R2.sumW (t : ℚ) (κ : ℚ) uO (by exact_mod_cast ht))
  /- The certificate. -/
  have hcertE : 0 < R2.base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < R2.eps (t : ℚ) (κ : ℚ) uO i then R2.eps (t : ℚ) (κ : ℚ) uO i * R2.UU (t : ℚ) (κ : ℚ) uO i
        else 0) := by
    rw [R2.exprB_eq]
    have ht' : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    cases uO
    · simp at haκ
      have hk1 : 1 ≤ κ := by omega
      have hk2 : 2 * κ ≤ 3 * t + 1 := by omega
      exact R2.cert_pos_false _ _ ht' (by exact_mod_cast hk1) (by exact_mod_cast hk2) _ _ _ _
    · simp at haκ
      have hk2 : 2 * κ ≤ 3 * t := by omega
      exact R2.cert_pos_true _ _ ht' (by positivity) (by exact_mod_cast hk2) _ _ _ _
  have hcert : 0 < R2.base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < R2.WW (t : ℚ) (κ : ℚ) uO i - R2.rho (t : ℚ) * R2.NN (t : ℚ) (κ : ℚ) uO i
        then (R2.WW (t : ℚ) (κ : ℚ) uO i - R2.rho (t : ℚ) * R2.NN (t : ℚ) (κ : ℚ) uO i) *
          R2.UU (t : ℚ) (κ : ℚ) uO i else 0) := hcertE
  unfold R2.base R2.mm at hcert
  /- Conclusion. -/
  obtain ⟨P, hP, hPc⟩ := hpack s hs
  refine ⟨P, hP, ?_⟩
  have hfin : ((3 * t * (6 * t + 1) : ℕ) : ℚ) - 1 < 6 * (t : ℚ) + val s := by
    have hg : ((3 * t * (6 * t + 1) : ℕ) : ℚ) = R2.gg (t : ℚ) := by
      simp only [R2.gg, R2.mm]; push_cast; ring
    rw [hg]
    linarith
  have hceil : ((3 * t * (6 * t + 1) : ℕ) : ℤ) - 1 < ⌈6 * (t : ℚ) + val s⌉ := by
    rw [Int.lt_ceil]; push_cast at hfin ⊢; linarith
  have hfinal : ((3 * t * (6 * t + 1) : ℕ) : ℤ) ≤ (P.card : ℤ) := by linarith
  exact_mod_cast hfinal

/-- **`P(n)` for `n ≡ 2 (mod 12)`, `n ≥ 14`, given the design.** Every tournament on `12t + 2`
vertices has at least `g(12t + 2)` arc-disjoint transitive triangles. -/
theorem P_class2 (t : ℕ) (ht : 1 ≤ t) (D : Design2 t) : NuLB (12 * t + 2) (gN (12 * t + 2)) := by
  rw [gN_class2]
  intro adj hT
  obtain ⟨x, -, hxmin⟩ := exists_min_image (univ : Finset (Fin (12 * t + 2)))
    (fun v => |2 * (outdeg adj v : ℤ) - ((12 * t + 2 : ℕ) - 1)|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 2 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 2 : ℕ) - 1)| := fun v => hxmin v (mem_univ v)
  by_cases hx : 12 * t + 2 ≤ 2 * outdeg adj x
  · exact core2 t ht D hT x hbal hx
  · have hr := outdeg_add_rev hT x
    have hbal' : ∀ v, |(2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 2 : ℕ) - 1))| ≤
        |2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 2 : ℕ) - 1)| := by
      intro v
      have hv := outdeg_add_rev hT v
      have e1 : (2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 2 : ℕ) - 1)) =
          -(2 * (outdeg adj x : ℤ) - ((12 * t + 2 : ℕ) - 1)) := by push_cast; omega
      have e2 : (2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 2 : ℕ) - 1)) =
          -(2 * (outdeg adj v : ℤ) - ((12 * t + 2 : ℕ) - 1)) := by push_cast; omega
      rw [e1, e2, abs_neg, abs_neg]
      exact hbal v
    obtain ⟨P, hP, hc⟩ := core2 t ht D hT.rev x hbal' (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

end Tuza32.Margin

end
