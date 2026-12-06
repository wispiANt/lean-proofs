module

public import Tuza32.Margin2
public import Tuza32.MarginCert6

@[expose] public section

/-!
# Tuza 32: `P(n)` for every `n ≡ 6 (mod 12)`, `n ≥ 18`, given a dipole design (Lemma D)

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), the family `F(n)`
and the weak-duality certificate (tuza32-w6-opus-general/RESULT.md §1-2; tuza32-w7-sol-read/REVIEW.md),
Lemma B and the type-count argument (tuza32-w11-opus-lower/RESULT.md §1-2; tuza32-w12-sol-read/REVIEW.md).

For `n = 12t + 18` the filler of the special group is `D_18`, whose clusters are four dipoles, so the
class has no star and no tripole (w11 §2: "for classes 2 and 6 there are no specials"). The labels are
`Lbl (3t + 4)`: the anchor `x`, `u`, and `3t + 4` dipoles. The proof is lean10's class-2 proof
(`Margin2.lean`) with `d = 3t + 4` dipoles in place of `3t`; the generic lemmas are imported from it.

`Design6 t`: a family of `24t² + 62t + 40` triangles avoiding `x`, pairwise sharing at most one label,
each a `u`-triangle, a diagonal triangle or a triangle on three dipoles, with `6t + 8` of each of the
first two kinds (lean11 `table 6`). `Class6Spec.lean` builds it from lean11's `FSpec`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin

open Tuza32

/-- The design hypothesis for `n = 12t + 18` (see the module docstring). -/
structure Design6 (t : ℕ) where
  tris : Finset (Finset (Lbl (3 * t + 4)))
  inter : ∀ B ∈ tris, ∀ B' ∈ tris, B ≠ B' → (B ∩ B').card ≤ 1
  kind : ∀ B ∈ tris, IsU B ∨ IsDiag B ∨ IsGen B
  cardU : (tris.filter IsU).card = 6 * t + 8
  cardDiag : (tris.filter IsDiag).card = 6 * t + 8
  card : tris.card = 24 * t ^ 2 + 62 * t + 40

lemma gN_class6 (t : ℕ) : gN (12 * t + 18) = (3 * t + 4) * (6 * t + 9) := by
  unfold gN
  have h1 : (12 * t + 18 - 1) ^ 2 = 4 * (36 * t ^ 2 + 102 * t + 72) + 1 := by
    rw [show 12 * t + 18 - 1 = 12 * t + 17 by omega]; ring
  rw [h1, show (3 * t + 4) * (6 * t + 9) = 18 * t ^ 2 + 51 * t + 36 by ring]
  generalize t ^ 2 = T
  omega

/-! ## Averaging over the states -/

/-- The state sum of `φ(#labels on O)` over all design triangles. -/
theorem sum_all6 (t : ℕ) (D : Design6 t) (φ : ℕ → ℚ) (uO : Bool) (κ : ℕ) :
    ∑ s ∈ St (3 * t + 4) κ, ∑ B ∈ D.tris, φ ((B.filter fun v => labC uO s.1 s.2 v = 1).card) =
      ((St (3 * t + 4) κ).card : ℚ) * ∑ i ∈ range 4, R6.WW t κ uO i * φ i := by
  rw [sum_comm]
  have hd3 : 3 ≤ 3 * t + 4 := by omega
  set G := fun B : Finset (Lbl (3 * t + 4)) =>
    ∑ s ∈ St (3 * t + 4) κ, φ ((B.filter fun v => labC uO s.1 s.2 v = 1).card)
  have hU : ∀ B ∈ D.tris.filter IsU, G B = ((3 * t + 4).choose κ : ℚ) * 2 ^ (3 * t + 4) *
      ∑ i ∈ range 4, wU ((3 * t + 4 : ℕ) : ℚ) κ uO i * φ i := by
    intro B hB
    obtain ⟨j₁, j₂, r₁, e₁, r₂, e₂, h12, rfl⟩ := (mem_filter.1 hB).2
    exact sumU φ uO (by omega) h12 r₁ e₁ r₂ e₂
  have hDg : ∀ B ∈ (D.tris.filter fun B => ¬ IsU B).filter IsDiag, G B =
      ((3 * t + 4).choose κ : ℚ) * 2 ^ (3 * t + 4) * ∑ i ∈ range 4, wD ((3 * t + 4 : ℕ) : ℚ) κ i * φ i := by
    intro B hB
    obtain ⟨j, j', e₁, e₂, r', e', hj, rfl⟩ := (mem_filter.1 hB).2
    exact sumDiag φ uO (by omega) hj e₁ e₂ r' e'
  have hG : ∀ B ∈ (D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B, G B =
      ((3 * t + 4).choose κ : ℚ) * 2 ^ (3 * t + 4) * ∑ i ∈ range 4, wG ((3 * t + 4 : ℕ) : ℚ) κ i * φ i := by
    intro B hB
    obtain ⟨h1, h3⟩ := mem_filter.1 hB
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    rcases D.kind B h1 with h | h | h
    · exact absurd h h2
    · exact absurd h h3
    obtain ⟨j₁, j₂, j₃, r₁, e₁, r₂, e₂, r₃, e₃, h12, h13, h23, rfl⟩ := h
    exact sumGen φ uO hd3 h12 h13 h23 r₁ e₁ r₂ e₂ r₃ e₃
  have hcD : ((D.tris.filter fun B => ¬ IsU B).filter IsDiag).card = 6 * t + 8 := by
    rw [filter_filter, ← D.cardDiag]
    congr 1
    apply filter_congr
    intro B _
    exact ⟨fun h => h.2, fun h => ⟨fun hU => U_not_diag hU h, h⟩⟩
  have hc1 := card_filter_add_card_filter_not (s := D.tris) (p := IsU)
  have hc2 := card_filter_add_card_filter_not (s := D.tris.filter fun B => ¬ IsU B) (p := IsDiag)
  have hcard := D.card
  have hcU := D.cardU
  have hcG : ((((D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B).card : ℕ) : ℚ) =
      24 * (t : ℚ) ^ 2 + 50 * t + 24 := by
    have e : ((D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B).card + 12 * t + 16 =
        24 * t ^ 2 + 62 * t + 40 := by omega
    have e' : ((((D.tris.filter fun B => ¬ IsU B).filter fun B => ¬ IsDiag B).card : ℕ) : ℚ) +
        12 * t + 16 = 24 * (t : ℚ) ^ 2 + 62 * t + 40 := by exact_mod_cast e
    linarith
  rw [← sum_filter_add_sum_filter_not D.tris IsU,
    ← sum_filter_add_sum_filter_not (D.tris.filter fun B => ¬ IsU B) IsDiag,
    sum_congr rfl hU, sum_congr rfl hDg, sum_congr rfl hG, sum_const, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, hcU, hcD, hcG, card_St]
  simp only [sum_range_succ, sum_range_zero, zero_add, R6.WW]
  push_cast
  ring

/-! ## The main estimate -/

/-- **Lemma D, residue 6, for a most balanced anchor with `2a ≥ n`.** -/
theorem core6 (t : ℕ) (D : Design6 t) {adj : Fin (12 * t + 18) → Fin (12 * t + 18) → Prop}
    (hT : IsTournament adj) (x : Fin (12 * t + 18))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 18 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 18 : ℕ) - 1)|)
    (hx : 12 * t + 18 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ (3 * t + 4) * (6 * t + 9) ≤ P.card := by
  have hB := lemmaB hT x hbal hx
  have hxr := outdeg_add_rev hT x
  set a := outdeg adj x with ha_def
  generalize huO : decide (a % 2 = 1) = uO
  set κ := a / 2 - (3 * t + 4) with hκ
  have haκ : a = 6 * t + 8 + 2 * κ + (if uO then 1 else 0) := by
    subst huO
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega
  have hκd : κ ≤ 3 * t + 4 := by omega
  have hcL : Fintype.card (Lbl (3 * t + 4)) = 12 * t + 18 := by rw [card_Lbl]; ring
  let eqv : Fin (12 * t + 18) ≃ Lbl (3 * t + 4) := (Fintype.equivFinOfCardEq hcL).symm
  let val : Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool) → ℚ := fun s =>
    ∑ B ∈ D.tris, ff adj x ((B.filter fun v => labC uO s.1 s.2 v = 1).card)
  -- class sizes of the anchor's neighbourhoods
  have c0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adj x v = 1).card = a := card_Oset (adj := adj) x hT
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 18 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1
    omega
  /- One state: Theorem A averaged over class-respecting relabelings. -/
  have hpack : ∀ s ∈ St (3 * t + 4) κ, ∃ P, IsPacking adj P ∧
      ⌈(6 * (t : ℚ) + 8) + val s⌉ ≤ (P.card : ℤ) := by
    intro s hs
    have hZ : s.1.card = κ := (mem_powersetCard.1 (mem_product.1 hs).1).2
    let lab : Fin (12 * t + 18) → Fin 3 := fun v => labC uO s.1 s.2 (eqv v)
    let X : Fin (3 * t + 4) × Bool → Finset (Lbl (3 * t + 4)) :=
      fun p => {none, lp p.1 p.2 false, lp p.1 p.2 true}
    let blk : ({B // B ∈ D.tris} ⊕ (Fin (3 * t + 4) × Bool)) → Finset (Fin (12 * t + 18)) :=
      Sum.elim (fun B => B.1.map eqv.symm.toEmbedding) (fun p => (X p).map eqv.symm.toEmbedding)
    have hm : ∀ A C : Finset (Lbl (3 * t + 4)),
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
    have hcnt : ∀ k, (univ.filter fun v => lab v = k).card =
        (univ.filter fun v => col adj x v = k).card := by
      have hL : ∀ k, (univ.filter fun v => lab v = k).card =
          (univ.filter fun v : Lbl (3 * t + 4) => labC uO s.1 s.2 v = k).card := fun k =>
        card_filter_equiv eqv (fun w => labC uO s.1 s.2 w = k)
      have h0 : (univ.filter fun v : Lbl (3 * t + 4) => labC uO s.1 s.2 v = 0).card = 1 := by
        rw [card_eq_one]; exact ⟨none, by ext v; simp [labC_zero]⟩
      have h1 := card_lab_one uO s.1 s.2
      have htot := card_split3 (labC uO s.1 s.2) (univ : Finset (Lbl (3 * t + 4)))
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
    have hXv : ∀ p : Fin (3 * t + 4) × Bool, typeFrac adj (col adj x) lab (blk (Sum.inr p)) = 1 := by
      intro p
      have hne : (typeSets (col adj x) lab (blk (Sum.inr p))).Nonempty :=
        ⟨(blk (Sum.inr p)).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
      have q1 : (none : Lbl (3 * t + 4)) ≠ lp p.1 p.2 false := by simp [lp]
      have q2 : (none : Lbl (3 * t + 4)) ≠ lp p.1 p.2 true := by simp [lp]
      have q3 : (lp p.1 p.2 false : Lbl (3 * t + 4)) ≠ lp p.1 p.2 true := by simp [lp]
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
    have hsum : ∑ i, typeFrac adj (col adj x) lab (blk i) = (6 * (t : ℚ) + 8) + val s := by
      rw [Fintype.sum_sum_type, sum_congr rfl fun B _ => hD B, sum_congr rfl fun p _ => hXv p,
        sum_coe_sort D.tris (fun B => ff adj x ((B.filter fun v => labC uO s.1 s.2 v = 1).card)),
        sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring
    rw [← hsum]; exact hcard
  /- Average over the states. -/
  have hSt : (St (3 * t + 4) κ).Nonempty := by
    rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos hκd) (by positivity)
  obtain ⟨s, hs, hmax⟩ := exists_max_image (St (3 * t + 4) κ) val hSt
  have hStq : (0 : ℚ) < (St (3 * t + 4) κ).card := by exact_mod_cast card_pos.2 hSt
  have hbest : ∑ i ∈ range 4, R6.WW t κ uO i * ff adj x i ≤ val s := by
    have h1 : ∑ s' ∈ St (3 * t + 4) κ, val s' ≤ ∑ _s' ∈ St (3 * t + 4) κ, val s :=
      sum_le_sum fun s' hs' => hmax s' hs'
    rw [sum_const, nsmul_eq_mul, sum_all6 t D (ff adj x) uO κ] at h1
    exact le_of_mul_le_mul_left h1 hStq
  /- The LP bounds on the transitive fractions. -/
  have hb_nat := c2
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = R6.aa (t : ℚ) (κ : ℚ) uO := by
    have : (a : ℚ) = 6 * (t : ℚ) + 8 + 2 * (κ : ℚ) + (if uO then 1 else 0) := by
      rw [haκ]; push_cast; split_ifs <;> simp
    cases uO <;> simp only [R6.aa] at this ⊢ <;> simp at this <;> linarith
  have hb_q : (b : ℚ) = R6.bb (t : ℚ) (κ : ℚ) uO := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 18 := by exact_mod_cast hb_nat
    have : (b : ℚ) = 12 * (t : ℚ) + 17 - a := by linarith
    rw [this, ha_q]; cases uO <;> simp only [R6.aa, R6.bb] <;> ring
  have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  have hb3 : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hOa : (Oset adj x).card = a := card_Oset (adj := adj) x hT
  have hIb : (Iset adj x).card = b := rfl
  have hNq : ∀ i ∈ range 4, ((TS adj x i (3 - i)).card : ℚ) = R6.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [card_TS (adj := adj) x i (3 - i), hOa, hIb]
    push_cast
    rw [mem_range] at hi
    interval_cases i
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 3 - 0 = 3 from rfl,
        cast_choose_three, hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = R6.aa (t : ℚ) (κ : ℚ) uO * R6.bb (t : ℚ) (κ : ℚ) uO * (R6.bb (t : ℚ) (κ : ℚ) uO - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = R6.aa (t : ℚ) (κ : ℚ) uO * (R6.aa (t : ℚ) (κ : ℚ) uO - 1) * R6.bb (t : ℚ) (κ : ℚ) uO / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three, ha_q]
      rfl
  have hNpos : ∀ i ∈ range 4, (0 : ℚ) < R6.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [← hNq i hi, card_TS (adj := adj) x i (3 - i), hOa, hIb]
    rw [mem_range] at hi
    have : 0 < a.choose i * b.choose (3 - i) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  have hff : ∀ i ∈ range 4, ff adj x i = (tr adj x i : ℚ) / R6.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi; unfold ff tr; rw [hNq i hi]
  have htrle : ∀ i, (tr adj x i : ℚ) ≤ (TS adj x i (3 - i)).card := fun i => by
    unfold tr; exact_mod_cast card_filter_le _ _
  have hlo : ∀ i ∈ range 4, 1 - R6.UU (t : ℚ) (κ : ℚ) uO i ≤ ff adj x i := by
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
      have e : (1 - R6.UU (t : ℚ) (κ : ℚ) uO 0) * R6.NN (t : ℚ) (κ : ℚ) uO 0 =
          (b : ℚ) * (b - 1) * (b - 3) / 8 := by
        show (1 - (R6.bb (t : ℚ) (κ : ℚ) uO + 1) / (4 * (R6.bb (t : ℚ) (κ : ℚ) uO - 2))) *
          (R6.bb (t : ℚ) (κ : ℚ) uO * (R6.bb (t : ℚ) (κ : ℚ) uO - 1) *
            (R6.bb (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← hb_q]
        have : (b : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · -- one in `O`, two in `I`
      have h1 := cyc12 hT x
      have hN1 : ((TS adj x 1 2).card : ℚ) = R6.NN (t : ℚ) (κ : ℚ) uO 1 := hNq 1 (by simp)
      rw [hOa, hIb, hN1] at h1
      have e : (1 - R6.UU (t : ℚ) (κ : ℚ) uO 1) * R6.NN (t : ℚ) (κ : ℚ) uO 1 =
          R6.NN (t : ℚ) (κ : ℚ) uO 1 - (a : ℚ) * (b : ℚ) ^ 2 / 4 := by
        show (1 - R6.bb (t : ℚ) (κ : ℚ) uO / (2 * (R6.bb (t : ℚ) (κ : ℚ) uO - 1))) *
          (R6.aa (t : ℚ) (κ : ℚ) uO * R6.bb (t : ℚ) (κ : ℚ) uO * (R6.bb (t : ℚ) (κ : ℚ) uO - 1) / 2) =
          R6.aa (t : ℚ) (κ : ℚ) uO * R6.bb (t : ℚ) (κ : ℚ) uO * (R6.bb (t : ℚ) (κ : ℚ) uO - 1) / 2 - _
        rw [← ha_q, ← hb_q]
        have : (b : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · -- two in `O`, one in `I`
      have h1 := cyc21 hT x
      have hN2 : ((TS adj x 2 1).card : ℚ) = R6.NN (t : ℚ) (κ : ℚ) uO 2 := hNq 2 (by simp)
      rw [hOa, hIb, hN2] at h1
      have e : (1 - R6.UU (t : ℚ) (κ : ℚ) uO 2) * R6.NN (t : ℚ) (κ : ℚ) uO 2 =
          R6.NN (t : ℚ) (κ : ℚ) uO 2 - (b : ℚ) * (a : ℚ) ^ 2 / 4 := by
        show (1 - R6.aa (t : ℚ) (κ : ℚ) uO / (2 * (R6.aa (t : ℚ) (κ : ℚ) uO - 1))) *
          (R6.aa (t : ℚ) (κ : ℚ) uO * (R6.aa (t : ℚ) (κ : ℚ) uO - 1) * R6.bb (t : ℚ) (κ : ℚ) uO / 2) =
          R6.aa (t : ℚ) (κ : ℚ) uO * (R6.aa (t : ℚ) (κ : ℚ) uO - 1) * R6.bb (t : ℚ) (κ : ℚ) uO / 2 - _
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
      have e : (1 - R6.UU (t : ℚ) (κ : ℚ) uO 3) * R6.NN (t : ℚ) (κ : ℚ) uO 3 =
          (a : ℚ) * (a - 1) * (a - 3) / 8 := by
        show (1 - (R6.aa (t : ℚ) (κ : ℚ) uO + 1) / (4 * (R6.aa (t : ℚ) (κ : ℚ) uO - 2))) *
          (R6.aa (t : ℚ) (κ : ℚ) uO * (R6.aa (t : ℚ) (κ : ℚ) uO - 1) *
            (R6.aa (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← ha_q]
        have : (a : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
  have hhi : ∀ i ∈ range 4, ff adj x i ≤ 1 := by
    intro i hi
    rw [hff i hi, div_le_one (hNpos i hi), ← hNq i hi]
    exact htrle i
  have hL : R6.LL (t : ℚ) (κ : ℚ) uO ≤ ∑ i ∈ range 4, R6.NN (t : ℚ) (κ : ℚ) uO i * ff adj x i := by
    have e1 : ∑ i ∈ range 4, R6.NN (t : ℚ) (κ : ℚ) uO i * ff adj x i =
        ∑ i ∈ range 4, (tr adj x i : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hff i hi]; field_simp [(hNpos i hi).ne']
    rw [e1, ← Nat.cast_sum, ← sum_tr hT x]
    have hv : ∀ v, v ≠ x → 6 * t + 8 + 1 + (a - (6 * t + 9)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 9)) ≤ 6 * t + 8 := by
      intro v _
      have h := hbal v
      have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - ((12 * t + 18 : ℕ) - 1) := by push_cast; omega
      rw [abs_of_nonneg hpos] at h
      rcases le_abs'.1 h with h | h <;> push_cast at h <;> omega
    have := trans_avoid_ge hT x (6 * t + 8) (a - (6 * t + 9)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 9) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 9 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [R6.LL, R6.mm]
    push_cast; ring
  have ht0 : (0 : ℚ) ≤ (t : ℚ) := by positivity
  have hLP := lp_bound (ff adj x) (R6.NN (t : ℚ) (κ : ℚ) uO) (R6.WW (t : ℚ) (κ : ℚ) uO)
    (R6.UU (t : ℚ) (κ : ℚ) uO) (R6.rho (t : ℚ)) (R6.LL (t : ℚ) (κ : ℚ) uO) hlo hhi
    (R6.rho_nonneg (t : ℚ) ht0) hL (R6.sumW (t : ℚ) (κ : ℚ) uO ht0)
  /- The certificate. -/
  have hcertE : 0 < R6.base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < R6.eps (t : ℚ) (κ : ℚ) uO i then R6.eps (t : ℚ) (κ : ℚ) uO i * R6.UU (t : ℚ) (κ : ℚ) uO i
        else 0) := by
    rw [R6.exprB_eq]
    cases uO
    · simp at haκ
      have hk1 : 1 ≤ κ := by omega
      have hk2 : 2 * κ ≤ 3 * t + 5 := by omega
      exact R6.cert_pos_false _ _ ht0 (by exact_mod_cast hk1) (by exact_mod_cast hk2) _ _ _ _
    · simp at haκ
      have hk2 : 2 * κ ≤ 3 * t + 4 := by omega
      exact R6.cert_pos_true _ _ ht0 (by positivity) (by exact_mod_cast hk2) _ _ _ _
  have hcert : 0 < R6.base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < R6.WW (t : ℚ) (κ : ℚ) uO i - R6.rho (t : ℚ) * R6.NN (t : ℚ) (κ : ℚ) uO i
        then (R6.WW (t : ℚ) (κ : ℚ) uO i - R6.rho (t : ℚ) * R6.NN (t : ℚ) (κ : ℚ) uO i) *
          R6.UU (t : ℚ) (κ : ℚ) uO i else 0) := hcertE
  unfold R6.base R6.mm at hcert
  /- Conclusion. -/
  obtain ⟨P, hP, hPc⟩ := hpack s hs
  refine ⟨P, hP, ?_⟩
  have hfin : (((3 * t + 4) * (6 * t + 9) : ℕ) : ℚ) - 1 < (6 * (t : ℚ) + 8) + val s := by
    have hg : (((3 * t + 4) * (6 * t + 9) : ℕ) : ℚ) = R6.gg (t : ℚ) := by
      simp only [R6.gg, R6.mm]; push_cast; ring
    rw [hg]
    linarith
  have hceil : (((3 * t + 4) * (6 * t + 9) : ℕ) : ℤ) - 1 < ⌈(6 * (t : ℚ) + 8) + val s⌉ := by
    rw [Int.lt_ceil]; push_cast at hfin ⊢; linarith
  have hfinal : (((3 * t + 4) * (6 * t + 9) : ℕ) : ℤ) ≤ (P.card : ℤ) := by linarith
  exact_mod_cast hfinal

/-- **`P(n)` for `n = 12t + 18`, given the design.** Every tournament on `12t + 18` vertices has at
least `g(12t + 18)` arc-disjoint transitive triangles. -/
theorem P_class6_design (t : ℕ) (D : Design6 t) : NuLB (12 * t + 18) (gN (12 * t + 18)) := by
  rw [gN_class6]
  intro adj hT
  obtain ⟨x, -, hxmin⟩ := exists_min_image (univ : Finset (Fin (12 * t + 18)))
    (fun v => |2 * (outdeg adj v : ℤ) - ((12 * t + 18 : ℕ) - 1)|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 18 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 18 : ℕ) - 1)| := fun v => hxmin v (mem_univ v)
  by_cases hx : 12 * t + 18 ≤ 2 * outdeg adj x
  · exact core6 t D hT x hbal hx
  · have hr := outdeg_add_rev hT x
    have hbal' : ∀ v, |(2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 18 : ℕ) - 1))| ≤
        |2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 18 : ℕ) - 1)| := by
      intro v
      have hv := outdeg_add_rev hT v
      have e1 : (2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 18 : ℕ) - 1)) =
          -(2 * (outdeg adj x : ℤ) - ((12 * t + 18 : ℕ) - 1)) := by push_cast; omega
      have e2 : (2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 18 : ℕ) - 1)) =
          -(2 * (outdeg adj v : ℤ) - ((12 * t + 18 : ℕ) - 1)) := by push_cast; omega
      rw [e1, e2, abs_neg, abs_neg]
      exact hbal v
    obtain ⟨P, hP, hc⟩ := core6 t D hT.rev x hbal' (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

end Tuza32.Margin

end
