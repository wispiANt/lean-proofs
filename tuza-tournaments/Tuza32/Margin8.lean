module

public import Tuza32.Margin8Weights
public import Tuza32.Margin2

@[expose] public section

/-!
# Tuza 32: `P(n)` for every `n ≡ 8 (mod 12)`, `n ≥ 56`, given lean11's design `FSpec n B`

Paper: Lemma D with a tripole (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md),
the family `F(n)` and the weak-duality certificate (tuza32-w6-opus-general/RESULT.md §1-2;
tuza32-w7-sol-read/REVIEW.md), Lemma B and the type-count argument (tuza32-w11-opus-lower/RESULT.md §1-2;
tuza32-w12-sol-read/REVIEW.md).

`P_class8 t (3 ≤ t) B (FSpec (12t+20) B)`: every tournament on `n = 12t + 20` vertices has at least
`g(n) = ⌈⌊(n-1)²/4⌋/2⌉` arc-disjoint transitive triangles. The design hypothesis is exactly lean11's
`Spec.FSpec n B` (DesignSpec.lean), which `Fill.fdesign` supplies for every even `n ≥ classStart`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin8

open Tuza32 Tuza32.Margin
open Tuza32.Spec (FSpec ttype fGraph Req pidx nSpec nStar table want evalTab tOf Key)

/-! ## The order `n = 12t + 20` -/

lemma n_mod (t : ℕ) : (12 * t + 20) % 12 = 8 := by omega

lemma tOf_n (t : ℕ) : tOf (12 * t + 20) = t := by
  unfold tOf; rw [n_mod]; show (12 * t + 20 - 2 - 18) / 12 = t; omega

lemma nStar_n (t : ℕ) : nStar (12 * t + 20) = 0 := by
  unfold nStar; rw [if_neg (by omega)]

lemma nSpec_n (t : ℕ) : nSpec (12 * t + 20) = 3 := by
  unfold nSpec Spec.nTri Spec.nPairs; rw [nStar_n, if_pos (by omega)]

lemma gN_class8 (t : ℕ) : gN (12 * t + 20) = 18 * t ^ 2 + 57 * t + 45 := by
  unfold gN
  have h1 : (12 * t + 20 - 1) ^ 2 = 4 * (36 * t ^ 2 + 114 * t + 90) + 1 := by
    rw [show 12 * t + 20 - 1 = 12 * t + 19 by omega]; ring
  rw [h1]
  generalize t ^ 2 = T
  omega

/-! ## The design's blocks -/

section Blocks

variable {n : ℕ} {B : Finset (Finset (Fin n))}

lemma adj_req {x y : Fin n} (h : (fGraph n).Adj x y) : Req n (min x.val y.val) (max x.val y.val) := h

lemma blk_card (hB : FSpec n B) {b : Finset (Fin n)} (hb : b ∈ B) : b.card = 3 := (hB.td.1 b hb).1

lemma blk_ne0 (hB : FSpec n B) {b : Finset (Fin n)} (hb : b ∈ B) : ∀ v ∈ b, v.val ≠ 0 := by
  intro v hv
  obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by rw [blk_card hB hb]; omega) v
  have h := adj_req ((hB.td.1 b hb).2 v hv w hw (Ne.symm hwv))
  have := h.1
  have : min v.val w.val ≤ v.val := min_le_left _ _
  omega

lemma blk_pidx (hB : FSpec n B) {b : Finset (Fin n)} (hb : b ∈ B) :
    ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 2 ≤ v.val → 2 ≤ w.val → (v.val - 2) / 2 ≠ (w.val - 2) / 2 := by
  intro v hv w hw hvw h2v h2w he
  have h := (adj_req ((hB.td.1 b hb).2 v hv w hw hvw)).2.2.2.1
  rcases le_total v.val w.val with hl | hl
  · rw [min_eq_left hl, max_eq_right hl] at h; exact h ⟨h2v, he⟩
  · rw [min_eq_right hl, max_eq_left hl] at h; exact h ⟨h2w, he.symm⟩

lemma blk_inter (hB : FSpec n B) {b b' : Finset (Fin n)} (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    (b ∩ b').card ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  have hadj := (hB.td.1 b hb).2 x (mem_inter.1 hx).1 y (mem_inter.1 hy).1 hxy
  obtain ⟨c, -, hc⟩ := hB.td.2 x y hadj
  exact hne ((hc b ⟨hb, (mem_inter.1 hx).1, (mem_inter.1 hy).1⟩).trans
    (hc b' ⟨hb', (mem_inter.1 hx).2, (mem_inter.1 hy).2⟩).symm)

lemma sum_list_swap {α β : Type*} (s : Finset α) (L : List β) (g : α → β → ℚ) :
    ∑ a ∈ s, (L.map (g a)).sum = (L.map fun b => ∑ a ∈ s, g a b).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [sum_add_distrib, ih]

/-- Every block's type is in the table; the sum over blocks of a function of the type is the
sum over the table weighted by the counts. -/
theorem group8 (t : ℕ) {B : Finset (Finset (Fin (12 * t + 20)))} (hB : FSpec (12 * t + 20) B)
    (F : Key → ℚ) :
    ∑ b ∈ B, F (ttype (12 * t + 20) b) =
      ((table 8).map fun e => ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) * F e.1).sum := by
  set S := ((table 8).map Prod.fst).toFinset
  have hw : ∀ k, (want (12 * t + 20) k : ℚ) =
      ((table 8).map fun e => if e.1 = k then ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) else 0).sum := by
    intro k
    unfold want evalTab
    rw [n_mod, tOf_n]
    push_cast [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [Function.comp]
    split_ifs <;> push_cast <;> rfl
  have hmaps : ∀ b ∈ B, ttype (12 * t + 20) b ∈ S := by
    intro b hb
    by_contra hk
    have h1 : 0 < (B.filter fun b' => ttype (12 * t + 20) b' = ttype (12 * t + 20) b).card :=
      card_pos.2 ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
    have h2 := hB.counts (ttype (12 * t + 20) b)
    have h3 : want (12 * t + 20) (ttype (12 * t + 20) b) = 0 := by
      unfold want evalTab
      rw [n_mod]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
      rw [if_neg]
      intro h
      exact hk (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, h⟩))
    rw [h3] at h2
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have e1 : ∀ k ∈ S, ∑ b ∈ B.filter (fun b => ttype (12 * t + 20) b = k), F (ttype (12 * t + 20) b) =
      (want (12 * t + 20) k : ℚ) * F k := by
    intro k _
    rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const, nsmul_eq_mul]
    congr 1
    have := hB.counts k
    exact_mod_cast this
  rw [sum_congr rfl e1]
  simp only [hw, List.sum_map_mul_right]
  rw [show ∑ k ∈ S, ((table 8).map fun e => if e.1 = k then ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2)
      else 0).sum * F k = ∑ k ∈ S, ((table 8).map fun e => (if e.1 = k then
        ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) else 0) * F k).sum from
    sum_congr rfl fun k _ => by rw [List.sum_map_mul_right]]
  rw [sum_list_swap]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  rw [if_pos (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))]

end Blocks

/-! ## Label classes -/

lemma sum4 (D : ℕ) (f : ℕ → ℕ) :
    ∑ w ∈ range (4 * D), f w = ∑ j ∈ range D, (f (4 * j) + f (4 * j + 1) + f (4 * j + 2) + f (4 * j + 3)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show 4 * (D + 1) = 4 * D + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring_nf

lemma sd_dipole {d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) {j q : ℕ}
    (hj : j < d) (hq : q < 4) :
    sd uO st Z o (8 + (4 * j + q)) = (decide ((⟨j, hj⟩ : Fin d) ∈ Z) || (o ⟨j, hj⟩ == decide (2 ≤ q))) := by
  unfold sd
  rw [if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨(8 + (4 * j + q) - 8) / 4, by omega⟩ : Fin d) = ⟨j, hj⟩ := Fin.ext (by simp; omega)
  have e2 : decide ((8 + (4 * j + q) - 8) / 2 % 2 = 1) = decide (2 ≤ q) := decide_eq_decide.2 (by omega)
  rw [e, e2]

/-- Labels on the out-side: `uO + 2·(tripole pairs out) + 2d + 2|Z|`. -/
theorem card_lab1 {n d : ℕ} (hn : n = 4 * d + 8) (uO : Bool) (st : TSt) (Z : Finset (Fin d))
    (o : Fin d → Bool) :
    (univ.filter fun v : Fin n => lab uO st Z o v = 1).card =
      uO.toNat + 2 * ((st 0).toNat + (st 1).toNat + (st 2).toNat) + 2 * d + 2 * Z.card := by
  let g : ℕ → ℕ := fun w => if w ≠ 0 ∧ sd uO st Z o w = true then 1 else 0
  have e1 : ∀ v : Fin n, (if lab uO st Z o v = 1 then 1 else 0) = g v.val := by
    intro v
    simp only [g, lab]
    by_cases h0 : v.val = 0
    · simp [h0]
    · by_cases hs : sd uO st Z o v.val = true
      · simp [h0, hs]
      · simp [h0, hs, (by decide : ((2 : Fin 3) = 1) = False)]
  rw [card_filter, sum_congr rfl fun v _ => e1 v, Fin.sum_univ_eq_sum_range g n]
  subst hn
  rw [show 4 * d + 8 = 8 + 4 * d by ring, sum_range_add, sum4]
  have hfirst : ∑ w ∈ range 8, g w = uO.toNat + 2 * ((st 0).toNat + (st 1).toNat + (st 2).toNat) := by
    simp only [sum_range_succ, sum_range_zero, g, sd]
    cases uO <;> cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> simp [h0, h1, h2]
  have hsecond : ∀ j ∈ range d, g (8 + 4 * j) + g (8 + (4 * j + 1)) + g (8 + (4 * j + 2)) +
      g (8 + (4 * j + 3)) = 2 + 2 * (if h : j < d then (if (⟨j, h⟩ : Fin d) ∈ Z then 1 else 0) else 0) := by
    intro j hj
    have hj' : j < d := mem_range.1 hj
    have e0 : g (8 + 4 * j) = g (8 + (4 * j + 0)) := rfl
    rw [e0]
    simp only [g, sd_dipole uO st Z o hj' (show 0 < 4 by norm_num), sd_dipole uO st Z o hj' (show 1 < 4 by norm_num),
      sd_dipole uO st Z o hj' (show 2 < 4 by norm_num), sd_dipole uO st Z o hj' (show 3 < 4 by norm_num),
      dif_pos hj']
    by_cases hz : (⟨j, hj'⟩ : Fin d) ∈ Z
    · simp [hz]
    · cases ho : o ⟨j, hj'⟩ <;> simp [hz, ho]
  rw [hfirst]
  rw [sum_congr rfl hsecond, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < d then (if (⟨j, h⟩ : Fin d) ∈ Z then 1 else 0) else 0) d]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]
  push_cast
  ring

/-- The two labels of a pair are on the same side. -/
lemma sd_pair {d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) (i : ℕ) :
    sd uO st Z o (2 + 2 * i) = sd uO st Z o (3 + 2 * i) := by
  unfold sd
  rw [if_neg (show ¬ 2 + 2 * i = 1 by omega), if_neg (show ¬ 3 + 2 * i = 1 by omega)]
  by_cases h : 2 + 2 * i < 8
  · rw [dif_pos h, dif_pos (show 3 + 2 * i < 8 by omega)]
    congr 2
    omega
  · rw [dif_neg h, dif_neg (show ¬ 3 + 2 * i < 8 by omega)]
    by_cases h' : (2 + 2 * i - 8) / 4 < d
    · have h'' : (3 + 2 * i - 8) / 4 < d := by omega
      rw [dif_pos h', dif_pos h'']
      have e : (⟨(3 + 2 * i - 8) / 4, h''⟩ : Fin d) = ⟨(2 + 2 * i - 8) / 4, h'⟩ := Fin.ext (by simp only; omega)
      have e2 : decide ((3 + 2 * i - 8) / 2 % 2 = 1) = decide ((2 + 2 * i - 8) / 2 % 2 = 1) :=
        decide_eq_decide.2 (by omega)
      rw [e, e2]
    · rw [dif_neg h', dif_neg (show ¬ (3 + 2 * i - 8) / 4 < d by omega)]

/-! ## Linearity of the weighted state sum -/

lemma TS_sum {d κ : ℕ} {ι : Type*} (s : Finset ι) (F : ι → TSt → Finset (Fin d) × (Fin d → Bool) → ℚ) :
    TS κ (fun st z => ∑ b ∈ s, F b st z) = ∑ b ∈ s, TS κ (F b) := by
  unfold TS
  beta_reduce
  rw [sum_add_distrib]
  congr 1
  · split_ifs
    · rw [sum_comm, mul_sum]
    · simp
  · calc ∑ p : Fin 3, ∑ z ∈ St d (κ - 2), ∑ b ∈ s, F b (sI p) z
          = ∑ p : Fin 3, ∑ b ∈ s, ∑ z ∈ St d (κ - 2), F b (sI p) z := sum_congr rfl fun p _ => sum_comm
      _ = ∑ b ∈ s, ∑ p : Fin 3, ∑ z ∈ St d (κ - 2), F b (sI p) z := sum_comm

/-! ## The main estimate -/

lemma lab_side {n d : ℕ} (uO : Bool) (st : TSt) (Z : Finset (Fin d)) (o : Fin d → Bool) (v : Fin n)
    (hv : v.val ≠ 0) : lab uO st Z o v = 1 ∨ lab uO st Z o v = 2 := by
  unfold lab; rw [if_neg hv]; split_ifs <;> simp

/-- **Lemma D, residue 8, for a most balanced anchor with `2a ≥ n`.** -/
theorem core8 (t : ℕ) (ht : 3 ≤ t) {B : Finset (Finset (Fin (12 * t + 20)))} (hB : FSpec (12 * t + 20) B)
    {adj : Fin (12 * t + 20) → Fin (12 * t + 20) → Prop}
    (hT : IsTournament adj) (x : Fin (12 * t + 20))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 20 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 20 : ℕ) - 1)|)
    (hx : 12 * t + 20 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ 18 * t ^ 2 + 57 * t + 45 ≤ P.card := by
  have hB4 := lemmaB hT x hbal hx
  have hxr := outdeg_add_rev hT x
  have hn : 12 * t + 20 = 4 * (3 * t + 3) + 8 := by ring
  have hd3 : 3 ≤ 3 * t + 3 := by omega
  have hs := nSpec_n t
  have hst := nStar_n t
  set a := outdeg adj x with ha_def
  generalize huO : decide (a % 2 = 1) = uO
  set κ := a / 2 - (3 * t + 3) with hκ
  have haκ : a = 2 * (3 * t + 3) + 2 * κ + uO.toNat := by
    subst huO
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega
  have hκ2 : 2 ≤ κ := by omega
  have hκd : κ ≤ 3 * t + 3 := by omega
  -- the blocks
  have hb3 : ∀ b ∈ B, b.card = 3 := fun b hb => blk_card hB hb
  have hb0 : ∀ b ∈ B, ∀ v ∈ b, v.val ≠ 0 := fun b hb => blk_ne0 hB hb
  have hbM : ∀ b ∈ B, ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 8 ≤ v.val → 8 ≤ w.val →
      (v.val - 2) / 2 ≠ (w.val - 2) / 2 := fun b hb v hv w hw hvw h1 h2 =>
    blk_pidx hB hb v hv w hw hvw (by omega) (by omega)
  -- class sizes of the anchor's neighbourhoods
  have c0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adj x v = 1).card = a := card_Oset (adj := adj) x hT
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 20 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1
    omega
  /- The value of a state. -/
  let val : TSt → Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool) → ℚ := fun st s =>
    ∑ b ∈ B, ff adj x (Ocnt uO st s.1 s.2 b)
  /- One state: Theorem A averaged over class-respecting relabelings. -/
  have hpack : ∀ (st : TSt) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool)),
      (st 0).toNat + (st 1).toNat + (st 2).toNat + s.1.card = κ →
      ∃ P, IsPacking adj P ∧ ⌈(6 * (t : ℚ) + 9) + val st s⌉ ≤ (P.card : ℤ) := by
    intro st s hZ
    let X : Fin (6 * t + 9) → Finset (Fin (12 * t + 20)) := fun p =>
      {⟨0, by omega⟩, ⟨2 + 2 * p.val, by omega⟩, ⟨3 + 2 * p.val, by omega⟩}
    let blk : ({b // b ∈ B} ⊕ Fin (6 * t + 9)) → Finset (Fin (12 * t + 20)) :=
      Sum.elim (fun b => b.1) X
    have hX3 : ∀ p : Fin (6 * t + 9), ((⟨0, by omega⟩ : Fin (12 * t + 20)) ≠ ⟨2 + 2 * p.val, by omega⟩) ∧
        ((⟨0, by omega⟩ : Fin (12 * t + 20)) ≠ ⟨3 + 2 * p.val, by omega⟩) ∧
        ((⟨2 + 2 * p.val, by omega⟩ : Fin (12 * t + 20)) ≠ ⟨3 + 2 * p.val, by omega⟩) := by
      intro p
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [Fin.ext_iff, Fin.val_mk] at h <;> omega
    have hBX : ∀ b ∈ B, ∀ p : Fin (6 * t + 9), (b ∩ X p).card ≤ 1 := by
      intro b hb p
      rw [card_le_one]
      intro u hu w hw
      by_contra huw
      have hu' : u.val = 2 + 2 * p.val ∨ u.val = 3 + 2 * p.val := by
        have h0 := hb0 b hb u (mem_inter.1 hu).1
        have h := (mem_inter.1 hu).2
        simp only [X, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_mk] at h
        omega
      have hw' : w.val = 2 + 2 * p.val ∨ w.val = 3 + 2 * p.val := by
        have h0 := hb0 b hb w (mem_inter.1 hw).1
        have h := (mem_inter.1 hw).2
        simp only [X, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_mk] at h
        omega
      have hM := blk_pidx hB hb u (mem_inter.1 hu).1 w (mem_inter.1 hw).1 huw (by omega) (by omega)
      have huw' : u.val ≠ w.val := fun h => huw (Fin.ext h)
      omega
    have hblk : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 1 := by
      rintro (b | p) (b' | q) hij
      · exact blk_inter hB b.2 b'.2 (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
      · exact hBX b.1 b.2 q
      · show (X p ∩ b'.1).card ≤ 1
        rw [inter_comm]; exact hBX b'.1 b'.2 p
      · show (X p ∩ X q).card ≤ 1
        have hpq' : p.val ≠ q.val := fun h => hij (congrArg Sum.inr (Fin.ext h))
        rw [card_le_one]
        intro u hu w hw
        simp only [X, mem_inter, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_mk] at hu hw
        apply Fin.ext
        omega
    have hcnt : ∀ k, (univ.filter fun v : Fin (12 * t + 20) => lab uO st s.1 s.2 v = k).card =
        (univ.filter fun v => col adj x v = k).card := by
      have h0 : (univ.filter fun v : Fin (12 * t + 20) => lab uO st s.1 s.2 v = 0).card = 1 := by
        rw [card_eq_one]
        refine ⟨⟨0, by omega⟩, ?_⟩
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        rw [lab_eq_zero, Fin.ext_iff]
      have h1 := card_lab1 hn uO st s.1 s.2
      have htot := card_split3 (lab uO st s.1 s.2) (univ : Finset (Fin (12 * t + 20)))
      rw [card_univ, Fintype.card_fin] at htot
      have h1' : (univ.filter fun v : Fin (12 * t + 20) => lab uO st s.1 s.2 v = 1).card = a := by
        rw [h1]; omega
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [h0, c0]
      · rw [c1, h1']
      · omega
    obtain ⟨σ0, hσ0⟩ := exists_perm_fibers (lab uO st s.1 s.2) (col adj x) hcnt
    obtain ⟨σ, -, P, hP, -, hcard⟩ := theoremP hT blk hblk univ (fun _ => 0)
      (fun i hi => (hi (mem_univ i)).elim) (col adj x) (lab uO st s.1 s.2) ⟨σ0, hσ0⟩
    refine ⟨P, hP, ?_⟩
    simp only [compl_univ, sum_empty, zero_add] at hcard
    have hD : ∀ b : {b // b ∈ B}, typeFrac adj (col adj x) (lab uO st s.1 s.2) (blk (Sum.inl b)) =
        ff adj x (Ocnt uO st s.1 s.2 b.1) := by
      intro b
      have hsp := card_split3 (lab uO st s.1 s.2) b.1
      have h0 : (b.1.filter fun v => lab uO st s.1 s.2 v = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv h
        exact hb0 b.1 b.2 v hv ((lab_eq_zero uO st s.1 s.2 v).1 h)
      rw [hb3 b.1 b.2] at hsp
      exact typeFrac_D x (lab uO st s.1 s.2) b.1 _ h0 rfl (by unfold Ocnt; omega)
    have hXv : ∀ p : Fin (6 * t + 9), typeFrac adj (col adj x) (lab uO st s.1 s.2) (blk (Sum.inr p)) = 1 := by
      intro p
      have hne : (typeSets (col adj x) (lab uO st s.1 s.2) (blk (Sum.inr p))).Nonempty :=
        ⟨(blk (Sum.inr p)).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
      obtain ⟨q1, q2, q3⟩ := hX3 p
      have hf : ∀ k, ((blk (Sum.inr p)).filter fun v => lab uO st s.1 s.2 v = k).card =
          (if lab uO st s.1 s.2 (⟨0, by omega⟩ : Fin (12 * t + 20)) = k then 1 else 0) +
          (if lab uO st s.1 s.2 (⟨2 + 2 * p.val, by omega⟩ : Fin (12 * t + 20)) = k then 1 else 0) +
          (if lab uO st s.1 s.2 (⟨3 + 2 * p.val, by omega⟩ : Fin (12 * t + 20)) = k then 1 else 0) := fun k =>
        card_filter_three q1 q2 q3 _
      have l0 : lab uO st s.1 s.2 (⟨0, by omega⟩ : Fin (12 * t + 20)) = 0 :=
        (lab_eq_zero uO st s.1 s.2 _).2 rfl
      have lp' : lab uO st s.1 s.2 (⟨3 + 2 * p.val, by omega⟩ : Fin (12 * t + 20)) =
          lab uO st s.1 s.2 (⟨2 + 2 * p.val, by omega⟩ : Fin (12 * t + 20)) := by
        simp [lab, sd_pair]
      have hc := lab_side uO st s.1 s.2 (⟨2 + 2 * p.val, by omega⟩ : Fin (12 * t + 20)) (by simp)
      apply typeFrac_X hT x (lab uO st s.1 s.2) _ hne
      · rw [hf, l0, lp']
        rcases hc with h | h <;> rw [h] <;> simp
      · rw [hf, hf, l0, lp']
        rcases hc with h | h <;> rw [h] <;> simp
    have hsum : ∑ i, typeFrac adj (col adj x) (lab uO st s.1 s.2) (blk i) = (6 * (t : ℚ) + 9) + val st s := by
      rw [Fintype.sum_sum_type, sum_congr rfl fun b _ => hD b, sum_congr rfl fun p _ => hXv p,
        sum_coe_sort B (fun b => ff adj x (Ocnt uO st s.1 s.2 b)), sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [← hsum]; exact hcard
  /- The states and the weighted average. -/
  let Sall : Finset (TSt × (Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool))) :=
    (if 3 ≤ κ then ({s111} : Finset TSt) ×ˢ St (3 * t + 3) (κ - 3) else ∅) ∪
      (univ.image sI) ×ˢ St (3 * t + 3) (κ - 2)
  have hSall : ∀ q ∈ Sall, (q.1 0).toNat + (q.1 1).toNat + (q.1 2).toNat + q.2.1.card = κ := by
    intro q hq
    rcases mem_union.1 hq with h | h
    · split_ifs at h with h3
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        rw [mem_singleton.1 h1]
        have := (mem_powersetCard.1 (mem_product.1 h2).1).2
        simp only [s111, Bool.toNat_true]
        omega
      · simp at h
    · obtain ⟨h1, h2⟩ := mem_product.1 h
      obtain ⟨p, -, hp⟩ := mem_image.1 h1
      rw [← hp]
      have := (mem_powersetCard.1 (mem_product.1 h2).1).2
      fin_cases p <;> simp [sI] <;> omega
  have hStne : (St (3 * t + 3) (κ - 2)).Nonempty := by
    rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hSne : Sall.Nonempty := by
    obtain ⟨s, hs'⟩ := hStne
    exact ⟨(sI 0, s), mem_union.2 (Or.inr (mem_product.2 ⟨mem_image.2 ⟨0, mem_univ _, rfl⟩, hs'⟩))⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image Sall (fun q => val q.1 q.2) hSne
  have hTSle : Margin8.TS (d := 3 * t + 3) κ val ≤ Margin8.TS (d := 3 * t + 3) κ (fun _ _ => val q.1 q.2) := by
    unfold Margin8.TS
    apply add_le_add
    · split_ifs with h3
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum fun s hs => hmax (s111, s)
          (mem_union.2 (Or.inl (by rw [if_pos h3]; exact mem_product.2 ⟨mem_singleton_self _, hs⟩)))
      · exact le_rfl
    · exact sum_le_sum fun p _ => sum_le_sum fun s hs => hmax (sI p, s)
        (mem_union.2 (Or.inr (mem_product.2 ⟨mem_image.2 ⟨p, mem_univ _, rfl⟩, hs⟩)))
  have hC : (0 : ℚ) < ((3 * t + 3).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 3) := by
    have : 0 < (3 * t + 3).choose (κ - 2) := Nat.choose_pos (by omega)
    positivity
  have hκq : (κ : ℚ) ≤ ((3 * t + 3 : ℕ) : ℚ) := by exact_mod_cast hκd
  have hκq2 : (2 : ℚ) ≤ κ := by exact_mod_cast hκ2
  have hWn : (0 : ℚ) < 3 + q111 ((3 * t + 3 : ℕ) : ℚ) κ := by
    unfold q111
    have : 0 < ((3 * t + 3 : ℕ) : ℚ) - κ + 3 := by linarith
    have : 0 ≤ 2 * ((κ : ℚ) - 2) / (((3 * t + 3 : ℕ) : ℚ) - κ + 3) := by
      apply div_nonneg <;> linarith
    linarith
  have hTS1 : Margin8.TS (d := 3 * t + 3) κ (fun _ _ => val q.1 q.2) = ((3 * t + 3).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 3) *
      (3 + q111 ((3 * t + 3 : ℕ) : ℚ) κ) * val q.1 q.2 := by
    unfold Margin8.TS
    simp only [sum_const, card_St, nsmul_eq_mul, Fin.sum_univ_three, card_univ, Fintype.card_fin]
    push_cast
    split_ifs with h3
    · rw [choose_rel (3 * t + 3) κ h3 hκd]; push_cast; ring
    · have hk2 : κ = 2 := by omega
      simp only [q111, show (κ : ℚ) = 2 by exact_mod_cast hk2]
      ring
  have hκlt : (κ : ℚ) < 3 * (t : ℚ) + 6 := by push_cast at hκq; linarith
  have hTSv : Margin8.TS (d := 3 * t + 3) κ val = ((3 * t + 3).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 3) *
      (3 + q111 ((3 * t + 3 : ℕ) : ℚ) κ) * ∑ i ∈ range 4, R8.WW t κ uO i * ff adj x i := by
    have e1 : Margin8.TS (d := 3 * t + 3) κ val = ∑ b ∈ B, Margin8.TS (d := 3 * t + 3) κ (fun st (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool)) =>
        ff adj x (Ocnt uO st s.1 s.2 b)) := TS_sum B _
    rw [e1, sum_congr rfl fun b hb => TS_tri hn hd3 hs hst b (hb3 b hb) (hb0 b hb) (hbM b hb)
      (ff adj x) uO κ hκ2 hκd, ← mul_sum]
    have hg : ∀ i ∈ range 4, ∑ b ∈ B, uw (ttype (12 * t + 20) b) uO ((3 * t + 3 : ℕ) : ℚ) κ i =
        (3 + q111 ((3 * t + 3 : ℕ) : ℚ) κ) * R8.WW t κ uO i := by
      intro i hi
      rw [group8 t hB (fun k => uw k uO ((3 * t + 3 : ℕ) : ℚ) κ i)]
      have hdq : ((3 * t + 3 : ℕ) : ℚ) = 3 * (t : ℚ) + 3 := by push_cast; ring
      have := tabW_eq (t : ℚ) (κ : ℚ) uO i (mem_range.1 hi) (by positivity) hκlt
      unfold tabW at this
      rw [hdq, this]
      congr 1
      unfold q111
      have hA' : (3 * (t : ℚ) + 6 - κ) ≠ 0 := by intro h; linarith
      rw [show (3 * (t : ℚ) + 3) - κ + 3 = 3 * (t : ℚ) + 6 - κ by ring, div_eq_iff hA', add_mul,
        div_mul_cancel₀ _ hA']
      ring
    simp only [mul_sum]
    rw [sum_comm]
    rw [show ∑ i ∈ range 4, ∑ b ∈ B, ((3 * t + 3).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 3) *
        (uw (ttype (12 * t + 20) b) uO ((3 * t + 3 : ℕ) : ℚ) κ i * ff adj x i) =
        ∑ i ∈ range 4, ((3 * t + 3).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 3) *
          ((∑ b ∈ B, uw (ttype (12 * t + 20) b) uO ((3 * t + 3 : ℕ) : ℚ) κ i) * ff adj x i) from
      sum_congr rfl fun i _ => by rw [sum_mul, mul_sum]]
    refine sum_congr rfl fun i hi => ?_
    rw [hg i hi]
    ring
  have hbest : ∑ i ∈ range 4, R8.WW t κ uO i * ff adj x i ≤ val q.1 q.2 := by
    have := hTSle
    rw [hTSv, hTS1] at this
    have hpos : (0 : ℚ) < ((3 * t + 3).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 3) *
        (3 + q111 ((3 * t + 3 : ℕ) : ℚ) κ) := mul_pos hC hWn
    exact le_of_mul_le_mul_left this hpos
  /- The LP bounds on the transitive fractions. -/
  have hb_nat := c2
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = R8.aa (t : ℚ) (κ : ℚ) uO := by
    have : (a : ℚ) = 6 * (t : ℚ) + 6 + 2 * (κ : ℚ) + (uO.toNat : ℚ) := by
      rw [haκ]; push_cast; ring
    cases uO <;> simp only [R8.aa, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at this ⊢ <;>
      linarith
  have hb_q : (b : ℚ) = R8.bb (t : ℚ) (κ : ℚ) uO := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 20 := by exact_mod_cast hb_nat
    have : (b : ℚ) = 12 * (t : ℚ) + 19 - a := by linarith
    rw [this, ha_q]; cases uO <;> simp only [R8.aa, R8.bb] <;> ring
  have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  have hb3' : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hOa : (Oset adj x).card = a := card_Oset (adj := adj) x hT
  have hIb : (Iset adj x).card = b := rfl
  have hNq : ∀ i ∈ range 4, ((Margin.TS adj x i (3 - i)).card : ℚ) = R8.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [card_TS (adj := adj) x i (3 - i), hOa, hIb]
    push_cast
    rw [mem_range] at hi
    interval_cases i
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 3 - 0 = 3 from rfl,
        cast_choose_three, hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = R8.aa (t : ℚ) (κ : ℚ) uO * R8.bb (t : ℚ) (κ : ℚ) uO * (R8.bb (t : ℚ) (κ : ℚ) uO - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = R8.aa (t : ℚ) (κ : ℚ) uO * (R8.aa (t : ℚ) (κ : ℚ) uO - 1) * R8.bb (t : ℚ) (κ : ℚ) uO / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three, ha_q]
      rfl
  have hNpos : ∀ i ∈ range 4, (0 : ℚ) < R8.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [← hNq i hi, card_TS (adj := adj) x i (3 - i), hOa, hIb]
    rw [mem_range] at hi
    have : 0 < a.choose i * b.choose (3 - i) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  have hff : ∀ i ∈ range 4, ff adj x i = (tr adj x i : ℚ) / R8.NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi; unfold ff tr; rw [hNq i hi]
  have htrle : ∀ i, (tr adj x i : ℚ) ≤ (Margin.TS adj x i (3 - i)).card := fun i => by
    unfold tr; exact_mod_cast card_filter_le _ _
  have hlo : ∀ i ∈ range 4, 1 - R8.UU (t : ℚ) (κ : ℚ) uO i ≤ ff adj x i := by
    intro i hi
    rw [hff i hi]
    apply lo_div (hNpos i hi)
    have hA := ha3
    have hBb := hb3'
    rw [mem_range] at hi
    interval_cases i
    · have h1 : tMin b ≤ (tr adj x 0 : ℚ) := by
        have := tMin_le_inside hT (Iset adj x)
        unfold tr; rw [show 3 - 0 = 3 from rfl, TS_zero hT x]; exact this
      have h2 := tMin_ge b
      have e : (1 - R8.UU (t : ℚ) (κ : ℚ) uO 0) * R8.NN (t : ℚ) (κ : ℚ) uO 0 = (b : ℚ) * (b - 1) * (b - 3) / 8 := by
        show (1 - (R8.bb (t : ℚ) (κ : ℚ) uO + 1) / (4 * (R8.bb (t : ℚ) (κ : ℚ) uO - 2))) *
          (R8.bb (t : ℚ) (κ : ℚ) uO * (R8.bb (t : ℚ) (κ : ℚ) uO - 1) * (R8.bb (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← hb_q]
        have : (b : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc12 hT x
      have hN1 : ((Margin.TS adj x 1 2).card : ℚ) = R8.NN (t : ℚ) (κ : ℚ) uO 1 := hNq 1 (by simp)
      rw [hOa, hIb, hN1] at h1
      have e : (1 - R8.UU (t : ℚ) (κ : ℚ) uO 1) * R8.NN (t : ℚ) (κ : ℚ) uO 1 =
          R8.NN (t : ℚ) (κ : ℚ) uO 1 - (a : ℚ) * (b : ℚ) ^ 2 / 4 := by
        show (1 - R8.bb (t : ℚ) (κ : ℚ) uO / (2 * (R8.bb (t : ℚ) (κ : ℚ) uO - 1))) *
          (R8.aa (t : ℚ) (κ : ℚ) uO * R8.bb (t : ℚ) (κ : ℚ) uO * (R8.bb (t : ℚ) (κ : ℚ) uO - 1) / 2) =
          R8.aa (t : ℚ) (κ : ℚ) uO * R8.bb (t : ℚ) (κ : ℚ) uO * (R8.bb (t : ℚ) (κ : ℚ) uO - 1) / 2 - _
        rw [← ha_q, ← hb_q]
        have : (b : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc21 hT x
      have hN2 : ((Margin.TS adj x 2 1).card : ℚ) = R8.NN (t : ℚ) (κ : ℚ) uO 2 := hNq 2 (by simp)
      rw [hOa, hIb, hN2] at h1
      have e : (1 - R8.UU (t : ℚ) (κ : ℚ) uO 2) * R8.NN (t : ℚ) (κ : ℚ) uO 2 =
          R8.NN (t : ℚ) (κ : ℚ) uO 2 - (b : ℚ) * (a : ℚ) ^ 2 / 4 := by
        show (1 - R8.aa (t : ℚ) (κ : ℚ) uO / (2 * (R8.aa (t : ℚ) (κ : ℚ) uO - 1))) *
          (R8.aa (t : ℚ) (κ : ℚ) uO * (R8.aa (t : ℚ) (κ : ℚ) uO - 1) * R8.bb (t : ℚ) (κ : ℚ) uO / 2) =
          R8.aa (t : ℚ) (κ : ℚ) uO * (R8.aa (t : ℚ) (κ : ℚ) uO - 1) * R8.bb (t : ℚ) (κ : ℚ) uO / 2 - _
        rw [← ha_q, ← hb_q]
        have : (a : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 : tMin a ≤ (tr adj x 3 : ℚ) := by
        have := tMin_le_inside hT (Oset adj x)
        rw [hOa] at this
        unfold tr; rw [show 3 - 3 = 0 from rfl, TS_three hT x]; exact this
      have h2 := tMin_ge a
      have e : (1 - R8.UU (t : ℚ) (κ : ℚ) uO 3) * R8.NN (t : ℚ) (κ : ℚ) uO 3 = (a : ℚ) * (a - 1) * (a - 3) / 8 := by
        show (1 - (R8.aa (t : ℚ) (κ : ℚ) uO + 1) / (4 * (R8.aa (t : ℚ) (κ : ℚ) uO - 2))) *
          (R8.aa (t : ℚ) (κ : ℚ) uO * (R8.aa (t : ℚ) (κ : ℚ) uO - 1) * (R8.aa (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← ha_q]
        have : (a : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
  have hhi : ∀ i ∈ range 4, ff adj x i ≤ 1 := by
    intro i hi
    rw [hff i hi, div_le_one (hNpos i hi), ← hNq i hi]
    exact htrle i
  have hL : R8.LL (t : ℚ) (κ : ℚ) uO ≤ ∑ i ∈ range 4, R8.NN (t : ℚ) (κ : ℚ) uO i * ff adj x i := by
    have e1 : ∑ i ∈ range 4, R8.NN (t : ℚ) (κ : ℚ) uO i * ff adj x i = ∑ i ∈ range 4, (tr adj x i : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hff i hi]; field_simp [(hNpos i hi).ne']
    rw [e1, ← Nat.cast_sum, ← sum_tr hT x]
    have hv : ∀ v, v ≠ x → 6 * t + 9 + 1 + (a - (6 * t + 10)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 10)) ≤ 6 * t + 9 := by
      intro v _
      have h := hbal v
      have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - ((12 * t + 20 : ℕ) - 1) := by push_cast; omega
      rw [abs_of_nonneg hpos] at h
      rcases le_abs'.1 h with h | h <;> push_cast at h <;> omega
    have := trans_avoid_ge hT x (6 * t + 9) (a - (6 * t + 10)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 10) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 10 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [R8.LL, R8.mm]
    push_cast; ring
  have ht0 : (0 : ℚ) ≤ (t : ℚ) := by positivity
  have hk14 : (κ : ℚ) < 9 * (t : ℚ) + 14 := by linarith
  have hLP := lp_bound (ff adj x) (R8.NN (t : ℚ) (κ : ℚ) uO) (R8.WW (t : ℚ) (κ : ℚ) uO)
    (R8.UU (t : ℚ) (κ : ℚ) uO) (R8.rho (t : ℚ)) (R8.LL (t : ℚ) (κ : ℚ) uO) hlo hhi
    (R8.rho_nonneg (t : ℚ) ht0) hL (R8.sumW (t : ℚ) (κ : ℚ) uO ht0 hk14)
  /- The certificate. -/
  have hcertE : 0 < R8.base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < R8.eps (t : ℚ) (κ : ℚ) uO i then R8.eps (t : ℚ) (κ : ℚ) uO i * R8.UU (t : ℚ) (κ : ℚ) uO i
        else 0) := by
    rw [R8.exprB_eq]
    have ht' : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    rcases Nat.lt_or_ge κ 3 with hk | hk
    · have hk2 : (κ : ℚ) = 2 := by rw [show κ = 2 by omega]; norm_num
      rw [hk2]
      cases uO
      · exact R8.cert_pos_false_k2 _ ht' _ _ _ _
      · exact R8.cert_pos_true_k2 _ ht' _ _ _ _
    · have hk3 : (3 : ℚ) ≤ κ := by exact_mod_cast hk
      cases uO
      · have h4 : 4 * κ ≤ 6 * t + 17 := by simp at haκ; omega
        exact R8.cert_pos_false_stable _ _ ht' hk3 (by exact_mod_cast h4) _ _ _ _
      · have h4 : 4 * κ ≤ 6 * t + 15 := by simp at haκ; omega
        exact R8.cert_pos_true_stable _ _ ht' hk3 (by exact_mod_cast h4) _ _ _ _
  have hcert : 0 < R8.base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < R8.WW (t : ℚ) (κ : ℚ) uO i - R8.rho (t : ℚ) * R8.NN (t : ℚ) (κ : ℚ) uO i
        then (R8.WW (t : ℚ) (κ : ℚ) uO i - R8.rho (t : ℚ) * R8.NN (t : ℚ) (κ : ℚ) uO i) *
          R8.UU (t : ℚ) (κ : ℚ) uO i else 0) := hcertE
  unfold R8.base R8.mm at hcert
  /- Conclusion. -/
  obtain ⟨P, hP, hPc⟩ := hpack q.1 q.2 (hSall q hq)
  refine ⟨P, hP, ?_⟩
  have hfin : ((18 * t ^ 2 + 57 * t + 45 : ℕ) : ℚ) - 1 < (6 * (t : ℚ) + 9) + val q.1 q.2 := by
    have hg : ((18 * t ^ 2 + 57 * t + 45 : ℕ) : ℚ) = R8.gg (t : ℚ) := by
      simp only [R8.gg, R8.mm]; push_cast; ring
    rw [hg]
    linarith
  have hceil : ((18 * t ^ 2 + 57 * t + 45 : ℕ) : ℤ) - 1 < ⌈(6 * (t : ℚ) + 9) + val q.1 q.2⌉ := by
    rw [Int.lt_ceil]; push_cast at hfin ⊢; linarith
  have hfinal : ((18 * t ^ 2 + 57 * t + 45 : ℕ) : ℤ) ≤ (P.card : ℤ) := by linarith
  exact_mod_cast hfinal

/-- **`P(n)` for `n ≡ 8 (mod 12)`, `n ≥ 56`, given lean11's design `FSpec n B`.** Every tournament on
`12t + 20` vertices has at least `g(12t + 20)` arc-disjoint transitive triangles. -/
theorem P_class8 (t : ℕ) (ht : 3 ≤ t) (B : Finset (Finset (Fin (12 * t + 20))))
    (hB : FSpec (12 * t + 20) B) : NuLB (12 * t + 20) (gN (12 * t + 20)) := by
  rw [gN_class8]
  intro adj hT
  obtain ⟨x, -, hxmin⟩ := exists_min_image (univ : Finset (Fin (12 * t + 20)))
    (fun v => |2 * (outdeg adj v : ℤ) - ((12 * t + 20 : ℕ) - 1)|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 20 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 20 : ℕ) - 1)| := fun v => hxmin v (mem_univ v)
  by_cases hx : 12 * t + 20 ≤ 2 * outdeg adj x
  · exact core8 t ht hB hT x hbal hx
  · have hr := outdeg_add_rev hT x
    have hbal' : ∀ v, |(2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 20 : ℕ) - 1))| ≤
        |2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 20 : ℕ) - 1)| := by
      intro v
      have hv := outdeg_add_rev hT v
      have e1 : (2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 20 : ℕ) - 1)) =
          -(2 * (outdeg adj x : ℤ) - ((12 * t + 20 : ℕ) - 1)) := by push_cast; omega
      have e2 : (2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 20 : ℕ) - 1)) =
          -(2 * (outdeg adj v : ℤ) - ((12 * t + 20 : ℕ) - 1)) := by push_cast; omega
      rw [e1, e2, abs_neg, abs_neg]
      exact hbal v
    obtain ⟨P, hP, hc⟩ := core8 t ht hB hT.rev x hbal' (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

/-- The same for `n` given by its residue: `n ≡ 8 (mod 12)`, `n ≥ 56`. -/
theorem P_class8_n (n : ℕ) (hn : n % 12 = 8) (h56 : 56 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : FSpec n B) : NuLB n (gN n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 20 := ⟨(n - 20) / 12, by omega⟩
  exact P_class8 t (by omega) B hB

end Tuza32.Margin8

end
