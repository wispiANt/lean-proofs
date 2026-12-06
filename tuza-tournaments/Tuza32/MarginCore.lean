module

public import Tuza32.Anchored

@[expose] public section

/-!
# Tuza 32, Lemma D: the tournament side of the margin

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md, read in tuza32-w6-sol-read/REVIEW.md), the weak-duality
certificate (tuza32-w6-opus-general/RESULT.md §2, tuza32-w7-sol-read/REVIEW.md) and Lemma B
(tuza32-w11-opus-lower/RESULT.md §1, tuza32-w12-sol-read/REVIEW.md).

For a vertex `x` with out-neighbourhood `O` (size `a`) and in-neighbourhood `I` (size `b`):
* `TS i j`: the 3-sets with `i` vertices in `O`, `j` in `I` (and not `x`); `card_TS`: `C(a,i) C(b,j)`.
* `ff i`: the transitive fraction of `TS i (3-i)`.
* Lower bounds: `tMin a` transitive triples inside `O` (and `I`); at most `b a²/4` cyclic triples
  with two vertices in `O` and one in `I` (and symmetrically); the score bound on `T - x`.
* `lemmaB`: if `x` is a most balanced vertex with `2a ≥ n`, then `4a + 2 ≤ 3n`.
* `lp_bound`: the weak-duality step.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin

open Tuza32

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-! ## Elementary facts -/

theorem sum_outdeg_q (hT : IsTournament adj) :
    ∑ v, (outdeg adj v : ℚ) = n * ((n : ℚ) - 1) / 2 := by
  let e : Fin n → Fin n → ℚ := fun u v => if adj u v then 1 else 0
  have hd (u : Fin n) : (outdeg adj u : ℚ) = ∑ v, e u v := by
    rw [outdeg, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun v _ => by by_cases h : adj u v <;> simp [e, h]
  have he (u v : Fin n) : e u v + e v u = if u = v then 0 else 1 := by
    by_cases huv : u = v
    · subst v; simp [e, hT.irrefl]
    · by_cases h : adj u v
      · simp [e, huv, h, hT.asymm h]
      · simp [e, huv, h, (hT.tour v u (Ne.symm huv)).2 h]
  have hrow (u : Fin n) : ∑ v, (if u = v then 0 else 1 : ℚ) = (n : ℚ) - 1 := by
    calc
      _ = ∑ v : Fin n, (1 - (if v = u then 1 else 0) : ℚ) := by
        refine sum_congr rfl fun v _ => ?_
        by_cases h : u = v <;> simp [h, eq_comm]
      _ = _ := by simp [sum_sub_distrib]
  have htotal : (∑ u, ∑ v, e u v) + (∑ u, ∑ v, e u v) = (n : ℚ) * ((n : ℚ) - 1) := by
    conv_lhs => rhs; rw [sum_comm]
    simp only [← sum_add_distrib, he, hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hd]
  linarith

lemma outdeg_add_rev (hT : IsTournament adj) (x : Fin n) :
    outdeg adj x + outdeg (rev adj) x + 1 = n := by
  have := outdeg_rev hT x; omega

lemma mem_transSets_of {a b c : Fin n} (h1 : adj a b) (h2 : adj b c) (h3 : adj a c) :
    ({a, b, c} : Finset (Fin n)) ∈ transSets adj :=
  mem_image.2 ⟨(a, b, c), mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩, rfl⟩

/-- Three vertices, two of which both beat (or both lose to) the third, span a transitive triple. -/
lemma trans_of_source (hT : IsTournament adj) {x v w : Fin n} (hvw : v ≠ w)
    (hv : adj x v) (hw : adj x w) : ({x, v, w} : Finset (Fin n)) ∈ transSets adj := by
  rcases (em (adj v w)) with h | h
  · exact mem_transSets_of hv h hw
  · have h' : adj w v := (hT.tour w v (Ne.symm hvw)).2 h
    have := mem_transSets_of hw h' hv
    rwa [show ({x, w, v} : Finset (Fin n)) = {x, v, w} by ext; simp; tauto] at this

lemma trans_of_sink (hT : IsTournament adj) {x v w : Fin n} (hvw : v ≠ w)
    (hv : adj v x) (hw : adj w x) : ({x, v, w} : Finset (Fin n)) ∈ transSets adj := by
  rcases (em (adj v w)) with h | h
  · have := mem_transSets_of h hw hv
    rwa [show ({v, w, x} : Finset (Fin n)) = {x, v, w} by ext; simp; tauto] at this
  · have h' : adj w v := (hT.tour w v (Ne.symm hvw)).2 h
    have := mem_transSets_of h' hv hw
    rwa [show ({w, v, x} : Finset (Fin n)) = {x, v, w} by ext; simp; tauto] at this

lemma card_of_mem_transSets (hT : IsTournament adj) {S : Finset (Fin n)} (hS : S ∈ transSets adj) :
    S.card = 3 := by
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
  exact card_verts hT (mem_filter.1 ht).2

/-! ## Induced subtournaments -/

/-- The subtournament on `S`, relabelled increasingly by `Fin S.card`. -/
def sub (adj : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Fin S.card → Fin S.card → Prop :=
  fun i j => adj (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)

lemma isTournament_sub (hT : IsTournament adj) (S : Finset (Fin n)) : IsTournament (sub adj S) :=
  ⟨fun _ => hT.irrefl _,
    fun _ _ hij => hT.tour _ _ (fun h => hij ((S.orderEmbOfFin rfl).injective h))⟩

lemma emb_mem (S : Finset (Fin n)) (i : Fin S.card) : S.orderEmbOfFin rfl i ∈ S :=
  orderEmbOfFin_mem S rfl i

lemma exists_emb {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    ∃ i, S.orderEmbOfFin rfl i = v := by
  have : v ∈ Set.range (S.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hv
  exact this

lemma map_verts (f : Fin k ↪ Fin n) (t : Fin k × Fin k × Fin k) :
    (verts t).map f = verts (f t.1, f t.2.1, f t.2.2) := by
  obtain ⟨a, b, c⟩ := t
  simp [verts, map_insert, map_singleton]

/-- The transitive 3-sets of the subtournament are those of `T` inside `S`. -/
lemma transSets_sub (S : Finset (Fin n)) :
    (transSets (sub adj S)).map ⟨fun U => U.map (S.orderEmbOfFin rfl).toEmbedding,
      map_injective _⟩ = (transSets adj).filter (· ⊆ S) := by
  set f := (S.orderEmbOfFin rfl).toEmbedding
  ext V
  simp only [mem_map, mem_filter, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hU
    have ht' := (mem_filter.1 ht).2
    refine ⟨?_, ?_⟩
    · rw [map_verts]
      exact mem_image.2 ⟨(f t.1, f t.2.1, f t.2.2), mem_filter.2 ⟨mem_univ _, ht'⟩, rfl⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := mem_map.1 hv
      exact emb_mem S i
  · rintro ⟨hV, hVS⟩
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := mem_image.1 hV
    have ht' := (mem_filter.1 ht).2
    obtain ⟨i, rfl⟩ := exists_emb (v := a) (hVS (by simp [verts]))
    obtain ⟨j, rfl⟩ := exists_emb (v := b) (hVS (by simp [verts]))
    obtain ⟨k, rfl⟩ := exists_emb (v := c) (hVS (by simp [verts]))
    refine ⟨verts (i, j, k), mem_image.2 ⟨(i, j, k), mem_filter.2 ⟨mem_univ _, ht'⟩, rfl⟩, ?_⟩
    rw [map_verts]; rfl

lemma card_trans_sub (hT : IsTournament adj) (S : Finset (Fin n)) :
    ((transSets adj).filter (· ⊆ S)).card = ttCount (sub adj S) := by
  rw [← transSets_sub, card_map, card_transSets (isTournament_sub hT S)]

/-- At least `tMin |S|` transitive triples lie inside `S`. -/
theorem tMin_le_inside (hT : IsTournament adj) (S : Finset (Fin n)) :
    tMin S.card ≤ (((transSets adj).filter (· ⊆ S)).card : ℚ) := by
  rw [card_trans_sub hT]
  exact ttCount_ge_tMin (isTournament_sub hT S)

lemma outdeg_sub (S : Finset (Fin n)) (i : Fin S.card) :
    outdeg (sub adj S) i = (S.filter fun w => adj (S.orderEmbOfFin rfl i) w).card := by
  rw [outdeg, ← card_map (S.orderEmbOfFin rfl).toEmbedding]
  congr 1
  ext w
  simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨emb_mem S j, hj⟩
  · rintro ⟨hw, h⟩
    obtain ⟨j, rfl⟩ := exists_emb hw
    exact ⟨j, h, rfl⟩

lemma sum_sub (S : Finset (Fin n)) (g : Fin n → ℚ) :
    ∑ i : Fin S.card, g (S.orderEmbOfFin rfl i) = ∑ v ∈ S, g v := by
  rw [show ∑ v ∈ S, g v = ∑ v ∈ univ.map (S.orderEmbOfFin rfl).toEmbedding, g v by
    rw [map_orderEmbOfFin_univ], sum_map]
  rfl

/-! ## Lemma B -/

/-- The vertices of out-degree at least `a` number at most `2n - 1 - 2a`. -/
theorem card_high (hT : IsTournament adj) (a : ℕ) (ha : a < n) :
    (univ.filter fun v => a ≤ outdeg adj v).card + 2 * a + 1 ≤ 2 * n := by
  set H := univ.filter fun v => a ≤ outdeg adj v
  rcases H.eq_empty_or_nonempty with h | h
  · rw [h, card_empty]; omega
  · have hk : 0 < H.card := card_pos.2 h
    have hsum := sum_outdeg_q (isTournament_sub hT H)
    obtain ⟨i, hi⟩ : ∃ i : Fin H.card, 2 * outdeg (sub adj H) i + 1 ≤ H.card := by
      by_contra hcon
      push Not at hcon
      have : ∑ _i : Fin H.card, (H.card : ℚ) ≤ ∑ i : Fin H.card, 2 * (outdeg (sub adj H) i : ℚ) :=
        sum_le_sum fun i _ => by have := hcon i; exact_mod_cast (show H.card ≤ 2 * outdeg (sub adj H) i by omega)
      rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have hk' : (0 : ℚ) < H.card := by exact_mod_cast hk
      nlinarith
    set v := H.orderEmbOfFin rfl i
    have hv : a ≤ outdeg adj v := (mem_filter.1 (emb_mem H i)).2
    have hsplit : outdeg adj v = ((univ.filter fun w => adj v w).filter (· ∈ H)).card +
        ((univ.filter fun w => adj v w).filter (· ∉ H)).card :=
      (card_filter_add_card_filter_not _).symm
    have h1 : ((univ.filter fun w => adj v w).filter (· ∈ H)).card = outdeg (sub adj H) i := by
      rw [outdeg_sub]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; exact and_comm
    have h2 : ((univ.filter fun w => adj v w).filter (· ∉ H)).card ≤ n - H.card := by
      calc _ ≤ (univ.filter (· ∉ H)).card := card_le_card (by
            intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.2)
        _ = n - H.card := by
          rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
            card_univ, Fintype.card_fin]
    have hHn : H.card ≤ n := by simpa using card_le_univ H
    omega

/-- **Lemma B.** If `x` is a most balanced vertex and `2a ≥ n`, then `4a + 2 ≤ 3n`. -/
theorem lemmaB (hT : IsTournament adj) (x : Fin n)
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - (n - 1))| ≤ |2 * (outdeg adj v : ℤ) - (n - 1)|)
    (hx : n ≤ 2 * outdeg adj x) : 4 * outdeg adj x + 2 ≤ 3 * n := by
  set a := outdeg adj x
  have hxr := outdeg_add_rev hT x
  have ha : a < n := by omega
  have hH := card_high hT a ha
  have hL := card_high hT.rev a ha
  have hcov : (univ : Finset (Fin n)) ⊆ (univ.filter fun v => a ≤ outdeg adj v) ∪
      (univ.filter fun v => a ≤ outdeg (rev adj) v) := by
    intro v _
    have hvr := outdeg_add_rev hT v
    have hb := hbal v
    have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - (n - 1) := by omega
    rw [abs_of_nonneg hpos] at hb
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases le_abs'.1 hb with h | h <;> omega
  have := card_le_card hcov
  rw [card_univ, Fintype.card_fin] at this
  have := this.trans (card_union_le _ _)
  omega

/-! ## The score bound on `T - x` -/

/-- If every other vertex keeps out-degree at least `m+1+δ` or at most `m-δ` (with `n = 2m+2`),
then `T - x` has at least `(2m+1)m(m-1)/2 + (2m+1)δ²/2` transitive triples. -/
theorem trans_avoid_ge (hT : IsTournament adj) (x : Fin n) (m δ : ℕ) (hn : n = 2 * m + 2)
    (hv : ∀ v, v ≠ x → m + 1 + δ ≤ outdeg adj v ∨ outdeg adj v + δ ≤ m) :
    ((2 * m + 1) * m * (m - 1) / 2 + (2 * m + 1) * δ ^ 2 / 2 : ℚ) ≤
      (((transSets adj).filter (x ∉ ·)).card : ℚ) := by
  set S := univ.erase x
  have hS : (transSets adj).filter (x ∉ ·) = (transSets adj).filter (· ⊆ S) := by
    ext U; simp only [mem_filter, S]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun v hv => mem_erase.2 ⟨fun e => h2 (e ▸ hv), mem_univ _⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun hx => (mem_erase.1 (h2 hx)).1 rfl⟩
  have hcard : S.card = 2 * m + 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  rw [hS, card_trans_sub hT, ttCount_score (isTournament_sub hT S)]
  have key : ∀ i : Fin S.card, (δ : ℚ) ^ 2 ≤ ((outdeg (sub adj S) i : ℚ) - scoreMean S.card) ^ 2 := by
    intro i
    set v := S.orderEmbOfFin rfl i
    have hvx : v ≠ x := (mem_erase.1 (emb_mem S i)).1
    have hd : outdeg (sub adj S) i ≤ outdeg adj v ∧ outdeg adj v ≤ outdeg (sub adj S) i + 1 := by
      rw [outdeg_sub]
      have e1 : S.filter (fun w => adj v w) = (univ.filter fun w => adj v w).erase x := by
        ext w; simp [S, and_comm]
      rw [e1]
      constructor
      · exact (card_erase_le).trans (le_refl _)
      · have := pred_card_le_card_erase (s := univ.filter fun w => adj v w) (a := x)
        unfold outdeg; omega
    have hmean : scoreMean S.card = (m : ℚ) := by
      rw [scoreMean, hcard]; push_cast; ring
    rw [hmean]
    rcases hv v hvx with h | h
    · have : (m : ℚ) + δ ≤ outdeg (sub adj S) i := by exact_mod_cast (show m + δ ≤ _ by omega)
      nlinarith
    · have : (outdeg (sub adj S) i : ℚ) + δ ≤ m := by exact_mod_cast (show _ + δ ≤ m by omega)
      nlinarith
  have hsum : ∑ _i : Fin S.card, (δ : ℚ) ^ 2 ≤
      ∑ i : Fin S.card, ((outdeg (sub adj S) i : ℚ) - scoreMean S.card) ^ 2 :=
    sum_le_sum fun i _ => key i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmean : scoreMean S.card = (m : ℚ) := by
    rw [scoreMean, hcard]; push_cast; ring
  have hcq : ((S.card : ℕ) : ℚ) = 2 * m + 1 := by rw [hcard]; push_cast; ring
  rw [hmean] at hsum ⊢
  rw [hcq] at hsum ⊢
  linarith

/-! ## Type sets for an anchor `x` -/

section TypeSets

variable (adj) (x : Fin n)

/-- Class of a vertex: `0` the anchor, `1` an out-neighbour, `2` an in-neighbour. -/
def col (v : Fin n) : Fin 3 := if v = x then 0 else if adj x v then 1 else 2

/-- The 3-sets with `i` vertices in `O`, `j` in `I` and none equal to `x`. -/
def TS (i j : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S => (S.filter fun v => col adj x v = 0).card = 0 ∧
    (S.filter fun v => col adj x v = 1).card = i ∧ (S.filter fun v => col adj x v = 2).card = j

/-- The transitive fraction of type `(i, 3-i)`. -/
def ff (i : ℕ) : ℚ :=
  (((TS adj x i (3 - i)).filter (· ∈ transSets adj)).card : ℚ) / (TS adj x i (3 - i)).card

/-- Number of transitive triples of type `(i, 3-i)`. -/
def tr (i : ℕ) : ℕ := ((TS adj x i (3 - i)).filter (· ∈ transSets adj)).card

def Oset : Finset (Fin n) := univ.filter fun v => col adj x v = 1
def Iset : Finset (Fin n) := univ.filter fun v => col adj x v = 2

end TypeSets

lemma col_eq_zero {x v : Fin n} : col adj x v = 0 ↔ v = x := by
  unfold col; split_ifs <;> simp_all

lemma col_eq_one {x v : Fin n} (hT : IsTournament adj) : col adj x v = 1 ↔ adj x v := by
  unfold col; split_ifs with h1 h2 <;> simp_all [hT.irrefl]

lemma card_three_split (x : Fin n) (S : Finset (Fin n)) :
    S.card = (S.filter fun v => col adj x v = 0).card + (S.filter fun v => col adj x v = 1).card +
      (S.filter fun v => col adj x v = 2).card := by
  rw [card_eq_sum_card_fiberwise (f := col adj x) (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_three]

lemma card_Oset (x : Fin n) (hT : IsTournament adj) : (Oset adj x).card = outdeg adj x := by
  unfold Oset outdeg; congr 1; ext v; simp [col_eq_one hT]

lemma card_O_add_I (x : Fin n) : (Oset adj x).card + (Iset adj x).card + 1 = n := by
  have := card_three_split (adj := adj) x univ
  rw [card_univ, Fintype.card_fin] at this
  have h0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  unfold Oset Iset; omega

/-- `|TS i j| = C(a,i) C(b,j)`. -/
theorem card_TS (x : Fin n) (i j : ℕ) :
    (TS adj x i j).card = (Oset adj x).card.choose i * (Iset adj x).card.choose j := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun S => (S.filter fun v => col adj x v = 1, S.filter fun v => col adj x v = 2))
    (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [TS, mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq] at hS
    simp only [mem_coe, mem_product, mem_powersetCard]
    refine ⟨⟨fun v hv => ?_, hS.2.1⟩, ⟨fun v hv => ?_, hS.2.2⟩⟩
    · simp only [Oset, mem_filter, mem_univ, true_and]; exact (mem_filter.1 hv).2
    · simp only [Iset, mem_filter, mem_univ, true_and]; exact (mem_filter.1 hv).2
  · rintro ⟨A, B⟩ h
    simp only [mem_coe, mem_product, mem_powersetCard] at h
    obtain ⟨⟨hA, hAc⟩, ⟨hB, hBc⟩⟩ := h
    have hA' : ∀ v ∈ A, col adj x v = 1 := fun v hv => by simpa [Oset] using hA hv
    have hB' : ∀ v ∈ B, col adj x v = 2 := fun v hv => by simpa [Iset] using hB hv
    simp only [TS, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro v hv
      rcases mem_union.1 hv with h | h
      · rw [hA' v h]; decide
      · rw [hB' v h]; decide
    · rw [← hAc]; congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hc⟩
        · exact h
        · rw [hB' v h] at hc; exact absurd hc (by decide)
      · intro h; exact ⟨Or.inl h, hA' v h⟩
    · rw [← hBc]; congr 1; ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hc⟩
        · rw [hA' v h] at hc; exact absurd hc (by decide)
        · exact h
      · intro h; exact ⟨Or.inr h, hB' v h⟩
  · intro S hS
    simp only [TS, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
    have h0 := hS.1
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    ext v; simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      have : col adj x v ≠ 0 := h0 hv
      revert this; generalize col adj x v = c; fin_cases c <;> simp_all
  · rintro ⟨A, B⟩ h
    simp only [mem_coe, mem_product, mem_powersetCard] at h
    obtain ⟨⟨hA, -⟩, ⟨hB, -⟩⟩ := h
    have hA' : ∀ v ∈ A, col adj x v = 1 := fun v hv => by simpa [Oset] using hA hv
    have hB' : ∀ v ∈ B, col adj x v = 2 := fun v hv => by simpa [Iset] using hB hv
    simp only [Prod.mk.injEq]
    constructor
    · ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hc⟩
        · exact h
        · rw [hB' v h] at hc; exact absurd hc (by decide)
      · intro h; exact ⟨Or.inl h, hA' v h⟩
    · ext v; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hc⟩
        · rw [hA' v h] at hc; exact absurd hc (by decide)
        · exact h
      · intro h; exact ⟨Or.inr h, hB' v h⟩

/-- The transitive triples avoiding `x` split by type. -/
theorem sum_tr (hT : IsTournament adj) (x : Fin n) :
    ((transSets adj).filter (x ∉ ·)).card = ∑ i ∈ range 4, tr adj x i := by
  rw [card_eq_sum_card_fiberwise (f := fun S => (S.filter fun v => col adj x v = 1).card)
    (t := range 4)]
  · refine sum_congr rfl fun i hi => ?_
    unfold tr
    congr 1
    ext S
    simp only [mem_filter, TS, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hS, hx⟩, hi⟩
      have h3 := card_of_mem_transSets hT hS
      have h0 : (S.filter fun v => col adj x v = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro v hv; rw [col_eq_zero]; rintro rfl; exact hx hv
      have := card_three_split (adj := adj) x S
      exact ⟨⟨h0, hi, by omega⟩, hS⟩
    · rintro ⟨⟨h0, hi, h2⟩, hS⟩
      refine ⟨⟨hS, fun hx => ?_⟩, hi⟩
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 hx (col_eq_zero.2 rfl)
  · intro S hS
    have hS' := (mem_filter.1 hS).1
    have h3 := card_of_mem_transSets hT hS'
    have := card_three_split (adj := adj) x S
    show (S.filter fun v => col adj x v = 1).card ∈ range 4
    rw [mem_range]; omega

lemma TS_three (hT : IsTournament adj) (x : Fin n) :
    (TS adj x 3 0).filter (· ∈ transSets adj) = (transSets adj).filter (· ⊆ Oset adj x) := by
  ext S
  simp only [mem_filter, TS, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hS⟩
    refine ⟨hS, fun v hv => ?_⟩
    have h3 := card_of_mem_transSets hT hS
    have : S.filter (fun v => col adj x v = 1) = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    rw [← this] at hv
    simpa [Oset] using (mem_filter.1 hv).2
  · rintro ⟨hS, hO⟩
    have h3 := card_of_mem_transSets hT hS
    have hc : ∀ v ∈ S, col adj x v = 1 := fun v hv => by simpa [Oset] using hO hv
    have e1 : S.filter (fun v => col adj x v = 1) = S := filter_true_of_mem hc
    refine ⟨⟨?_, by rw [e1, h3], ?_⟩, hS⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; intro v hv; rw [hc v hv]; decide
    · rw [card_eq_zero, filter_eq_empty_iff]; intro v hv; rw [hc v hv]; decide

lemma TS_zero (hT : IsTournament adj) (x : Fin n) :
    (TS adj x 0 3).filter (· ∈ transSets adj) = (transSets adj).filter (· ⊆ Iset adj x) := by
  ext S
  simp only [mem_filter, TS, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hS⟩
    refine ⟨hS, fun v hv => ?_⟩
    have h3 := card_of_mem_transSets hT hS
    have : S.filter (fun v => col adj x v = 2) = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    rw [← this] at hv
    simpa [Iset] using (mem_filter.1 hv).2
  · rintro ⟨hS, hO⟩
    have h3 := card_of_mem_transSets hT hS
    have hc : ∀ v ∈ S, col adj x v = 2 := fun v hv => by simpa [Iset] using hO hv
    have e1 : S.filter (fun v => col adj x v = 2) = S := filter_true_of_mem hc
    refine ⟨⟨?_, ?_, by rw [e1, h3]⟩, hS⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; intro v hv; rw [hc v hv]; decide
    · rw [card_eq_zero, filter_eq_empty_iff]; intro v hv; rw [hc v hv]; decide

/-! ## Cyclic triples with two vertices on one side -/

/-- At most `|Q| |P|²/4` cyclic triples have two vertices in `P` and one in `Q`. -/
theorem cyc_le (hT : IsTournament adj) (P Q : Finset (Fin n)) (hPQ : Disjoint P Q)
    (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, S ∉ transSets adj ∧ ∃ p ∈ P, ∃ q ∈ P, ∃ w ∈ Q, p ≠ q ∧ S = {p, q, w}) :
    (F.card : ℚ) ≤ Q.card * (P.card : ℚ) ^ 2 / 4 := by
  let G := Q.sigma fun w => (P.filter fun p => adj p w) ×ˢ (P.filter fun q => adj w q)
  have hsub : F ⊆ G.image fun s => ({s.2.1, s.2.2, s.1} : Finset (Fin n)) := by
    intro S hS
    obtain ⟨hcyc, p, hp, q, hq, w, hw, hpq, rfl⟩ := hF S hS
    have hpw : p ≠ w := fun e => disjoint_left.1 hPQ hp (e ▸ hw)
    have hqw : q ≠ w := fun e => disjoint_left.1 hPQ hq (e ▸ hw)
    simp only [mem_image, mem_sigma, mem_product, mem_filter, G]
    rcases em (adj p w) with h1 | h1
    · rcases em (adj q w) with h2 | h2
      · exact absurd (by
          have := trans_of_sink hT hpq h1 h2
          rwa [show ({w, p, q} : Finset (Fin n)) = {p, q, w} by ext; simp; tauto] at this) hcyc
      · have h2' : adj w q := (hT.tour w q (Ne.symm hqw)).2 h2
        exact ⟨⟨w, p, q⟩, ⟨hw, ⟨hp, h1⟩, ⟨hq, h2'⟩⟩, rfl⟩
    · have h1' : adj w p := (hT.tour w p (Ne.symm hpw)).2 h1
      rcases em (adj q w) with h2 | h2
      · exact ⟨⟨w, q, p⟩, ⟨hw, ⟨hq, h2⟩, ⟨hp, h1'⟩⟩, by ext; simp; tauto⟩
      · have h2' : adj w q := (hT.tour w q (Ne.symm hqw)).2 h2
        exact absurd (by
          have := trans_of_source hT hpq h1' h2'
          rwa [show ({w, p, q} : Finset (Fin n)) = {p, q, w} by ext; simp; tauto] at this) hcyc
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 : (G.card : ℚ) ≤ Q.card * (P.card : ℚ) ^ 2 / 4 := by
    rw [card_sigma, Nat.cast_sum]
    have : ∀ w ∈ Q, (((P.filter fun p => adj p w) ×ˢ (P.filter fun q => adj w q)).card : ℚ) ≤
        (P.card : ℚ) ^ 2 / 4 := by
      intro w hw
      have hs : (P.filter fun p => adj p w).card + (P.filter fun q => adj w q).card = P.card := by
        rw [← card_filter_add_card_filter_not (s := P) (p := fun p => adj p w)]
        congr 1; congr 1; ext q
        simp only [mem_filter, and_congr_right_iff]
        intro hq
        have hqw : q ≠ w := fun e => disjoint_left.1 hPQ hq (e ▸ hw)
        exact hT.tour w q (Ne.symm hqw)
      rw [card_product]
      have hs' : ((P.filter fun p => adj p w).card : ℚ) + (P.filter fun q => adj w q).card = P.card := by
        exact_mod_cast hs
      push_cast
      nlinarith [sq_nonneg (((P.filter fun p => adj p w).card : ℚ) - (P.filter fun q => adj w q).card)]
    calc _ ≤ ∑ _w ∈ Q, (P.card : ℚ) ^ 2 / 4 := sum_le_sum this
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc (F.card : ℚ) ≤ G.card := by exact_mod_cast h1
    _ ≤ _ := h2

/-- Extract the shape of a set of profile `(2, 1)` in classes `k₁ ≠ k₂`. -/
lemma shape21 (x : Fin n) (S : Finset (Fin n)) (k₁ k₂ : Fin 3)
    (h1 : (S.filter fun v => col adj x v = k₁).card = 2) (h2 : (S.filter fun v => col adj x v = k₂).card = 1)
    (h3 : S.card = 3) :
    ∃ p ∈ S.filter (fun v => col adj x v = k₁), ∃ q ∈ S.filter (fun v => col adj x v = k₁),
      ∃ w ∈ S.filter (fun v => col adj x v = k₂), p ≠ q ∧ S = {p, q, w} := by
  obtain ⟨p, q, hpq, hpq'⟩ := card_eq_two.1 h1
  obtain ⟨w, hw⟩ := card_eq_one.1 h2
  have hp : p ∈ S.filter (fun v => col adj x v = k₁) := by rw [hpq']; simp
  have hq : q ∈ S.filter (fun v => col adj x v = k₁) := by rw [hpq']; simp
  have hw' : w ∈ S.filter (fun v => col adj x v = k₂) := by rw [hw]; simp
  refine ⟨p, hp, q, hq, w, hw', hpq, ?_⟩
  have hsub : ({p, q, w} : Finset (Fin n)) ⊆ S := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (mem_filter.1 hp).1
    · exact (mem_filter.1 hq).1
    · exact (mem_filter.1 hw').1
  have hk : k₁ ≠ k₂ := by
    rintro rfl; omega
  have hpw : p ≠ w := by
    rintro rfl; exact hk ((mem_filter.1 hp).2.symm.trans (mem_filter.1 hw').2)
  have hqw : q ≠ w := by
    rintro rfl; exact hk ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hw').2)
  have hc : ({p, q, w} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpw]), card_insert_of_notMem (by simp [hqw]), card_singleton]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

theorem cyc21 (hT : IsTournament adj) (x : Fin n) :
    ((TS adj x 2 1).card : ℚ) - tr adj x 2 ≤ (Iset adj x).card * ((Oset adj x).card : ℚ) ^ 2 / 4 := by
  have hdisj : Disjoint (Oset adj x) (Iset adj x) := by
    rw [disjoint_left]; intro v h1 h2; simp [Oset, Iset] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  have := cyc_le hT (Oset adj x) (Iset adj x) hdisj ((TS adj x 2 1).filter (· ∉ transSets adj)) (by
    intro S hS
    obtain ⟨hS, hc⟩ := mem_filter.1 hS
    simp only [TS, mem_filter, mem_univ, true_and] at hS
    have h3 := card_three_split (adj := adj) x S
    obtain ⟨p, hp, q, hq, w, hw, hpq, rfl⟩ := shape21 x S 1 2 hS.2.1 hS.2.2 (by omega)
    refine ⟨hc, p, ?_, q, ?_, w, ?_, hpq, rfl⟩
    · simpa [Oset] using (mem_filter.1 hp).2
    · simpa [Oset] using (mem_filter.1 hq).2
    · simpa [Iset] using (mem_filter.1 hw).2)
  have e := card_filter_add_card_filter_not (s := TS adj x 2 1) (p := (· ∈ transSets adj))
  unfold tr
  have e' : ((((TS adj x 2 1).filter (· ∈ transSets adj)).card : ℚ)) +
      (((TS adj x 2 1).filter (· ∉ transSets adj)).card : ℚ) = (TS adj x 2 1).card := by exact_mod_cast e
  simp only [show (3 : ℕ) - 2 = 1 from rfl]
  linarith

theorem cyc12 (hT : IsTournament adj) (x : Fin n) :
    ((TS adj x 1 2).card : ℚ) - tr adj x 1 ≤ (Oset adj x).card * ((Iset adj x).card : ℚ) ^ 2 / 4 := by
  have hdisj : Disjoint (Iset adj x) (Oset adj x) := by
    rw [disjoint_left]; intro v h1 h2; simp [Oset, Iset] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  have := cyc_le hT (Iset adj x) (Oset adj x) hdisj ((TS adj x 1 2).filter (· ∉ transSets adj)) (by
    intro S hS
    obtain ⟨hS, hc⟩ := mem_filter.1 hS
    simp only [TS, mem_filter, mem_univ, true_and] at hS
    have h3 := card_three_split (adj := adj) x S
    obtain ⟨p, hp, q, hq, w, hw, hpq, rfl⟩ := shape21 x S 2 1 hS.2.2 hS.2.1 (by omega)
    refine ⟨hc, p, ?_, q, ?_, w, ?_, hpq, rfl⟩
    · simpa [Iset] using (mem_filter.1 hp).2
    · simpa [Iset] using (mem_filter.1 hq).2
    · simpa [Oset] using (mem_filter.1 hw).2)
  have e := card_filter_add_card_filter_not (s := TS adj x 1 2) (p := (· ∈ transSets adj))
  unfold tr
  have e' : ((((TS adj x 1 2).filter (· ∈ transSets adj)).card : ℚ)) +
      (((TS adj x 1 2).filter (· ∉ transSets adj)).card : ℚ) = (TS adj x 1 2).card := by exact_mod_cast e
  simp only [show (3 : ℕ) - 1 = 2 from rfl]
  linarith

/-! ## Weak duality -/

/-- The weak-duality step: with `f i ∈ [1 - U i, 1]`, `∑ N i f i ≥ L`, `ρ ≥ 0` and
`∑ W i = ρ ∑ N i`, we get `∑ W i f i ≥ ρ L - ∑_{ε i > 0} ε i U i` with `ε i = W i - ρ N i`. -/
theorem lp_bound (f N W U : ℕ → ℚ) (ρ L : ℚ) (hlo : ∀ i ∈ range 4, 1 - U i ≤ f i)
    (hhi : ∀ i ∈ range 4, f i ≤ 1) (hρ : 0 ≤ ρ) (hL : L ≤ ∑ i ∈ range 4, N i * f i)
    (hW : ∑ i ∈ range 4, W i = ρ * ∑ i ∈ range 4, N i) :
    ρ * L - ∑ i ∈ range 4, (if 0 < W i - ρ * N i then (W i - ρ * N i) * U i else 0) ≤
      ∑ i ∈ range 4, W i * f i := by
  have key : ∀ i ∈ range 4, (W i - ρ * N i) -
      (if 0 < W i - ρ * N i then (W i - ρ * N i) * U i else 0) ≤ (W i - ρ * N i) * f i := by
    intro i hi
    split_ifs with h
    · nlinarith [hlo i hi]
    · nlinarith [hhi i hi]
  have hs := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hW, sub_self, zero_sub] at hs
  have : ∑ i ∈ range 4, (W i - ρ * N i) * f i =
      ∑ i ∈ range 4, W i * f i - ρ * ∑ i ∈ range 4, N i * f i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this] at hs
  nlinarith [mul_le_mul_of_nonneg_left hL hρ]

end Tuza32.Margin

end
