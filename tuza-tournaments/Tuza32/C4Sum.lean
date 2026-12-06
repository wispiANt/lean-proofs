module

public import Tuza32.C4Base

@[expose] public section

/-!
# Tuza 32, `n ≡ 4 (mod 12)`: state sums of a whole `FSpec` design

* `sum_tri`: for a triangle `b` of the design, the sum over the dipole states of `φ (#vertices of b on O)`
  is `|St| · HK … (ttype n b)`: it depends only on the type key of `b`.
* `sum_types`: a sum over the design of a function of the type key is the sum over lean11's type table
  `table 4` weighted by the counts `a + b t + c t²` (from `FSpec.counts`).
* `exists_state`: some dipole state does at least as well as the table average.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C4

open Tuza32 Tuza32.Margin

/-- The base part (specials and `u`) of a type key, in state `c`, `uO`. -/
def baseK (c : ℕ → Bool) (uO : Bool) (k : Spec.Key) : ℕ :=
  (k.1.map fun i => (c i).toNat).sum + (if k.2.1 then uO.toNat else 0)

/-- The state average of `φ (#on O)` over a triangle of type key `k`. -/
def HK (dQ : ℚ) (c : ℕ → Bool) (uO : Bool) (κ : ℚ) (φ : ℕ → ℚ) (k : Spec.Key) : ℚ :=
  ∑ h ∈ range 4, Psel (Multiset.card k.2.2) k.2.2.sum dQ κ h * φ (baseK c uO k + h)

section Tri

variable (t : ℕ)

lemma countO_eq (uO : Bool) (c : ℕ → Bool) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool))
    (b : Finset (Fin (12 * t + 28))) (h0 : ∀ v ∈ b, v.val ≠ 0) :
    (b.filter fun v => labN t uO c s v = 1).card =
      ((b.filter fun v => v.val = 1).card * uO.toNat +
        ∑ v ∈ b.filter (fun v => ¬ v.val = 1 ∧ v.val < 16), (c ((v.val - 2) / 2)).toNat) +
      ∑ v ∈ b.filter (fun v => 16 ≤ v.val), dsd s (jN t v.val) (rN v.val) := by
  rw [card_filter]
  have e1 : ∀ v ∈ b, (if labN t uO c s v = 1 then 1 else 0) = (sideN t uO c s v.val).toNat := by
    intro v hv
    unfold labN
    rw [if_neg (h0 v hv)]
    cases sideN t uO c s v.val <;> simp [(by decide : ((2 : Fin 3) = 1) = False)]
  rw [sum_congr rfl e1, ← sum_filter_add_sum_filter_not b (fun v => v.val = 1),
    ← sum_filter_add_sum_filter_not (b.filter fun v => ¬ v.val = 1) (fun v => v.val < 16),
    filter_filter, filter_filter, ← add_assoc]
  congr 1
  congr 1
  · rw [sum_congr rfl (g := fun _ => uO.toNat) (fun v hv => by
      simp [sideN, (mem_filter.1 hv).2]), sum_const, smul_eq_mul]
  · refine sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hv).2
    simp [sideN, h1, h2]
  · rw [filter_congr (q := fun v : Fin (12 * t + 28) => 16 ≤ v.val) (fun v _ => by
      constructor
      · intro h; omega
      · intro h; omega)]
    refine sum_congr rfl fun v hv => ?_
    have h := (mem_filter.1 hv).2
    simp only [sideN, dsd]
    rw [if_neg (by omega), if_neg (by omega)]

variable {t}

/-- The facts about a design triangle that the averaging uses. -/
lemma tri_facts {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    {b : Finset (Fin (12 * t + 28))} (hb : b ∈ B) :
    b.card = 3 ∧ (∀ v ∈ b, v.val ≠ 0) ∧
      (∀ v ∈ b, ∀ w ∈ b, v ≠ w → 2 ≤ v.val → 2 ≤ w.val → (v.val - 2) / 2 ≠ (w.val - 2) / 2) := by
  obtain ⟨hc, hadj⟩ := hB.td.1 b hb
  have hR : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → 1 ≤ min v.val w.val ∧
      ¬ (2 ≤ min v.val w.val ∧ Spec.pidx (min v.val w.val) = Spec.pidx (max v.val w.val)) := by
    intro v hv w hw hvw
    have h := hadj v hv w hw hvw
    change Spec.Req (12 * t + 28) (min v.val w.val) (max v.val w.val) at h
    obtain ⟨h1, -, -, h4, -⟩ := h
    exact ⟨h1, h4⟩
  refine ⟨hc, fun v hv => ?_, fun v hv w hw hvw h2v h2w => ?_⟩
  · obtain ⟨w, hw, hwv⟩ := exists_mem_ne (s := b) (by omega) v
    have h := (hR v hv w hw hwv.symm).1
    have := min_le_left v.val w.val
    omega
  · have h := (hR v hv w hw hvw).2
    unfold Spec.pidx at h
    intro e
    apply h
    rcases le_total v.val w.val with hl | hl
    · rw [min_eq_left hl, max_eq_right hl]; exact ⟨h2v, e⟩
    · rw [min_eq_right hl, max_eq_left hl]; exact ⟨h2w, e.symm⟩

variable (t)

lemma card_filter_one (b : Finset (Fin (12 * t + 28))) :
    (b.filter fun v => v.val = 1).card = if 1 ∈ b.val.map Fin.val then 1 else 0 := by
  split_ifs with h
  · obtain ⟨v, hv, hv1⟩ := Multiset.mem_map.1 h
    rw [card_eq_one]
    refine ⟨v, ?_⟩
    ext w
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, hw⟩; exact Fin.ext (hw.trans hv1.symm)
    · rintro rfl; exact ⟨hv, hv1⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv hv1
    exact h (Multiset.mem_map.2 ⟨v, hv, hv1⟩)

lemma baseK_ttype (uO : Bool) (c : ℕ → Bool) (b : Finset (Fin (12 * t + 28)))
    (h0 : ∀ v ∈ b, v.val ≠ 0) :
    baseK c uO (Spec.ttype (12 * t + 28) b) =
      (b.filter fun v => v.val = 1).card * uO.toNat +
        ∑ v ∈ b.filter (fun v => ¬ v.val = 1 ∧ v.val < 16), (c ((v.val - 2) / 2)).toNat := by
  unfold baseK
  rw [add_comm]
  congr 1
  · rw [card_filter_one]
    simp only [Spec.ttype, Spec.tkey, decide_eq_true_eq]
    split_ifs <;> simp
  · simp only [Spec.ttype, Spec.tkey]
    rw [nSpec_eq, Multiset.filter_map, Multiset.map_map, Multiset.map_map, sum_eq_multiset_sum,
      filter_val]
    congr 1
    rw [Multiset.filter_congr (q := fun v : Fin (12 * t + 28) => ¬ v.val = 1 ∧ v.val < 16) (fun v hv => by
      have := h0 v hv
      simp only [Function.comp, Spec.pidx]
      constructor
      · intro h; omega
      · intro h; omega)]
    rfl

lemma dd_ttype (b : Finset (Fin (12 * t + 28))) (h0 : ∀ v ∈ b, v.val ≠ 0) :
    (Spec.ttype (12 * t + 28) b).2.2 =
      ((b.filter fun v => 16 ≤ v.val).val.map fun v => Spec.cid (12 * t + 28) v.val).dedup.map
        fun j => ((b.filter fun v => 16 ≤ v.val).val.map fun v => Spec.cid (12 * t + 28) v.val).count j := by
  have e : ((b.val.map Fin.val).filter fun v => 2 ≤ v ∧ Spec.nSpec (12 * t + 28) ≤ Spec.pidx v).map
      (Spec.cid (12 * t + 28)) =
      (b.filter fun v => 16 ≤ v.val).val.map fun v => Spec.cid (12 * t + 28) v.val := by
    rw [nSpec_eq, Multiset.filter_map, Multiset.map_map, filter_val]
    congr 1
    apply Multiset.filter_congr
    intro v hv
    have := h0 v hv
    simp only [Function.comp, Spec.pidx]
    constructor
    · intro h; omega
    · intro h; omega
  simp only [Spec.ttype, Spec.tkey]
  rw [e]

lemma dd_card {α : Type*} [DecidableEq α] (D : Finset α) (f : α → ℕ) :
    Multiset.card (((D.val.map f).dedup).map fun j => (D.val.map f).count j) = (D.image f).card := by
  rw [Multiset.card_map, ← card_val, image_val]

lemma dd_sum {α : Type*} [DecidableEq α] (D : Finset α) (f : α → ℕ) :
    (((D.val.map f).dedup).map fun j => (D.val.map f).count j).sum = D.card := by
  have h := Multiset.toFinset_sum_count_eq (D.val.map f)
  rw [sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.card_map, card_val] at h
  exact h

/-- **The state sum of one design triangle**, from its type key. -/
theorem sum_tri {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    {b : Finset (Fin (12 * t + 28))} (hb : b ∈ B) (uO : Bool) (c : ℕ → Bool) (κ : ℕ) (φ : ℕ → ℚ) :
    ∑ s ∈ St (3 * t + 3) κ, φ ((b.filter fun v => labN t uO c s v = 1).card) =
      ((3 * t + 3).choose κ : ℚ) * 2 ^ (3 * t + 3) *
        HK ((3 * t + 3 : ℕ) : ℚ) c uO κ φ (Spec.ttype (12 * t + 28) b) := by
  obtain ⟨hc3, h0, hp⟩ := tri_facts hB hb
  rw [sum_congr rfl fun s _ => by rw [countO_eq t uO c s b h0]]
  rw [← baseK_ttype t uO c b h0]
  rw [sum_dip t φ _ κ (b.filter fun v => 16 ≤ v.val) (fun v hv => (mem_filter.1 hv).2)
    ((card_filter_le _ _).trans hc3.le) (fun v hv w hw hvw =>
      hp v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 hvw (by have := (mem_filter.1 hv).2; omega)
        (by have := (mem_filter.1 hw).2; omega))]
  unfold HK
  rw [dd_ttype t b h0, dd_card, dd_sum]

end Tri

/-! ## Summing over the design with the type table -/

lemma evalTab_cons (a : Spec.Key × ℤ × ℤ × ℤ) (L : List (Spec.Key × ℤ × ℤ × ℤ)) (T : ℤ) (k : Spec.Key) :
    Spec.evalTab (a :: L) T k =
      (if a.1 = k then a.2.1 + a.2.2.1 * T + a.2.2.2 * T ^ 2 else 0) + Spec.evalTab L T k := by
  simp [Spec.evalTab]

lemma evalTab_of_not_mem (L : List (Spec.Key × ℤ × ℤ × ℤ)) (T : ℤ) {k : Spec.Key}
    (hk : k ∉ L.map Prod.fst) : Spec.evalTab L T k = 0 := by
  induction L with
  | nil => simp [Spec.evalTab]
  | cons a L ih =>
    rw [evalTab_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [if_neg (Ne.symm hk.1), ih hk.2, add_zero]

lemma evalTab_of_mem (L : List (Spec.Key × ℤ × ℤ × ℤ)) (T : ℤ) (hL : (L.map Prod.fst).Nodup)
    {e : Spec.Key × ℤ × ℤ × ℤ} (he : e ∈ L) :
    Spec.evalTab L T e.1 = e.2.1 + e.2.2.1 * T + e.2.2.2 * T ^ 2 := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    rw [evalTab_cons]
    rw [List.map_cons, List.nodup_cons] at hL
    rcases List.mem_cons.1 he with rfl | he'
    · rw [if_pos rfl, evalTab_of_not_mem L T hL.1, add_zero]
    · have hne : a.1 ≠ e.1 := fun h => hL.1 (h ▸ List.mem_map.2 ⟨e, he', rfl⟩)
      rw [if_neg hne, zero_add, ih hL.2 he']

lemma table4_nodup : ((Spec.table 4).map Prod.fst).Nodup := by
  decide

/-- **Sum over the design by type.** -/
theorem sum_types (t : ℕ) {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    (H : Spec.Key → ℚ) :
    ∑ b ∈ B, H (Spec.ttype (12 * t + 28) b) =
      ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) * H e.1).sum := by
  have hmod : (12 * t + 28) % 12 = 4 := by omega
  have htOf : Spec.tOf (12 * t + 28) = t := by
    unfold Spec.tOf; rw [hmod]; simp only [Spec.schS]; omega
  have hwant : ∀ k, Spec.want (12 * t + 28) k = Spec.evalTab (Spec.table 4) t k := by
    intro k; unfold Spec.want; rw [hmod, htOf]
  set K := ((Spec.table 4).map Prod.fst).toFinset
  have hcnt : ∀ k, ((B.filter fun b => Spec.ttype (12 * t + 28) b = k).card : ℚ) =
      ((Spec.evalTab (Spec.table 4) t k : ℤ) : ℚ) := by
    intro k
    rw [← hwant k, ← hB.counts k]
    push_cast; rfl
  have hmaps : ∀ b ∈ B, Spec.ttype (12 * t + 28) b ∈ K := by
    intro b hb
    by_contra hk
    have h0 : Spec.evalTab (Spec.table 4) t (Spec.ttype (12 * t + 28) b) = 0 :=
      evalTab_of_not_mem _ _ (fun h => hk (List.mem_toFinset.2 h))
    have h1 := hcnt (Spec.ttype (12 * t + 28) b)
    rw [h0] at h1
    have : (B.filter fun b' => Spec.ttype (12 * t + 28) b' = Spec.ttype (12 * t + 28) b).card = 0 := by
      exact_mod_cast h1
    rw [card_eq_zero, filter_eq_empty_iff] at this
    exact this hb rfl
  rw [← sum_fiberwise_of_maps_to hmaps]
  rw [sum_congr rfl fun k _ => sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]]
  simp only [sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun k _ => by rw [hcnt k]]
  rw [List.sum_toFinset _ table4_nodup, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [Function.comp]
  rw [evalTab_of_mem _ _ table4_nodup he]

/-- **All dipole states, all triangles.** -/
theorem sum_B (t : ℕ) {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    (uO : Bool) (c : ℕ → Bool) (κ : ℕ) (φ : ℕ → ℚ) :
    ∑ s ∈ St (3 * t + 3) κ, ∑ b ∈ B, φ ((b.filter fun v => labN t uO c s v = 1).card) =
      ((3 * t + 3).choose κ : ℚ) * 2 ^ (3 * t + 3) *
        ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
          HK ((3 * t + 3 : ℕ) : ℚ) c uO κ φ e.1).sum := by
  rw [sum_comm, sum_congr rfl fun b hb => sum_tri t hB hb uO c κ φ, ← mul_sum,
    sum_types t hB (HK ((3 * t + 3 : ℕ) : ℚ) c uO κ φ)]

/-- **Some dipole state is at least the table average.** -/
theorem exists_state (t : ℕ) {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    (uO : Bool) (c : ℕ → Bool) (κ : ℕ) (hκ : κ ≤ 3 * t + 3) (φ : ℕ → ℚ) :
    ∃ s ∈ St (3 * t + 3) κ,
      ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
          HK ((3 * t + 3 : ℕ) : ℚ) c uO κ φ e.1).sum ≤
        ∑ b ∈ B, φ ((b.filter fun v => labN t uO c s v = 1).card) := by
  have hSt : (St (3 * t + 3) κ).Nonempty := by
    rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos hκ) (by positivity)
  obtain ⟨s, hs, hmax⟩ := exists_max_image (St (3 * t + 3) κ)
    (fun s => ∑ b ∈ B, φ ((b.filter fun v => labN t uO c s v = 1).card)) hSt
  refine ⟨s, hs, ?_⟩
  have h1 := sum_le_sum fun s' hs' => hmax s' hs'
  rw [sum_const, nsmul_eq_mul, sum_B t hB uO c κ φ, card_St, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at h1
  have hpos : (0 : ℚ) < ((3 * t + 3).choose κ : ℚ) * 2 ^ (3 * t + 3) := by
    have : 0 < (3 * t + 3).choose κ := Nat.choose_pos hκ
    positivity
  exact le_of_mul_le_mul_left h1 hpos

end Tuza32.Margin.C4
