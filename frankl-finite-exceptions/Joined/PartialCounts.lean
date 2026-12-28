module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic
public import Joined.LastTools.Slice
public import Joined.PrefixPotential
public import Joined.Window.Statements

@[expose] public section

universe u v w

open Finset
open scoped BigOperators

namespace WindowSlices

private theorem density_prob {m k : ℕ} (P : Window.Row m → Prop) [DecidablePred P] :
    Window.density (Window.slice m k) P = LastTools.sprob (univ : Finset (Fin m)) k P := by
  classical
  rw [Window.density, Window.slice, LastTools.sprob, LastTools.smean, expect_eq_sum_div_card]
  congr 1
  rw [← Finset.sum_boole (R := ℝ) P (univ.powersetCard k)]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

private theorem density_one {m k : ℕ} (hk : k ≤ m) (P : Window.Row m → Prop) [DecidablePred P] :
    Window.density (Window.slice m k) P ≤ 1 := by
  rw [density_prob]
  exact LastTools.sprob_le_one (by simpa using hk) P

private theorem density_mono {m k : ℕ} {P Q : Window.Row m → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ X ∈ Window.slice m k, P X → Q X) :
    Window.density (Window.slice m k) P ≤ Window.density (Window.slice m k) Q := by
  rw [density_prob, density_prob]
  exact LastTools.sprob_mono fun X hX hcard hP => h X (mem_powersetCard.mpr ⟨hX,hcard⟩) hP

private theorem density_union {m k : ℕ} (P Q : Window.Row m → Prop) [DecidablePred P]
    [DecidablePred Q] :
    Window.density (Window.slice m k) (fun X => P X ∨ Q X) ≤
      Window.density (Window.slice m k) P + Window.density (Window.slice m k) Q := by
  simp only [density_prob, LastTools.sprob_or_le]

private theorem label_map_initial {m y : ℕ} (hy : y ≤ m) :
    (Window.initialSegment m y).map Fin.valEmbedding = Ico 0 y := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    have h : a.val < y := (mem_filter.mp ha).2
    exact mem_Ico.mpr ⟨Nat.zero_le _, h⟩
  · intro hx
    have h := (mem_Ico.mp hx).2
    exact mem_map.mpr ⟨⟨x,h.trans_le hy⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

private theorem label_map_set {m : ℕ} (X : Window.Row m) :
    X.map Fin.valEmbedding ⊆ Ico 0 m := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  exact mem_Ico.mpr ⟨Nat.zero_le _, a.isLt⟩

private theorem label_map_count {m y : ℕ} (X : Window.Row m) (hy : y ≤ m) :
    (X.map Fin.valEmbedding ∩ Ico 0 y).card = Window.prefixCount y X := by
  rw [← label_map_initial hy, ← map_inter, card_map, Window.prefixCount]

private theorem forward_one_sign {m k r L : ℕ} (hm : 0 < m) (hr : 0 < r) (hk : k ≤ m)
    (hL : 2 * L ≤ m) (hp : (k : ℝ) / m ≤ 6 / r)
    {A ζ sign : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hsg : sign = 1 ∨ sign = -1) :
    Window.density (Window.slice m k) (fun X => ∃ y ≤ L,
      A + ζ * y / r ≤ sign * Window.centeredCount k y X) ≤ Real.exp (-(ζ * A / 108)) := by
  classical
  let E (y c : ℕ) := y ≤ L ∧ A + ζ * y / r ≤ sign * (c - (k : ℝ) * y / m)
  let P (X : Window.Row m) := ∃ y ≤ L, A + ζ * y / r ≤ sign * Window.centeredCount k y X
  let S := (Window.slice m k).filter P
  have hsub : S.map (Finset.mapEmbedding (Fin.valEmbedding : Fin m ↪ ℕ)).toEmbedding ⊆
      Prefix.hits m E 0 0 k := by
    intro D hD
    obtain ⟨X, hX, rfl⟩ := mem_map.mp hD
    have hX' := (mem_filter.mp hX).1
    obtain ⟨y, hy, hh⟩ := (mem_filter.mp hX).2
    have hy' : y < m := by omega
    apply Prefix.mem_hits.mpr
    refine ⟨mem_powersetCard.mpr ⟨label_map_set X, ?_⟩, y, mem_Ico.mpr ⟨by omega, hy'⟩, ?_⟩
    · change (X.map Fin.valEmbedding).card = k
      rw [card_map]
      exact (mem_powersetCard.mp hX').2
    · rw [Nat.zero_add]
      change y ≤ L ∧ A + ζ * y / r ≤
        sign * ((X.map Fin.valEmbedding ∩ Ico 0 y).card - (k : ℝ) * y / m)
      rw [label_map_count X hy'.le]
      exact ⟨hy, hh⟩
  have hc : (S.card : ℝ) ≤ (Prefix.hits m E 0 0 k).card := by
    exact_mod_cast (show S.card ≤ (Prefix.hits m E 0 0 k).card from
      (card_map _).symm.le.trans (card_le_card hsub))
  have hc0 : 0 ≤ (m.choose k : ℝ) := by positivity
  have ht := Prefix.first_half_crossing hm hr hk hL hp hA hζ hζ1 hsg
  unfold Window.density
  change (S.card : ℝ) / (Window.slice m k).card ≤ _
  rw [Window.slice, card_powersetCard, card_univ, Fintype.card_fin]
  exact (div_le_div_of_nonneg_right hc hc0).trans ht

private theorem forward_abs {m k r L : ℕ} (hm : 0 < m) (hr : 0 < r) (hk : k ≤ m)
    (hL : 2 * L ≤ m) (hp : (k : ℝ) / m ≤ 6 / r)
    {A ζ : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    Window.density (Window.slice m k) (fun X => ∃ y ≤ L,
      A + ζ * y / r ≤ |Window.centeredCount k y X|) ≤ 2 * Real.exp (-(ζ * A / 108)) := by
  classical
  let P (X : Window.Row m) := ∃ y ≤ L, A + ζ * y / r ≤ 1 * Window.centeredCount k y X
  let Q (X : Window.Row m) := ∃ y ≤ L, A + ζ * y / r ≤ (-1) * Window.centeredCount k y X
  have hP := forward_one_sign hm hr hk hL hp hA hζ hζ1 (Or.inl (rfl : (1 : ℝ) = 1))
  have hQ := forward_one_sign hm hr hk hL hp hA hζ hζ1 (Or.inr (rfl : (-1 : ℝ) = -1))
  refine (density_mono (Q := fun X => P X ∨ Q X) (fun X _ h => ?_)).trans
    ((density_union P Q).trans (by dsimp [P,Q]; linarith))
  obtain ⟨y,hy,hh⟩ := h
  rcases le_abs.mp hh with h | h
  · exact Or.inl ⟨y,hy,by simpa using h⟩
  · exact Or.inr ⟨y,hy,by simpa using h⟩

private def reverseRow {m : ℕ} (X : Window.Row m) := X.map Fin.revPerm.toEmbedding

private theorem reverse_row_involutive {m : ℕ} : Function.Involutive (@reverseRow m) := by
  intro X
  ext a
  simp [reverseRow, mem_map_equiv, Fin.revPerm_symm]

private theorem reverse_density {m k : ℕ} (P : Window.Row m → Prop) [DecidablePred P] :
    Window.density (Window.slice m k) (fun X => P (reverseRow X)) =
      Window.density (Window.slice m k) P := by
  classical
  unfold Window.density
  congr 1
  let e : Equiv.Perm (Window.Row m) :=
    ⟨reverseRow, reverseRow, reverse_row_involutive, reverse_row_involutive⟩
  apply Nat.cast_injective.eq_iff.mpr
  apply Finset.card_equiv e
  intro X
  change X ∈ (Window.slice m k).filter (fun Z => P (reverseRow Z)) ↔
    reverseRow X ∈ (Window.slice m k).filter P
  have hx : X ∈ Window.slice m k ↔ reverseRow X ∈ Window.slice m k := by
    simp only [Window.slice, mem_powersetCard, subset_univ, true_and, reverseRow, card_map]
  exact ⟨fun h => mem_filter.mpr ⟨hx.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨hx.mpr (mem_filter.mp h).1, (mem_filter.mp h).2⟩⟩

private theorem reverse_prefix {m y : ℕ} (X : Window.Row m) (hy : y ≤ m) :
    Window.prefixCount y (reverseRow X) + Window.prefixCount (m - y) X = X.card := by
  have hf (X' : Window.Row m) (z : ℕ) :
      Window.prefixCount z X' = (X'.filter (fun a => a.val < z)).card := by
    unfold Window.prefixCount Window.initialSegment
    congr 1
    ext a
    simp
  rw [hf, hf]
  unfold reverseRow
  rw [filter_map, card_map]
  have hpred : (X.filter (fun a => ((Fin.revPerm a : Fin m) : ℕ) < y)) =
      X.filter (fun a => ¬a.val < m - y) := by
    ext a
    simp only [mem_filter, Fin.revPerm_apply, Fin.val_rev]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;> have := a.isLt <;> omega
  change (X.filter (fun a => ((Fin.revPerm a : Fin m) : ℕ) < y)).card + _ = _
  rw [hpred, add_comm, card_filter_add_card_filter_not]

private theorem reverse_centered {m k y : ℕ} (hm : 0 < m) {X : Window.Row m}
    (hy : y ≤ m) (hX : X ∈ Window.slice m k) :
    Window.centeredCount k (m - y) (reverseRow X) = -Window.centeredCount k y X := by
  have hk := (mem_powersetCard.mp hX).2
  have he := reverse_prefix X (show m - y ≤ m by omega)
  rw [show m - (m - y) = y by omega, hk] at he
  have he' : (Window.prefixCount (m - y) (reverseRow X) : ℝ) + Window.prefixCount y X = k :=
    by exact_mod_cast he
  unfold Window.centeredCount
  rw [Nat.cast_sub hy]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  nlinarith

/-- Both partial-count inequalities in §2.3, with the paper's constants. -/
theorem partial_counts : Window.Stmt_2_3 := by
  classical
  intro m k r hk hr hp
  constructor
  · intro ζ A hζ hζ1 hA
    by_cases hA0 : A = 0
    · subst A
      apply (density_one hk _).trans
      norm_num
    have hA' : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    by_cases hm : m = 0
    · subst m
      have he : ∀ X : Window.Row 0, ¬∃ y : Fin 1,
          A + ζ * min y.val (0 - y.val) / r ≤ |Window.centeredCount k y.val X| := by
        intro X h
        obtain ⟨y,hy⟩ := h
        have hy0 : y = 0 := Subsingleton.elim _ _
        have hXe : X = ∅ := eq_empty_of_forall_notMem fun a => Fin.elim0 a
        exact hA'.not_ge (by
          simpa [hXe, hy0, Window.centeredCount, Window.prefixCount, Window.initialSegment] using hy)
      simp only [Window.density, filter_false_of_mem (fun X _ => he X), card_empty, Nat.cast_zero, zero_div]
      positivity
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    let L := m / 2
    let P (X : Window.Row m) := ∃ y ≤ L, A + ζ * y / r ≤ |Window.centeredCount k y X|
    let Q (X : Window.Row m) := P (reverseRow X)
    have hP := forward_abs hm' hr hk (show 2 * L ≤ m by omega) hp hA hζ hζ1
    have hQ : Window.density (Window.slice m k) Q ≤ 2 * Real.exp (-(ζ * A / 108)) := by
      exact (reverse_density (m := m) (k := k) P).le.trans hP
    apply (density_mono (Q := fun X => P X ∨ Q X) ?_).trans
    · exact (density_union P Q).trans (by
        have hExp : -(1 / 108 : ℝ) * ζ * A = -(ζ * A / 108) := by ring
        rw [hExp]
        linarith)
    · intro X hX h
      obtain ⟨y,hy⟩ := h
      have hyM : y.val ≤ m := by have := y.isLt; omega
      by_cases hyL : y.val ≤ L
      · left
        exact ⟨y.val,hyL,by rwa [min_eq_left (by omega : y.val ≤ m - y.val)] at hy⟩
      · right
        refine ⟨m - y.val, by omega, ?_⟩
        rw [reverse_centered hm' hyM hX, abs_neg]
        rwa [min_eq_right (by omega : m - y.val ≤ y.val)] at hy
  · intro Y A hY hA
    by_cases hA0 : A = 0
    · subst A
      apply (density_one hk _).trans
      norm_num
    by_cases hY0 : Y = 0
    · subst Y
      apply (density_one hk _).trans
      norm_num
    have hY' : 0 < Y := Nat.pos_of_ne_zero hY0
    have hm : 0 < m := by omega
    have hA' : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let ζ := min 1 (A * r / (2 * Y))
    have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
    have hB (y : ℕ) (hy : y ≤ Y) : A / 2 + ζ * y / r ≤ A := by
      have hζ' : ζ ≤ A * r / (2 * Y) := min_le_right _ _
      have h₁ : ζ * y / r ≤ (A * r / (2 * Y)) * Y / r := by
        apply div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hζ' (by exact_mod_cast hy) (by positivity) (by positivity)
      have h₂ : A * r / (2 * Y) * Y / r = A / 2 := by field_simp
      linarith
    have h := forward_abs hm hr hk hY hp (A := A / 2) (by positivity) hζ (min_le_left _ _)
    refine (density_mono (Q := fun X => ∃ y ≤ Y, A / 2 + ζ * y / r ≤
      |Window.centeredCount k y X|) (fun X _ hX => ?_)).trans ?_
    · obtain ⟨y,hy⟩ := hX
      have hyY : y.val ≤ Y := by have := y.isLt; omega
      exact ⟨y.val,hyY,(hB _ hyY).trans hy⟩
    · apply h.trans_eq
      congr 2
      change -(ζ * (A / 2) / 108) = -(1 / 216 : ℝ) * A * ζ
      ring

end WindowSlices
