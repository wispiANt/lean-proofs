module

public import PachTardos.Ranks
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I T C : Finset α} {x y : α} {k : ℕ}
  {w : α → ℝ} {B : ℝ}

omit [DecidableEq α] in
lemma wt_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hT : T ⊆ I) : 0 < wt w T :=
  prod_pos fun i h => lt_of_lt_of_le zero_lt_one (hw i (hT h))

omit [DecidableEq α] in
lemma total_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k ≤ I.card) : 0 < total w I k := by
  apply sum_pos
  · exact fun T h => wt_pos hw (mem_powersetCard.mp h).1
  · obtain ⟨E,hE,e⟩ := exists_subset_card_eq hk
    exact ⟨E, mem_powersetCard.mpr ⟨hE,e⟩⟩

def flipSet (x y : α) (T : Finset α) := T.map (Equiv.swap x y).toEmbedding

lemma mem_flip (z : α) : z ∈ flipSet x y T ↔ Equiv.swap x y z ∈ T := by
  simp [flipSet, mem_map_equiv]

lemma flip_twice (x y : α) (T : Finset α) : flipSet x y (flipSet x y T) = T := by
  ext z
  simp [mem_flip]

lemma flip_same (h : x ∈ T ↔ y ∈ T) : flipSet x y T = T := by
  ext z
  rw [mem_flip]
  by_cases h₁ : z = x
  · simpa [h₁] using h.symm
  by_cases h₂ : z = y
  · simpa [h₂] using h
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma flip_change (hx : x ∈ T) (hy : y ∉ T) :
    flipSet x y T = insert y (T.erase x) := by
  have h : flipSet x y (T.erase x) = T.erase x :=
    flip_same (by simp [hy])
  calc
    _ = flipSet x y (insert x (T.erase x)) := by rw [insert_erase hx]
    _ = _ := by simp only [flipSet, map_insert, Equiv.coe_toEmbedding,
                            Equiv.swap_apply_left]; rw [← flipSet, h]

lemma wt_flip_aux (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hT : T ⊆ I) (hx : x ∈ T) (hy : y ∉ T) (hyi : y ∈ I) :
    wt w T ≤ B * wt w (flipSet x y T) := by
  have h := wt_pos hw ((erase_subset x T).trans hT)
  have hb' := hb x (hT hx)
  have hn : 0 ≤ B := le_trans (by norm_num) ((hw x (hT hx)).trans hb')
  rw [flip_change hx hy]
  unfold wt
  rw [prod_insert (by simp [hy] : y ∉ T.erase x), ← mul_assoc]
  calc
    _ = w x * ∏ i ∈ T.erase x, w i := (mul_prod_erase T w hx).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hb'.trans (le_mul_of_one_le_right hn (hw y hyi))) h.le

lemma wt_flip (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hT : T ⊆ I) (hx : x ∈ I) (hy : y ∈ I) :
    wt w T ≤ B * wt w (flipSet x y T) := by
  by_cases h : x ∈ T ↔ y ∈ T
  · rw [flip_same h]
    exact le_mul_of_one_le_left (wt_pos hw hT).le ((hw x hx).trans (hb x hx))
  by_cases h' : x ∈ T
  · exact wt_flip_aux hw hb hT h' (fun hy' => h ⟨fun _ => hy', fun _ => h'⟩) hy
  · have h'' : y ∈ T := by by_contra hn; exact h (iff_of_false h' hn)
    have he : flipSet x y T = flipSet y x T := by unfold flipSet; rw [Equiv.swap_comm x y]
    rw [he]
    exact wt_flip_aux hw hb hT h'' h' hx

/-- D gives the available labels for each independent auxiliary sample. -/
def pick (w : α → ℝ) (I : Finset α) (k : ℕ) (D : Finset α → Finset α) (x : α) :=
  (∑ T ∈ I.powersetCard k, if x ∈ D T then wt w T / (D T).card else 0) / total w I k

lemma flip_rank (hx : x ∈ I) (hy : y ∈ I) :
    ∀ T ∈ I.powersetCard k, flipSet x y T ∈ I.powersetCard k := by
  intro T h
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
  have he := flip_same (iff_of_true hx hy)
  exact mem_powersetCard.mpr ⟨(map_subset_map.mpr hs : flipSet x y T ⊆ flipSet x y I).trans
    he.subset, by simpa [flipSet] using hc⟩

theorem pick_le (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hk : k ≤ I.card) (hx : x ∈ I) (hy : y ∈ I) (D : Finset α → Finset α)
    (hd : ∀ T, D (flipSet x y T) = flipSet x y (D T)) :
    pick w I k D x ≤ B * pick w I k D y := by
  let f := fun T : Finset α => if y ∈ D T then wt w T / ((D T).card : ℝ) else 0
  have he : ∑ T ∈ I.powersetCard k, f (flipSet x y T) = ∑ T ∈ I.powersetCard k, f T :=
    sum_nbij' (flipSet x y) (flipSet x y) (flip_rank hx hy) (flip_rank hx hy)
      (fun T _ => flip_twice x y T) (fun T _ => flip_twice x y T) (fun _ _ => rfl)
  unfold pick
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (total_pos hw hk).le
  rw [← he, mul_sum]
  refine sum_le_sum fun T hT => ?_
  dsimp only [f]
  simp only [hd, mem_flip, Equiv.swap_apply_right]
  have hc : (flipSet x y (D T)).card = (D T).card := card_map _
  rw [hc]
  split
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (wt_flip hw hb (mem_powersetCard.mp hT).1 hx hy)
      (Nat.cast_nonneg _)
  · simp

theorem pick_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k ≤ I.card)
    (D : Finset α → Finset α) (hT : T ∈ I.powersetCard k) (hx : x ∈ D T) :
    0 < pick w I k D x := by
  apply div_pos _ (total_pos hw hk)
  apply sum_pos' _ ⟨T,hT,?_⟩
  · intro S hS
    split
    · exact div_nonneg (wt_pos hw (mem_powersetCard.mp hS).1).le (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [if_pos hx]
    exact div_pos (wt_pos hw (mem_powersetCard.mp hT).1)
      (by exact_mod_cast card_pos.mpr ⟨x,hx⟩)

def down (w : α → ℝ) (I : Finset α) (k : ℕ) (E : Finset α) :=
  pick w I k (fun T => E \ T)
def up (w : α → ℝ) (I : Finset α) (k : ℕ) (T : Finset α) :=
  pick w I (k+1) (fun E => E \ T)

lemma down_le (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hC : C ∈ I.powersetCard (k+1)) (hx : x ∈ C) (hy : y ∈ C) :
    down w I k C x ≤ B * down w I k C y := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
  have := card_le_card hs
  refine pick_le hw hb (by omega) (hs hx) (hs hy) _ ?_
  intro T
  change C \ flipSet x y T = flipSet x y (C \ T)
  have he := flip_same (iff_of_true hx hy)
  unfold flipSet at *
  rw [map_sdiff, he]

lemma up_le (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hC : C ∈ I.powersetCard k) (hx : x ∈ I \ C) (hy : y ∈ I \ C) :
    up w I k C x ≤ B * up w I k C y := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
  obtain ⟨hxi,hxc⟩ := mem_sdiff.mp hx
  obtain ⟨hyi,hyc⟩ := mem_sdiff.mp hy
  have := card_lt_card (show C ⊂ I from ⟨hs, fun h => hxc (h hxi)⟩)
  refine pick_le hw hb (by omega) hxi hyi _ ?_
  intro T
  change flipSet x y T \ C = flipSet x y (T \ C)
  have he := flip_same (iff_of_false hxc hyc)
  unfold flipSet at *
  rw [map_sdiff, he]

lemma down_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hC : C ∈ I.powersetCard (k+1))
    (hx : x ∈ C) : 0 < down w I k C x := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
  have := card_le_card hs
  exact pick_pos hw (by omega) _ (T := C.erase x)
    (mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs, by rw [card_erase_of_mem hx,hc]; rfl⟩)
    (mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩)

lemma up_pos (hw : ∀ i ∈ I, 1 ≤ w i) (hC : C ∈ I.powersetCard k)
    (hx : x ∈ I \ C) : 0 < up w I k C x := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
  obtain ⟨hxi,hxc⟩ := mem_sdiff.mp hx
  have := card_lt_card (show C ⊂ I from ⟨hs, fun h => hxc (h hxi)⟩)
  exact pick_pos hw (by omega) _ (T := insert x C)
    (mem_powersetCard.mpr ⟨insert_subset hxi hs, by rw [card_insert_of_notMem hxc,hc]⟩)
    (mem_sdiff.mpr ⟨mem_insert_self _ _,hxc⟩)
end PT.Rank
