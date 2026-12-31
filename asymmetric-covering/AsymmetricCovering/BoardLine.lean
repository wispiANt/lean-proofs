module
public import AsymmetricCovering.BoardSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ye Lemma 10. Line estimate without conditioning on a null event. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) {κ : I} (z : Space I K) (w : K) (a : Dir F I)
  (c : I → U)
variable (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
    (l : K → Bool → ℝ) (hl : ∀ b, ∑ u, l b u = 1)
    (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ b u, 0 ≤ t b u) (hn'' : ∀ b u, 0 ≤ l b u)
    (q β α : ℝ) (hq : ∀ b, p b true = q)
    (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β)
    (hα : ∀ b, l b true = α)

def lineCost (r : ℕ) := r*r + r*r + 1

include hp ht hl hn hn' hn'' hq hb hα in
theorem line_degree (hκ : κ ≠ 0) (hw : w ≠ height T.frame a z)
    (hd : lineRate (Fintype.card (Dir F I)) q β α ∈ Set.Icc (0:ℝ) 1)
    (D : ℝ) (he : |Fintype.card K * lineRate (Fintype.card (Dir F I)) q β α - D| ≤ 1) :
    ∑ s, linePMF p t l s * ((∑ x, T.lineCheck z w a c κ s x) - D)^2 ≤
      2 * ((Fintype.card K:ℝ) * lineCost (Fintype.card (Dir F I)) +
        ((Fintype.card (Dir F I):ℝ) + 1)^2) := by
  let r := Fintype.card (Dir F I)
  let S := univ.filter fun x => regular T.frame (z + ray T.frame a x) w
  let d := lineRate r q β α
  have hS (x) (h : x ∈ S) : regular T.frame (z + ray T.frame a x) w := (mem_filter.mp h).2
  have hpos (s) : 0 ≤ linePMF p t l s := by
    exact mul_nonneg (prod_nonneg fun b _ => hn'' _ _)
      (mul_nonneg (prod_nonneg fun b _ => hn _ _) (prod_nonneg fun b _ => hn' _ _))
  have hu := line_sum p hp t ht l hl
  have hX (s x) : T.lineCheck z w a c κ s x ∈ Set.Icc (0:ℝ) 1 := by
    unfold lineCheck
    split <;> simp
  let X := fun s x => T.lineCheck z w a c κ s x - d
  have hx (s x) (_ : x ∈ S) : |X s x| ≤ 1 := by
    obtain ⟨b,c⟩ := hX s x
    change d ∈ Set.Icc (0:ℝ) 1 at hd
    unfold X
    rw [abs_le]
    constructor <;> linarith [hd.1,hd.2]
  let M := T.lineMarks κ z w a
  let B := T.lineBlocks κ z w a
  let adj := fun x => insert x ((S.filter fun y => ¬ Disjoint (M x) (M y)) ∪
    (S.filter fun y => ¬ Disjoint (B x) (B y)))
  have hbad (x) (hx : x ∈ S) : ((adj x).card:ℝ) ≤ lineCost r := by
    have hm := test_overlap S M r r (fun _ _ => card_image_le.trans (card_le_univ _))
      (T.line_marks_bound hκ z w a S) x hx
    have hB := test_overlap S B r r (fun _ _ => card_image_le.trans (card_le_univ _))
      (T.line_blocks_bound hκ z w a S) x hx
    exact Nat.cast_le.mpr ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hm hB)) 1))
  have hmean (x) (hx : x ∈ S) := T.line_mean z w a c p hp t ht l hl x hκ (hS x hx) q β α hq hb hα
  have hv := overlap_variance _ hpos hu.le S X hx adj _ hbad (by
    intro x hx y hy hne
    simp only [adj,mem_insert,mem_union,mem_filter,hy,true_and,not_or,not_not] at hne
    refine centered_pair (linePMF p t l) (fun s => T.lineCheck z w a c κ s x)
      (fun s => T.lineCheck z w a c κ s y) d d ?_ ?_ ?_
    · rw [hu,one_mul]; exact hmean x hx
    · rw [hu,one_mul]; exact hmean y hy
    · rw [hu,one_mul,T.line_pair z w a c p hp t ht l hl x y (Ne.symm hne.1) hne.2.1 hne.2.2,
        hmean x hx,hmean y hy])
  simp only [X,sum_sub_distrib,sum_const,nsmul_eq_mul] at hv
  have hi : (univ \ S).card ≤ r := by
    have heq : univ \ S = univ.filter (fun x => ¬regular T.frame (z + ray T.frame a x) w) := by
      ext x
      simp [S]
    rw [heq]
    exact irregular_line T.frame hw univ
  refine (First.restore _ hpos hu.le univ S (subset_univ _) _ hX _ hd D _ 1
    (by rw [card_univ]; exact he) hv).trans ?_
  have hc := card_le_univ S
  gcongr

end
end AsymmetricCovering.Geometry.Tower
