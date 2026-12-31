module
public import AsymmetricCovering.JointLaw
public import AsymmetricCovering.FirstDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) {κ : I} {z : Space I K}

omit [Fintype K] in
theorem marks_sep (hκ : κ ≠ 0) {v w : K} (hne : v ≠ w) :
    Disjoint (T.pointMarks κ z v) (T.pointMarks κ z w) := by
  apply disjoint_left.mpr
  intro b h g
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨d,_,he⟩ := mem_image.mp g
  exact hne ((mark_height T.frame (T.mate_ne hκ a) z v).symm.trans
    ((congrArg second he.symm).trans (mark_height T.frame (T.mate_ne hκ d) z w)))

variable (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1) (c : I → U)
    (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ b u, 0 ≤ t b u)
    (q β : ℝ) (hq : ∀ b, p b true = q)
    (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β)

include hp ht in
omit [Field I] [Field K] in
theorem weights_sum : ∑ y, weights p t y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weights,← mul_sum]
  rw [← sum_mul]
  have h1 : ∑ x, mass p x = 1 := (Cells.total p).trans (by simp only [hp,prod_const_one])
  have h2 : ∑ x, mass t x = 1 := (Cells.total t).trans (by simp [ht])
  exact (congrArg₂ (· * ·) h1 h2).trans (one_mul _)

def rate (r : ℕ) (q β : ℝ) := q^(r/2) * β^r

include hp ht hn hn' hq hb in
theorem shift_variance (hκ : κ ≠ 0) (S : Finset K) (hs : ∀ w ∈ S, regular T.frame z w)
    (hu : rate (Fintype.card (Dir F I)) q β ∈ Set.Icc (0:ℝ) 1) :
    ∑ y, weights p t y * ((∑ w ∈ S, T.allowed κ z c y w) -
      S.card * rate (Fintype.card (Dir F I)) q β)^2 ≤
      S.card * ((Fintype.card (Dir F I):ℝ)^2) := by
  let r := Fintype.card (Dir F I)
  let X := fun y w => T.allowed κ z c y w - rate r q β
  have hw : ∀ y, 0 ≤ weights p t y := fun _ =>
    mul_nonneg (prod_nonneg fun b _ => hn b _) (prod_nonneg fun b _ => hn' b _)
  have ht' := weights_sum p hp t ht
  have hm (w : K) (h : w ∈ S) :
      ∑ y, weights p t y * T.allowed κ z c y w = rate r q β := by
    rw [T.split_mean]
    exact congrArg₂ (· * ·) (T.mark_law hκ (hs w h) p hp q hq)
      (T.table_law hκ (hs w h) t ht β hb c)
  have hx (y w) (_ : w ∈ S) : |X y w| ≤ 1 := by
    unfold X allowed
    change rate r q β ∈ Set.Icc (0:ℝ) 1 at hu
    rw [abs_le]
    split <;> constructor <;> linarith [hu.1,hu.2]
  let D := T.pointBlocks κ z
  let bad := fun v => S.filter fun w => ¬ Disjoint (D v) (D w)
  have hh (v) (hv : v ∈ S) : ((bad v).card : ℝ) ≤ (r:ℝ)^2 := by
    rw [sq]
    exact_mod_cast test_overlap S D r r (fun _ _ => card_image_le.trans card_univ.le)
      (T.point_blocks_bound hκ z S) v hv
  have h := overlap_variance _ hw ht'.le S X hx bad _ hh (by
    intro v hv w hw' he
    have hd : Disjoint (D v) (D w) := by
      by_contra hg
      exact he (mem_filter.mpr ⟨hw',hg⟩)
    have ne : v ≠ w := by
      rintro rfl
      exact disjoint_left.mp hd (mem_image_of_mem _ (mem_univ (0,1)))
        (mem_image_of_mem _ (mem_univ (0,1)))
    refine centered_pair (weights p t) (fun y => T.allowed κ z c y v)
      (fun y => T.allowed κ z c y w) (rate r q β) (rate r q β) ?_ ?_ ?_
    · rw [ht',one_mul,hm v hv]
    · rw [ht',one_mul,hm w hw']
    · rw [ht',one_mul,T.pair_mean p hp t ht c v w (T.marks_sep hκ ne) hd,hm v hv,hm w hw'])
  simpa only [X,sum_sub_distrib,sum_const,nsmul_eq_mul] using h

include hp ht hn hn' hq hb in
theorem shift_degree (hκ : κ ≠ 0) (hz : first z ≠ 0) (W : Finset K)
    (hu : rate (Fintype.card (Dir F I)) q β ∈ Set.Icc (0:ℝ) 1)
    (D : ℝ) (he : |(W.card:ℝ) * rate (Fintype.card (Dir F I)) q β - D| ≤ 1) :
    ∑ y, weights p t y * ((∑ w ∈ W, T.allowed κ z c y w) - D)^2 ≤
      2 * (W.card * ((Fintype.card (Dir F I):ℝ)^2) +
        ((Fintype.card (Dir F I):ℝ) + 1)^2) := by
  let S := W.filter (regular T.frame z)
  have hv := T.shift_variance p hp t ht c hn hn' q β hq hb hκ S
    (fun _ h => (mem_filter.mp h).2) hu
  have hw : ∀ y, 0 ≤ weights p t y := fun _ =>
    mul_nonneg (prod_nonneg fun b _ => hn b _) (prod_nonneg fun b _ => hn' b _)
  have hx (y w) : T.allowed κ z c y w ∈ Set.Icc (0:ℝ) 1 := by
    unfold allowed
    split <;> simp
  have hi : (W \ S).card ≤ Fintype.card (Dir F I) := by
    have heq : W \ S = W.filter (fun w => ¬regular T.frame z w) := by
      ext w
      simp [S]; tauto
    rw [heq]
    exact irregular_targets T.frame hz W
  refine (First.restore _ hw (weights_sum p hp t ht).le W S (filter_subset _ _) _ hx _
    hu D _ _ he hv).trans ?_
  gcongr
  exact filter_subset _ _

end
end AsymmetricCovering.Geometry.Tower
