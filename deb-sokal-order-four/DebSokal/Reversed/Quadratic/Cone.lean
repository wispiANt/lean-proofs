module

public import DebSokal.Reversed.Interpolation

/-!
# A cone stable under partial advances

Generate a cone from nonnegative families, square corrections and their cross terms.
Deleting the scalar term `a^4` times the original family from an advance preserves this
cone. The remaining terms will control a distinguished cubic contribution.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.Charge
set_option maxHeartbeats 2500000

lemma sub_span {X Y : Quad} (hx : Span X) (hy : Span Y) : Span (X-Y) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y]
  exact .add hx (.mul _ hy)

lemma lift_diff {B : Quad} (h : Positive B) {a : ℝ} (ha : 0 ≤ a) :
    Positive (lift a B - a^4 • B) := by
  have v := sub_span (h.span.lifted a) (.mul (a^4) h.span)
  refine ⟨v,ordered v.alt ?_⟩
  intro i j k l x y z
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lift,c0,c1,c2,c3]
  rw [sub_nonneg,show a^4*B i j k l = a*(a*(a*(a*B i j k l))) by ring]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ ha) ?_
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ ha) ?_
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ ha) ?_
      · exact le_add_of_nonneg_right (h.good _ _ _ _ (by omega) (by omega) (by omega))
      · repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h.good <;> omega
    · repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h.good <;> omega
  · repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h.good <;> omega

def cut (a : ℝ) (H : Family) := adv a H - a^4 • H

lemma cut_pos {H : Family} (h : Pos H) {a : ℝ} (ha : 0 ≤ a) : Pos (cut a H) := by
  intro i j k l
  simp only [cut,adv,Pi.sub_apply,Pi.smul_apply,add_sub_right_comm]
  exact (lift_diff (h i j k l) ha).add (((((h (i+1) j k l).add
    ((h i (j+1) k l).mul ha)).add ((h i j (k+1) l).mul (sq_nonneg a))).add
    ((h i j k (l+1)).mul (pow_nonneg ha 3))).mul (by positivity : 0 ≤ 1+a))

lemma cut_Q (a : ℝ) (H : Family) :
    cut a (Q H) = Q (cut a H) + (1+a) • J a H := by
  unfold cut
  rw [adv_Q,add_sub_right_comm]
  congr 1
  funext i j k l p q r s
  simp only [Q,m1,m2,m3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma cut_J (a b : ℝ) (H : Family) :
    cut a (J b H) = J b (cut a H) + ((1+a)*a*b*(a-b)^2) • H := by
  unfold cut
  rw [adv_J,add_sub_right_comm]
  congr 1
  funext i j k l p q r s
  simp only [J,m1,m2,m3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The three kinds of terms created when the square correction is moved
past a root step. -/
inductive Cone : Family → Prop
  | basic {H} : Pos H → Cone H
  | square {H} : Pos H → Cone (Q H)
  | cross {H} {b : ℝ} : 0 < b → Pos H → Cone (J b H)
  | add {H K} : Cone H → Cone K → Cone (H+K)
  | mul {H} {a : ℝ} : 0 ≤ a → Cone H → Cone (a • H)

lemma Cone.iter_pos {H} (h : Cone H) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive (iter l H 0 0 0 0) := by
  induction h with
  | basic e => exact e.iterating l hl 0 0 0 0
  | square e => exact square_sum e l hl
  | cross b e => exact pair_square e b l hl
  | add _ _ ih ig => rw [iter_add]; exact ih.add ig
  | mul e _ ih => rw [iter_mul]; exact ih.mul e

lemma Cone.cut_mem {H} (h : Cone H) {a : ℝ} (ha : 0 < a) : Cone (cut a H) := by
  induction h with
  | basic e => exact .basic (cut_pos e ha.le)
  | square e =>
    rw [cut_Q]
    exact .add (.square (cut_pos e ha.le)) (.mul (by positivity) (.cross ha e))
  | cross hb e =>
    rw [cut_J]
    exact .add (.cross hb (cut_pos e ha.le)) (.mul (by positivity) (.basic e))
  | add _ _ ih ig =>
    simp only [cut,adv_add,smul_add,add_sub_add_comm] at *
    exact .add ih ig
  | @mul H b e _ ih =>
    rw [cut,adv_mul,smul_comm (a^4) b,← smul_sub]
    exact .mul e ih

lemma Cone.adv_mem {H} (h : Cone H) {a : ℝ} (ha : 0 < a) : Cone (adv a H) := by
  have e : adv a H = cut a H + a^4 • H := (sub_add_cancel _ _).symm
  rw [e]; exact .add (h.cut_mem ha) (.mul (by positivity) h)

end DebSokal.Four.Charge
