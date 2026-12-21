module

public import DebSokal.Reversed.Linear.Check

/-!
# A one-factor bound for the exceptional states

Keep just two terms of the determinant lift, shifting all columns or only the first three.
Together the reserved point determinants dominate the required point determinant
multiplied by `1 + a`.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.MarkTen

lemma lift_bound {B : Quad} (h : Good B) {a : ℝ} (ha : 0 ≤ a)
    {i j k l : ℤ} (x : i < j) (y : j < k) (z : k < l) :
    a * B (i-1) (j-1) (k-1) l + B (i-1) (j-1) (k-1) (l-1) ≤ lift a B i j k l := by
  unfold lift c0 c1 c2 c3
  apply le_add_of_nonneg_of_le
  · repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h <;> omega
  apply le_add_of_nonneg_of_le
  · repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h <;> omega
  apply le_add_of_nonneg_of_le
  · repeat' first | apply add_nonneg | apply mul_nonneg ha | apply h <;> omega
  exact le_rfl

lemma lift_pair {B C D : Quad} (h : Good B) (g : Good C) {a : ℝ} (ha : 0 ≤ a)
    (p : ∀ i j k l, B (i-1) (j-1) (k-1) (l-1) = D i j k l)
    {i j k l : ℤ} (q : D i j k l ≤ C (i-1) (j-1) (k-1) l)
    (x : i < j) (y : j < k) (z : k < l) :
    (1+a) * D i j k l ≤ lift a B i j k l + lift a C i j k l := by
  rw [add_mul,one_mul]
  apply add_le_add
  · apply le_trans _ (lift_bound h ha x y z)
    rw [p]
    exact le_add_of_nonneg_left (mul_nonneg ha (h _ _ _ _ (by omega) (by omega) (by omega)))
  apply le_trans _ (lift_bound g ha x y z)
  exact (mul_le_mul_of_nonneg_left q ha).trans <| le_add_of_nonneg_right (g _ _ _ _ (by omega) (by omega) (by omega))

lemma pay_point {a : ℝ} (ha : 0 ≤ a) :
    Positive (lift a (eval (frame []) [((0,4,8,12),2),((0,4,8,16),2)]) -
      (1+a) • eval (frame []) [((4,8,12,16),2)]) := by
  have s : Span (lift a (eval (frame []) [((0,4,8,12),2),((0,4,8,16),2)]) -
      (1+a) • eval (frame []) [((4,8,12,16),2)]) := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ]
    exact .add ((span_eval _ _).lifted a) (.mul _ (.mul _ (span_eval _ _)))
  refine ⟨s,ordered s.alt ?_⟩
  intro i j k l x y z
  have e (u : ℤ) : point 0 (u-1) = point 1 u := by unfold point;split_ifs <;> first | rfl | omega
  have f (u : ℤ) : point 1 (u-1) = point 2 u := by unfold point;split_ifs <;> first | rfl | omega
  have g (u : ℤ) : point 2 (u-1) = point 3 u := by unfold point;split_ifs <;> first | rfl | omega
  have r (u : ℤ) : point 3 (u-1) = point 4 u := by unfold point;split_ifs <;> first | rfl | omega
  have b : Good (det (point 0) (point 1) (point 2) (point 3)) := point4 (by decide) (by decide) (by decide)
  have c : Good (det (point 0) (point 1) (point 2) (point 4)) := point4 (by decide) (by decide) (by decide)
  have q : det (point 1) (point 2) (point 3) (point 4) i j k l ≤
      det (point 0) (point 1) (point 2) (point 4) (i-1) (j-1) (k-1) l := by
    have v := c (i-1) (j-1) (k-1) l (by omega) (by omega) (by omega)
    by_cases u : 1 ≤ i ∧ l ≤ 4
    · rw [show i=1 by omega, show j=2 by omega, show k=3 by omega, show l=4 by omega]
      norm_num [det,Three.det,point]
    have z0 : det (point 1) (point 2) (point 3) (point 4) i j k l = 0 := by
      rcases (show i < 1 ∨ 4 < l by omega) with u|u
      · simp [det,Three.det,point,show i ≠ 1 by omega,show i ≠ 2 by omega,
          show i ≠ 3 by omega,show i ≠ 4 by omega]
      simp [det,Three.det,point,show l ≠ 1 by omega,show l ≠ 2 by omega,
        show l ≠ 3 by omega,show l ≠ 4 by omega]
    rw [z0]
    exact v
  have p := lift_pair (D:=det (point 1) (point 2) (point 3) (point 4)) b c ha
    (by intros; simp only [det,Three.det,e,f,g,r])
    q x y z
  norm_num [eval,wedge,frame_empty (by decide : 0%4 = 0),frame_empty (by decide : 4%4 = 0),
    frame_empty (by decide : 8%4 = 0),frame_empty (by decide : 12%4 = 0),
    frame_empty (by decide : 16%4 = 0),lift_add,lift_mul]
  linarith only [p]

end DebSokal.Four.MarkTen
