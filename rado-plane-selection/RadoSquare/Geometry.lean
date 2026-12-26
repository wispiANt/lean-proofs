module
public import RadoSquare.Base
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric

@[expose] def Earn (E : Set Pt) (a : ℝ) : Prop :=
  ∃ T : Set Pt, T ⊆ E ∧ MeasurableSet T ∧ volume T ≠ ⊤ ∧ a ≤ volume.real T

theorem Earn.mono {E F : Set Pt} {a b : ℝ} (h : Earn E a) (hs : E ⊆ F) (ha : b ≤ a) :
    Earn F b := by
  obtain ⟨T,t,m,f,l⟩ := h
  exact ⟨T,t.trans hs,m,f,ha.trans l⟩

theorem Earn.add {E F G : Set Pt} {a b : ℝ} (h : Earn E a) (k : Earn F b)
    (he : E ⊆ G) (hf : F ⊆ G) (hd : ∀ z ∈ E, z ∈ F → False) : Earn G (a+b) := by
  obtain ⟨T,t,m,f,l⟩ := h
  obtain ⟨U,u,n,g,r⟩ := k
  have d : Disjoint T U := Set.disjoint_left.mpr fun {z} x y => hd z (t x) (u y)
  refine ⟨T ∪ U,Set.union_subset (t.trans he) (u.trans hf),m.union n,?_,?_⟩
  · exact (measure_union_le T U).trans_lt (ENNReal.add_lt_top.mpr ⟨f.lt_top,g.lt_top⟩) |>.ne
  rw [measureReal_union d n f g]
  exact add_le_add l r

theorem area (c : Pt) {r : ℝ} (h : 0 ≤ r) :
    volume.real (closedBall c r) = 4*r^2 := by
  have e : closedBall c r = Set.Icc (c.1-r) (c.1+r) ×ˢ Set.Icc (c.2-r) (c.2+r) := by
    ext z
    simp only [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le,
      Set.mem_prod, Set.mem_Icc]
    constructor <;> rintro ⟨⟨a,b⟩,c',d⟩ <;> constructor <;> constructor <;> linarith
  rw [e,measureReal_def]
  change ((volume.prod (volume : Measure ℝ)) _).toReal = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
  ring

structure Frame where
  x : Pt → ℝ
  y : Pt → ℝ
  zero : x 0 = 0 ∧ y 0 = 0
  metric : ∀ z w, dist z w = max |x z - x w| |y z - y w|
  box : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
    Earn {z | a < x z ∧ x z < b ∧ c < y z ∧ y z < d} ((b-a)*(d-c))

@[expose] def std : Frame where
  x := Prod.fst
  y := Prod.snd
  zero := ⟨rfl,rfl⟩
  metric z w := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  box a b c d h k := by
    let T := Set.Ioo a b ×ˢ Set.Ioo c d
    have e : volume T = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
      change (volume.prod (volume : Measure ℝ)) (_ ×ˢ _) = _
      rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    refine ⟨T,fun z hz => ⟨hz.1.1,hz.1.2,hz.2⟩,measurableSet_Ioo.prod measurableSet_Ioo,
      by rw [e]; finiteness,?_⟩
    rw [measureReal_def,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr h),
      ENNReal.toReal_ofReal (sub_nonneg.mpr k)]

@[expose] def Frame.flip (F : Frame) : Frame where
  x := F.y
  y := F.x
  zero := F.zero.symm
  metric z w := by rw [F.metric,max_comm]
  box a b c d h k := (F.box c d a b k h).mono
    (fun z hz => ⟨hz.2.2.1,hz.2.2.2,hz.1,hz.2.1⟩) (mul_comm _ _).le

@[expose] def Frame.turn (F : Frame) : Frame where
  x := F.y
  y := fun z => -F.x z
  zero := ⟨F.zero.2,by simp [F.zero.1]⟩
  metric z w := by rw [F.metric,neg_sub_neg,abs_sub_comm (F.x w),max_comm]
  box a b c d h k := by
    apply (F.box (-d) (-c) a b (neg_le_neg k) h).mono
    · exact fun z hz => ⟨hz.2.2.1,hz.2.2.2,by linarith [hz.2.1],by linarith [hz.1]⟩
    · exact le_of_eq (by ring)

theorem Frame.bounds (F : Frame) {z w : Pt} {r : ℝ} (hz : z ∈ closedBall w r) :
    (-r ≤ F.x z - F.x w ∧ F.x z - F.x w ≤ r) ∧
    (-r ≤ F.y z - F.y w ∧ F.y z - F.y w ≤ r) := by
  rwa [mem_closedBall,F.metric,max_le_iff,abs_le,abs_le] at hz

theorem Frame.origin (F : Frame) {z : Pt} {r : ℝ} :
    z ∈ closedBall (0 : Pt) r ↔ (-r ≤ F.x z ∧ F.x z ≤ r) ∧ (-r ≤ F.y z ∧ F.y z ≤ r) := by
  rw [mem_closedBall,F.metric,F.zero.1,F.zero.2,sub_zero,sub_zero,max_le_iff,abs_le,abs_le]

end SquareSelection
