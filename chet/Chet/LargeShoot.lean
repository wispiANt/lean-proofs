module

public import Chet.LargeBox
public import Chet.LargePath
public import Chet.LargeSign

@[expose] public section

noncomputable section
namespace Chet.Large
variable {m : ℕ} {h t : ℝ} {L : ℕ → ℝ} {X : ℕ → Triple}

theorem denom_pos (b : Box m h L) (i : ℕ) (hi : i+1 < m) : 0 < denom h i := by
  have a := mul_lt_mul_of_pos_right (show ((i+1:ℕ):ℝ) < m by exact_mod_cast hi) b.pos
  rw [Nat.cast_add_one,b.scale] at a
  unfold denom
  linarith

theorem Flow.inside (s : Flow m h L t X) (b : Box m h L)
    (ht : t ∈ Set.Icc 0 (21/20*L 1)) :
    InBox L (fun i => (X i).1) (m-1) := by
  rintro (_|j) hj hjm
  · omega
  change 0 ≤ (X (j+1)).1 ∧ (X (j+1)).1 ≤ _
  by_cases e : j = 0
  · subst j
    rw [s.one]
    exact ht
  rw [s.next j (by omega)]
  have p := strict b (j+1) hj (by omega)
  exact ⟨le_min (by positivity) (le_max_left _ _),min_le_left _ _⟩

/-- Once a coordinate hits either face, the final residual has a strict sign. -/
theorem propagate (s : Flow m h L t X) (b : Box m h L) (hm : 128 ≤ m)
    (ht : t ∈ Set.Icc 0 (21/20*L 1)) (i : ℕ) (hi : 0 < i) (him : i ≤ m-1) :
    ((X i).1 = 0 → num (param m h t) h (m-1) (X (m-1)) < 0) ∧
    ((X i).1 = 21/20*L i → 0 < num (param m h t) h (m-1) (X (m-1))) := by
  have a := a_bound b hm t ht.1 ht.2
  change 1 < param m h t ∧ param m h t ≤ 21/20 at a
  have ap : 0 < param m h t := by linarith
  have face (j : ℕ) (hj : 0 < j) (hjm : j < m) :
      ((X j).1 = 0 → num (param m h t) h j (X j) < 0) ∧
      ((X j).1 = 21/20*L j →
        denom h j*(21/20*L (j+1)) < num (param m h t) h j (X j)) := by
    have box : InBox L (fun k => (X k).1) j :=
      fun k hk hkj => s.inside b ht k hk (by omega)
    constructor
    · intro e
      have neg := (negative b hm j hj hjm.le box (s.log j) (s.root j)).1
      unfold num
      rw [e,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg ap neg
    · exact upper_face b hm j hj hjm box (s.log j) (s.root j) a.1 a.2
  induction him using Nat.decreasingInduction with
  | self =>
    obtain ⟨p,q⟩ := face _ hi (by omega)
    rw [show m-1+1=m by omega,b.last,mul_zero,mul_zero] at q
    exact ⟨p,q⟩
  | of_succ i him ih =>
    obtain ⟨p,q⟩ := face i hi (by omega)
    obtain ⟨low,high⟩ := ih (by omega)
    have d := denom_pos b i (by omega)
    have z : 0 ≤ 21/20*L (i+1) := mul_nonneg (by norm_num) (strict b _ (by omega) (by omega)).le
    constructor
    · intro e
      apply low
      rw [s.next i hi,clamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (p e).le d.le),
        min_eq_right z]
    · intro e
      apply high
      rw [s.next i hi,clamp]
      apply min_eq_left
      apply le_max_of_le_right
      apply (le_div_iff₀ d).mpr
      rw [mul_comm]
      exact (q e).le

theorem unclamp (s : Flow m h L t X) (b : Box m h L) (hm : 128 ≤ m)
    (ht : t ∈ Set.Icc 0 (21/20*L 1))
    (hz : num (param m h t) h (m-1) (X (m-1)) = 0)
    (i : ℕ) (hi : 0 < i) (him : i < m) :
    num (param m h t) h i (X i) = denom h i * (X (i+1)).1 := by
  by_cases e : i = m-1
  · subst i
    rw [hz]
    have d : denom h (m-1) = 0 := by
      unfold denom
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      linarith only [b.scale]
    rw [d,zero_mul]
  have q := propagate s b hm ht (i+1) (by omega) (by omega)
  rw [hz,s.next i hi] at q
  have d := denom_pos b i (by omega)
  rw [s.next i hi]
  generalize num (param m h t) h i (X i) = x at *
  have eq : clamp (21/20*L (i+1)) (x/denom h i) = x/denom h i := by
    unfold clamp at *
    rw [min_eq_right (show max 0 (x/denom h i) ≤ 21/20*L (i+1) from by
      by_contra! ha
      exact lt_irrefl _ (q.2 (min_eq_left ha.le)))] at *
    apply max_eq_right
    by_contra! ha
    exact lt_irrefl _ (q.1 (max_eq_left ha.le))
  rw [eq,mul_comm,div_mul_cancel₀ _ d.ne']

theorem shoot (m : ℕ) (hm : 128 ≤ m) :
    ∃ (h a : ℝ) (U w g : ℕ → ℝ), (m:ℝ)*h=1 ∧ 0<a ∧ U 0=0 ∧ w 0=0 ∧ g 0=1 ∧
    a=1+h*(1+((m:ℝ)-1)*U 1) ∧ LogDeriv U w (m-1) ∧ RootStep h g w (m-1) ∧
    (∀ i : ℕ, 0 < i → i < m → (1-i*h+h)*U i + a*g i = (1-i*h-h)*U (i+1)) ∧
    (∀ i : ℕ, 0 < i → i < m → g i < 0) := by
  obtain ⟨h,L,b⟩ := box_exists m hm
  let d := 21/20*L 1
  have dp : 0 ≤ d := mul_nonneg (by norm_num) (strict b 1 (by omega) (by omega)).le
  have s (t : ℝ) : Flow m h L t (path m h L t) := fun i => path_eq i
  let f (t : ℝ) := num (param m h t) h (m-1) (path m h L t (m-1))
  have cf : Continuous f := continuous_num (m-1) (continuous_path _)
  have low : f 0 < 0 :=
    (propagate (s 0) b hm ⟨le_rfl,dp⟩ 1 (by omega) (by omega)).1 (s 0).one
  have high : 0 < f d :=
    (propagate (s d) b hm ⟨dp,le_rfl⟩ 1 (by omega) (by omega)).2 (s d).one
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc dp cf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f d)
    from ⟨low.le,high.le⟩)
  have flow := s t
  have ap : 0 < param m h t := lt_trans zero_lt_one (a_bound b hm t ht.1 ht.2).1
  refine ⟨h,param m h t,fun i => (path m h L t i).1,fun i => (path m h L t i).2.1,
    fun i => (path m h L t i).2.2,b.scale,ap,?_,?_,?_,?_,flow.log _,flow.root _,
    unclamp flow b hm ht hz,?_⟩
  · simp [flow.zero]
  · simp [flow.zero]
  · simp [flow.zero]
  · simp [flow.one,param]
  intro i hi him
  exact (negative b hm i hi him.le
    (U:=fun j => (path m h L t j).1)
    (fun j hj hji => flow.inside b ht j hj (by omega)) (flow.log i) (flow.root i)).1
