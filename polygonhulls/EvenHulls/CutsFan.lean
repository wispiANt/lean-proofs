module

public import EvenHulls.CutsArea
public import EvenHulls.Cuts

@[expose] public section
noncomputable section
namespace EvenHulls.Fan
open MeasureTheory Measure Set

def turn (a b c : Point) := det (b-a) (c-a)

theorem cyclic (a b c : Point) : turn a b c = turn b c a := by
  simp [turn, det]
  ring

theorem reverse (a b c : Point) : turn a b c = -turn a c b := by
  simp [turn, det]
  ring

@[simp] theorem turn_left (a b : Point) : turn a a b = 0 := by simp [turn, det]
@[simp] theorem turn_mid (a b : Point) : turn a b a = 0 := by simp [turn, det]
@[simp] theorem turn_right (a b : Point) : turn a b b = 0 := by rw [cyclic, turn_left]

theorem support {s : Set Point} {a b x : Point}
    (h : ∀ z ∈ s, 0 ≤ turn a b z) (hx : x ∈ convexHull ℝ s) :
    0 ≤ turn a b x := by
  have hc : Convex ℝ {z | 0 ≤ turn a b z} := by
    intro u hu v hv p q hp hq he
    change 0 ≤ turn a b u at hu
    change 0 ≤ turn a b v at hv
    change 0 ≤ turn a b _
    rw [show turn a b (p • u + q • v) = p * turn a b u + q * turn a b v by
      rw [show q = 1-p by linarith]
      simp [turn, det]
      ring]
    exact add_nonneg (mul_nonneg hp hu) (mul_nonneg hq hv)
  exact convexHull_min (fun z hz => h z hz) hc hx

theorem mem_triangle {a b c x : Point}
    (ht : 0 < turn a b c) (h1 : 0 ≤ turn a b x)
    (h2 : 0 ≤ turn b c x) (h3 : 0 ≤ turn c a x) : x ∈ convexHull ℝ {a,b,c} := by
  have hid : turn a b c - turn c a x - turn a b x = turn b c x := by
    simp [turn, det]
    ring
  rw [triangle_param, image_image]
  refine ⟨((turn c a x + turn a b x) / turn a b c, turn a b x / turn a b c),
    ⟨div_nonneg h1 ht.le, div_le_div_of_nonneg_right (le_add_of_nonneg_left h3) ht.le,
      (div_le_one ht).mpr (by linarith)⟩, ?_⟩
  ext <;> simp only [triangleMap, Matrix.toLin_finTwoProd_apply, Prod.fst_add, Prod.snd_add] <;>
    field_simp <;> simp [turn, det] <;> ring

local instance : IsAddHaarMeasure (volume : Measure Point) := by
  rw [volume_eq_prod]
  infer_instance

theorem line_null {a b c : Point} (ht : 0 < turn a b c) :
    volume {x | turn a b x = 0} = 0 := by
  let f : Point →ₗ[ℝ] ℝ := (b.1-a.1) • LinearMap.snd ℝ ℝ ℝ -
    (b.2-a.2) • LinearMap.fst ℝ ℝ ℝ
  have hf : f.ker ≠ ⊤ := by
    intro h
    exact ht.ne' (LinearMap.congr_fun (LinearMap.ker_eq_top.mp h) (c-a))
  have he : {x | turn a b x = 0} = (fun x => a+x) '' (f.ker : Set Point) := by
    ext x
    constructor
    · intro hx
      exact ⟨x-a, LinearMap.mem_ker.mpr hx, add_sub_cancel _ _⟩
    · rintro ⟨y,hy,rfl⟩
      change det (b-a) (a+y-a) = 0
      rw [add_sub_cancel_left]
      exact LinearMap.mem_ker.mp hy
  rw [he, image_add_left, measure_preimage_add, volume.addHaar_submodule f.ker hf]

def sector (a : Point) (p : ℕ → Point) (i : ℕ) :=
  convexHull ℝ {a,p i,p (i+1)}

structure Ordered (a : Point) (p : ℕ → Point) (n : ℕ) : Prop where
  strict : ∀ i < n, 0 < turn a (p i) (p (i+1))
  radial : ∀ i j, i ≤ j → j ≤ n → 0 ≤ turn a (p i) (p j)
  outer : ∀ i < n, ∀ j ≤ n, 0 ≤ turn (p i) (p (i+1)) (p j)

variable {a : Point} {p : ℕ → Point} {n : ℕ}

theorem separate (radial : ∀ i j, i ≤ j → j ≤ n → 0 ≤ turn a (p i) (p j))
    {i j : ℕ} (hij : i < j) (hj : j < n) (ht : 0 < turn a (p j) (p (j+1))) :
    AEDisjoint volume (sector a p i) (sector a p j) := by
  refine measure_mono_null ?_ (line_null (ht))
  rintro x ⟨hi,hj'⟩
  change turn a (p j) x = 0
  apply le_antisymm
  · rw [cyclic, cyclic, reverse, neg_nonpos, cyclic]
    apply support _ hi
    rintro z (rfl|rfl|hz)
    · simp
    · rw [cyclic]
      exact radial i j hij.le hj.le
    · rw [mem_singleton_iff.mp hz, cyclic]
      exact radial (i+1) j hij hj.le
  · apply support _ hj'
    rintro z (rfl|rfl|hz)
    · simp
    · simp
    · rw [mem_singleton_iff.mp hz]
      exact (ht).le

theorem bracket (f : ℕ → ℝ) (hn : 0 < n) (h0 : 0 ≤ f 0) (he : f n ≤ 0) :
    ∃ i < n, 0 ≤ f i ∧ f (i+1) ≤ 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt 0 (f m) with h|h
    · exact ⟨m, by omega, h, he⟩
    · have hm : m ≠ 0 := by rintro rfl; exact h.not_ge h0
      obtain ⟨i,hi,hf⟩ := ih (by omega) h.le
      exact ⟨i, by omega, hf⟩

theorem triangulation (h : Ordered a p n) (hn : 0 < n) :
    convexHull ℝ (insert a (p '' Iic n)) =
      ⋃ i ∈ Finset.range n, sector a p i := by
  ext x
  simp only [mem_iUnion, Finset.mem_range]
  constructor
  · intro hx
    have h0 : 0 ≤ turn a (p 0) x := by
      apply support _ hx
      rintro z (rfl | ⟨i,hi,rfl⟩)
      · simp
      · exact h.radial 0 i (Nat.zero_le i) hi
    have he : turn a (p n) x ≤ 0 := by
      rw [reverse, neg_nonpos, cyclic, cyclic]
      apply support _ hx
      rintro z (rfl | ⟨i,hi,rfl⟩)
      · simp
      · rw [cyclic]
        exact h.radial i n hi le_rfl
    obtain ⟨i,hi,h1,h3⟩ := bracket (fun i => turn a (p i) x) hn h0 he
    refine ⟨i,hi,mem_triangle (h.strict i hi) h1 ?_ ?_⟩
    · apply support _ hx
      rintro z (rfl|⟨j,hj,rfl⟩)
      · rw [cyclic, cyclic]
        exact (h.strict i hi).le
      · exact h.outer i hi j hj
    · rw [cyclic, reverse]
      exact neg_nonneg.mpr h3
  · rintro ⟨i,hi,hx⟩
    refine convexHull_mono ?_ hx
    rintro z (rfl | rfl | hz)
    · exact Or.inl rfl
    · exact Or.inr ⟨i,hi.le,rfl⟩
    · exact Or.inr ⟨i+1,hi,(mem_singleton_iff.mp hz).symm⟩

theorem area (h : Ordered a p n) (hn : 0 < n) :
    volume.real (convexHull ℝ (insert a (p '' Iic n))) =
      (∑ i ∈ Finset.range n, turn a (p i) (p (i+1))) / 2 := by
  have hc : ∀ i, IsCompact (sector a p i) := fun i =>
    (show Set.Finite {a,p i,p (i+1)} by simp).isCompact_convexHull ℝ
  rw [triangulation h hn, measureReal_biUnion_finset₀ _ (fun i _ =>
    (hc i).measurableSet.nullMeasurableSet) (fun i _ => (hc i).measure_lt_top.ne),
    Finset.sum_div]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    rw [sector, triangle_area, ← turn, abs_of_pos (h.strict i (Finset.mem_range.mp hi))]
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact separate h.radial hlt (Finset.mem_range.mp hj) (h.strict j (Finset.mem_range.mp hj))
    · exact (separate h.radial hlt (Finset.mem_range.mp hi) (h.strict i (Finset.mem_range.mp hi))).symm

theorem sum_turn (a : Point) (p : ℕ → Point) (n : ℕ) :
    (∑ i ∈ Finset.range n, turn a (p i) (p (i+1))) =
    det a (p 0) + (∑ i ∈ Finset.range n, det (p i) (p (i+1))) + det (p n) a := by
  induction n with
  | zero => simp [det]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [turn, det]
    ring

theorem shoelace (h : Ordered a p n) (hn : 0 < n) :
    volume.real (convexHull ℝ (insert a (p '' Iic n))) =
    (det a (p 0) + (∑ i ∈ Finset.range n, det (p i) (p (i+1))) + det (p n) a) / 2 := by
  rw [area h hn, sum_turn]

/-- All cyclically ordered triples turn left. -/
def Positive (x : ℕ → Point) (m : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k < m → 0 < turn (x i) (x j) (x k)

theorem Positive.ordered {x : ℕ → Point} (h : Positive x (n+2)) :
    Ordered (x 0) (fun i => x (i+1)) n := by
  constructor
  · intro i hi
    exact h 0 (i+1) (i+1+1) (by omega) (by omega) (by omega)
  · intro i j hij hj
    rcases hij.eq_or_lt with rfl|hlt
    · simp
    · exact (h 0 (i+1) (j+1) (by omega) (by omega) (by omega)).le
  · intro i hi j hj
    rcases lt_trichotomy j i with hji|rfl|hij
    · rw [cyclic, cyclic]
      exact (h (j+1) (i+1) (i+1+1) (by omega) (by omega) (by omega)).le
    · simp
    · rcases (show i+1 ≤ j from hij).eq_or_lt with rfl|hlt
      · simp
      · exact (h (i+1) (i+1+1) (j+1) (by omega) (by omega) (by omega)).le

theorem closed_area {x : ℕ → Point} {m : ℕ} (hm : 3 ≤ m) (h : Positive x m)
    (hc : x m = x 0) :
    volume.real (convexHull ℝ (x '' Iio m)) =
      (∑ i ∈ Finset.range m, det (x i) (x (i+1))) / 2 := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n + 2 := ⟨m-2,by omega⟩
  have he : x '' Iio (n+2) = insert (x 0) ((fun i => x (i+1)) '' Iic n) := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < n+2 at hi
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,show i ≤ n by omega,rfl⟩
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨0,show 0 < n+2 by omega,rfl⟩
      · change i ≤ n at hi
        exact ⟨i+1, show i+1 < n+2 by omega,rfl⟩
  rw [he, shoelace h.ordered (by omega), Finset.sum_range_succ _ (n+1),
    Finset.sum_range_succ' _ n, hc, add_comm (det (x 0) _)]

theorem gap_area {x d : ℕ → Point} {m : ℕ} (hm : 3 ≤ m) (h : Positive x m)
    (hc : x m = x 0) (hd : ∀ i < m, d i = x (i+1) - x i) :
    volume.real (convexHull ℝ (x '' Iio m)) =
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, det (d j) (d i)) / 2 := by
  rw [closed_area hm h hc, gap_shoelace x d m hc hd]


/-- The fan gives a lower bound even with repeated or collinear points. -/
theorem radial_lower (hr : ∀ i j, i ≤ j → j ≤ n → 0 ≤ turn a (p i) (p j)) :
    (∑ i ∈ Finset.range n, turn a (p i) (p (i+1))) / 2 ≤
      volume.real (convexHull ℝ (insert a (p '' Iic n))) := by
  have hc : ∀ i, IsCompact (sector a p i) := fun i =>
    (show Set.Finite {a,p i,p (i+1)} by simp).isCompact_convexHull ℝ
  have hsep : ∀ i j, i < j → j < n → AEDisjoint volume (sector a p i) (sector a p j) := by
    intro i j hij hj
    rcases (hr j (j+1) (by omega) hj).eq_or_lt with he|ht
    · have hm : volume.real (sector a p j) = 0 := by
        rw [sector, triangle_area, ← turn, ← he, abs_zero, zero_div]
      exact measure_mono_null inter_subset_right
        ((measureReal_eq_zero_iff (hc j).measure_lt_top.ne).mp hm)
    · exact separate hr hij hj ht
  have hd : (↑(Finset.range n) : Set ℕ).Pairwise
      (fun i j => AEDisjoint volume (sector a p i) (sector a p j)) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact hsep i j hlt (Finset.mem_range.mp hj)
    · exact (hsep j i hlt (Finset.mem_range.mp hi)).symm
  calc
    _ = volume.real (⋃ i ∈ Finset.range n, sector a p i) := by
      rw [measureReal_biUnion_finset₀ hd (fun i _ =>
        (hc i).measurableSet.nullMeasurableSet) (fun i _ => (hc i).measure_lt_top.ne),
        Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [sector, triangle_area, ← turn, abs_of_nonneg (hr i (i+1) (by omega) (Finset.mem_range.mp hi))]
    _ ≤ _ := by
      apply measureReal_mono _
        ((((finite_Iic n).image p).insert a).isCompact_convexHull ℝ).measure_lt_top.ne
      intro x hx
      simp only [mem_iUnion, Finset.mem_range] at hx
      obtain ⟨i,hi,hx⟩ := hx
      refine convexHull_mono ?_ hx
      rintro z (rfl | rfl | hz)
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi.le,rfl⟩
      · exact Or.inr ⟨i+1,hi,(mem_singleton_iff.mp hz).symm⟩

theorem sorted_lower (d : ℕ → Point) (hd : ∀ i < n, d i = p (i+1) - p i)
    (hs : ∀ i j, i < j → j < n → 0 ≤ det (d i) (d j)) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, det (d j) (d i)) / 2 ≤
      volume.real (convexHull ℝ (p '' Iic n)) := by
  have step : ∀ i j, i ≤ j → j < n → 0 ≤ det (p i - p 0) (d j) := by
    intro i j hij hj
    have he := gap_det_prefix p d (d j) i (fun k hk => hd k (by omega))
    rw [show det (p i-p 0) (d j) = det (p i) (d j) - det (p 0) (d j) by
      simp [det]; ring, ← he]
    exact Finset.sum_nonneg (fun k hk => hs k j (lt_of_lt_of_le (Finset.mem_range.mp hk) hij) hj)
  have he : ∀ i j, j < n →
      turn (p 0) (p i) (p (j+1)) = turn (p 0) (p i) (p j) + det (p i - p 0) (d j) := by
    intro i j hj
    rw [hd j hj]
    simp [turn, det]
    ring
  have hr : ∀ i j, i ≤ j → j ≤ n → 0 ≤ turn (p 0) (p i) (p j) := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [he i j hj]
      exact add_nonneg (ih (by omega)) (step i j hij hj)
  have hl := radial_lower hr
  rw [insert_eq_of_mem (show p 0 ∈ p '' Iic n from ⟨0,Nat.zero_le n,rfl⟩)] at hl
  refine le_trans (le_of_eq ?_) hl
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [he i i (Finset.mem_range.mp hi), turn_right, zero_add,
    gap_det_prefix p d (d i) i (fun k hk => hd k (hk.trans (Finset.mem_range.mp hi)))]
  simp [det]
  ring

end EvenHulls.Fan

