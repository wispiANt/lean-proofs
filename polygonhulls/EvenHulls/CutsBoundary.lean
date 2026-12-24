module

public import EvenHulls.CutsFan
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section
noncomputable section
namespace EvenHulls.Fan
open Set MeasureTheory

def shear (t : ℝ) (x : Point) := x.1 + t * x.2

theorem generic_shear {s : Set Point} (hs : s.Finite) : ∃ t, InjOn (shear t) s := by
  obtain ⟨t,ht⟩ := ((hs.prod hs).image (fun z => (z.2.1-z.1.1) / (z.1.2-z.2.2))).exists_notMem
  refine ⟨t, ?_⟩
  intro x hx y hy he
  unfold shear at he
  by_cases h : x.2 = y.2
  · rw [h] at he
    exact Prod.ext (by linarith) h
  · exact (ht ⟨(x,y), ⟨hx,hy⟩, (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)⟩).elim

def slope (a : Point) (t : ℝ) (x : Point) := (x.2-a.2) / (shear t x - shear t a)

variable {a b c : Point} {t : ℝ}

theorem slope_lt (hb : shear t a < shear t b) (hc : shear t a < shear t c)
    (hlt : slope a t b < slope a t c) : 0 < turn a b c := by
  have h := (div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr hc)).mp hlt
  simp [turn,det]
  unfold shear at h
  linarith

theorem slope_segment (hb : shear t a < shear t b) (hc : shear t b ≤ shear t c)
    (he : slope a t b = slope a t c) : b ∈ segment ℝ a c := by
  have h := (div_eq_div_iff (sub_pos.mpr hb).ne' (sub_pos.mpr (hb.trans_le hc)).ne').mp he
  have hp := sub_pos.mpr (hb.trans_le hc)
  let r := (shear t b - shear t a) / (shear t c - shear t a)
  have hr : r ≤ 1 := (div_le_one hp).mpr (by linarith)
  refine ⟨1-r,r,sub_nonneg.mpr hr, div_nonneg (sub_nonneg.mpr hb.le) hp.le, by ring, ?_⟩
  ext <;> simp [r] <;> field_simp <;> unfold shear at *
  · linarith [congrArg (fun z => t*z) h]
  · linarith

theorem enumerate {s : Set Point} (hs : s.Finite) {f : Point → ℝ} (hf : InjOn f s)
    (fallback : Point) : ∃ n : ℕ, ∃ p : ℕ → Point,
      p '' Iio n = s ∧ (∀ i j, i < j → j < n → f (p i) < f (p j)) ∧ p n = fallback := by
  classical
  let u := (hs.image f).toFinset
  let e := u.orderIsoOfFin rfl
  have h : ∀ i, ∃ x ∈ s, f x = (e i : ℝ) :=
    fun i => (hs.image f).mem_toFinset.mp (e i).property
  choose q hq hq' using h
  let p := fun i => if hi : i < u.card then q ⟨i,hi⟩ else fallback
  refine ⟨u.card,p,?_,?_,by simp [p]⟩
  · ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [show p i = q ⟨i,hi⟩ from dite_eq_left hi]
      exact hq _
    · intro hx
      let y : u := ⟨f x,(hs.image f).mem_toFinset.mpr ⟨x,hx,rfl⟩⟩
      let i := e.symm y
      refine ⟨i.val,i.isLt,?_⟩
      rw [show p i.val = q i from dite_eq_left i.isLt]
      apply hf (hq i) hx
      rw [hq', show e i = y from e.apply_symm_apply _]
  · intro i j hij hj
    rw [show p i = q ⟨i,hij.trans hj⟩ from dite_eq_left (hij.trans hj),
      show p j = q ⟨j,hj⟩ from dite_eq_left hj, hq', hq']
    exact e.strictMono (show (⟨i,hij.trans hj⟩ : Fin u.card) < ⟨j,hj⟩ from hij)

theorem order_extremes {s : Set Point} (hs : s.Finite) (hne : s.Nonempty)
    (he : ∀ x ∈ s, x ∉ convexHull ℝ (s \ {x})) :
    ∃ m : ℕ, ∃ x : ℕ → Point, 0 < m ∧ x m = x 0 ∧ x '' Iio m = s ∧ Positive x m := by
  classical
  obtain ⟨t,ht⟩ := generic_shear hs
  obtain ⟨a,ha,hmin⟩ := hs.toFinset.exists_min_image (shear t)
    (by simpa using hne)
  let r := s \ {a}
  have ha' := hs.mem_toFinset.mp ha
  have hp : ∀ x ∈ r, shear t a < shear t x := by
    intro x hx
    exact lt_of_le_of_ne (hmin x (hs.mem_toFinset.mpr hx.1))
      (fun h => hx.2 (ht ha' hx.1 h).symm)
  have hinj : InjOn (slope a t) r := by
    have aux : ∀ x ∈ r, ∀ y ∈ r, shear t x ≤ shear t y → slope a t x = slope a t y → x = y := by
      intro x hx y hy hxy hsl
      by_contra hne'
      apply he x hx.1
      have hseg := slope_segment (hp x hx) hxy hsl
      rw [← convexHull_pair] at hseg
      refine convexHull_mono ?_ hseg
      rintro z (rfl|hz)
      · exact ⟨ha',fun h => hx.2 (mem_singleton_iff.mp h).symm⟩
      · rw [mem_singleton_iff.mp hz]
        exact ⟨hy.1,fun h => hne' (mem_singleton_iff.mp h).symm⟩
    intro x hx y hy h
    rcases le_total (shear t x) (shear t y) with h'|h'
    · exact aux x hx y hy h' h
    · exact (aux y hy x hx h' h.symm).symm
  obtain ⟨n,p,him,hlt,hend⟩ := enumerate (hs.subset (show r ⊆ s from sdiff_subset)) hinj a
  have hm : ∀ i < n, p i ∈ r := fun i hi => him ▸ (show p i ∈ p '' Iio n from ⟨i,hi,rfl⟩)
  have ht' : ∀ i j, i < j → j < n → 0 < turn a (p i) (p j) :=
    fun i j hij hj => slope_lt (hp _ (hm i (hij.trans hj))) (hp _ (hm j hj)) (hlt i j hij hj)
  let x : ℕ → Point := fun i => Nat.casesOn i a p
  refine ⟨n+1,x,by omega,hend,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < n+1 at hi
      cases i with
      | zero => exact ha'
      | succ i => exact (hm i (by omega)).1
    · intro hz
      by_cases heq : z = a
      · exact ⟨0,show 0 < n+1 by omega,heq.symm⟩
      · obtain ⟨i,hi,rfl⟩ := (show z ∈ p '' Iio n by rw [him]; exact ⟨hz,heq⟩)
        exact ⟨i+1,Nat.succ_lt_succ hi,rfl⟩
  · intro i j k hij hjk hk
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact ht' j k (by omega) (by omega)
        | succ i =>
          change 0 < turn (p i) (p j) (p k)
          have hk' : k < n := by omega
          have hj' : j < n := by omega
          by_contra! hbad
          apply he (p j) (hm j hj').1
          have hmem : p j ∈ convexHull ℝ {a,p i,p k} := by
            apply mem_triangle (ht' i k (by omega) hk') (ht' i j (by omega) hj').le
            · rw [reverse]
              exact neg_nonneg.mpr hbad
            · rw [cyclic]
              exact (ht' j k (by omega) hk').le
          refine convexHull_mono ?_ hmem
          rintro z (rfl|rfl|hz)
          · exact ⟨ha',fun h => (hm j hj').2 (mem_singleton_iff.mp h).symm⟩
          · exact ⟨(hm i (by omega)).1,fun h =>
              (hlt i j (by omega) hj').ne (congrArg _ (mem_singleton_iff.mp h))⟩
          · rw [mem_singleton_iff.mp hz]
            exact ⟨(hm k hk').1,fun h =>
              (hlt j k (by omega) hk').ne (congrArg _ (mem_singleton_iff.mp h).symm)⟩

theorem all_gap_area {x d : ℕ → Point} {m : ℕ} (hm : 0 < m) (h : Positive x m)
    (hc : x m = x 0) (hd : ∀ i < m, d i = x (i+1) - x i) :
    volume.real (convexHull ℝ (x '' Iio m)) =
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, det (d j) (d i)) / 2 := by
  by_cases h3 : 3 ≤ m
  · exact gap_area h3 h hc hd
  rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
  · have he : x '' Iio 1 = {x 0,x 0,x 0} := by
      rw [show Iio (1 : ℕ) = {0} by ext; simp]
      simp
    rw [he, triangle_area]
    simp [det]
  · have he : x '' Iio 2 = {x 0,x 1,x 1} := by
      rw [show Iio (2 : ℕ) = {0,1} by ext i; simp; omega]
      simp
    rw [he, triangle_area]
    simp [Finset.sum_range_succ,hd 0 (by omega),hd 1 (by omega), hc,det]
    ring_nf
    exact abs_zero

theorem finite_boundary {s : Set Point} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ m : ℕ, ∃ x : ℕ → Point, 0 < m ∧ x m = x 0 ∧ Positive x m ∧
      x '' Iio m ⊆ s ∧ convexHull ℝ (x '' Iio m) = convexHull ℝ s ∧
      ∀ i < m, x i ∉ convexHull ℝ (s \ {x i}) := by
  let k := convexHull ℝ s
  let e := extremePoints ℝ k
  have hsub : e ⊆ s := extremePoints_convexHull_subset
  have hf := hs.subset hsub
  have he : convexHull ℝ e = k := by
    rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ s)
  have hext : ∀ z ∈ e, z ∉ convexHull ℝ (s \ {z}) := by
    intro z hz h
    have h' := (convex_convexHull ℝ s).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hz
    exact h'.2 (convexHull_mono (sdiff_subset_sdiff (subset_convexHull ℝ s) Subset.rfl) h)
  have hne' : e.Nonempty := by
    by_contra hn
    have hk : k.Nonempty := hne.mono (subset_convexHull ℝ s)
    rw [← he, not_nonempty_iff_eq_empty.mp hn, convexHull_empty] at hk
    exact not_nonempty_empty hk
  obtain ⟨m,x,hm,hc,hx,hpos⟩ := order_extremes hf hne' (fun z hz h =>
    hext z hz (convexHull_mono (sdiff_subset_sdiff hsub Subset.rfl) h))
  exact ⟨m,x,hm,hc,hpos,hx ▸ hsub,by rw [hx]; exact he,
    fun i hi => hext _ (by rw [← hx]; exact ⟨i,hi,rfl⟩)⟩

theorem indexed_boundary {ι : Type*} [Finite ι] [Nonempty ι] (p : ι → Point)
    (hp : Function.Injective p) :
    ∃ m : ℕ, ∃ v : ℕ → ι, 0 < m ∧ v m = v 0 ∧ Positive (p ∘ v) m ∧
      (∀ i < m, p (v i) ∉ convexHull ℝ (p '' {j | j ≠ v i})) ∧
      convexHull ℝ ((p ∘ v) '' Iio m) = convexHull ℝ (range p) ∧
      ∀ d : ℕ → Point, (∀ i < m, d i = p (v (i+1)) - p (v i)) →
        volume.real (convexHull ℝ (range p)) =
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, det (d j) (d i)) / 2 := by
  classical
  obtain ⟨m,x,hm,hc,hpos,hsub,he,hext⟩ := finite_boundary (finite_range p) (range_nonempty p)
  let v := Function.invFun p ∘ x
  have hv : ∀ i ≤ m, p (v i) = x i := by
    intro i hi
    apply Function.invFun_eq
    rcases hi.eq_or_lt with rfl|hlt
    · rw [hc]
      exact hsub ⟨0,hm,rfl⟩
    · exact hsub ⟨i,hlt,rfl⟩
  refine ⟨m,v,hm,congrArg (Function.invFun p) hc,?_,?_,?_,?_⟩
  · intro i j k hij hjk hk
    simp only [Function.comp_apply,hv i (by omega),hv j (by omega),hv k (by omega)]
    exact hpos i j k hij hjk hk
  · intro i hi h
    apply hext i hi
    rw [← hv i hi.le]
    refine convexHull_mono ?_ h
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨⟨j,rfl⟩,fun heq => hj (hp (mem_singleton_iff.mp heq))⟩
  · rw [image_congr (show EqOn (p ∘ v) x (Iio m) from fun i hi => hv i (le_of_lt hi))]
    exact he
  · intro d hd
    rw [← he]
    apply all_gap_area hm hpos hc
    intro i hi
    rw [hd i hi,hv _ hi,hv i hi.le]

end EvenHulls.Fan

