module

public import PaperLib.Topology.BorsukUlam.OctahedralTucker

@[expose] public section
noncomputable section
open Finset

namespace BrualdiShen
namespace Rice
variable {d : ℕ}

abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1

def left (l : Fin (d+1) → ℝ) (i : Fin (d+1)) : ℝ :=
  ∑ j ∈ univ.filter (· < i), l j

def len (x : Sphere d) (i : Fin (d+1)) : ℝ := (x.val i)^2

def direction (x : Sphere d) (i : Fin (d+1)) : ℝ := if 0 ≤ x.val i then 1 else -1

def term (F : ℝ → ℝ) (i : Fin (d+1)) (x : Sphere d) : ℝ :=
  direction x i * (F (left (len x) i + len x i) - F (left (len x) i))

theorem continuous_term {F : ℝ → ℝ} (hF : Continuous F) (i : Fin (d+1)) :
    Continuous (term F i) := by
  have coord (j : Fin (d+1)) : Continuous fun x : Sphere d => x.val j :=
    (PiLp.continuous_apply 2 (fun _ => ℝ) j).comp continuous_subtype_val
  have hl (j : Fin (d+1)) : Continuous fun x : Sphere d => len x j := (coord j).pow 2
  have ha : Continuous fun x : Sphere d => left (len x) i :=
    continuous_finsetSum _ fun j _ => hl j
  have hb := (hF.comp (ha.add (hl i))).sub (hF.comp ha)
  unfold term
  simp only [direction, ite_mul, one_mul, neg_one_mul]
  apply Continuous.if_le hb hb.neg continuous_const (coord i)
  intro x hx
  simp [Function.comp_def, len, ← hx]

theorem term_odd (F : ℝ → ℝ) (i : Fin (d+1)) (x : Sphere d) :
    term F i (-x) = -term F i x := by
  have he : len (-x) = len x := by
    funext j
    change (-x.val j)^2 = (x.val j)^2
    rw [neg_sq]
  unfold term
  rw [he]
  rcases lt_trichotomy (x.val i) 0 with h | h | h
  · simp [direction, h.le, h.not_ge]
  · simp [len, h]
  · simp [direction, h.le, h.not_ge]

/-- A simultaneous signed partition for arbitrary continuous primitives.
There are d+1 consecutive pieces. Repeated cut positions are allowed. -/
theorem partition (F : Fin d → ℝ → ℝ) (hc : ∀ j, Continuous (F j)) :
    ∃ l s : Fin (d+1) → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ j, ∑ i, s i * (F j (left l i + l i) - F j (left l i)) = 0 := by
  let φ : Sphere d → EuclideanSpace ℝ (Fin d) :=
    fun x => WithLp.toLp 2 fun j => ∑ i, term (F j) i x
  have hφ : Continuous φ :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (continuous_pi fun j =>
      continuous_finsetSum _ fun i _ => continuous_term (hc j) i)
  obtain ⟨x,hx⟩ := exists_antipodal_eq_of_continuous_sphere_euclidean (le_refl d) hφ
  refine ⟨len x, direction x, fun i => sq_nonneg _, ?_, ?_, ?_⟩
  · unfold len
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.property, one_pow]
  · intro i
    unfold direction
    split <;> simp
  · intro j
    have h : ∑ i, term (F j) i x = ∑ i, term (F j) i (-x) :=
      congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) hx
    simp only [term_odd, sum_neg_distrib] at h
    exact eq_zero_of_neg_eq h.symm

/-- Fraction of the unit edge e traversed by normalized time u. -/
def ramp {N : ℕ} (e : Fin N) (u : ℝ) : ℝ := min 1 (max 0 (N * u - e.val))

theorem ramp_zero {N : ℕ} (e : Fin N) : ramp e 0 = 0 := by
  simp [ramp]

theorem ramp_one {N : ℕ} (e : Fin N) : ramp e 1 = 1 := by
  have h : (e.val : ℝ) + 1 ≤ N := by exact_mod_cast e.isLt
  unfold ramp
  rw [mul_one, min_eq_left (le_max_of_le_right (le_sub_iff_add_le.mpr (by rw [add_comm]; exact h)))]

/-- Finite step functions, with arbitrary signed vectors attached to the
ordered edge occurrences. No positivity hypothesis on N or d is needed. -/
theorem finite_partition {N : ℕ} (w : Fin N → Fin d → ℝ) :
    ∃ l s : Fin (d+1) → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ j, ∑ i, s i * ∑ e, (ramp e (left l i + l i) - ramp e (left l i)) * w e j = 0 := by
  let F := fun j u => ∑ e, ramp e u * w e j
  have hc (j) : Continuous (F j) := by
    apply continuous_finsetSum
    intro e _
    exact (continuous_const.min (continuous_const.max
      ((continuous_const.mul continuous_id).sub continuous_const))).mul continuous_const
  obtain ⟨l,s,a,b,c,h⟩ := partition F hc
  refine ⟨l,s,a,b,c,fun j => ?_⟩
  simpa only [F, sub_mul, sum_sub_distrib] using h j

/-- The intervals in the partition really concatenate. -/
theorem prefix_succ (l : Fin (d+1) → ℝ) (i : Fin (d+1)) :
    ∑ j ∈ univ.filter (fun j : Fin (d+1) => j ≤ i), l j = left l i + l i := by
  have he : univ.filter (fun j : Fin (d+1) => j ≤ i) =
      insert i (univ.filter fun j => j < i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    omega
  rw [he, sum_insert (by simp), add_comm]
  rfl

theorem telescope (l : Fin (d+1) → ℝ) (hl : ∑ i, l i = 1) (F : ℝ → ℝ) :
    ∑ i, (F (left l i + l i) - F (left l i)) = F 1 - F 0 := by
  let p (a : ℕ) := ∑ j ∈ univ.filter (fun j : Fin (d+1) => j.val < a), l j
  have hp (i : Fin (d+1)) : p (i.val + 1) = left l i + l i := by
    rw [← prefix_succ]
    rfl
  have h0 : p 0 = 0 := by simp [p]
  have h1 : p (d+1) = 1 := by
    have hu : univ.filter (fun j : Fin (d+1) => j.val < d+1) = univ :=
      filter_true_of_mem fun j _ => j.isLt
    simp only [p, hu, hl]
  calc
    _ = ∑ i : Fin (d+1), (F (p (i.val+1)) - F (p i.val)) := by
      apply sum_congr rfl
      intro i _
      rw [hp]
      rfl
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun a => F (p (a+1)) - F (p a)),
          sum_range_sub (fun a => F (p a)), h1, h0]

theorem edge_mass {N : ℕ} (l : Fin (d+1) → ℝ) (hl : ∑ i, l i = 1) (e : Fin N) :
    ∑ i, (ramp e (left l i + l i) - ramp e (left l i)) = 1 := by
  rw [telescope l hl (ramp e), ramp_zero, ramp_one, sub_zero]

theorem fraction_nonneg {N : ℕ} (l : Fin (d+1) → ℝ) (hl : ∀ i, 0 ≤ l i)
    (e : Fin N) (i : Fin (d+1)) :
    0 ≤ ramp e (left l i + l i) - ramp e (left l i) := by
  apply sub_nonneg.mpr
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hl i)) (Nat.cast_nonneg N)) le_rfl))

/-- One color receives exactly half the full vector, counting fractional
lengths. The complement then receives the other half. -/
theorem half {N : ℕ} (w : Fin N → Fin d → ℝ) :
    ∃ (l : Fin (d+1) → ℝ) (C : Finset (Fin (d+1))),
      (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      ∀ j, 2 * ∑ i ∈ C, ∑ e, (ramp e (left l i + l i) - ramp e (left l i)) * w e j =
        ∑ e, w e j := by
  obtain ⟨l,s,hl,h1,hs,h⟩ := finite_partition w
  refine ⟨l,univ.filter (fun i => s i = 1),hl,h1,?_⟩
  intro j
  let v := fun i => ∑ e, (ramp e (left l i + l i) - ramp e (left l i)) * w e j
  have he (i) : 2 * (if s i = 1 then v i else 0) = s i * v i + v i := by
    rcases hs i with a | a <;> simp [a, two_mul, show (-1 : ℝ) ≠ 1 from (neg_lt_self zero_lt_one).ne]
  have hv : ∑ i, v i = ∑ e, w e j := by
    unfold v
    rw [sum_comm]
    simp only [← sum_mul, edge_mass l h1, one_mul]
  change 2 * ∑ i ∈ univ.filter (fun i => s i = 1), v i = _
  rw [sum_filter, mul_sum, sum_congr rfl (fun i _ => he i), sum_add_distrib, hv]
  exact (congrArg (· + ∑ e, w e j) (h j)).trans (zero_add _)

end Rice
end BrualdiShen
