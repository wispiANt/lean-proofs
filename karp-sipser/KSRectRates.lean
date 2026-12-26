module

public import KSRectLabels
public import KSScalar

@[expose] public section
/-! Uniform arithmetic and slack choices for the rectangle union bound. -/
namespace KSRect
open KSScalar Filter
open scoped Topology
noncomputable section
variable {c δ ε : ℝ}

def exposureRate (c δ : ℝ) :=
  -c*(alpha c + beta c) + 2*c*δ + δ

def totalRate (c δ : ℝ) :=
  exposureRate c δ + (2+Real.exp δ)*δ

def ratio (c δ : ℝ) := c^2 * Real.exp (totalRate c δ)

/-- First fix δ independently of the depth and degree cap. -/
theorem choose_delta (hc : 0 < c) (hne : c ≠ Real.exp 1) :
    ∃ δ : ℝ, 0 < δ ∧ ratio c δ < 1 := by
  have eq : ratio c 0 = c^2 * alpha c * beta c := by
    have hh : Real.exp (-c * beta c) = alpha c := g_beta hc
    simp only [ratio,totalRate,exposureRate,mul_zero,add_zero,mul_add,Real.exp_add,hh]
    change c^2 * (beta c * alpha c) = _
    ring
  have h : Continuous (ratio c) := by
    unfold ratio totalRate exposureRate
    fun_prop
  have h' : ∀ᶠ δ : ℝ in 𝓝[>] 0, ratio c δ < 1 :=
    (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Iio_mem_nhds (eq.trans_lt (stable hc hne)))
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and h').exists

structure Small (c δ ε : ℝ) (B : ℕ) : Prop where
  pos : 0 < ε
  internal : c*ε ≤ δ^2
  collisions : 4*B*c*ε ≤ 1
  slack : (c*B + 2*B*c^2 + c)*ε ≤ δ

/-- ε may depend on the depth and cap through B. -/
theorem choose_eps (c : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∃ ε : ℝ, Small c δ ε B := by
  have low (x y : ℝ) (hy : 0 < y) : ∀ᶠ ε : ℝ in 𝓝[>] 0, x*ε ≤ y := by
    have h : Tendsto (fun ε => x*ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have g : ContinuousAt (fun ε : ℝ => x*ε) (0:ℝ) := by fun_prop
      simpa only [mul_zero] using (g.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
    exact h.eventually (ge_mem_nhds hy)
  obtain ⟨ε,hε,a,b,d⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    ((low c (δ^2) (by positivity)).and ((low (4*B*c) 1 one_pos).and
      (low (c*B+2*B*c^2+c) δ hδ)))).exists
  exact ⟨ε,hε,a,b,d⟩

private theorem suble (x y : ℕ) : (x : ℝ) - y ≤ ↑(x-y) := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h]
  have h' : (x : ℝ) ≤ y := Nat.cast_le.mpr (by omega)
  exact (sub_nonpos.mpr h').trans (Nat.cast_nonneg _)

variable {n k a u m B : ℕ}

theorem small_collision (hc : 0 ≤ c) (hn : 0 < n) (size : a + 1 = k)
    (hk : (k : ℝ) ≤ ε*n) (se : Small c δ ε B) :
    4 * ↑(B*a) * (c/n) ≤ (1 : ℝ) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (a : ℝ) ≤ ε*n := (Nat.cast_le.mpr (show a ≤ k by omega)).trans hk
  rw [← mul_div_assoc,div_le_iff₀ pn,Nat.cast_mul]
  calc
    _ = 4*B*c*a := by ring
    _ ≤ 4*B*c*(ε*n) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 4*B*c*ε*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right se.collisions pn.le

theorem exposure_bound (hc : 0 ≤ c) (hn : 0 < n) (size : a + 1 = k)
    (hk : (k : ℝ) ≤ ε*n) (se : Small c δ ε B) (hδ : 0 ≤ δ)
    (hu : (alpha c - δ)*n ≤ u) (hun : u ≤ n) (hm : (beta c - δ)*n ≤ m) :
    ↑((u - k*B) * a) * (-(c/n) + 2*↑(B*a)*(c/n)^2) -
      (c/n)*↑(k*(m-a)) ≤ c*alpha c + k*exposureRate c δ := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := div_nonneg hc pn.le
  have ak : (a : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have one : (a : ℝ) + 1 = k := by exact_mod_cast size
  have upper : (↑((u-k*B)*a) : ℝ) ≤ n*(k:ℝ) :=
    by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (Nat.mul_le_mul ((Nat.sub_le u _).trans hun) (show a ≤ k by omega))
  have lower : ((alpha c - δ)*n - k*B)*a ≤ (↑((u-k*B)*a) : ℝ) := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := suble u (k*B)
    rw [Nat.cast_mul] at h
    exact (sub_le_sub hu le_rfl).trans h
  have lower' : k*((beta c - δ)*n - k) ≤ (↑(k*(m-a)) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub hm ak).trans (suble m a)) (Nat.cast_nonneg _)
  have cap : (↑(B*a) : ℝ) ≤ B*(k:ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ak (Nat.cast_nonneg _)
  rw [mul_add,mul_neg]
  refine (sub_le_sub (add_le_add (neg_le_neg (mul_le_mul_of_nonneg_right lower hp))
    (mul_le_mul upper (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 2 by norm_num)) (sq_nonneg _))
      (by positivity) (by positivity))) (mul_le_mul_of_nonneg_left lower' hp)).trans ?_
  have e : (a : ℝ) = k-1 := by linarith
  rw [e]
  have s : ((c*B + 2*B*c^2 + c)*k/n : ℝ) ≤ δ := by
    rw [div_le_iff₀ pn]
    refine (mul_le_mul_of_nonneg_left hk (show 0 ≤ c*B+2*B*c^2+c by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right se.slack pn.le
  have t := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  unfold exposureRate
  field_simp at t ⊢
  nlinarith [show 0 ≤ c*δ*n by positivity, show 0 ≤ c*(B:ℝ)*k by positivity]

#print axioms exposure_bound
#print axioms choose_delta
#print axioms choose_eps
end
end KSRect
