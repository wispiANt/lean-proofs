module

public import ChanPak.Base

@[expose] public section


/-!
# Addition and dilation of the coordinate regions

The shared height splits at the upper endpoint of the first block. Each
of the two pieces can then be rescaled with its own block of coordinates.
-/

noncomputable section
open Set
open scoped Pointwise
namespace ChanPak

variable {P Q : Marked} {p q d r s t : ℝ}

private theorem smul_mem_region {a : ℝ} (ha : 0 ≤ a) {f : Idx P Q → ℝ}
    (hf : f ∈ region P Q p q d) : a • f ∈ region P Q (a*p) (a*q) (a*d) := by
  obtain ⟨hu, hv, hP, hQ, hw, hPw, hwQ, hz⟩ := hf
  have box {x b : ℝ} (h : x ∈ Icc 0 b) : a * x ∈ Icc 0 (a*b) :=
    ⟨mul_nonneg ha h.1, mul_le_mul_of_nonneg_left h.2 ha⟩
  refine ⟨fun i => box (hu i), fun j => box (hv j),
    fun _ _ h => mul_le_mul_of_nonneg_left (hP h) ha,
    fun _ _ h => mul_le_mul_of_nonneg_left (hQ h) ha,
    ?_, fun i h => mul_le_mul_of_nonneg_left (hPw i h) ha, ?_, box hz⟩
  · rw [← mul_add]
    exact box hw
  · intro j hj
    change a * f w - a * f (v j) ≤ a * p
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hwQ j hj) ha

theorem region_smul (P Q : Marked) (p q d : ℝ) {a : ℝ} (ha : 0 < a) :
    a • region P Q p q d = region P Q (a*p) (a*q) (a*d) := by
  refine Subset.antisymm (smul_set_subset_iff.mpr fun _ hf => smul_mem_region ha.le hf) ?_
  intro f hf
  refine mem_smul_set.mpr ⟨a⁻¹ • f, ?_, smul_inv_smul₀ ha.ne' f⟩
  simpa only [inv_mul_cancel_left₀ ha.ne'] using smul_mem_region (inv_nonneg.mpr ha.le) hf

private theorem add_mem_region {f g : Idx P Q → ℝ} (hf : f ∈ region P Q p q d)
    (hg : g ∈ region P Q r s t) : f + g ∈ region P Q (p+r) (q+s) (d+t) := by
  obtain ⟨hu, hv, hP, hQ, hw, hPw, hwQ, hz⟩ := hf
  obtain ⟨gu, gv, gP, gQ, gw, gPw, gwQ, gz⟩ := hg
  have box {x y a b : ℝ} (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 b) :
      x+y ∈ Icc 0 (a+b) := ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩
  refine ⟨fun i => box (hu i) (gu i), fun j => box (hv j) (gv j),
    fun _ _ h => add_le_add (hP h) (gP h), fun _ _ h => add_le_add (hQ h) (gQ h),
    ?_, fun i h => add_le_add (hPw i h) (gPw i h), ?_, box hz gz⟩
  · rw [add_add_add_comm p r q s]
    exact box hw gw
  · intro j hj
    simp only [Pi.add_apply]
    linarith only [hwQ j hj, gwQ j hj]

/-- Extract the part of a point corresponding to target widths r, s, t. -/
private def part (f : Idx P Q → ℝ) (p q d r s t : ℝ) : Idx P Q → ℝ
  | .inl (.inl i) => r * (f (u i) / p)
  | .inl (.inr j) => s * (f (v j) / q)
  | .inr false => r * (min (f w) p / p) + s * ((f w - min (f w) p) / q)
  | .inr true => t * (f z / d)

private theorem part_mem {f : Idx P Q → ℝ} (hf : f ∈ region P Q p q d)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    part f p q d r s t ∈ region P Q r s t := by
  obtain ⟨hu, hv, hP, hQ, hw, hPw, hwQ, hz⟩ := hf
  have box {x a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : x ∈ Icc 0 a) :
      b * (x/a) ∈ Icc 0 b :=
    ⟨mul_nonneg hb (div_nonneg hx.1 ha.le),
      mul_le_of_le_one_right hb ((div_le_one ha).mpr hx.2)⟩
  have mono {x y a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : x ≤ y) :
      b * (x/a) ≤ b * (y/a) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h ha.le) hb
  have front := box hp hr (x := min (f w) p) ⟨le_min hw.1 hp.le, min_le_right _ _⟩
  have tail := box hq hs (x := f w - min (f w) p) ⟨sub_nonneg.mpr (min_le_left _ _), by
    rw [← max_sub_sub_left, sub_self]
    exact max_le hq.le (by linarith only [hw.2])⟩
  refine ⟨fun i => box hp hr (hu i), fun j => box hq hs (hv j),
    fun _ _ h => mono hp hr (hP h), fun _ _ h => mono hq hs (hQ h),
    ⟨add_nonneg front.1 tail.1, add_le_add front.2 tail.2⟩, ?_, ?_, box hd ht hz⟩
  · intro i hi
    exact (mono hp hr (le_min (hPw i hi) (hu i).2)).trans (le_add_of_nonneg_right tail.1)
  · intro j hj
    have h : f w - min (f w) p ≤ f (v j) := by
      rw [← max_sub_sub_left, sub_self]
      exact max_le (hv j).1 (by linarith only [hwQ j hj])
    exact sub_le_iff_le_add.mpr (add_le_add front.2 (mono hq hs h))

theorem region_sum (P Q : Marked) {p q d r s t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    region P Q p q d + region P Q r s t = region P Q (p+r) (q+s) (d+t) := by
  ext f
  rw [mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact add_mem_region ha hb
  · intro hf
    have hpr := add_pos_of_pos_of_nonneg hp hr
    have hqs := add_pos_of_pos_of_nonneg hq hs
    have hdt := add_pos_of_pos_of_nonneg hd ht
    refine ⟨_, part_mem hf hpr hqs hdt hp.le hq.le hd.le,
      _, part_mem hf hpr hqs hdt hr hs ht, ?_⟩
    funext i
    rw [Pi.add_apply]
    rcases i with (i | j) | (_ | _)
    · exact (add_mul p r _).symm.trans (mul_div_cancel₀ (f (u i)) hpr.ne')
    · exact (add_mul q s _).symm.trans (mul_div_cancel₀ (f (v j)) hqs.ne')
    · simp only [part]
      rw [add_add_add_comm, ← add_mul, ← add_mul, mul_div_cancel₀ _ hpr.ne',
          mul_div_cancel₀ _ hqs.ne', add_sub_cancel]
      rfl
    · exact (add_mul d t _).symm.trans (mul_div_cancel₀ (f z) hdt.ne')

end ChanPak
