module

public import SingleTest

@[expose] public section

/-! Suffix integral bound for the transfer calculation in the finite checker.
The first and last cells may be only partly traversed. Between these two
cells we keep signed contributions, including negative ones. -/
open MeasureTheory Set
noncomputable section
namespace TwoColours.Cells

/-- Uniform upper bound for all suffixes ending at b. -/
def Suffix (f : ℝ → ℝ) (b w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ l ∈ Ioc 0 b, (∫ v in Ioc l b, f v) ≤ w

namespace Suffix
variable {f : ℝ → ℝ} {a b w u l : ℝ}

lemma interval (hab : a ≤ b) (hi : IntegrableOn f (Ioc a b))
    (hf : ∀ t ∈ Ioo a b, f t ≤ u) : (∫ t in Ioc a b, f t) ≤ u*(b-a) := by
  rw [integral_Ioc_eq_integral_Ioo]
  apply (setIntegral_mono_on (hi.mono_set Ioo_subset_Ioc_self)
    (integrableOn_const (C := u) (measure_Ioo_lt_top.ne)) measurableSet_Ioo hf).trans
  rw [← integral_Ioc_eq_integral_Ioo,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),mul_comm]

lemma start (hf : ∀ t ∈ Ioo 0 a, f t ≤ 0) : Suffix f a 0 := by
  refine ⟨le_rfl,?_⟩
  intro l hl
  by_cases hi : IntegrableOn f (Ioc l a)
  · simpa using interval hl.2 hi (fun t ht => hf t ⟨hl.1.trans ht.1,ht.2⟩)
  · exact (integral_undef hi).le

lemma step (h : Suffix f a w) (hab : a ≤ b) (hf : ∀ t ∈ Ioo a b, f t ≤ u)
    {s : ℝ} (hs : 0 ≤ s) (hw : w + u*(b-a) ≤ s) : Suffix f b s := by
  refine ⟨hs,?_⟩
  intro l hl
  by_cases hi : IntegrableOn f (Ioc l b)
  · rcases le_total l a with hla|hal
    · have hi₁ := hi.mono_set (Ioc_subset_Ioc_right hab)
      have hi₂ := hi.mono_set (Ioc_subset_Ioc_left hla)
      rw [← Ioc_union_Ioc_eq_Ioc hla hab,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi₁ hi₂]
      exact (add_le_add (h.2 l ⟨hl.1,hla⟩) (interval hab hi₂ hf)).trans hw
    apply (interval hl.2 hi (fun t ht => hf t ⟨hal.trans_lt ht.1,ht.2⟩)).trans
    rcases le_total 0 u with hu|hu
    · exact ((mul_le_mul_of_nonneg_left (sub_le_sub_left hal b) hu).trans
        (le_add_of_nonneg_left h.1)).trans hw
    exact (mul_nonpos_of_nonpos_of_nonneg hu (sub_nonneg.mpr hl.2)).trans hs
  · exact (integral_undef hi).le.trans hs

end Suffix

/-- Maximum of zero and the signed suffix sums of the first n rows. -/
def backlog (cost : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => max 0 (backlog cost i + cost i)

lemma suffix_scan {f : ℝ → ℝ} {x u cost : ℕ → ℝ} {n : ℕ}
    (tiny : ∀ t ∈ Ioo 0 (x 0), f t ≤ 0)
    (cell : ∀ i < n, x i ≤ x (i+1) ∧
      (∀ t ∈ Ioo (x i) (x (i+1)), f t ≤ u i) ∧
      u i * (x (i+1)-x i) ≤ cost i) :
    Suffix f (x n) (backlog cost n) := by
  induction n with
  | zero => exact Suffix.start tiny
  | succ n ih =>
    obtain ⟨hx,hf,hu⟩ := cell n (Nat.lt_succ_self n)
    rw [backlog]
    exact (ih (fun i hi => cell i (by omega))).step hx hf (le_max_left _ _)
      (le_max_of_le_right (add_le_add_right hu _))

/-- The terminal cell only contributes the positive part of its full
upper estimate. The suffixes in the preceding cells retain their signs. -/
lemma Suffix.partial_cell {f : ℝ → ℝ} {a b p u w d : ℝ} (h : Suffix f a w)
    (hp : p ∈ Icc a b) (hf : ∀ t ∈ Ioo a p, f t ≤ u) (hd : u*(b-a) ≤ d) :
    Suffix f p (w + max 0 d) := by
  apply h.step hp.1 hf (add_nonneg h.1 (le_max_left _ _))
  apply add_le_add_right
  rcases le_total 0 u with hu|hu
  · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left
      (sub_le_sub hp.2 (le_refl a)) hu).trans hd)
  exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hu (sub_nonneg.mpr hp.1))

end TwoColours.Cells
