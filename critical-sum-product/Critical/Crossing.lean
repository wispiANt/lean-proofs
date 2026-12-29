module
public import Critical.Rank
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Real
namespace Critical.Gap

local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1

private theorem mvt {f d : ℝ → ℝ} (hc : ContinuousOn f J)
    (hd : ∀ x ∈ I, HasDerivAt f (d x) x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) :
    ∃ c ∈ Ioo a b, d c = (f b-f a)/(b-a) :=
  exists_hasDerivAt_eq_slope f d h (hc.mono (Icc_subset_Icc ha hb))
    (fun x hx => hd x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)

/-- A derivative with at most one sign change, from positive to negative. -/
theorem hump {f d : ℝ → ℝ} (hc : ContinuousOn f J)
    (hd : ∀ x ∈ I, HasDerivAt f (d x) x) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hs : ∀ x ∈ I, ∀ y ∈ I, x < y → d x ≤ 0 → d y < 0) :
    ∀ x ∈ I, 0 < f x := by
  intro x hx
  by_contra! h
  obtain ⟨a,ha,ea⟩ := mvt hc hd le_rfl hx.2.le hx.1
  obtain ⟨b,hb,eb⟩ := mvt hc hd hx.1.le le_rfl hx.2
  rw [h₀,sub_zero,sub_zero] at ea
  rw [h₁] at eb
  have neg := hs a ⟨ha.1,ha.2.trans hx.2⟩ b ⟨hx.1.trans hb.1,hb.2⟩
    (ha.2.trans hb.1) (ea.le.trans (div_nonpos_of_nonpos_of_nonneg h hx.1.le))
  exact neg.not_ge (eb.ge.trans' (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2.le)))

/-- A function with zero boundary values and a derivative whose nonpositive
region is an interval cannot cross zero upwards. -/
theorem no_rise {f d : ℝ → ℝ} (hc : ContinuousOn f J)
    (hd : ∀ x ∈ I, HasDerivAt f (d x) x) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hs : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z → d x ≤ 0 → d z ≤ 0 → d y < 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h : x < y) (fx : f x ≤ 0) : f y < 0 := by
  by_contra! fy
  obtain ⟨a,ha,ea⟩ := mvt hc hd le_rfl hx.2.le hx.1
  obtain ⟨b,hb,eb⟩ := mvt hc hd hx.1.le hy.2.le h
  obtain ⟨c,hc',ec⟩ := mvt hc hd hy.1.le le_rfl hy.2
  rw [h₀,sub_zero,sub_zero] at ea
  rw [h₁] at ec
  have neg := hs a ⟨ha.1,ha.2.trans hx.2⟩ b ⟨hx.1.trans hb.1,hb.2.trans hy.2⟩
    c ⟨hy.1.trans hc'.1,hc'.2⟩ (ha.2.trans hb.1) (hb.2.trans hc'.1)
    (ea.le.trans (div_nonpos_of_nonpos_of_nonneg fx hx.1.le))
    (ec.le.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fy) (sub_nonneg.mpr hy.2.le)))
  rw [eb] at neg
  exact neg.not_ge (div_nonneg (sub_nonneg.mpr (fx.trans fy)) (sub_nonneg.mpr h.le))

def kernel (a b x : ℝ) := x^a * (1-x)^b

theorem kernel_pos {x : ℝ} (hx : x ∈ I) (a b : ℝ) : 0 < kernel a b x :=
  mul_pos (rpow_pos_of_pos hx.1 _) (rpow_pos_of_pos (sub_pos.mpr hx.2) _)

theorem kernel_deriv {x : ℝ} (hx : x ∈ I) (a b : ℝ) :
    HasDerivAt (kernel a b) (kernel a b x / (x*(1-x)) * (a-(a+b)*x)) x := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  have l := (hasDerivAt_id' x).rpow_const (p := a) (.inl h₀.ne')
  have r := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := b) (.inl h₁.ne')
  convert l.mul r using 1 <;> try rfl
  unfold kernel
  rw [rpow_sub_one h₀.ne', rpow_sub_one h₁.ne']
  field_simp
  ring

/-- Strict concavity of the weighted geometric mean along the simplex. -/
theorem kernel_chord {x y z v : ℝ} (hv : v ∈ I) (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (h : x < y) (k : y < z) :
    (z-y)*kernel (1-v) v x + (y-x)*kernel (1-v) v z < (z-x)*kernel (1-v) v y := by
  let w := fun x : ℝ => x/(1-x)
  have mono : StrictMonoOn w I := by
    intro a ha b hb e
    exact (div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)).mpr (by linarith)
  have mem (a) (ha : a ∈ I) : w a ∈ Ici 0 := (div_pos ha.1 (sub_pos.mpr ha.2)).le
  have e := (strictConcaveOn_rpow (sub_pos.mpr hv.2) (sub_lt_self 1 hv.1)).secant_strict_mono
    (mem y hy) (mem x hx) (mem z hz) (mono hx hy h).ne (mono hy hz k).ne' (mono hx hz (h.trans k))
  have X := sub_pos.mpr hx.2
  have Y := sub_pos.mpr hy.2
  have Z := sub_pos.mpr hz.2
  have id (a) (ha : a ∈ I) : kernel (1-v) v a = (1-a)*(w a)^(1-v) := by
    have A := sub_pos.mpr ha.2
    unfold kernel w
    rw [div_rpow ha.1.le A.le, rpow_sub A, rpow_one]
    have := rpow_pos_of_pos A v
    field_simp
  rw [id x hx,id y hy,id z hz]
  rw [← neg_div_neg_eq (w x ^ (1-v) - w y ^ (1-v)), neg_sub, neg_sub] at e
  have g := (div_lt_div_iff₀ (sub_pos.mpr (mono hy hz k)) (sub_pos.mpr (mono hx hy h))).mp e
  generalize (w x)^(1-v) = X' at *
  generalize (w y)^(1-v) = Y' at *
  generalize (w z)^(1-v) = Z' at *
  unfold w at g
  field_simp at g
  linarith only [g]

end Critical.Gap
