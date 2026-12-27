module

public import Pivotal
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Finset Function MeasureTheory
noncomputable section
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Cube (I : Type) := I → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

def atom (z : ℝ → I → ℝ) (x : Cube I) (i : I) (t : ℝ) :=
  (1 + z t i * spin (x i)) / 2

def mass (z : ℝ → I → ℝ) (x : Cube I) (t : ℝ) := ∏ i, atom z x i t

def speed (z dz : ℝ → I → ℝ) (x : Cube I) (i : I) (t : ℝ) :=
  (∏ j ∈ univ.erase i, atom z x j t) * (dz t i / 2)

def diff (U : Cube I → ℝ) (x : Cube I) (i : I) :=
  (U (update x i true) - U (update x i false))/2

variable (U V : Cube I → ℝ) (g s : ℝ) (z dz : ℝ → I → ℝ)

def potential (t : ℝ) (x : Cube I) :=
  g * sign (V x) - (U x - t * V x) * (sign (V x) - s)

def correction (t : ℝ) (i : I) (x : Cube I) :=
  (1+t*spin (x i)) * (spin (x i)*diff V x i - diff U x i) * (sign (V x)-s)

def toggle (i : I) : Cube I ≃ Cube I :=
  Involutive.toPerm (fun x => update x i (!(x i))) (by
    intro x
    simp)

omit [Fintype I] in
theorem paired (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hV : ∀ x i, V (update x i false) ≤ V (update x i true))
    (hg : ∀ x, g ≤ U x + |V x|) (i : I) (x : Cube I) :
    spin (x i)*potential U V g s t x +
      spin (toggle i x i)*potential U V g s t (toggle i x) ≤
    correction U V s t i x + correction U V s t i (toggle i x) := by
  have h := pivotal s ht.1 ht.2 (hV x i) (hg (update x i true)) (hg (update x i false))
  change _ + spin ((update x i (!(x i))) i) * potential _ _ _ _ _ (update x i (!(x i))) ≤
    _ + correction _ _ _ _ _ (update x i (!(x i)))
  unfold potential correction diff spin
  cases hxi : x i
  · have he : update x i false = x := by rw [← hxi]; simp
    simp [he] at h ⊢
    linarith only [h]
  · have he : update x i true = x := by rw [← hxi]; simp
    simp [he] at h ⊢
    linarith only [h]

theorem mass_deriv (t : ℝ) (hd : ∀ i, HasDerivAt (fun u => z u i) (dz t i) t)
    (x : Cube I) : HasDerivAt (mass z x) (∑ i, speed z dz x i t * spin (x i)) t := by
  have ha (i : I) : HasDerivAt (atom z x i) (dz t i * spin (x i) / 2) t :=
    (((hd i).mul_const _).const_add _).div_const _
  convert HasDerivAt.fun_finsetProd (u := univ) (fun i _ => ha i) using 1
  · rfl
  apply sum_congr rfl
  intro i _
  simp only [smul_eq_mul, speed]
  ring

def Q (t : ℝ) := ∑ x, mass z x t * potential U V g s t x

def slope (t : ℝ) := ∑ x, ((∑ i, speed z dz x i t * spin (x i)) *
  potential U V g s t x + mass z x t * (V x * (sign (V x) - s)))

def errorTerm (t : ℝ) := ∑ x, ((∑ i, speed z dz x i t * correction U V s t i x) +
  mass z x t * (V x * (sign (V x) - s)))

theorem Q_deriv (t : ℝ) (hd : ∀ i, HasDerivAt (fun u => z u i) (dz t i) t) :
    HasDerivAt (Q U V g s z) (slope U V g s z dz t) t := by
  unfold Q slope
  apply HasDerivAt.fun_sum
  intro x _
  apply (mass_deriv z dz t hd x).mul
  have h := (((hasDerivAt_id' t).mul_const (V x)).const_sub (U x)).mul_const
    (sign (V x) - s)
  simpa [potential] using h.const_sub (g * sign (V x))

theorem slope_le (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (hV : ∀ x i, V (update x i false) ≤ V (update x i true))
    (hg : ∀ x, g ≤ U x + |V x|) (hz : ∀ i, z t i ∈ Set.Icc (-1:ℝ) 1)
    (hd : ∀ i, 0 ≤ dz t i) :
    slope U V g s z dz t ≤ errorTerm U V s z dz t := by
  unfold slope errorTerm
  rw [sum_add_distrib, sum_add_distrib]
  apply add_le_add_left
  simp_rw [sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Cube I)))]
  apply sum_le_sum
  intro i _
  let A := fun x : Cube I => speed z dz x i t * spin (x i) * potential U V g s t x
  let B := fun x : Cube I => speed z dz x i t * correction U V s t i x
  have h (x : Cube I) : A x + A (toggle i x) ≤ B x + B (toggle i x) := by
    have he : speed z dz (toggle i x) i t = speed z dz x i t := by
      unfold speed
      congr 1
      apply prod_congr rfl
      intro j hj
      unfold atom
      change (1 + z t j * spin (update x i (!(x i)) j)) / 2 = _
      rw [update_of_ne (mem_erase.mp hj).1]
    have hn : 0 ≤ speed z dz x i t := by
      apply mul_nonneg _ (div_nonneg (hd i) (by norm_num))
      apply prod_nonneg
      intro j _
      obtain ⟨h₁,h₂⟩ := hz j
      unfold atom spin
      split <;> linarith
    unfold A B
    rw [he, mul_assoc, mul_assoc (speed _ _ _ _ _) (spin _)]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (paired U V g s t ht hV hg i x) hn
  have hs := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, sum_add_distrib, (toggle i).sum_comp A, (toggle i).sum_comp B] at hs
  change ∑ x, A x ≤ ∑ x, B x
  linarith only [hs]

theorem endpoint (b : Bool) (hz : ∀ i, z (spin b) i = spin b)
    (hv : sign (V (fun _ => b)) = spin b) :
    Q U V g (spin b) z (spin b) = g * spin b := by
  unfold Q
  rw [sum_eq_single (fun _ => b)]
  · have h : mass z (fun _ => b) (spin b) = 1 := by
      apply prod_eq_one
      intro i _
      unfold atom
      rw [hz]
      cases b <;> norm_num [spin]
    simp [h,potential,hv]
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have h : mass z x (spin b) = 0 := by
      apply prod_eq_zero (mem_univ i)
      unfold atom
      rw [hz]
      cases b <;> cases hxv : x i <;> norm_num [spin] <;> exact hi hxv
    rw [h, zero_mul]
  · simp

/-- Section 2 with the two halves separated. The correction includes
the probability mass, so its formula is continuous even at the endpoints. -/
theorem path
    (hV : ∀ x i, V (update x i false) ≤ V (update x i true))
    (hg : ∀ x, g ≤ U x + |V x|)
    (hz : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ i, z t i ∈ Set.Icc (-1:ℝ) 1)
    (hd : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ i, 0 ≤ dz t i)
    (hder : ∀ t i, HasDerivAt (fun u => z u i) (dz t i) t)
    (hc : ∀ i, Continuous (fun t => dz t i))
    (he : ∀ b i, z (spin b) i = spin b)
    (hv : ∀ b, sign (V (fun _ => b)) = spin b) :
    g ≤ (∑ x, mass z x 0 * U x) +
      ((∫ t in (-1:ℝ)..0, errorTerm U V (-1) z dz t) +
       (∫ t in (0:ℝ)..1, errorTerm U V 1 z dz t))/2 := by
  have cz (i : I) : Continuous (fun t => z t i) :=
    continuous_iff_continuousAt.mpr fun t => (hder t i).continuousAt
  have half (a b s : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      Q U V g s z b - Q U V g s z a ≤ ∫ t in a..b, errorTerm U V s z dz t := by
    have cs : Continuous (slope U V g s z dz) := by
      unfold slope potential mass speed atom
      fun_prop
    have ce : Continuous (errorTerm U V s z dz) := by
      unfold errorTerm correction mass speed atom
      fun_prop
    have hs := cs.intervalIntegrable a b (μ := volume)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Q_deriv U V g s z dz t (hder t)) hs]
    apply intervalIntegral.integral_mono_on hab hs (ce.intervalIntegrable a b)
    intro t ht
    have h : t ∈ Set.Icc (-1:ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
    exact slope_le U V g s z dz t h hV hg (hz t h) (hd t h)
  have h₁ := half (-1) 0 (-1) le_rfl (by norm_num) (by norm_num)
  have h₂ := half 0 1 1 (by norm_num) (by norm_num) le_rfl
  have l := endpoint U V g z false (he false) (hv false)
  have r := endpoint U V g z true (he true) (hv true)
  norm_num [spin] at l r
  have jump : Q U V g 1 z 0 - Q U V g (-1) z 0 = 2 * ∑ x, mass z x 0 * U x := by
    unfold Q potential
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  linarith only [l,r,h₁,h₂,jump]

end ExactSplit
