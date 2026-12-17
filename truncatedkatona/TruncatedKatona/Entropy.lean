module
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open Finset Real
noncomputable section
namespace CubeEntropy
variable {α : Type*} [DecidableEq α]

def A (f : Finset α → ℝ) (z : Finset α) := ∑ i ∈ z, f (z.erase i)

def C (f : Finset α → ℝ) (z : Finset α) :=
  ∑ i ∈ z, f (z.erase i) * (1 + log (f z) - log (f (z.erase i)))

def E (f : Finset α → ℝ) (z : Finset α) :=
  (A f z)^2 / f z +
    ∑ i ∈ z, A f (z.erase i) * (log (f z) - log (f (z.erase i)))

lemma scalar {a b d v : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hv : 0 < v) :
    0 ≤ b*d/a + v*(log a - log b - (1 + log d - log v)) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < b*d/(v*a) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hb.ne' hd.ne',
    Real.log_mul hv.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hv.le
  rw [mul_sub, mul_sub, show v * (b*d/(v*a)) = b*d/a by field_simp] at h'
  linarith

lemma swap (z : Finset α) (k : α → α → ℝ) :
    ∑ i ∈ z, ∑ j ∈ z.erase i, k i j = ∑ i ∈ z, ∑ j ∈ z.erase i, k j i := by
  simp only [← Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [ne_comm]

lemma offdiag (f : Finset α → ℝ) (z : Finset α) (hf : ∀ w, 0 < f w) :
    ∑ i ∈ z, (f (z.erase i))^2 / f z ≤ E f z - A (C f) z := by
  let b := fun i => f (z.erase i)
  let v := fun i j => f ((z.erase i).erase j)
  have sq : (A f z)^2 / f z =
      ∑ i ∈ z, (b i)^2 / f z + ∑ i ∈ z, ∑ j ∈ z.erase i, b i*b j / f z := by
    rw [← sum_add_distrib, pow_two, A, sum_mul, sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, sum_div, ← add_sum_erase _ _ hi, pow_two]
  have sw : ∑ i ∈ z, ∑ j ∈ z.erase i, v i j * (1 + log (b i) - log (v i j)) =
      ∑ i ∈ z, ∑ j ∈ z.erase i, v i j * (1 + log (b j) - log (v i j)) := by
    rw [swap]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold v; rw [erase_right_comm]
  unfold E
  rw [sq, add_assoc, add_sub_assoc]
  apply le_add_of_nonneg_right
  change 0 ≤ _ + _ - ∑ i ∈ z, ∑ j ∈ z.erase i, v i j * (1 + log (b i) - log (v i j))
  rw [sw]
  simp only [A, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have h := scalar (hf z) (hf (z.erase i)) (hf (z.erase j)) (hf ((z.erase i).erase j))
  dsimp [v,b]
  linarith

lemma curvature (f : Finset α → ℝ) (z : Finset α) (hf : ∀ w, 0 < f w) (c : ℝ) :
    2*c*A f z - c^2*z.card*f z ≤ E f z - A (C f) z := by
  apply le_trans _ (offdiag f z hf)
  rw [A, mul_sum, mul_comm (c^2), mul_assoc (z.card : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => (le_div_iff₀ (hf z)).2 ?_
  nlinarith [sq_nonneg (f (z.erase i) - c * f z)]

variable [Fintype α]

def B (g : Finset α → ℝ) (w : Finset α) := ∑ i ∈ wᶜ, g (insert i w)

lemma adjoint (f g : Finset α → ℝ) :
    ∑ w, B g w * f w = ∑ z, g z * A f z := by
  simp only [A, B, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
  · intro p _
    simp
  · rintro ⟨w,i⟩ hw ⟨z,j⟩ hz he
    simp at hw hz he
    obtain ⟨he, rfl⟩ := he
    have h := congrArg (fun s : Finset α => s.erase i) he
    simp [hw, hz] at h
    simp [h]
  · rintro ⟨z,i⟩ hz
    simp at hz
    exact ⟨⟨z.erase i,i⟩, by simp, by simp [insert_erase hz]⟩
  · rintro ⟨w,i⟩ hw
    simp at hw
    simp [hw]

def F (f g : Finset α → ℝ) := ∑ z, g z * (f z * log (f z))

def G (f g : Finset α → ℝ) := ∑ z, g z * C f z

def K (f g : Finset α → ℝ) := ∑ z, g z * (E f z - A (C f) z)

variable {f g : ℝ → Finset α → ℝ} {t : ℝ}

lemma product_sum {p : ℝ → Finset α → ℝ} {q : Finset α → ℝ}
    (hp : ∀ z, HasDerivAt (fun u => p u z) (q z) t)
    (hg : ∀ z, HasDerivAt (fun u => g u z) (-B (g t) z) t) :
    HasDerivAt (fun u => ∑ z, g u z * p u z) (∑ z, g t z * (q z - A (p t) z)) t := by
  have h := HasDerivAt.fun_sum (u := univ) (fun z _ => (hg z).mul (hp z))
  simp only [neg_mul, sum_add_distrib, sum_neg_distrib, adjoint] at h
  simp only [mul_sub, sum_sub_distrib]
  rw [sub_eq_add_neg, add_comm]
  exact h

lemma first (hf : ∀ z, HasDerivAt (fun u => f u z) (A (f t) z) t)
    (hg : ∀ z, HasDerivAt (fun u => g u z) (-B (g t) z) t)
    (hpos : ∀ z, 0 < f t z) :
    HasDerivAt (fun u => F (f u) (g u)) (G (f t) (g t)) t := by
  have h := product_sum (p := fun u z => f u z * log (f u z))
      (q := fun z => A (f t) z * (1 + log (f t z))) (by
        intro z
        convert (hf z).mul ((hf z).log (hpos z).ne') using 1
        have := hpos z
        field_simp
        ring) hg
  unfold G
  simp only [A, sum_mul, ← sum_sub_distrib, ← mul_sub] at h
  exact h

omit [Fintype α] in
lemma deriv_C (hf : ∀ z, HasDerivAt (fun u => f u z) (A (f t) z) t)
    (hpos : ∀ z, 0 < f t z) (z : Finset α) :
    HasDerivAt (fun u => C (f u) z) (E (f t) z) t := by
  unfold E
  rw [pow_two, mul_div_assoc, show A (f t) z * _ = ∑ i ∈ z, f t (z.erase i) *
      (A (f t) z / f t z) from sum_mul _ _ _, ← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hf (z.erase i)).mul ((((hf z).log (hpos z).ne').const_add 1).sub
    ((hf (z.erase i)).log (hpos _).ne')) using 1
  simp only [Pi.sub_apply]
  have := hpos (z.erase i)
  have := hpos z
  field_simp
  ring

lemma second (hf : ∀ z, HasDerivAt (fun u => f u z) (A (f t) z) t)
    (hg : ∀ z, HasDerivAt (fun u => g u z) (-B (g t) z) t)
    (hpos : ∀ z, 0 < f t z) :
    HasDerivAt (fun u => G (f u) (g u)) (K (f t) (g t)) t :=
  product_sum (p := fun u => C (f u)) (q := E (f t)) (deriv_C hf hpos) hg

lemma bound (f g : Finset α → ℝ) (hf : ∀ z, 0 < f z) (hg : ∀ z, 0 < g z) (c : ℝ) :
    ∑ z, g z * (2*c*A f z - c^2*z.card*f z) ≤ K f g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (curvature f z hf c) (hg z).le

def rev (f : Finset α → ℝ) (z : Finset α) := f zᶜ

lemma A_rev (g : Finset α → ℝ) (z : Finset α) : A (rev g) zᶜ = B g z := by
  simp only [A, rev, compl_erase, compl_compl, B]

lemma reindex (k : Finset α → ℝ) : ∑ z, k z = ∑ z, k zᶜ :=
  sum_bij' (fun z _ => zᶜ) (fun z _ => zᶜ) (by simp) (by simp) (by simp) (by simp) (by simp)

lemma combined (f g : Finset α → ℝ) (hf : ∀ z, 0 < f z) (hg : ∀ z, 0 < g z) (c : ℝ) :
    4*c*(∑ z, g z * A f z) - c^2*Fintype.card α*(∑ z, g z * f z) ≤
      K f g + K (rev g) (rev f) := by
  have h := bound (rev g) (rev f) (fun z => hg zᶜ) (fun z => hf zᶜ) c
  rw [reindex] at h
  simp only [A_rev, rev, compl_compl] at h
  apply le_trans _ (add_le_add (bound f g hf hg c) h)
  have hflux := adjoint f g
  rw [show 4*c*(∑ z, g z * A f z) = 2*c*(∑ z, g z * A f z) + 2*c*(∑ z, B g z * f z)
    by rw [hflux]; ring]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  have hz : (Fintype.card α : ℝ) = z.card + (zᶜ.card : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl z).symm
  rw [hz]
  exact le_of_eq (by ring)

lemma normalized (f g : Finset α → ℝ) (hf : ∀ z, 0 < f z) (hg : ∀ z, 0 < g z)
    (hm : ∑ z, g z * f z = 1) {D : ℝ} (hd : ∑ z, g z * A f z = D) :
    4*D^2/Fintype.card α ≤ K f g + K (rev g) (rev f) := by
  have h := combined f g hf hg (2*D/Fintype.card α)
  rw [hm, hd] at h
  apply le_trans _ h
  by_cases hn : (Fintype.card α : ℝ) = 0
  · simp [hn]
  exact le_of_eq (by field_simp; ring)

end CubeEntropy
