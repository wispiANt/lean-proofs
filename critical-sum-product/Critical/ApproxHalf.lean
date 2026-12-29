module
public import Critical.Greedy
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real CrossMany
namespace Critical.TwoRow
variable {k l r : ℕ} {x α : ℝ}

def stitch (D : Family k) (f : PointSet k → Family l) : Family (k+l) :=
  univ.filter fun X => front l X ∈ D ∧ back k X ∈ f (front l X)

theorem stitch_down {D : Family k} (d : Downward D) {f : PointSet k → Family l}
    (g : ∀ A, Downward (f A)) (q : ∀ A ∉ peaks D, f A = univ) :
    Downward (stitch D f) := by
  intro X hX Y hY
  have a : front l Y ⊆ front l X := fun i hi => mem_filter.mpr
    ⟨mem_univ _,hY (mem_filter.mp hi).2⟩
  have b : back k Y ⊆ back k X := fun i hi => mem_filter.mpr
    ⟨mem_univ _,hY (mem_filter.mp hi).2⟩
  obtain ⟨u,w⟩ := (mem_filter.mp hX).2
  refine mem_filter.mpr ⟨mem_univ _,d _ u _ a,?_⟩
  by_cases e : front l Y ∈ peaks D
  · rw [← (mem_filter.mp e).2 _ u a]
    exact g _ _ w _ b
  rw [q _ e]
  exact mem_univ _

theorem stitch_mass (D : Family k) {f : PointSet k → Family l}
    (q : ∀ A ∉ peaks D, f A = univ) (x : ℝ) :
    μ x (stitch D f) = μ x D-∑ A ∈ peaks D, atomMass x A*(1-μ x (f A)) := by
  have e (A) : fiber (stitch D f) A = if A ∈ D then f A else ∅ := by
    ext B; by_cases h : A ∈ D <;> simp [stitch,h]
  rw [mass_split]
  simp only [e,apply_ite (μ x),show μ x (∅ : Family l) = 0 by simp [μ],mul_ite,mul_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter]
  have s : peaks D ⊆ D := filter_subset _ _
  rw [sum_subset s (f := fun A => atomMass x A*(1-μ x (f A))) (fun A _ h => by simp [q A h,mass_univ]),
    μ,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  unfold atomMass; ring

theorem approximate (hx : x ∈ Set.Ioo (0:ℝ) 1) (u : x ≤ 1/2)
    {m : ℕ} (hm : 2*(m:ℝ)*(1-x)^(k/2) ≤ 1) (h : (1-x)^m ≤ x^l) :
    ∃ D : Family (k+l), Downward D ∧ μ x D-1/2 ∈ Set.Icc 0 (x^l) := by
  obtain ⟨D,d,s,v,w⟩ := minimal_half hx u k
  have a := sub_pos.mpr hx.2
  have b : m ≤ (peaks D).card := by
    have y := peak_cover hx s
    have j : (m:ℝ) ≤ (peaks D).card := by
      apply le_of_mul_le_mul_right _ (pow_pos a (k/2))
      linarith
    exact_mod_cast j
  have z : (μ x D-1/2)*(1-x)^(peaks D).card ≤ x^l := by
    apply le_trans (mul_le_of_le_one_left (pow_nonneg a.le _) (by linarith [(mass_mem hx D).2]))
    exact (pow_le_pow_of_le_one a.le (by linarith [hx.1]) b).trans h
  obtain ⟨f,g,q,y⟩ := greedy hx (peaks D) (sub_nonneg.mpr v) w z
  refine ⟨_,stitch_down d g q,?_⟩
  rw [stitch_mass D q,sub_right_comm]
  exact y

theorem half_uniform (ha : 0 < α) (h : α ≤ 1/2) :
    ∃ b : ℕ, ∀ k l : ℕ, 2*(b:ℝ)*l*(1-α)^(k/2) ≤ 1 →
      ∀ x ∈ Set.Icc α (1/2:ℝ), ∃ D : Family (k+l), Downward D ∧
        μ x D-1/2 ∈ Set.Icc 0 (x^l) := by
  have c : 0 ≤ 1-α := by linarith
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one ha (by linarith : 1-α < 1)
  refine ⟨b,fun k l v x hx => ?_⟩
  have e : 0 ≤ 1-x := by linarith [hx.2]
  have a : 1-x ≤ 1-α := by linarith [hx.1]
  apply approximate (m := b*l) ⟨ha.trans_le hx.1,by linarith [hx.2]⟩ hx.2
  · rw [Nat.cast_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e a _) (by positivity)).trans v
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg e _) ((pow_le_pow_left₀ e a b).trans (hb.le.trans hx.1)) _

theorem dual_lower {p : Fin r → ℝ} (hp : Parameters p) {i j : Fin r} (ne : i ≠ j)
    {D : Family k} (d : Downward D) :
    (1/4-(μ (1-p i) D-1/2)^2) * (∏ a ∈ One.rest i j, p a)^k ≤ M p 1 := by
  have e := (score_le_Mn hp (One.paired_cross ne d)).trans (Mn_le_M hp 1 _)
  rw [One.paired_value ne] at e
  apply le_trans _ e
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (prod_nonneg fun a _ => (hp.valid a).1.le) _)
  have m := One.decreasing_mass (hp.omit i) (hp.valid j) (One.pair hp ne) d
  linarith [mul_le_mul_of_nonneg_left m (mass_mem (hp.omit i) D).1]
end Critical.TwoRow
