module
public import Critical.Cover
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

theorem mixture (hp : Parameters p) {m : ℝ} (hm : 0 ≤ m)
    (U R : Fin r → Family k) (i : Fin r) (T : Family k) (d : Disjoint (U i) T)
    (l : ∀ j, m ≤ μ (1-p j) (U j))
    (h : ∀ A : Fin r → PointSet k, k-(univ.biUnion A).card < t →
      A i ∈ U i ∪ T → (∀ j, j ≠ i → A j ∈ U j \ R j) → False) :
    m^(r-1)*μ (1-p i) T ≤ Mn p t k - (∏ j, μ (1-p j) (U j)) + cost p R := by
  let V := Function.update (fun j => U j \ R j) i (U i ∪ T)
  have a := feasible hp (t := t) V (fun A b g => h A b (by simpa [V] using g i)
    fun j e => by simpa [V,e] using g j)
  let y := Function.update (fun j => μ (1-p j) (U j)) i (μ (1-p i) (U i)+μ (1-p i) T)
  have e : μ (1-p i) (V i) = y i := by
    simp only [y,V,Function.update_self,μ,sum_union d]
  have f (j) : μ (1-p j) (V j) ≤ y j ∧ y j ≤ 1 ∧ y j - μ (1-p j) (V j) ≤ μ (1-p j) (R j) := by
    by_cases g : j=i
    · subst j
      rw [← e,sub_self]
      exact ⟨le_rfl,(mass_mem (hp.omit i) _).2,(mass_mem (hp.omit i) _).1⟩
    simp only [V,y,Function.update_of_ne g]
    exact ⟨mass_mono (hp.omit j) sdiff_subset,(mass_mem (hp.omit j) _).2,
      remove_loss (hp.omit j) _ _⟩
  have w : (∏ j, y j) - (∏ j, μ (1-p j) (V j)) ≤ cost p R :=
    (prod_loss (fun j => (mass_mem (hp.omit j) (V j)).1) (fun j => (f j).1)
      (fun j => (f j).2.1) univ).trans (sum_le_sum fun j _ => (f j).2.2)
  have b := prod_one_gain hm l i _ (mass_mem (hp.omit i) T).1
  unfold y at w
  linarith

def Expand (t : ℕ) (X : Cells r k) (c γ : ℝ) : Prop :=
  ∀ A : Fin r → PointSet k, k-(univ.biUnion A).card < t → ∀ i,
    ∃ j, j ≠ i ∧ c*(X i (A i))^γ ≤ 1-X j (A j)

theorem pointwise (hp : Parameters p) {m : ℝ} (hm : 0 ≤ m) (he : 0 < ε)
    (hc : 0 < c) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (w : Expand t X c γ)
    (l : ∀ j, m ≤ μ (1-p j) (big ε (X j))) (i : Fin r) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    m^(r-1)*μ (1-p i) (cut (big ε (X i))ᶜ (fun A => X i A/ε) z) ≤
      Mn p t k - (∏ j, μ (1-p j) (big ε (X j))) +
      ∑ j, μ (1-p j) (cut (big ε (X j)) (fun A => (1-X j A)/(c*ε^γ)) z) := by
  apply mixture hp hm (fun j => big ε (X j))
    (fun j => cut (big ε (X j)) (fun A => (1-X j A)/(c*ε^γ)) z) i _
    (disjoint_left.mpr fun _ a b => mem_compl.mp (mem_filter.mp b).1 a) l
  intro A a b d
  obtain ⟨j,f,g⟩ := w A a i
  obtain ⟨u,v⟩ := mem_sdiff.mp (d j f)
  apply v
  refine mem_filter.mpr ⟨u,le_min ((le_div_iff₀ (by positivity)).mpr ?_) hz.2.le⟩
  have x : z*ε ≤ X i (A i) := by
    rcases mem_union.mp b with b|b
    · exact (mul_le_of_le_one_left he.le hz.2.le).trans ((big_mem _ _).mp b).le
    exact (le_div_iff₀ he).mp ((mem_filter.mp b).2.trans (min_le_left _ _))
  have y : z ≤ z^γ := by
    simpa using rpow_le_rpow_of_exponent_ge hz.1 hz.2.le hg.2.le
  calc
    _ ≤ z^γ*(c*ε^γ) := mul_le_mul_of_nonneg_right y (by positivity)
    _ = c*(z*ε)^γ := by rw [mul_rpow hz.1.le he.le]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg hz.1.le he.le) x hg.1.le) hc.le).trans g

theorem averaged (hp : Parameters p) {m : ℝ} (hm : 0 ≤ m) (he : 0 < ε)
    (hc : 0 < c) (hg : γ ∈ Set.Ioo (0:ℝ) 1) (w : Expand t X c γ)
    (hx : ∀ i A, X i A ∈ Set.Icc (0:ℝ) 1)
    (l : ∀ j, m ≤ μ (1-p j) (big ε (X j))) (i : Fin r) :
    m^(r-1)*(smallMass (1-p i) ε (X i)/ε) ≤
      Mn p t k - (∏ j, μ (1-p j) (big ε (X j))) +
      (∑ j, deficitMass (1-p j) ε (X j))/(c*ε^γ) := by
  let u := fun z => μ (1-p i) (cut (big ε (X i))ᶜ (fun A => X i A/ε) z)
  let v := fun j z => μ (1-p j) (cut (big ε (X j)) (fun A => (1-X j A)/(c*ε^γ)) z)
  let a := Mn p t k - (∏ j, μ (1-p j) (big ε (X j)))
  have b : IntervalIntegrable u volume 0 1 := cut_int (hp.omit i) _ _
  have d (j) (_ : j ∈ univ) : IntervalIntegrable (v j) volume 0 1 := cut_int (hp.omit j) _ _
  have e : IntervalIntegrable (fun z => ∑ j, v j z) volume 0 1 := by
    rw [show (fun z => ∑ j, v j z) = ∑ j, v j by ext; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ d
  have g := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
    (f := fun z => m^(r-1)*u z) (g := fun z => a + ∑ j, v j z)
    (b.const_mul _) (intervalIntegrable_const.add e) (fun _ z => pointwise hp hm he hc hg w l i z)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const e,
    intervalIntegral.integral_finsetSum d,intervalIntegral.integral_const,sub_zero,one_smul] at g
  have h : (∫ z in (0:ℝ)..1, u z) = smallMass (1-p i) ε (X i)/ε := by
    unfold u smallMass
    rw [cut_mean (hp.omit i) _ _ (fun A _ => div_nonneg (hx i A).1 he.le),sum_div]
    refine sum_congr rfl fun A ha => ?_
    rw [min_eq_left ((div_le_one he).mpr (le_of_not_gt fun z => mem_compl.mp ha ((big_mem _ _).mpr z))),
      mul_div_assoc]
  rw [h] at g
  refine g.trans (add_le_add le_rfl ?_)
  rw [sum_div]
  refine sum_le_sum fun j _ => ?_
  unfold v deficitMass
  rw [cut_mean (hp.omit j) _ _ (fun A _ => div_nonneg (sub_nonneg.mpr (hx j A).2) (by positivity)),sum_div]
  refine sum_le_sum fun A _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (wt_pos (hp.omit j) _ _).le
end Critical.Cert
