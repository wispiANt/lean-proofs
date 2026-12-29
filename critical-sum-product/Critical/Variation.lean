module
public import Critical.Warp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {u : Cells r d} {b h : ℝ}

def Allowed (t : ℕ) (u : Cells r d) :=
  ∀ A : Fin r → PointSet d, d-(univ.biUnion A).card < t → (∑ i, u i (A i)) ≤ 0

theorem warp_cone (hp : Parameters p) {x v : Fin r → ℝ} (hx : ∀ i, x i ∈ unitMass)
    (w : Cone p x) (ha : 0 < a) (hh : 0 ≤ h) (g : ∑ i, v i ≤ 0) :
    Cone p (fun i => warp a (h*(v i/σ (p i))) (x i)) := by
  by_cases z : ∃ i, x i = 0
  · obtain ⟨i,e⟩ := z
    exact cone_zero (i := i) (by simp [warp,e,interiorMass]) p
  push Not at z
  have m := w.interior hp (fun i => lt_of_le_of_ne (hx i).1 (z i).symm) (fun i => (hx i).2)
  apply cone_real hp (fun i => a*quant p x i+h*v i)
  · intro i
    rw [warp,ite_eq_left (m i),normalMass,quant,add_div,← mul_div_assoc]
    have l := (sigma_pos (hp.valid i)).ne'
    congr 1
    field_simp
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (w.total hp m))
    (mul_nonpos_of_nonneg_of_nonpos hh g)

theorem warp_finite (hp : Parameters p) (g : Allowed t u) (ha : 0 < a) (hh : 0 ≤ h)
    (dk : d ≤ k) {Y : Cells r k} (hy : Y ∈ Set.Icc 0 1) (w : tests p t Y) :
    (∏ i, ∫ x, warp a (h*(u i (pref d x)/σ (p i))) (Y i (pref k x)) ∂law (p i)) ≤ M p t := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le dk
  let Z : Cells r (d+l) := fun i A => warp a (h*(u i (front l A)/σ (p i))) (Y i A)
  have f (i A) : Z i A ∈ unitMass := warp_mem _ _ ⟨hy.1 _ _ ,hy.2 _ _⟩
  have c : tests p t Z := by
    intro A m
    refine warp_cone hp (v := fun i => u i (front l (A i)))
      (fun i => ⟨hy.1 _ _,hy.2 _ _⟩) (w A m) ha hh (g _ ?_)
    have e := glue_biUnion (fun i => front l (A i)) (fun i => back d (A i))
    simp only [glue_split] at e
    rw [e,glue_card] at m
    have := card_finset_fin_le (univ.biUnion fun i => back d (A i))
    omega
  refine le_trans (le_of_eq ?_) ((objective_le_L hp
    ⟨fun i A => (f i A).1,fun i A => (f i A).2⟩ c).trans (L_le_M hp _ _))
  refine prod_congr rfl fun i _ => ?_
  simpa only [Z,pref_front] using integral_pref (hp.valid i) (Z i)

theorem warp_meas {Y V : Ω → ℝ} (y : Measurable Y) (v : Measurable V) (a : ℝ) :
    Measurable (fun x => warp a (V x) (Y x)) :=
  Measurable.ite (y measurableSet_Ioo)
    (Phi_cont.measurable.comp ((measurable_const.mul (inv_meas.comp y)).add v)) y

def perturbed (p : Fin r → ℝ) (P : Data r) (u : Cells r d) (b h : ℝ) (i : Fin r) :=
  ∫ x, warp (1+h*b) (h*(u i (pref d x)/σ (p i))) (terminal p P i x) ∂law (p i)

theorem variation (hp : Parameters p) (v : Admissible p t P) (g : Allowed t u)
    (ha : 0 < 1+h*b) (hh : 0 ≤ h) : (∏ i, perturbed p P u b h i) ≤ M p t := by
  obtain ⟨n,Y,c,l,w,z⟩ := trimmed hp v
  let F := fun k i x => warp (1+h*b) (h*(u i (pref d x)/σ (p i))) (Y k i (pref (n k) x))
  have a (i) : Tendsto (fun k => ∫ x, F k i x ∂law (p i)) atTop (𝓝 (perturbed p P u b h i)) := by
    have m (k x) : Y k i (pref (n k) x) ∈ unitMass := ⟨(l k).1 _ _,(l k).2 _ _⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (warp_meas (continuous_pref (Y k i)).measurable
        (measurable_const.mul ((continuous_pref (u i)).measurable.div_const _)) _).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun x => ?_
      have f : F k i x ∈ unitMass := warp_mem _ _ (m k x)
      rw [Real.norm_of_nonneg f.1]; exact f.2
    filter_upwards [z i] with x hx
    exact warp_limit ha (fun k => m k x) hx
  apply le_of_tendsto (tendsto_finsetProd univ fun i _ => a i)
  filter_upwards [c.tendsto_atTop.eventually (eventually_ge_atTop d)] with k hk
  exact warp_finite hp g ha hh hk (l k) (w k)
end Critical.Contact
