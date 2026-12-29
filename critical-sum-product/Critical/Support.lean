module
public import Critical.Certificate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

def outside (e : Fin s ↪ Fin r) := (univ.map e)ᶜ

structure Support (e : Fin s ↪ Fin r) (p : Fin r → ℝ) : Prop where
  rows : Parameters (p ∘ e)
  off : ∀ i ∈ outside e, p i = 1

def restrict (e : Fin s ↪ Fin r) (P : Data r) : Data s := fun k i => P k (e i)
def added {α : Type} (e : Fin s ↪ Fin r) (v : Fin s → α) (w : Fin r → α) :=
  Function.extend e v w

@[simp] theorem added_on {α : Type} (v : Fin s → α) (w : Fin r → α) (i) :
    added e v w (e i) = v i := e.injective.extend_apply _ _ _

theorem added_off {α : Type} (v : Fin s → α) (w : Fin r → α) {i} (hi : i ∈ outside e) :
    added e v w i = w i := by
  apply Function.extend_apply'
  rintro ⟨j,rfl⟩
  exact mem_compl.mp hi (mem_map.mpr ⟨j,mem_univ _,rfl⟩)

@[to_additive]
theorem split_prod {α : Type} [CommMonoid α] (e : Fin s ↪ Fin r) (v : Fin r → α) :
    (∏ i, v i) = (∏ i, v (e i)) * ∏ j ∈ outside e, v j := by
  rw [← prod_mul_prod_compl (univ.map e),prod_map]; rfl

theorem extend_cross {F : Fin s → Family k} (h : Cross t F) (e : Fin s ↪ Fin r) :
    Cross t (added e F (fun _ => {univ})) := by
  intro Y y
  refine (h (fun i => Y (e i)) (fun i => by simpa using y (e i))).trans (card_le_card ?_)
  intro x g
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  by_cases b : j ∈ univ.map e
  · obtain ⟨i,_,rfl⟩ := mem_map.mp b
    exact (mem_filter.mp g).2 i
  have q := y j
  rw [added_off _ _ (show j ∈ outside e from mem_compl.mpr b),mem_singleton] at q
  rw [q]; exact mem_univ _

theorem extended_score (h : Support e p) (F : Fin s → Family k) :
    score p (added e F (fun _ => {univ})) = score (p ∘ e) F := by
  unfold score
  rw [split_prod e]
  have w (i) (hi : i ∈ outside e) : μ (p i) (added e F (fun _ => {univ}) i) = 1 := by
    rw [added_off _ _ hi,h.off _ hi]
    simp [μ]
  rw [prod_eq_one w,mul_one]
  simp

theorem lower_limit (h : Support e p) (ha : ∀ n, Parameters (a n))
    (l : Tendsto a atTop (𝓝 p)) {v : ℝ} (g : Tendsto (fun n => M (a n) t) atTop (𝓝 v)) :
    M (p ∘ e) t ≤ v := by
  apply ciSup_le
  intro k
  obtain ⟨F,b,w⟩ := Mn_realized h.rows t (k+t)
  rw [← w,← extended_score h]
  let D := added e F (fun _ => {univ})
  have u : Continuous (fun q : Fin r → ℝ => score q D) := by unfold score μ; fun_prop
  exact le_of_tendsto_of_tendsto' ((u.tendsto p).comp l) g fun n =>
    (score_le_Mn (ha n) (extend_cross b e)).trans (Mn_le_M (ha n) _ _)

theorem max_lower (hp : Parameters p) (t : ℕ) : (1/2:ℝ)^r ≤ M p t := by
  simpa only [gaussian,normalMass,zero_div,Phi_half,prod_const,card_univ,Fintype.card_fin]
    using (gaussian_le_G (c := fun _ => 0) (by simp) p).trans (G_le_M hp t)

theorem empty_lower (hp : Parameters p) (h : Admissible p t P) (b : root P = M p t)
    (k : ℕ) (i) : (1/2:ℝ)^r ≤ P k i ∅ := by
  have g : root P ≤ P 0 i ∅ := prod_coord (x := fun j => P 0 j ∅) (fun j => h.cube.1 _ _ _)
    (fun j => h.cube.2 _ _ _) i
  refine ((max_lower hp t).trans (b.ge.trans g)).trans ?_
  rw [h.law.base k]
  have w : ∑ A : PointSet k, atomMass (1-p i) A = 1 := mass_univ _ _
  calc
    _ ≤ ∑ A : PointSet k, atomMass (1-p i) A * P k i ∅ :=
      sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ((h.order k).1 i (empty_subset A))
        (wt_pos (hp.omit i) k A.card).le
    _ = _ := by rw [← sum_mul,w,one_mul]
end Critical.Face
