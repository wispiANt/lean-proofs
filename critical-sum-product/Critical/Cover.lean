module
public import Critical.Cut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

def mid (ε η : ℝ) (f : PointSet k → ℝ) := (big ε f).filter fun A => f A ≤ 1-η

def Hits (t : ℕ) (V R : Fin r → Family k) : Prop :=
  (∀ i, R i ⊆ V i) ∧ ∀ A : Fin r → PointSet k, k-(univ.biUnion A).card < t →
    (∀ i, A i ∈ V i) → ∃ i, A i ∈ R i

def cost (p : Fin r → ℝ) (R : Fin r → Family k) := ∑ i, μ (1-p i) (R i)

theorem cheapest (hp : Parameters p) (V : Fin r → Family k) (t : ℕ) :
    ∃ R, Hits t V R ∧ ∀ S, Hits t V S → cost p R ≤ cost p S := by
  classical
  let i : Fin r := ⟨0,by have := hp.rows; omega⟩
  have a : Hits t V V := ⟨fun _ => Subset.rfl,fun _ _ h => ⟨i,h i⟩⟩
  obtain ⟨R,h,g⟩ := exists_min_image (univ.filter (Hits t V)) (cost p)
    ⟨V,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  exact ⟨R,(mem_filter.mp h).2,fun S b => g S (mem_filter.mpr ⟨mem_univ _,b⟩)⟩

theorem feasible (hp : Parameters p) (U : Fin r → Family k)
    (h : ∀ A : Fin r → PointSet k, k-(univ.biUnion A).card < t → (∀ i, A i ∈ U i) → False) :
    (∏ i, μ (1-p i) (U i)) ≤ Mn p t k := by
  have a : Cross t (fun i => dual (U i)) := by
    intro X hx
    rw [show (univ.filter fun x => ∀ i, x ∈ X i) =
      (univ.biUnion fun i => (X i)ᶜ)ᶜ by ext; simp,card_compl,Fintype.card_fin]
    exact le_of_not_gt fun u => h _ u (fun i => mem_dual.mp (hx i))
  have b := score_le_Mn hp a
  unfold CrossMany.score at b
  refine le_trans (le_of_eq (prod_congr rfl fun i _ => ?_)) b
  rw [← mass_dual (p i),dual_dual]

theorem remove_loss (hq : s ∈ Set.Ioo (0:ℝ) 1) (U R : Family k) :
    μ s U - μ s (U \ R) ≤ μ s R := by
  have a := mass_mono hq (inter_subset_right (s₁ := U) (s₂ := R))
  rw [show U \ R = U \ (U ∩ R) by ext; simp]
  have e : μ s (U \ (U ∩ R)) + μ s (U ∩ R) = μ s U :=
    sum_sdiff (inter_subset_left)
  linarith

def Reverse (p : Fin r → ℝ) (t : ℕ) (X : Cells r k) : Prop :=
  ∀ A : Fin r → PointSet k, k-(univ.biUnion A).card < t → ∀ i,
    (∏ j ∈ univ.erase i, (X j (A j))^(1/(1-p i))) ≤ 1-X i (A i)

theorem remove_cover (hp : Parameters p) (he : 0 < ε)
    (ha : ∀ i, η ≤ (ε^(1/(1-p i)))^(r-1)) (w : Reverse p t X)
    {R : Fin r → Family k} (u : Hits t (fun i => mid ε η (X i)) R) :
    (∏ i, μ (1-p i) (big ε (X i))) ≤ Mn p t k + cost p R := by
  let U := fun i => big ε (X i) \ R i
  have a : (∏ i, μ (1-p i) (U i)) ≤ Mn p t k := by
    apply feasible hp
    intro A h m
    have b (i) := (mem_sdiff.mp (m i)).1
    suffices v : ∀ i, A i ∈ mid ε η (X i) by
      obtain ⟨i,d⟩ := u.2 A h v
      exact (mem_sdiff.mp (m i)).2 d
    intro i
    refine mem_filter.mpr ⟨b i,?_⟩
    have g := prod_le_prod₀ (s := univ.erase i) (fun _ _ => rpow_nonneg he.le (1/(1-p i)))
      (fun j _ => rpow_le_rpow he.le ((big_mem _ _).mp (b j)).le (one_div_pos.mpr (hp.omit i).1).le)
    rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at g
    linarith [w A h i,ha i]
  have d := prod_loss (fun i => (mass_mem (hp.omit i) (U i)).1)
    (y := fun i => μ (1-p i) (big ε (X i))) (fun i => mass_mono (hp.omit i) sdiff_subset)
    (fun i => (mass_mem (hp.omit i) _).2) univ
  have e := d.trans (sum_le_sum fun i _ => remove_loss (hp.omit i) _ (R i))
  unfold cost
  linarith
end Critical.Cert
