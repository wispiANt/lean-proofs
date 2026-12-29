module
public import Critical.Active
public import Critical.Half
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real
namespace Critical.TwoRow
variable {k l : ℕ} {x : ℝ} {D : Family k}

def peaks (D : Family k) := D.filter fun A => ∀ B ∈ D, A ⊆ B → B = A

theorem lower_ball (hx : x ∈ Set.Ioo (0:ℝ) 1) (u : x ≤ 1/2) (k : ℕ) :
    1/2 ≤ μ x (ball (univ : PointSet k) (k/2)) := by
  let H := ball (univ : PointSet k) (k/2)
  have h : Downward H := by
    intro A hA B hB
    simp [H] at hA ⊢
    exact (card_le_card hB).trans hA
  have s : One.partner H ⊆ H := by
    intro A hA
    simp [H,One.partner,card_compl] at hA ⊢
    omega
  have y : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have a := mass_mono y s
  rw [One.partner_mass,show (1:ℝ)-1/2 = 1/2 by norm_num] at a
  exact le_trans (by linarith : 1/2 ≤ μ (1/2) H) (One.decreasing_mass hx y u h)

theorem minimal_half (hx : x ∈ Set.Ioo (0:ℝ) 1) (u : x ≤ 1/2) (k : ℕ) :
    ∃ D : Family k, Downward D ∧ D ⊆ ball univ (k/2) ∧ 1/2 ≤ μ x D ∧
      ∀ A ∈ peaks D, μ x D-1/2 ≤ atomMass x A := by
  classical
  let H := ball (univ : PointSet k) (k/2)
  let T := univ.filter fun D : Family k => Downward D ∧ D ⊆ H ∧ 1/2 ≤ μ x D
  have h : Downward H := by
    intro A hA B hB
    simp [H] at hA ⊢
    exact (card_le_card hB).trans hA
  obtain ⟨D,d,m⟩ := exists_min_image T card ⟨H,mem_filter.mpr
    ⟨mem_univ _,h,Subset.rfl,lower_ball hx u k⟩⟩
  obtain ⟨f,g,w⟩ := (mem_filter.mp d).2
  refine ⟨D,f,g,w,fun A hA => ?_⟩
  obtain ⟨a,b⟩ := mem_filter.mp hA
  have l : Downward (D.erase A) := by
    intro B hB C hC
    obtain ⟨ne,v⟩ := mem_erase.mp hB
    exact mem_erase.mpr ⟨fun e => ne (b B v (e ▸ hC)),f B v C hC⟩
  have e : μ x D = atomMass x A+μ x (D.erase A) :=
    (add_sum_erase _ (atomMass x) a).symm
  by_contra! z
  exact (card_erase_lt_of_mem a).not_ge (m _ (mem_filter.mpr
    ⟨mem_univ _,l,(erase_subset _ _).trans g,by linarith⟩))

theorem mass_union_bound {ι : Type} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (I : Finset ι) (U : ι → Family k) : μ x (I.biUnion U) ≤ ∑ i ∈ I, μ x (U i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have a : μ x (U i ∪ I.biUnion U) + μ x (U i ∩ I.biUnion U) =
        μ x (U i)+μ x (I.biUnion U) := sum_union_inter
    linarith [(mass_mem hx (U i ∩ I.biUnion U)).1]

theorem peak_cover (hx : x ∈ Set.Ioo (0:ℝ) 1) (s : D ⊆ ball univ (k/2)) :
    μ x D ≤ (peaks D).card * (1-x)^(k/2) := by
  have c : D ⊆ (peaks D).biUnion powerset := by
    intro A hA
    obtain ⟨B,hB,v⟩ := exists_max_image (D.filter (A ⊆ ·)) card
      ⟨A,mem_filter.mpr ⟨hA,Subset.rfl⟩⟩
    obtain ⟨b,e⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨b,fun C hC l =>
      (eq_of_subset_of_card_le l (v C (mem_filter.mpr ⟨hC,e.trans l⟩))).symm⟩,mem_powerset.mpr e⟩
  refine (mass_mono hx c).trans ?_
  calc
    _ ≤ ∑ A ∈ peaks D, μ x A.powerset := by
      exact mass_union_bound hx _ _
    _ ≤ ∑ _A ∈ peaks D, (1-x)^(k/2) := by
      apply sum_le_sum
      intro A hA
      have y := s (mem_filter.mp hA).1
      simp at y
      have a := Face.free_mass (1-x) Aᶜ
      rw [sub_sub_cancel,compl_compl,card_compl,Fintype.card_fin] at a
      rw [a]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]) (by omega)
    _ = _ := by rw [sum_const,nsmul_eq_mul]
end Critical.TwoRow
