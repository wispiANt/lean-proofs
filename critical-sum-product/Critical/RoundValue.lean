module
public import Critical.RoundHead
public import Critical.Half
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF CrossMany Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {p : Fin r → ℝ} {i j : Fin r} {f : PointSet k → ℝ}

def roundedTuple (i j : Fin r) (f : PointSet k → ℝ) (m : Fin r) : Family k :=
  if m = i then rounded f else if m = j then One.partner (rounded f)
  else (strong f)ᶜ.powerset

theorem roundedTuple_cross (ne : i ≠ j) (h : Antitone f) :
    Cross 1 (fun m => dual (roundedTuple i j f m)) := by
  intro X hx
  have u : (X i)ᶜ ∈ rounded f := by simpa [roundedTuple] using hx i
  have v : X j ∉ rounded f := by simpa [roundedTuple,ne.symm,One.partner] using hx j
  by_contra! w
  apply v
  have b : X j ∩ strong f ⊆ (X i)ᶜ := by
    intro a ha
    obtain ⟨c,d⟩ := mem_inter.mp ha
    rw [mem_compl]
    intro l
    have m : ∀ z, a ∈ X z := by
      intro z
      by_cases e : z = i
      · exact e.symm ▸ l
      by_cases g : z = j
      · exact g.symm ▸ c
      have y : (X z)ᶜ ⊆ (strong f)ᶜ := by simpa [roundedTuple,e,g] using hx z
      by_contra t
      exact mem_compl.mp (y (mem_compl.mpr t)) d
    exact w.not_ge (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,m⟩⟩)
  simpa [rounded,inter_assoc] using rounded_down h _ u _ b

theorem roundedTuple_bound (hp : Parameters p) (ne : i ≠ j) (h : Antitone f) :
    μ (1-p i) (rounded f)*(1-μ (p j) (rounded f))*
      (∏ m ∈ One.rest i j, (p m)^(strong f).card) ≤ M p 1 := by
  have b := (score_le_Mn hp (roundedTuple_cross ne h)).trans (Mn_le_M hp _ _)
  unfold score at b
  simp only [← mass_dual (p _),dual_dual] at b
  rw [← One.rest_prod ne] at b
  have g : ∏ m ∈ One.rest i j, μ (1-p m) (roundedTuple i j f m) =
      ∏ m ∈ One.rest i j, (p m)^(strong f).card := by
    apply prod_congr rfl
    intro m hm
    simp [roundedTuple,(mem_erase.mp hm).1,(mem_erase.mp (mem_erase.mp hm).2).1,Face.free_mass]
  rw [g] at b
  simpa [roundedTuple,ne.symm,One.partner_mass,mul_assoc] using b

theorem hit_average {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (S : PointSet k)
    (h : Antitone f) (b : ∀ A, 0 ≤ f A) :
    avg a f ≤ a^S.card*f ∅+∑ x ∈ S, (1-a)*f {x} := by
  have m (A : PointSet k) : 0 ≤ atomMass (1-a) A := by
    unfold atomMass
    have u := sub_pos.mpr ha.2
    rw [sub_sub_cancel]
    have v := ha.1
    positivity
  have s (x : Fin k) : ∑ A : PointSet k, (if x ∈ A then atomMass (1-a) A else 0) = 1-a := by
    have l : lock x (univ : Family k) = univ := by ext; simp [mem_lock]
    have y := incidence_lock univ x (1-a)
    rw [l,mass_univ,mul_one] at y
    rw [← sum_filter]
    exact y
  calc
    _ ≤ ∑ A : PointSet k, ((if A ∈ Sᶜ.powerset then atomMass (1-a) A else 0)*f ∅+
        ∑ x ∈ S, (if x ∈ A then atomMass (1-a) A else 0)*f {x}) := by
      apply sum_le_sum
      intro A _
      have n (x : Fin k) (_ : x ∈ S) :
          0 ≤ (if x ∈ A then atomMass (1-a) A else 0)*f {x} :=
        mul_nonneg (ite_nonneg (m A) le_rfl) (b _)
      split_ifs with e
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h (empty_subset A)) (m A))
          (sum_nonneg n)
      rw [zero_mul,zero_add]
      rw [mem_powerset,Finset.not_subset] at e
      obtain ⟨x,c,d⟩ := e
      have l := single_le_sum n (show x ∈ S by simpa using d)
      rw [ite_eq_left c] at l
      exact (mul_le_mul_of_nonneg_left (h (singleton_subset_iff.mpr c)) (m A)).trans l
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← sum_filter,sum_comm (s := univ) (t := S)]
      congr 1
      · rw [← Face.free_mass,filter_mem_eq_inter,univ_inter]; rfl
      apply sum_congr rfl
      intro x _
      rw [← sum_mul,s]
end Critical.TwoRow
