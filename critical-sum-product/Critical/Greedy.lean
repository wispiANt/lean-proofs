module
public import Critical.MaxPatterns
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real
namespace Critical.TwoRow
variable {k l : ℕ} {x η w : ℝ}

theorem deduction (hx : x ∈ Set.Ioo (0:ℝ) 1) (h : x^l < η)
    (m : η ≤ w) (u : w ≤ 1) :
    ∃ D : Family l, Downward D ∧ x*η ≤ w*(1-μ x D) ∧ w*(1-μ x D) ≤ η := by
  have y : 0 < η := (pow_pos hx.1 _).trans h
  have e : ∃ j : ℕ, w*x^j ≤ η := ⟨l,(mul_le_of_le_one_left (pow_nonneg hx.1.le _) u).trans h.le⟩
  let j := Nat.find e
  have b : j ≤ l := Nat.find_min' e ((mul_le_of_le_one_left (pow_nonneg hx.1.le _) u).trans h.le)
  have a : x*η ≤ w*x^j := by
    cases g : j with
    | zero => rw [pow_zero,mul_one]; exact (mul_le_of_le_one_left y.le hx.2.le).trans m
    | succ i =>
      have z := lt_of_not_ge (Nat.find_min e (show i < j by omega))
      rw [pow_succ,← mul_assoc,mul_comm x]
      exact mul_le_mul_of_nonneg_right z.le hx.1.le
  obtain ⟨S,_,f⟩ := exists_subset_card_eq (s := (univ : PointSet l)) (by simpa using b : j ≤ _)
  refine ⟨One.partner Sᶜ.powerset,?_,?_⟩
  · intro A hA B hB
    simp only [One.partner,mem_dual,mem_compl,mem_powerset] at hA ⊢
    exact fun d => hA ((compl_le_compl hB).trans d)
  rw [One.partner_mass,Face.free_mass,f,sub_sub_cancel]
  exact ⟨a,Nat.find_spec e⟩

theorem greedy (hx : x ∈ Set.Ioo (0:ℝ) 1) (U : Family k)
    (y : 0 ≤ η) (w : ∀ A ∈ U, η ≤ atomMass x A) (u : η*(1-x)^U.card ≤ x^l) :
    ∃ f : PointSet k → Family l, (∀ A, Downward (f A)) ∧ (∀ A ∉ U, f A = univ) ∧
      η-(∑ A ∈ U, atomMass x A*(1-μ x (f A))) ∈ Set.Icc 0 (x^l) := by
  induction U using Finset.induction_on generalizing η with
  | empty =>
    exact ⟨fun _ => univ,fun _ _ _ _ _ => mem_univ _,fun _ _ => rfl,by simpa using
      (show 0 ≤ η ∧ η* (1-x)^(∅ : Family k).card ≤ x^l from ⟨y,u⟩)⟩
  | @insert A U ha ih =>
    by_cases h : η ≤ x^l
    · refine ⟨fun _ => univ,fun _ _ _ _ _ => mem_univ _,fun _ _ => rfl,?_⟩
      simpa [mass_univ] using (show η ∈ Set.Icc 0 (x^l) from ⟨y,h⟩)
    have m : atomMass x A ≤ 1 := by simpa [μ,atomMass] using (mass_mem hx ({A} : Family k)).2
    obtain ⟨D,d,v,z⟩ := deduction hx (lt_of_not_ge h) (w A (mem_insert_self _ _)) m
    let b := η-atomMass x A*(1-μ x D)
    have p : b ≤ η*(1-x) := by unfold b; linarith
    have l' : b ≤ η := sub_le_self _ ((mul_nonneg hx.1.le y).trans v)
    rw [card_insert_of_notMem ha,pow_succ',← mul_assoc] at u
    obtain ⟨f,g,q,r⟩ := ih (sub_nonneg.mpr z)
      (fun B hB => l'.trans (w B (mem_insert_of_mem hB)))
      ((mul_le_mul_of_nonneg_right p (pow_nonneg (sub_nonneg.mpr hx.2.le) _)).trans u)
    refine ⟨Function.update f A D,fun B => ?_,fun B hB => ?_,?_⟩
    · by_cases e : B = A <;> simp [e,d,g]
    · simp only [mem_insert,not_or] at hB
      rw [Function.update_of_ne hB.1,q B hB.2]
    rw [sum_insert ha,Function.update_self,← sub_sub]
    have E : (∑ B ∈ U, atomMass x B*(1-μ x (Function.update f A D B))) =
        ∑ B ∈ U, atomMass x B*(1-μ x (f B)) := by
      refine sum_congr rfl fun B hB => ?_
      rw [Function.update_of_ne (show B ≠ A from fun e => ha (e ▸ hB))]
    rw [E]; exact r
end Critical.TwoRow
