module

public import LST.Majority

@[expose] public section

namespace LST
open Finset
variable {n t : ℕ} {p : ℝ}

theorem one_mass (A : Family n) : μ 1 A = if univ ∈ A then 1 else 0 := by
  have e (b : Point n) (hb : b ≠ univ) : 1^b.card * ((1:ℝ)-1)^(n-b.card) = 0 := by
    have hlt : b.card < n := by
      have le : b.card ≤ n := by simpa using b.card_le_univ
      exact lt_of_le_of_ne le (fun eq => hb (b.eq_univ_of_card (by simpa)))
    rw [sub_self,zero_pow (by omega : n-b.card ≠ 0),mul_zero]
  unfold μ
  split
  · rename_i h
    rw [sum_eq_single_of_mem _ h (fun b _ => e b)];simp
  · rename_i h
    exact sum_eq_zero fun b hb => e b (by rintro rfl;contradiction)

theorem finite_zero (ht : 1 ≤ t) (h : n < t ∨ p = 0) : Exact n t p 0 (fun _ _ => True) := by
  refine ⟨⟨∅,∅,by simp [Cross],by simp [μ]⟩,?_⟩
  intro A B hc
  have e : μ p A * μ p B = 0 := by
    rcases h with e|rfl
    · exact small_product hc e _
    · exact zero_product ht hc
  simp [e]

theorem finite_unit (hn : t ≤ n) :
    Exact n t 1 1 (fun A B => univ ∈ A ∧ univ ∈ B) := by
  refine ⟨⟨{univ},{univ},by simpa [Cross],by simp [one_mass]⟩,?_⟩
  intro A B _
  rw [one_mass,one_mass]
  split_ifs <;> simp_all

theorem star_example (hn : 1 ≤ n) (p : ℝ) :
    ∃ A B : Family n, Cross 1 A B ∧ μ p A * μ p B = p^2 := by
  obtain ⟨I,hI⟩ := block_exists (by omega : 1+2*0 ≤ n)
  exact ⟨_,_,block_cross hI,by rw [block_measure p hI];simp [G,H,sq]⟩

/-- The fixed-dimension maximum and all maximizing pairs for every bias. -/
theorem fixed_dimension_proof : FiniteStatement := by
  intro n t p ht _ _
  refine ⟨finite_zero ht,?_,?_⟩
  · rintro hn rfl
    exact finite_unit hn
  intro hn hp hq
  refine ⟨fun ht' => finite_many ht' hn hp hq,?_⟩
  rintro rfl
  refine ⟨fun hl => ⟨star_example hn p,fun _ _ => star_product hp hl⟩,?_,fun hh => finite_high hn hh hq⟩
  rintro rfl
  exact ⟨by convert star_example hn (1/2) using 3; norm_num,endpoint n⟩
end LST
