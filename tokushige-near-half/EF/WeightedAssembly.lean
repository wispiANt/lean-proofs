module

public import EF.FourRoots

@[expose] public section
open Finset
namespace EF.Weighted

def Small (r : ℕ) (q x : ℝ) : Prop :=
  (x < 191/1000 ∧ (q^2+3*q+1)*x < 1) ∧
  (4 ≤ r → x < 81/1000 ∧ 3*2^(r-2)*q*x < 1 ∧ (1+q)^3*x < 1)

def SmallCase : Prop :=
  ∀ (q : ℝ), 1 ≤ q → ∀ r n t, 3 ≤ r → 1 ≤ t → t ≤ n → ∀ G : Fin r → Family (n+1),
    UnionBound (n+1-t) G → (∀ i, (G i).Nonempty) → (∀ i, Downward (G i)) →
    (∀ i, Right (G i)) → M q r (n+1) t ≤ N q G →
    (∀ i, Small r q (freq q (G i))) → HasCover t G

theorem biased_of_small (small : SmallCase) : BiasedTheorem := by
  apply biased_of_goal
  intro q hw r n t hr ht hn
  have hq : 0 < q := by linarith
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ n
    · apply from_shifted hq hr ht hn
      intro G hu ne hd hs hb
      obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => freq q (G i))
        ⟨⟨0,by omega⟩,mem_univ _⟩
      by_cases he : weight q (absent (G j)) ≤ weight q (present (G j))
      · exact free_induction hq (by omega) h (ih h) hu ne hd hb j he
      have b := section_frequency hq (by omega) h (ih h) hu hb ne j (fun i => hj i (mem_univ _))
      have hl : (1+q)*freq q (G j) < q := by
        unfold freq
        rw [← mul_div_assoc,div_lt_iff₀ (positive hq (ne j)),section_weight]
        linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge he) hq]
      apply small q hw r n t hr ht h G hu ne hd hs hb
      intro i
      have le := hj i (mem_univ _)
      have hx := freq_nonneg hq (G j)
      have h3 := three_root hw hx hl hr b
      refine ⟨⟨le.trans_lt h3.1,(mul_le_mul_of_nonneg_left le (by positivity)).trans_lt h3.2⟩,?_⟩
      intro hr'
      have h4 := four_root hw hx hl hr' b
      exact ⟨le.trans_lt h4.1,(mul_le_mul_of_nonneg_left le (by positivity)).trans_lt h4.2.1,
        (mul_le_mul_of_nonneg_left le (by positivity)).trans_lt h4.2.2⟩
    rw [show t = n+1 by omega]
    intro G hu ne hd _
    refine ⟨0,by simp,univ,by simp,fun _ => 0,by simp,?_⟩
    intro i A ha
    choose X hx using ne
    have hh := hu (Function.update X i A) (fun j => by
      by_cases he : j = i
      · subst j;simpa
      simpa [he] using hx j)
    have le : A ⊆ univ.biUnion (Function.update X i A) :=
      fun x h => mem_biUnion.mpr ⟨i,mem_univ _,by simpa⟩
    exact mem_ball.mpr ((card_le_card inter_subset_left).trans
      ((card_le_card le).trans (hh.trans (by omega))))
end EF.Weighted
