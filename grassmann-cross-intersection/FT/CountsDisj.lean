module

public import FT.Counts
public import FT.RigidityGeometry
public import FT.SpectrumLeading
public import FT.DisjBasic

@[expose] public section

/-! Double count containment of one more independent direction in a disjoint neighbour. -/

noncomputable section
open Module Finset
open scoped Classical

namespace FT

def C (q : ℝ) (n a b : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => ((qnum q b - qnum q j) / (qnum q n - qnum q (a+j))) * C q n a b j

theorem C_zero (q : ℝ) (n a b : ℕ) : C q n a b 0 = 1 := rfl

theorem C_succ (q : ℝ) (n a b j : ℕ) :
    C q n a b (j+1) = ((qnum q b - qnum q j) / (qnum q n - qnum q (a+j))) * C q n a b j := rfl

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a b : ℕ}

private lemma point_extensions (A R : Submodule K V)
    (B : Gr K V b) (h : Disjoint A B.val) :
    (∑ P ∈ inside 1 (⊤ : Submodule K V) \ inside 1 (A ⊔ R), inc b (R ⊔ P.val) B) =
      (qnum (Fintype.card K) b - qnum (Fintype.card K) (finrank K R)) * inc b R B := by
  by_cases hr : R ≤ B.val
  · have hBR : (A ⊔ R) ⊓ B.val = R := by
      rw [sup_comm, sup_inf_assoc_of_le _ hr, h.eq_bot, sup_bot_eq]
    have he : ((inside 1 (⊤ : Submodule K V) \ inside 1 (A ⊔ R)).filter
        (fun P => P.val ≤ B.val)) = inside 1 B.val \ inside 1 R := by
      ext P
      have hp : (P.val ≤ A ⊔ R ∧ P.val ≤ B.val) ↔ P.val ≤ R := by rw [← le_inf_iff, hBR]
      simp [inside]
      tauto
    simp only [inc, sup_le_iff, hr, true_and, ite_true, mul_one, ← sum_filter]
    rw [he, sum_const, nsmul_eq_mul, mul_one, outside_count points_card hr, B.property]
  · simp [inc, sup_le_iff, hr]

private lemma count_step (A : Gr K V a) {S R : Submodule K V}
    (hR : R ≤ S) (hj : finrank K S = finrank K R + 1) (h : Disjoint A.val S) (b : ℕ) :
    (qnum (Fintype.card K) (finrank K V) - qnum (Fintype.card K) (a + finrank K R)) *
      disjAvg a (inc b S) A =
    (qnum (Fintype.card K) b - qnum (Fintype.card K) (finrank K R)) *
      disjAvg a (inc b R) A := by
  let T := inside 1 (⊤ : Submodule K V) \ inside 1 (A.val ⊔ R)
  have har := h.mono_right hR
  have ht := outside_count points_card (le_top : A.val ⊔ R ≤ ⊤)
  rw [finrank_top, Rigid.sup_dim har, A.property] at ht
  have hp (P : Gr K V 1) (hP : P ∈ T) :
      (∑ B ∈ neighbors b A.val, inc b (R ⊔ P.val) B) =
      ∑ B ∈ neighbors b A.val, inc b S B := by
    have ho : ¬ P.val ≤ A.val ⊔ R := by
      intro hc
      exact (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨mem_univ _,hc⟩)
    have hi := Rigid.join_pt (show ¬ P.val ≤ R from fun hl => ho (hl.trans le_sup_right))
    have hd : Disjoint A.val (R ⊔ P.val) := by
      rw [disjoint_iff, ← Submodule.finrank_eq_zero]
      have he := Submodule.finrank_sup_add_finrank_inf_eq A.val (R ⊔ P.val)
      rw [← sup_assoc, Rigid.join_pt ho, Rigid.sup_dim har, hi] at he
      omega
    simp only [inc, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [disj_contains_card_eq A A b (hi.trans hj.symm) hd h]
  rw [← ht, disjAvg, disjAvg, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  calc
    _ = ∑ P ∈ T, ∑ B ∈ neighbors b A.val, inc b (R ⊔ P.val) B := by
      rw [sum_congr rfl hp, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl (fun B hB => point_extensions A.val R B (mem_filter.mp hB).2)

theorem disjAvg_indicator (h : a+b ≤ finrank K V) (S : Submodule K V)
    (hj : finrank K S ≤ b) (A : Gr K V a) :
    disjAvg a (inc b S) A =
      C (Fintype.card K) (finrank K V) a b (finrank K S) * (if Disjoint A.val S then 1 else 0) := by
  by_cases hd : Disjoint A.val S
  · rw [ite_eq_left hd, mul_one]
    generalize hr : finrank K S = j at hj ⊢
    induction j generalizing S with
    | zero =>
      rw [Submodule.finrank_eq_zero.mp hr, inc_bot, disjAvg_one h, Pi.one_apply, C_zero]
    | succ j ih =>
      obtain ⟨R,hR,hjR⟩ := exists_rank_le S (k := j) (by omega)
      have he := count_step A hR (by omega) hd b
      rw [ih R (hd.mono_right hR) hjR (by omega), hjR] at he
      have hpos := sub_pos.mpr (qnum_strictMono (by linarith [card_ge_two K] :
        (1 : ℝ) < Fintype.card K) (show a+j < finrank K V by omega))
      rw [C_succ, div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm]
      exact he
  · rw [ite_eq_right hd, mul_zero, disjAvg]
    refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun B hB => ?_))
    exact ite_eq_right (fun hs => hd (((mem_filter.mp hB).2 : Disjoint A.val B.val).mono_right hs))

end FT
