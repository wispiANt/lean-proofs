module

public import Joined.WindowRepairs.Draws
public import Joined.WindowRepairs.HighScore

@[expose] public section

/-! 18.5, steps 2 and 4: rows in their windows certify a repair, unless one of them is in the
interior of the failing rows, or two of them fail. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous WindowSlices
open scoped BigOperators

variable {N : ℕ} {v : Fin N → ℝ} {d m : ℕ} {β β₁ τ C μ w : ℝ}

/-- All rows of a chain have scores near `μ`. -/
theorem chain_near (hw : 0 < w) : ∀ {k : ℕ} {P : Row N} {t : List (Row N)},
    P.card = (k+1)*d → |score v P-(k+1)*μ| ≤ w → IsDraw d (k+1) P t →
    Chain v μ w (k+1) P t → ∀ X ∈ t, |score v X-μ| ≤ w
  | 0, P, t, hP, hn, ht, _, X, hX => by
    have h₁ := ht.sub X hX
    have hXP : X = P := eq_of_subset_of_card_le h₁.1 (by rw [hP,h₁.2]; omega)
    rw [hXP]; simpa using hn
  | _+1, _, [], _, _, ht, _, _, _ => ht.elim
  | k+1, P, Y :: t, hP, hn, ht, hc, X, hX => by
    obtain ⟨h₁,h₂,h₃⟩ := ht
    obtain ⟨hin,hc⟩ := hc
    rcases List.mem_cons.mp hX with rfl | hX
    · exact hin.near hw
    refine chain_near hw (P := P \ Y) ?_ ?_ h₃ hc X hX
    · rw [card_sdiff_of_subset h₁,hP,h₂,Nat.succ_mul (k+1)]; omega
    · rw [score_sdiff v h₁]
      have h₄ := abs_le.mp hn
      unfold InWin lo at hin
      push_cast at h₄ hin
      rw [abs_le]
      split_ifs at hin with hh <;> constructor <;> nlinarith [h₄.1,h₄.2,hin.1,hin.2]

theorem pairSum_nonneg {φ : Row N → ℝ} (hφ : ∀ X, 0 ≤ φ X) : ∀ t : List (Row N),
    0 ≤ pairSum φ t
  | [] => le_rfl
  | X :: t => add_nonneg (mul_nonneg (hφ X) (List.sum_nonneg fun x hx => by
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact hφ Y)) (pairSum_nonneg hφ t)

theorem one_le_sum {φ : Row N → ℝ} (hφ : ∀ X, 0 ≤ φ X) {t : List (Row N)} {X : Row N}
    (hX : X ∈ t) (h : 1 ≤ φ X) : 1 ≤ (t.map φ).sum :=
  h.trans (List.single_le_sum (fun x hx => by
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact hφ Y) _ (List.mem_map_of_mem hX))

/-- Without a pair of rows of `F`, at most one row is in `F`. -/
theorem pairwise_of_pairSum {F : Row N → Prop} : ∀ {t : List (Row N)},
    pairSum (fun X => ind (F X)) t < 1 → t.Pairwise fun X Y => ¬(F X ∧ F Y)
  | [], _ => .nil
  | X :: t, h => by
    have h₁ := pairSum_nonneg (φ := fun X => ind (F X)) (fun _ => ind_nonneg _) t
    have h₂ : 0 ≤ (t.map fun X => ind (F X)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
    simp only [pairSum] at h
    refine List.pairwise_cons.mpr ⟨fun Y hY hh => ?_,pairwise_of_pairSum ?_⟩
    · have h₃ := one_le_sum (φ := fun X => ind (F X)) (fun _ => ind_nonneg _) hY
        (ind_true hh.2).ge
      rw [ind_true hh.1] at h; linarith
    · have := mul_nonneg (ind_nonneg (F X)) h₂
      linarith

/-- An exchange of `j` labels changes the score by at most `2jτ`. -/
theorem score_exchange (hτ : ∀ x, |v x| ≤ τ) (hτ₀ : 0 ≤ τ) {X Y : Row N} (hc : X.card = Y.card) {j : ℕ}
    (h : (X \ Y).card ≤ j) : score v X-score v Y ≤ 2*j*τ := by
  have hb (Z : Row N) (hZ : Z.card ≤ j) : |score v Z| ≤ j*τ := by
    calc
      |score v Z| ≤ ∑ x ∈ Z, |v x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Z, τ := sum_le_sum fun x _ => hτ x
      _ = Z.card*τ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hτ₀
  have h₁ : (Y \ X).card ≤ j := by
    have h₂ := card_sdiff_add_card_inter X Y
    have h₃ := card_sdiff_add_card_inter Y X
    rw [inter_comm] at h₃; omega
  have h₂ : score v X-score v Y = score v (X \ Y)-score v (Y \ X) := by
    unfold score
    rw [← sum_sdiff_sub_sum_sdiff]
  rw [h₂]
  linarith [(abs_le.mp (hb _ h)).2,(abs_le.mp (hb _ h₁)).1]

/-- The rows of 18.5, step 4. -/
def Inner (A : Family N) (v : Fin N → ℝ) (d j : ℕ) (β C w : ℝ) (X : Row N) : Prop :=
  X ∈ sliceInterior (univ : Row N) d j (failing A v d w) ∧ RowOk v β X ∧ |score v X| ≤ C+1

theorem inner_mild (A : Family N) (v : Fin N → ℝ) (d j : ℕ) (β C w : ℝ) :
    Mild v β C (Inner A v d j β C w) := fun _ h => h.2

theorem certificate {A : Family N} {j k : ℕ} {U : Row N} {t : List (Row N)}
    (hw : 0 < w) (hw₁ : w ≤ 1) (hτ : ∀ x, |v x| ≤ τ) (hτ₀ : 0 ≤ τ) (hj : 2*j*τ ≤ w) (hjk : j ≤ k)
    (hμ : 5*w ≤ μ) (hμC : μ ≤ C) (ht : IsDraw d m U t) (hU : U.card = m*d)
    (hnear : ∀ X ∈ t, |score v X-μ| ≤ w) (hok : ∀ X ∈ t, RowOk v β X)
    (hrep : ¬Repairable A d m U k) :
    1 ≤ (t.map fun X => ind (Inner A v d j β C w X)).sum+
      pairSum (fun X => ind (X ∈ failing A v d w)) t := by
  classical
  have hp₀ := pairSum_nonneg (φ := fun X => ind (X ∈ failing A v d w)) (fun _ => ind_nonneg _) t
  by_contra! hlt
  have hs₀ : 0 ≤ (t.map fun X => ind (Inner A v d j β C w X)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
  have hpw := pairwise_of_pairSum (t := t) (by linarith)
  have hIn : ∀ X ∈ t, ¬Inner A v d j β C w X := fun X hX h => by
    have := one_le_sum (φ := fun X => ind (Inner A v d j β C w X)) (fun _ => ind_nonneg _) hX
      (ind_true h).ge
    linarith
  have hF : ∀ X ∈ t, X ∉ A → X ∈ failing A v d w := fun X hX h =>
    mem_failing.mpr ⟨(ht.sub X hX).2,h,by linarith [(abs_le.mp (hnear X hX)).1]⟩
  have hswap : ∀ X ∈ t, ∃ Y ∈ A, Y.card = d ∧ (X \ Y).card ≤ j := by
    intro X hX
    by_cases hXA : X ∈ A
    · exact ⟨X,hXA,(ht.sub X hX).2,by simp⟩
    have hc := (ht.sub X hX).2
    have hn := abs_le.mp (hnear X hX)
    have h₁ : X ∉ sliceInterior (univ : Row N) d j (failing A v d w) := fun h =>
      hIn X hX ⟨h,hok X hX,by rw [abs_le]; constructor <;> linarith⟩
    simp only [sliceInterior,mem_filter,mem_powersetCard,subset_univ,true_and,not_and,
      not_forall] at h₁
    obtain ⟨Y,hY,hXY,hYf⟩ := h₁ hc
    refine ⟨Y,?_,hY,hXY⟩
    by_contra hYA
    refine hYf (mem_failing.mpr ⟨hY,hYA,?_⟩)
    linarith [score_exchange hτ hτ₀ (hc.trans hY.symm) hXY]
  let R : Fin m → Row N := fun i => t.get (i.cast ht.length.symm)
  have hR : RowPartition d m U R := ht.partition hU
  have hRt (i) : R i ∈ t := List.get_mem _ _
  by_cases hall : ∀ i, R i ∈ A
  · exact hrep ⟨R,R,hR,fun i => ⟨hall i,hR.card i⟩,by simp⟩
  push Not at hall
  obtain ⟨a,ha⟩ := hall
  obtain ⟨Y,hYA,hYc,hY⟩ := hswap _ (hRt a)
  have hone (i) (hi : i ≠ a) : R i ∈ A := by
    by_contra hiA
    have h₁ := hF _ (hRt i) hiA
    have h₂ := hF _ (hRt a) ha
    rcases lt_or_gt_of_ne hi with hl | hl
    · exact List.pairwise_iff_get.mp hpw _ _ (by simpa using hl) ⟨h₁,h₂⟩
    · exact List.pairwise_iff_get.mp hpw _ _ (by simpa using hl) ⟨h₂,h₁⟩
  refine hrep ⟨R,Function.update R a Y,hR,fun i => ?_,?_⟩
  · by_cases hi : i = a
    · subst hi; rw [Function.update_self]; exact ⟨hYA,hYc⟩
    · rw [Function.update_of_ne hi]; exact ⟨hone i hi,hR.card i⟩
  · rw [← add_sum_erase _ _ (mem_univ a),Function.update_self,sum_eq_zero]
    · omega
    · intro i hi
      rw [Function.update_of_ne (mem_erase.mp hi).1]; simp

end WindowRepairs
