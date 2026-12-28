module

public import Joined.WindowRepairs.Chain

@[expose] public section

/-! 18.5, step 1: the mass of all windows together, from below and from above, and the mean
number of rows of a given family among rows in their windows. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

variable {N : ℕ} {v : Fin N → ℝ} {d m : ℕ} {β β₁ τ C μ w : ℝ}

theorem Small.beta₁_nonneg (h : Small v d m β β₁ τ C w) : 0 ≤ β₁ :=
  le_trans (by have := h.beta; positivity) h.beta₁

theorem Kp_pos_le (hτ : 0 ≤ τ) (hs : Small v d m β β₁ τ C w) : 0 ≤ Kp β₁ τ w :=
  Kp_nonneg hτ hs.w_pos.le hs.beta₁_nonneg

/-- All windows are hit, unless an unusual row is drawn, with at least the product of the
one-row masses. -/
theorem chain_lower (hs : Small v d m β β₁ τ C w) (hμ : |μ| ≤ C) (hK : 0 ≤ Km β₁ τ w)
    (hK₁ : Km β₁ τ w ≤ 1) : ∀ {k : ℕ} {P : Row N}, Rest v d m β μ w (k+1) P →
    (Km β₁ τ w)^k ≤ seqAvg d (k+1) P fun t =>
      ind (Chain v μ w (k+1) P t ∨ ∃ X ∈ t, ¬RowOk v β X)
  | 0, P, h => by
    refine (pow_zero _).trans_le (le_of_eq ?_)
    refine ((seqAvg_congr fun t _ => ind_true (Or.inl trivial)).trans (seqAvg_const ?_ 1)).symm
    rw [h.card]
  | k+1, P, h => by
    classical
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left (h.lower hs hμ) (pow_nonneg hK k)).trans ?_
    rw [← rowAvg_mul]
    refine rowAvg_mono fun X hX hc => ?_
    have hcard : (k+1)*d ≤ (P \ X).card := card_sdiff_row (h.card.ge) hX hc
    by_cases hin : InWin v μ w (k+2) P X
    swap
    · rw [ind_false hin,mul_zero]
      exact seqAvg_nonneg hcard fun _ _ => ind_nonneg _
    rw [ind_true hin,mul_one]
    by_cases hok : RowOk v β X
    · refine (chain_lower hs hμ hK hK₁ (h.next hX hc hok hin)).trans (seqAvg_mono fun t _ => ?_)
      refine ind_mono fun hh => ?_
      rcases hh with hh | ⟨Y,hY,hh⟩
      · exact Or.inl ⟨hin,hh⟩
      · exact Or.inr ⟨Y,List.mem_cons_of_mem _ hY,hh⟩
    · refine (pow_le_one₀ hK hK₁).trans (le_of_eq ?_)
      exact ((seqAvg_congr fun t _ => ind_true (Or.inr ⟨X,List.mem_cons_self,hok⟩)).trans
        (seqAvg_const hcard 1)).symm

/-- Usual rows, all in their windows. -/
def Hit (v : Fin N → ℝ) (β μ w : ℝ) (k : ℕ) (P : Row N) (t : List (Row N)) : Prop :=
  Chain v μ w k P t ∧ ∀ X ∈ t, RowOk v β X

theorem hit_cons {k : ℕ} {P X : Row N} {t : List (Row N)} :
    Hit v β μ w (k+2) P (X :: t) ↔
      (InWin v μ w (k+2) P X ∧ RowOk v β X) ∧ Hit v β μ w (k+1) (P \ X) t := by
  unfold Hit
  simp only [Chain,List.forall_mem_cons]
  tauto

theorem hit_upper (hs : Small v d m β β₁ τ C w) (hμ : |μ| ≤ C) (hτ : 0 ≤ τ) :
    ∀ {k : ℕ} {P : Row N}, Rest v d m β μ w (k+1) P →
    seqAvg d (k+1) P (fun t => ind (Hit v β μ w (k+1) P t)) ≤ (Kp β₁ τ w)^k*√(k+1)
  | 0, P, h => by
    refine (seqAvg_mono fun t _ => ind_le_one _).trans (le_of_eq ?_)
    rw [seqAvg_const h.card.ge]; simp
  | k+1, P, h => by
    classical
    have hK := Kp_pos_le hτ hs
    have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
    let B := (Kp β₁ τ w)^k*√(k+1)
    have hB : 0 ≤ B := by positivity
    have h₁ : seqAvg d (k+2) P (fun t => ind (Hit v β μ w (k+2) P t)) ≤
        rowAvg d P fun X => B*ind (InWin v μ w (k+2) P X) := by
      refine rowAvg_mono fun X hX hc => ?_
      simp only [hit_cons,ind_and]
      rw [seqAvg_mul]
      by_cases hin : InWin v μ w (k+2) P X
      swap
      · rw [ind_false hin]; simp
      by_cases hok : RowOk v β X
      swap
      · rw [ind_false hok]; simpa using mul_nonneg hB (ind_nonneg _)
      rw [ind_true hin,ind_true hok,one_mul,one_mul,mul_one]
      exact hit_upper hs hμ hτ (h.next hX hc hok hin)
    refine h₁.trans ?_
    rw [rowAvg_mul]
    refine (mul_le_mul_of_nonneg_left (h.upper hs hμ hτ) hB).trans (le_of_eq ?_)
    simp only [B]
    have h₂ : √((k:ℝ)+1)*√((k+2)/(k+1)) = √(k+2) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    calc
      _ = (Kp β₁ τ w)^k*Kp β₁ τ w*(√((k:ℝ)+1)*√((k+2)/(k+1))) := by ring
      _ = _ := by rw [h₂,pow_succ]; push_cast; congr 2; ring

/-- Usual rows of moderate score. -/
def Mild (v : Fin N → ℝ) (β C : ℝ) (I : Row N → Prop) : Prop :=
  ∀ X, I X → RowOk v β X ∧ |score v X| ≤ C+1

/-- The mean number of rows of `I` among rows in their windows. -/
theorem hit_count (hs : Small v d m β β₁ τ C w) (hμ : |μ| ≤ C) (hτ : 0 ≤ τ) (hd : 0 < d)
    {I : Row N → Prop} (hI : Mild v β C I) :
    ∀ {k : ℕ} {P : Row N}, Rest v d m β μ w (k+2) P →
    seqAvg d (k+2) P (fun t => ind (Hit v β μ w (k+2) P t)*(t.map fun X => ind (I X)).sum) ≤
      (k+2)*((Kp β₁ τ w)^k*√(k+1))*rowAvg d P (fun X => ind (I X)) := by
  classical
  have hK := Kp_pos_le hτ hs
  have hφ (X : Row N) : 0 ≤ ind (I X) := ind_nonneg _
  have hsum (t : List (Row N)) : 0 ≤ (t.map fun X => ind (I X)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨X,_,rfl⟩ := List.mem_map.mp hx; exact hφ X
  intro k
  -- The first row and the others, for a pool of `k+2` rows.
  have key : ∀ {k : ℕ} {P : Row N}, Rest v d m β μ w (k+2) P → ∀ D : ℝ,
      (∀ X ⊆ P, X.card = d → RowOk v β X → InWin v μ w (k+2) P X →
        seqAvg d (k+1) (P \ X) (fun t => ind (Hit v β μ w (k+1) (P \ X) t)*
          (t.map fun X => ind (I X)).sum) ≤ D*rowAvg d (P \ X) (fun Y => ind (I Y))) →
      0 ≤ D →
      seqAvg d (k+2) P (fun t => ind (Hit v β μ w (k+2) P t)*(t.map fun X => ind (I X)).sum) ≤
        ((Kp β₁ τ w)^k*√(k+1))*rowAvg d P (fun X => ind (I X))+
          D*rowAvg d P (fun X => ind (InWin v μ w (k+2) P X)*
            rowAvg d (P \ X) (fun Y => ind (I Y))) := by
    intro k P h D hD hD₀
    rw [← rowAvg_mul,← rowAvg_mul,← rowAvg_add]
    refine rowAvg_mono fun X hX hc => ?_
    simp only [hit_cons,List.map_cons,List.sum_cons,ind_and]
    have hdk : d ≤ (P \ X).card := by
      have := card_sdiff_row (k := k+1) h.card.ge hX hc
      exact (Nat.le_mul_of_pos_left _ (by omega)).trans this
    have hr₀ : 0 ≤ rowAvg d (P \ X) (fun Y => ind (I Y)) := rowAvg_nonneg fun _ _ _ => hφ _
    have hB : 0 ≤ (Kp β₁ τ w)^k*√((k:ℝ)+1) := by positivity
    by_cases hin : InWin v μ w (k+2) P X
    swap
    · rw [ind_false hin]
      simp only [zero_mul,mul_zero,add_zero]
      rw [seqAvg_const (card_sdiff_row (k := k+1) h.card.ge hX hc)]
      exact mul_nonneg hB (hφ X)
    by_cases hok : RowOk v β X
    swap
    · rw [ind_false hok]
      simp only [zero_mul,mul_zero]
      rw [seqAvg_const (card_sdiff_row (k := k+1) h.card.ge hX hc),ind_true hin,one_mul]
      exact add_nonneg (mul_nonneg hB (hφ X)) (mul_nonneg hD₀ hr₀)
    rw [ind_true hin,ind_true hok]
    simp only [one_mul,mul_add]
    rw [seqAvg_add]
    refine add_le_add ?_ (hD X hX hc hok hin)
    calc
      _ = ind (I X)*seqAvg d (k+1) (P \ X) (fun t => ind (Hit v β μ w (k+1) (P \ X) t)) := by
        rw [← seqAvg_mul]; exact seqAvg_congr fun _ _ => mul_comm _ _
      _ ≤ ind (I X)*((Kp β₁ τ w)^k*√(k+1)) :=
        mul_le_mul_of_nonneg_left (hit_upper hs hμ hτ (h.next hX hc hok hin)) (hφ X)
      _ = _ := mul_comm _ _
  have hswap {k : ℕ} {P : Row N} (h : Rest v d m β μ w (k+2) P) :
      rowAvg d P (fun X => ind (InWin v μ w (k+2) P X)*
        rowAvg d (P \ X) (fun Y => ind (I Y))) =
      rowAvg d P fun Y => ind (I Y)*rowAvg d (P \ Y) fun X => ind (InWin v μ w (k+2) P X) := by
    have hdd : d+d ≤ P.card := by rw [h.card]; nlinarith
    calc
      _ = rowAvg d P fun X => rowAvg d (P \ X) fun Y =>
          ind (InWin v μ w (k+2) P X)*ind (I Y) :=
        rowAvg_congr fun X _ _ => (rowAvg_mul _ _ _ _).symm
      _ = _ := rowAvg_swap hdd _
      _ = _ := rowAvg_congr fun Y _ _ => by
        rw [← rowAvg_mul]; exact rowAvg_congr fun _ _ _ => mul_comm _ _
  induction k with
  | zero =>
    intro P h
    have hdd : d+d ≤ P.card := by rw [h.card]; omega
    refine (key h 1 (fun X hX hc _ _ => ?_) zero_le_one).trans ?_
    · have hc' := card_sdiff_row (k := 1) h.card.ge hX hc
      refine (seqAvg_mono fun t _ =>
        mul_le_of_le_one_left (hsum t) (ind_le_one _)).trans (le_of_eq ?_)
      rw [seqAvg_sum _ hc']; norm_num
    · rw [hswap h]
      have : rowAvg d P (fun Y => ind (I Y)*rowAvg d (P \ Y) fun X =>
          ind (InWin v μ w (0+2) P X)) ≤ rowAvg d P fun Y => ind (I Y) := by
        refine rowAvg_mono fun Y hY hc => mul_le_of_le_one_right (hφ Y) ?_
        exact rowAvg_le (by rw [card_sdiff_of_subset hY]; omega) fun _ _ _ => ind_le_one _
      norm_num at this ⊢
      linarith
  | succ k ih =>
    intro P h
    have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
    let D : ℝ := (k+2)*((Kp β₁ τ w)^k*√(k+1))
    have hD : 0 ≤ D := by positivity
    refine (key h D (fun X hX hc hok hin => ih (h.next hX hc hok hin)) hD).trans ?_
    rw [hswap h]
    have h₁ : rowAvg d P (fun Y => ind (I Y)*rowAvg d (P \ Y) fun X =>
        ind (InWin v μ w (k+1+2) P X)) ≤
          Kp β₁ τ w*√((k+2)/(k+1))*rowAvg d P fun Y => ind (I Y) := by
      rw [← rowAvg_mul]
      refine rowAvg_mono fun Y hY hc => ?_
      by_cases hIY : I Y
      · rw [ind_true hIY,one_mul,mul_one]
        exact (h.remove hs hμ hY hc (hI Y hIY).1 (hI Y hIY).2).upper hs hτ _
      · rw [ind_false hIY]; simp
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hD)).trans (le_of_eq ?_)
    have h₂ : √((k:ℝ)+1)*√((k+2)/(k+1)) = √(k+2) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have h₃ : (((k+1:ℕ):ℝ)+1) = k+2 := by push_cast; ring
    rw [h₃]
    calc
      _ = (Kp β₁ τ w)^(k+1)*√(k+2)*rowAvg d P (fun X => ind (I X))+
          (k+2)*((Kp β₁ τ w)^(k+1)*(√((k:ℝ)+1)*√((k+2)/(k+1))))*
            rowAvg d P (fun X => ind (I X)) := by simp only [D]; ring
      _ = _ := by rw [h₂]; push_cast; ring

end WindowRepairs
