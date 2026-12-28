module

public import Joined.WindowRepairs.Draws

@[expose] public section

/-! 18.6, step 3: draws of rows with scores in one fixed interval `(a,a+w]`. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous
open scoped BigOperators Topology

variable {N : ℕ} {v : Fin N → ℝ} {d m k n n₀ : ℕ} {β β₁ τ C w a e M : ℝ} {X P : Row N}

/-- The score is in the interval. -/
def InSlot (v : Fin N → ℝ) (a w : ℝ) (X : Row N) : Prop := a < score v X ∧ score v X ≤ a+w

/-- A usual row with score in the interval. -/
def Slot (v : Fin N → ℝ) (β a w : ℝ) (X : Row N) : Prop := InSlot v a w X ∧ RowOk v β X

/-- What is known about a remaining pool of `k` rows. -/
structure Near (v : Fin N → ℝ) (d m : ℕ) (β C e : ℝ) (k : ℕ) (P : Row N) : Prop where
  card : P.card = k*d
  le : k ≤ m
  sq_le : |sq v P-k| ≤ β*(2*m-k)
  score_le : |score v P| ≤ C+(m-k)*e

theorem InSlot.abs_le (h : InSlot v a w X) (ha : 0 ≤ a) (he : a+w ≤ e) : |score v X| ≤ e :=
  _root_.abs_le.mpr ⟨by linarith [h.1,h.2],h.2.trans he⟩

theorem Near.typical (h : Near v d m β C e k P) (hs : Small v d m β β₁ τ C w) (hk : 1 ≤ k)
    (he : m*e ≤ 1) (he₀ : 0 ≤ e) : Typical v d k β₁ P := by
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨h.card,h.sq_le.trans (hs.beta_le hk),?_⟩
  have h₁ : |score v P| ≤ C+1 := by
    have : (m-k)*e ≤ m*e := mul_le_mul_of_nonneg_right (by linarith) he₀
    linarith [h.score_le]
  have h₂ := hs.C_nonneg
  have h₃ := hs.one_le
  calc
    (score v P)^2 ≤ (C+1)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    _ ≤ (2*(C+2))^2 := by nlinarith
    _ ≤ β₁*d := hs.large
    _ ≤ k^2*(β₁*d) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hk₁)
    _ = _ := by ring

theorem Near.next (h : Near v d m β C e (k+1) P) (hX : X ⊆ P) (hc : X.card = d)
    (hin : Slot v β a w X) (ha : 0 ≤ a) (he : a+w ≤ e) : Near v d m β C e k (P \ X) := by
  refine ⟨?_,by have := h.le; omega,?_,?_⟩
  · rw [card_sdiff_of_subset hX,h.card,hc,Nat.succ_mul]; omega
  · have h₁ := _root_.abs_le.mp h.sq_le
    have h₂ := _root_.abs_le.mp hin.2
    rw [sq_sdiff v hX,_root_.abs_le]
    push_cast at h₁ ⊢
    constructor <;> nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · have h₁ := h.score_le
    have h₂ := hin.1.abs_le ha he
    rw [score_sdiff v hX]
    push_cast at h₁
    have := abs_sub (score v P) (score v X)
    linarith

/-- On a pool of `k+1` rows all rows fall into the interval with at most the product of the
one-row masses; the last row is free. -/
theorem slot_upper (hs : Small v d m β β₁ τ C w) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (he : a+w ≤ e)
    (hme : m*e ≤ 1) : ∀ {k : ℕ} {P : Row N}, Near v d m β C e (k+1) P →
    seqAvg d (k+1) P (fun t => ind (∀ X ∈ t, Slot v β a w X)) ≤ (Kp β₁ τ w)^k*√(k+1)
  | 0, P, h => by
    refine (seqAvg_mono fun t _ => ind_le_one _).trans (le_of_eq ?_)
    rw [seqAvg_const h.card.ge]; simp
  | k+1, P, h => by
    classical
    have hw := hs.w_pos
    have hK := Kp_pos_le hτ hs
    have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have hB : 0 ≤ (Kp β₁ τ w)^k*√(k+1) := by positivity
    calc
      _ ≤ rowAvg d P (fun X => ((Kp β₁ τ w)^k*√(k+1))*
          ind (a < score v X ∧ score v X ≤ a+w)) := by
        refine rowAvg_mono fun X hX hc => ?_
        have hcard : (k+1)*d ≤ (P \ X).card := card_sdiff_row h.card.ge hX hc
        by_cases hin : Slot v β a w X
        · rw [ind_true (show a < score v X ∧ score v X ≤ a+w from hin.1),mul_one]
          refine (seqAvg_mono fun t _ => ind_mono fun hh Y hY =>
            hh Y (List.mem_cons_of_mem _ hY)).trans (slot_upper hs hτ ha he hme
              (h.next hX hc hin ha he))
        · refine le_trans (le_of_eq ?_) (mul_nonneg hB (ind_nonneg _))
          refine (seqAvg_congr fun t _ => ind_false fun hh => hin
            (hh X List.mem_cons_self)).trans (seqAvg_const hcard 0)
      _ ≤ ((Kp β₁ τ w)^k*√(k+1))*(Kp β₁ τ w*√((k+2)/(k+1))) := by
        rw [rowAvg_mul]
        exact mul_le_mul_of_nonneg_left
          ((h.typical hs (by omega) hme (by linarith)).upper hs hτ a) hB
      _ = _ := by
        have h₁ : √((k:ℝ)+1)*√((k+2)/(k+1)) = √(((k+1:ℕ):ℝ)+1) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; push_cast; field_simp; ring
        rw [← h₁]; ring

/-- What is known about the labels outside the drawn rows, with `k` rows still to draw. -/
structure Far (v : Fin N → ℝ) (d m : ℕ) (C e : ℝ) (k n : ℕ) (P : Row N) : Prop where
  card : P.card = n*d
  sq_le : |sq v P-n| ≤ 1+(m-k)
  score_le : |score v P| ≤ C+(m-k)*e

/-- The numerical assumptions for `Far`. -/
structure Room (v : Fin N → ℝ) (d m : ℕ) (β β₁ τ C a w e M : ℝ) (n₀ : ℕ) : Prop where
  beta : β ≤ 1
  small : 0 ≤ β₁ ∧ β₁ ≤ 1/16
  tau : ∀ x, |v x| ≤ τ
  start : 0 ≤ a
  w_nonneg : 0 ≤ w
  finish : a+w ≤ e
  total : m*e ≤ 1
  C_nonneg : 0 ≤ C
  rows : 2 ≤ n₀
  many : 1+m ≤ β₁*n₀
  large : (2*(C+2))^2 ≤ β₁*d
  M_le : M ≤ 1/2
  left : (C+1)/n₀ ≤ M/2
  right : e ≤ M/2

theorem Far.typical (h : Far v d m C e k n P) (hs : Room v d m β β₁ τ C a w e M n₀)
    (hn : n₀ ≤ n) : Typical v d n β₁ P := by
  have hn₁ : (n₀:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : (2:ℝ) ≤ n₀ := by exact_mod_cast hs.rows
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have he : 0 ≤ e := (add_nonneg hs.start hs.w_nonneg).trans hs.finish
  refine ⟨h.card,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left hn₁ hs.small.1
    linarith [h.sq_le,hs.many]
  · have h₁ : |score v P| ≤ C+1 := by
      have : (m-k)*e ≤ m*e := mul_le_mul_of_nonneg_right (by linarith) he
      linarith [h.score_le,hs.total]
    have h₂ := hs.C_nonneg
    have h₄ : 0 ≤ β₁*d := (sq_nonneg _).trans hs.large
    calc
      (score v P)^2 ≤ (C+1)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      _ ≤ (2*(C+2))^2 := by nlinarith
      _ ≤ β₁*d := hs.large
      _ ≤ n^2*(β₁*d) := le_mul_of_one_le_left h₄ (one_le_pow₀ (by linarith))
      _ = _ := by ring

theorem Far.next (h : Far v d m C e (k+1) (n+1) P) (hs : Room v d m β β₁ τ C a w e M n₀)
    (hX : X ⊆ P) (hc : X.card = d) (hin : Slot v β a w X) : Far v d m C e k n (P \ X) := by
  refine ⟨?_,?_,?_⟩
  · rw [card_sdiff_of_subset hX,h.card,hc,Nat.succ_mul]; omega
  · have h₁ := _root_.abs_le.mp h.sq_le
    have h₂ := _root_.abs_le.mp hin.2
    have := hs.beta
    rw [sq_sdiff v hX,_root_.abs_le]
    push_cast at h₁ ⊢
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · have h₁ := h.score_le
    have h₂ := hin.1.abs_le hs.start hs.finish
    rw [score_sdiff v hX]
    push_cast at h₁
    have := abs_sub (score v P) (score v X)
    linarith

/-- The lower bound for one row. -/
noncomputable def Kl (β₁ τ w M : ℝ) : ℝ := w*LastTools.phi 0*(1-β₁)*(1-2*M^2)-80*τ

theorem Far.lower (h : Far v d m C e k n P) (hs : Room v d m β β₁ τ C a w e M n₀)
    (hn : n₀ ≤ n) : Kl β₁ τ w M ≤ rowAvg d P (fun X => ind (InSlot v a w X)) := by
  have ht := h.typical hs hn
  have hn₁ : (n₀:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : (2:ℝ) ≤ n₀ := by exact_mod_cast hs.rows
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have he : 0 ≤ e := (add_nonneg hs.start hs.w_nonneg).trans hs.finish
  have h₁ : |score v P| ≤ C+1 := by
    have : (m-k)*e ≤ m*e := mul_le_mul_of_nonneg_right (by linarith) he
    linarith [h.score_le,hs.total]
  have h₂ : |score v P/n| ≤ M/2 := by
    rw [abs_div,abs_of_nonneg (by linarith : (0:ℝ) ≤ n)]
    have := hs.C_nonneg
    calc
      _ ≤ (C+1)/n₀ := by gcongr
      _ ≤ _ := hs.left
  have h₃ := _root_.abs_le.mp h₂
  have h₄ : 1 ≤ β₁*d := by nlinarith [hs.large,hs.C_nonneg]
  have := hs.start; have := hs.right; have := hs.finish
  exact row_lower ht (hs.rows.trans hn) hs.small.2 h₄ hs.tau hs.w_nonneg hs.M_le
    (by linarith) (by linarith)

theorem slot_lower (hs : Room v d m β β₁ τ C a w e M n₀) (hK : 0 ≤ Kl β₁ τ w M)
    (hK₁ : Kl β₁ τ w M ≤ 1) : ∀ {k n : ℕ} {P : Row N}, n₀ ≤ n → Far v d m C e k (n+k) P →
    (Kl β₁ τ w M)^k ≤ seqAvg d k P fun t =>
      ind ((∀ X ∈ t, Slot v β a w X) ∨ ∃ X ∈ t, ¬RowOk v β X)
  | 0, n, P, _, h => by
    rw [pow_zero]
    exact (ind_true (Or.inl (by simp))).ge
  | k+1, n, P, hn, h => by
    classical
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left (h.lower hs (by omega)) (pow_nonneg hK k)).trans ?_
    rw [← rowAvg_mul]
    refine rowAvg_mono fun X hX hc => ?_
    have hcard : k*d ≤ (P \ X).card := by
      rw [card_sdiff_of_subset hX,h.card,hc]
      have : (n+(k+1))*d = n*d+k*d+d := by ring
      omega
    by_cases hin : InSlot v a w X
    swap
    · rw [ind_false hin,mul_zero]
      exact seqAvg_nonneg hcard fun _ _ => ind_nonneg _
    rw [ind_true hin,mul_one]
    by_cases hok : RowOk v β X
    · refine (slot_lower hs hK hK₁ hn (h.next (n := n+k) hs hX hc ⟨hin,hok⟩)).trans
        (seqAvg_mono fun t _ => ind_mono fun hh => ?_)
      rcases hh with hh | ⟨Y,hY,hh⟩
      · refine Or.inl fun Y hY => ?_
        rcases List.mem_cons.mp hY with rfl | hY
        · exact ⟨hin,hok⟩
        · exact hh Y hY
      · exact Or.inr ⟨Y,List.mem_cons_of_mem _ hY,hh⟩
    · refine (pow_le_one₀ hK hK₁).trans (le_of_eq ?_)
      exact ((seqAvg_congr fun t _ => ind_true (Or.inr ⟨X,List.mem_cons_self,hok⟩)).trans
        (seqAvg_const hcard 1)).symm

end WindowRepairs
