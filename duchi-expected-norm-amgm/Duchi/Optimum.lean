module

public import Duchi.Results
public import Duchi.Cycle
public import Duchi.Minimum

@[expose] public section

/-! Sharp four-draw projection constant. The lower bound applies without a
positivity hypothesis on D. The matching example has D strictly positive. -/

noncomputable section
namespace Duchi
open Equiv Real Template
variable {n : ℕ} {M : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

lemma large96 (hn : 96 ≤ n) : Large (α n) (γ n) := by
  have h : (96:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ)-1 := by linarith
  have q : 0 < (n:ℝ)-2 := by linarith
  unfold α γ
  exact ⟨by positivity,by positivity,(div_le_div_iff₀ q (by norm_num)).mpr (by linarith),
    by field_simp; linarith⟩

lemma coeff_iff (hn : 0 < n) (l : List (Fin n)) (f : List (Fin n) → ℝ) :
    coefficient n M * D l f ≤ W 4 f ↔
    scale n * ((n:ℝ)+2+M) * shuffle l f ≤ Fintype.card (Perm (Fin n)) * iid 4 f := by
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  unfold coefficient D W
  field_simp

theorem sharp_lower (hn : 96 ≤ n) (m : Minimum (α n) (γ n) M)
    (A : Fin n → Op E) (P : ∀ i, Proj (A i))
    (l : List (Fin n)) (hl : l.Nodup) (h : l.length = 4) :
    coefficient n M * D l (score A) ≤ W 4 (score A) := by
  rw [coeff_iff (by omega)]
  match l with
  | [a,b,c,d] =>
    simp at hl
    rw [show (n:ℝ)+2+M = n-1+(3+M) by ring]
    exact lowerFour A a b c d P hl.1.1 hl.1.2.1 hl.1.2.2 hl.2.1.1 hl.2.1.2 hl.2.2
      n _ (by simp) (by exact_mod_cast (show 4 ≤ n by omega)) ((large96 hn).scalar m)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

lemma cycleCost {s t a c : ℝ} (sp : 0 < s) (tp : 0 < t) (et : t^2 = 1-s^2) :
    R (cycleCert s t) + a * P (cycleCert s t) + c =
      (5+F a c s)*(cycleCert s t).d := by
  rw [F,← et,sqrt_sq tp.le]
  simp [R,P,cycleCert,base,U]
  field_simp
  ring

theorem sharp_attained (hn : 96 ≤ n) (m : Minimum (α n) (γ n) M) :
    ∃ A : Fin n → Op (Space (Fin n)), (∀ i, Proj (A i)) ∧ equalRank A ∧
      0 < D (first (by omega : 4 ≤ n)) (score A) ∧
      W 4 (score A) = coefficient n M * D (first (by omega : 4 ≤ n)) (score A) := by
  have h : 4 ≤ n := by omega
  have e : (4:ℝ) ≤ n := by exact_mod_cast h
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have m0 := m
  obtain ⟨s,⟨sp,su⟩,fs,_⟩ := m0
  let t := √(1-s^2)
  have tp : 0 < t := sqrt_pos.mpr (by linarith)
  have et : t^2 = 1-s^2 := sq_sqrt (by linarith)
  have tu : t ≤ 1 := by nlinarith
  have T := cycleTemplate sp tp (by nlinarith) et
  let A := family n (cycle s t) (fun _ => 1)
  have pr : ∀ i, Proj (A i) := projBlocks _ _ (fun _ => T.unit _) (fun i => by
    unfold pad; split <;> simp)
  have low := T.meanLower h
  refine ⟨A,pr,rankBlocks _ _,div_pos (lt_of_lt_of_le (mul_pos cp T.dp) low) cp,
    le_antisymm ?_ (sharp_lower hn m A pr _ (first_ne h) rfl)⟩
  have est := T.estimate h
  rw [cycleCost sp tp et,fs] at est
  have mp : 0 ≤ 5+M := by
    rw [← fs]
    change 0 ≤ 5+(base t+U (α n) (γ n) t/s)
    have u := (large96 hn).lowerU tp tu
    have p := (large96 hn).ap
    unfold base
    linarith only [div_pos (show 0 < U (α n) (γ n) t by linarith) sp,
      div_pos (by norm_num : (0:ℝ) < 3) tp]
  have a : 0 ≤ scale n := by
    unfold scale
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have np : 0 < (n:ℝ) := by linarith
  unfold W D coefficient A
  field_simp
  linarith only [est, mul_le_mul_of_nonneg_left low (mul_nonneg a mp)]

lemma four_le_of_96 (hn : 96 ≤ n) : 4 ≤ n := Nat.le_trans (by decide : 4 ≤ 96) hn

theorem sharp_optimum (hn : 96 ≤ n) :
    ∃ M, Minimum (α n) (γ n) M ∧
      (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (A : Fin n → Op V) (l : List (Fin n)), l.Nodup → l.length = 4 →
        (∀ i, Proj (A i)) → coefficient n M * D l (score A) ≤ W 4 (score A)) ∧
      ∃ A : Fin n → Op (Space (Fin n)), (∀ i, Proj (A i)) ∧ equalRank A ∧
        0 < D (first (four_le_of_96 hn)) (score A) ∧
        W 4 (score A) = coefficient n M * D (first (four_le_of_96 hn)) (score A) := by
  obtain ⟨M,m⟩ := (large96 hn).minimum
  exact ⟨M,m,fun _ _ _ _ A l d h p => sharp_lower hn m A p l d h, sharp_attained hn m⟩
end Duchi
