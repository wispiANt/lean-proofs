module

public import ChanPak.Presentation
public import ChanPak.Gadget

@[expose] public section


noncomputable section
open Computability PaperLib.Computability
open scoped Classical
namespace ChanPak
variable {α Γ : Type}

def FastMarked (ea : α → List Γ) (P : α → Marked) : Prop :=
  ∃ F : ∀ x, Presentation (P x).carrier, Fast ea F ∧
    ∀ x, ∃ i : Fin (F x).n, i.val = 0 ∧ (F x).label i = (P x).mark

def word : List Bool → Marked
  | [] => unitMark
  | true :: l => Step.switch (word l)
  | false :: l => Step.keep (word l)

theorem size_word (l : List Bool) : size (word l) = l.length + 1 := by
  induction l with
  | nil => exact unitMark_size
  | cons b l ih => cases b <;> simp [word, Step.size_keep, Step.size_switch, ih]

private theorem add_word (l : List Bool) (k : ℕ) :
    ∃ m : List Bool, m.length = l.length + k ∧ ratio (word m) = k + ratio (word l) := by
  induction k with
  | zero => exact ⟨l,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨m,hm,hr⟩ := ih
    exact ⟨false :: m,by simp [hm,add_assoc],by rw [word,Step.ratio_keep,hr,Nat.cast_succ]; ring⟩

theorem realize_word (N b : ℕ) (hb : 0 < b) (h : b ≤ N) :
    ∃ l : List Bool, l.length + 1 = quotientSum N b ∧ ratio (word l) = (N : ℚ) / b := by
  have hdiv : 0 < N / b := Nat.div_pos h hb
  have hcast : ((N / b - 1 : ℕ) : ℚ) = (N / b : ℕ) - (1 : ℚ) := by
    rw [Nat.cast_sub hdiv,Nat.cast_one]
  have heq : (N : ℚ) / b = ((N / b : ℕ) : ℚ) + (N % b : ℕ) / (b : ℚ) := by
    have hc : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hk : (N : ℚ) = ((N / b : ℕ) : ℚ) * b + (N % b : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' N b).symm
    rw [hk, add_div, mul_div_cancel_right₀ _ hc]
  rw [quotientSum_step N b hb, heq]
  by_cases hr : N % b = 0
  · obtain ⟨m,hm,hM⟩ := add_word [] (N / b - 1)
    refine ⟨m, ?_, ?_⟩
    · rw [hm,List.length_nil,hr,quotientSum_zero]; omega
    · rw [hM,hcast,word,unitMark_ratio,hr,Nat.cast_zero,zero_div]; ring
  · have hlt := Nat.mod_lt N hb
    obtain ⟨l,hl,hL⟩ := realize_word b (N % b) (Nat.pos_of_ne_zero hr) hlt.le
    obtain ⟨m,hm,hM⟩ := add_word (true::l) (N / b - 1)
    refine ⟨m, ?_, ?_⟩
    · rw [hm,List.length_cons]; omega
    · rw [hM,hcast,word,Step.ratio_switch,hL,inv_div]; ring
termination_by b

end ChanPak
