module

public import Shen.Structure.Balance.Order

@[expose] public section
namespace BrualdiShen.Restore
open Finset
variable {m n : ℕ} {B : Board m n}

structure Pairs (m : ℕ) where
  mate : Fin m → Fin m
  inv : Function.Involutive mate
  free : ∀ i, mate i ≠ i

def turn (hm : m = m/2 + m/2) (i : Fin m) : Fin m :=
  if h : i.val < m/2 then ⟨i.val + m/2, by omega⟩ else ⟨i.val - m/2, by omega⟩

theorem turn_val (hm : m = m/2 + m/2) (i : Fin m) :
    (turn hm i).val = if i.val < m/2 then i.val + m/2 else i.val - m/2 := by
  unfold turn; split <;> rfl

theorem turn_inv (hm : m = m/2 + m/2) : Function.Involutive (turn hm) := by
  intro i
  apply Fin.ext
  simp only [turn_val]; split_ifs <;> omega

theorem turn_free (hm : m = m/2 + m/2) (i : Fin m) : turn hm i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  rw [turn_val] at he
  split at he <;> omega

theorem interlace (hm : m = m/2 + m/2) (a b : Fin m) :
    let l := min a (turn hm a)
    let u := max a (turn hm a)
    (l ≤ b ∧ b ≤ u) ∨ (l ≤ turn hm b ∧ turn hm b ≤ u) := by
  simp only [min_le_iff,le_max_iff]
  simp only [Fin.le_def,turn_val]; split_ifs <;> omega

def opposite (hm : m = m/2 + m/2) (σ : Equiv.Perm (Fin m)) : Pairs m where
  mate i := σ (turn hm (σ.symm i))
  inv i := by simp [turn_inv hm _]
  free i h := turn_free hm (σ.symm i) (σ.injective (h.trans (σ.apply_symm_apply i).symm))

def Consistent (B : Board m n) (p : Pairs m) : Prop :=
  ∀ x i j, B i x = B (p.mate i) x → B j x = B (p.mate j) x → B i x = B j x

theorem consistent (em : Even m) (hs : ∀ i x, IsSign (B i x)) (h : SignedStaircase B) :
    ∃ p, Consistent B p := by
  have hm : m = m/2 + m/2 := by obtain ⟨k,hk⟩ := em; omega
  obtain ⟨σ,hσ⟩ := ordered hs h
  refine ⟨opposite hm σ, ?_⟩
  intro x i j hi hj
  obtain ⟨z,hz,hz'⟩ := hσ x
  have aux (a b : Fin m) (ha : B a x = B ((opposite hm σ).mate a) x)
      (hb : B b x = B ((opposite hm σ).mate b) x) (he : B a x = z) : B b x = z := by
    have h₀ : B (σ (σ.symm a)) x = z := by simpa using he
    have h₁ : B (σ (turn hm (σ.symm a))) x = z := ha.symm.trans he
    have inside := hz' (min (σ.symm a) (turn hm (σ.symm a)))
    have hl : B (σ (min (σ.symm a) (turn hm (σ.symm a)))) x = z := by
      rcases min_choice (σ.symm a) (turn hm (σ.symm a)) with e|e <;> rw [e] <;> assumption
    have hu : B (σ (max (σ.symm a) (turn hm (σ.symm a)))) x = z := by
      rcases max_choice (σ.symm a) (turn hm (σ.symm a)) with e|e <;> rw [e] <;> assumption
    rcases interlace hm (σ.symm a) (σ.symm b) with h|h
    · simpa using inside _ _ h.1 h.2 hl hu
    · exact hb.trans (inside _ _ h.1 h.2 hl hu)
  have h₁ := aux i j hi hj
  have h₂ := aux j i hj hi
  rcases hz with rfl|rfl <;> rcases hs i x with a|a <;> rcases hs j x with b|b <;> omega

end BrualdiShen.Restore
