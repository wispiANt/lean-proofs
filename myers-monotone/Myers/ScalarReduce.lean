module

public import Myers.ScalarProps

@[expose] public section

namespace Myers.K7
open Finset
variable (o : Bool) (s h : ℕ)

def Good (a b : ℚ) : Prop := ∃ t, 0 ≤ t ∧ t ≤ b ∧ t ≤ a ∧ 0 ≤ F o s h t a b

def Bounded : Prop := ∀ a b : ℕ, 1 ≤ b → b ≤ a → a ≤ R s h → Good o s h a b

theorem swap {a b : ℚ} (hg : Good o s h a b) : Good o s h b a := by
  obtain ⟨t,ht,htb,hta,hf⟩ := hg
  refine ⟨t,ht,hta,htb,?_⟩
  unfold F at *
  rw [add_comm b a]
  linarith

theorem Z_cap (x y : ℚ) : Z o s h x (min y (R s h)) = Z o s h x y := by
  rw [Z_sum,Z_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [min_assoc,min_eq_right
    (by exact_mod_cast R_mono s (Nat.sub_le h i) : (R s (h-i) : ℚ) ≤ R s h)]

theorem uncap {a b : ℚ} (hb : 0 ≤ b)
    (hg : Good o s h (min a (R s h)) b) : Good o s h a b := by
  obtain ⟨t,ht,htb,hta,hf⟩ := hg
  refine ⟨t,ht,htb,hta.trans (min_le_left _ _),?_⟩
  have he : U o s h (min a (R s h) + b) = U o s h (a+b) := by
    rcases le_total a (R s h : ℚ) with ha|ha
    · rw [min_eq_left ha]
    rw [min_eq_right ha,U,U,Z_symm,Z_symm o s h (a+b),
      ← Z_cap o s h (R s h) ((R s h : ℚ)+b),← Z_cap o s h (R s h) (a+b),
      min_eq_right (by linarith : (R s h : ℚ) ≤ R s h + b),
      min_eq_right (by linarith : (R s h : ℚ) ≤ a+b)]
  have he' : A o s h (b-t) (min a (R s h)) = A o s h (b-t) a := by rw [A,A,Z_cap]
  rw [F,he,he'] at hf
  rw [F]
  have hm := A_mono o s h b (sub_le_sub (min_le_left a (R s h)) (le_refl t))
  linarith

theorem scalar (H : Bounded o s h) : Scalar (F o s h) := by
  suffices ho : ∀ a b : ℕ, b ≤ a → Good o s h a b by
    intro a b
    rcases le_total b a with hab|hab
    · exact ho a b hab
    · exact swap o s h (ho b a hab)
  intro a b hab
  apply uncap o s h (by positivity)
  apply swap
  apply uncap o s h (by positivity)
  apply swap
  rw [← Nat.cast_min, ← Nat.cast_min]
  have hle := min_le_min_right (R s h) hab
  by_cases hb : 1 ≤ min b (R s h)
  · exact H _ _ hb hle (min_le_right _ _)
  rw [show min b (R s h) = 0 by omega,Nat.cast_zero]
  refine ⟨0,le_rfl,le_rfl,by positivity,?_⟩
  simp [F,A,U,Z_zero,Z_symm o s h _ 0]

end Myers.K7
