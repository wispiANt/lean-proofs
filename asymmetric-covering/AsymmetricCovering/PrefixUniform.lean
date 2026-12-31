module
public import AsymmetricCovering.PrefixPack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform parity and individual coordinates under counting measure. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {t : ℕ}

theorem uniform {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X → Y) (h : ∀ i j, ∃ e : Equiv.Perm X, ∀ x, f x = i ↔ f (e x) = j)
    (g : Y → ℝ) :
    ∑ x, g (f x) = (Fintype.card X : ℝ) * ((∑ y, g y) / Fintype.card Y) := by
  let s := fun i => univ.filter (fun x => f x = i)
  obtain ⟨i⟩ := ‹Nonempty Y›
  have he (j) : (s i).card = (s j).card := by
    obtain ⟨e,he⟩ := h i j
    exact card_bij' (fun x _ => e x) (fun y _ => e.symm y)
      (fun x hx => by simpa [s,← he] using hx)
      (fun y hy => by simpa [s,he] using hy)
      (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)
  have hc : Fintype.card Y * (s i).card = Fintype.card X := by
    have ht := sum_card_fiberwise_eq_card_filter (univ : Finset X) univ f
    rw [filter_true_of_mem (fun _ _ => mem_univ _),card_univ,← sum_congr rfl
      (show ∀ j ∈ univ, (s i).card = (s j).card from fun j _ => he j)] at ht
    simpa using ht
  rw [← sum_fiberwise univ f,← hc]
  have hx (j) : ∑ x ∈ s j, g (f x) = (s i).card * g j := by
    rw [he j, sum_congr rfl (show ∀ x ∈ s j, g (f x) = g j from
      fun x hx => congrArg g (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
  change ∑ j, ∑ x ∈ s j, g (f x) = _
  simp_rw [hx]
  rw [← mul_sum,Nat.cast_mul]
  field_simp

def flip (a : Fin t) (x : Word t) := if a ∈ x then x.erase a else insert a x

theorem flip_twice (a : Fin t) (x : Word t) : flip a (flip a x) = x := by
  by_cases h : a ∈ x <;> simp [flip,h]

theorem flip_mod (a : Fin t) (x : Word t) :
    (flip a x).card % 2 = 1 ↔ ¬ x.card % 2 = 1 := by
  unfold flip
  split
  · rename_i h
    rw [card_erase_of_mem h]
    have := card_pos.mpr (show x.Nonempty from ⟨a,h⟩)
    omega
  · rw [card_insert_of_notMem ‹_›]; omega

theorem shape_sum (ht : 0 < t) (g : Finset D → ℝ) :
    ∑ x : Blocks D t, g (shape x) =
      (2:ℝ)^(Fintype.card D*t) * ((∑ y, g y) / 2^Fintype.card D) := by
  have h (i j : Finset D) : ∃ e : Equiv.Perm (Blocks D t), ∀ x, shape x = i ↔ shape (e x) = j := by
    let p := fun d => d ∈ i ↔ d ∈ j
    let f : Blocks D t → Blocks D t := fun x d => if p d then x d else flip ⟨0,ht⟩ (x d)
    have hf (x) : f (f x) = x := by
      funext d
      by_cases h : p d <;> simp [f,h,flip_twice]
    refine ⟨⟨f,f,hf,hf⟩,fun x => ?_⟩
    change shape x = i ↔ shape (f x) = j
    rw [Finset.ext_iff,Finset.ext_iff]
    apply forall_congr'
    intro d
    by_cases hd : p d
    · simp [shape,f,hd,show d ∈ i ↔ d ∈ j from hd]
    · simp only [shape,mem_filter,mem_univ,true_and,f,ite_eq_right hd,flip_mod]
      unfold p at hd
      tauto
  simpa [mul_comm (Fintype.card D) t,pow_mul] using uniform (shape (t := t)) h g

theorem coord_sum (d : D) (g : Word t → ℝ) :
    ∑ x : Blocks D t, g (x d) =
      (2:ℝ)^(Fintype.card D*t) * ((∑ y, g y) / 2^t) := by
  have h (i j : Word t) : ∃ e : Equiv.Perm (Blocks D t), ∀ x, x d = i ↔ (e x) d = j := by
    let f : Blocks D t → Blocks D t := fun x a => Equiv.swap i j (x a)
    have hf (x) : f (f x) = x := by funext a; simp [f]
    refine ⟨⟨f,f,hf,hf⟩,fun x => ?_⟩
    change x d = i ↔ Equiv.swap i j (x d) = j
    rw [← Equiv.eq_symm_apply]
    simp
  rw [uniform _ h,blocks_card]
  simp [Word]

end
end AsymmetricCovering.Prefix
