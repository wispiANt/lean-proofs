module

public import Kurz.Spectral

public noncomputable section
namespace Kurz
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem dimension_order (K : Space V) :
    (pts K).card = 2 ^ Module.finrank F K := by
  let _ : Fintype K := Fintype.ofFinite K
  have hh : Fintype.card K = (pts K).card := Fintype.card_subtype _
  rw [← hh, Module.card_eq_pow_finrank (K := F), ZMod.card]

theorem finiteDual : Finite (Dual V) :=
  Finite.of_injective (fun ξ : Dual V => (ξ : V → F))
    (fun _ _ hh => LinearMap.ext (congrFun hh))

variable [Fintype (Dual V)] {S : Finset V} {r : ℕ}

omit [Fintype (Dual V)] in
private theorem one_nonneg (h : Input S r 1) (ξ : Dual V) :
    0 ≤ walsh (weight S 1) ξ := by
  have hl : -(S.card : ℝ) ≤ ∑ x ∈ S, chi ξ x := by
    simpa using sum_le_sum (s := S) (f := fun _ => (-1 : ℝ)) (g := chi ξ)
      (fun x _ => by unfold chi; split <;> norm_num)
  have hb : -(scale r : ℝ) < walsh (weight S 1) ξ := by
    rw [walsh, weighted_sum, show chi ξ 0 = 1 by simp [chi]]
    have hc := card_real h
    norm_num at hc ⊢
    linarith
  rcases lattice_gap (by positivity) (lattice_of_input h ξ) with he|he
  · exact he.ge
  by_contra! hn
  rw [abs_of_neg hn] at he
  linarith

theorem one_split (ho : Orth (V := V)) (h : Input S r 1) : Splits S r 1 := by
  let T := insert 0 S
  let f := weight S 1
  have hf (x : V) : f x = if x ∈ T then 1 else 0 := by
    by_cases hx : x = 0
    · simp [f,weight,ind,hx,h.zero,T]
    · simp [f,weight,ind,hx,T]
  have h0 : (0 : V) ∈ T := mem_insert_self ..
  have hadd (x y : V) (hx : x ∈ T) (hy : y ∈ T) : x + y ∈ T := by
    have hi : (∑ ξ, walsh f ξ * chi ξ x) + (∑ ξ, walsh f ξ * chi ξ y) ≤
        (∑ ξ, walsh f ξ * chi ξ (x+y)) + ∑ ξ, walsh f ξ * chi ξ 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro ξ _
      rw [← mul_add, ← mul_add, sign_product, show chi ξ 0 = 1 by simp [chi]]
      apply mul_le_mul_of_nonneg_left _ (one_nonneg h ξ)
      unfold chi
      split <;> split <;> norm_num
    by_contra hn
    simp only [invert_sum ho,hf,ite_eq_left hx,ite_eq_left hy,ite_eq_left h0,ite_eq_right hn] at hi
    have : (0 : ℝ) < Fintype.card (Dual V) := by positivity
    linarith
  let K : Space V := {
    carrier := ↑T
    zero_mem' := h0
    add_mem' := fun {x y} => hadd x y
    smul_mem' := by
      intro a x hx
      rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) a with rfl|rfl
      · simpa using h0
      · simpa using hx }
  have hK : pts K = T := by ext x; simp [pts,K]
  refine ⟨{K}, by simp, ?_, ?_⟩
  · intro L hL
    obtain rfl := mem_singleton.mp hL
    apply Nat.pow_right_injective (a := 2) (by decide)
    change 2 ^ Module.finrank F K = scale r
    rw [← dimension_order, hK, show T = insert 0 S from rfl, card_insert_of_notMem h.zero,
      h.size, one_mul, Nat.sub_add_cancel (scale_pos' r)]
  · intro x hx
    by_cases hs : x ∈ S <;> simp [filter_singleton, K,T,hx,hs]
end Kurz
