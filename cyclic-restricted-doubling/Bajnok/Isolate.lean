module

public import Bajnok.Spectrum

@[expose] public section

namespace Bajnok.Wang
open Finset
open scoped Pointwise
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    {A B : Finset (ZMod n)} {c : ZMod n → K}
local notation "G" => ZMod n

/-- Extract one diagonal coefficient. The weight r kills any other
representation in the same fiber. -/
lemma extract (w r : G → K) (nz : ∀ x, c x ≠ 0) (root : ∀ x, c x ^ n = 1)
    {x : G} (hx : x ∈ A) (hy : x ∈ B)
    (iso : ∀ a ∈ A, ∀ b ∈ B, c a*c b = c x*c x → a = x ∧ b = x ∨ r b = 0)
    (prod : ∀ i, wave A c w i * wave B c r i = 0) :
    w x * r x = 0 := by
  let s := (c x*c x)⁻¹
  have ds : c x*c x ≠ 0 := mul_ne_zero (nz x) (nz x)
  have aux (a b : G) (ne : c a*c b ≠ c x*c x ∨ r b = 0) :
      (∑ i ∈ range n, w a*c a^(i : ℤ)*(r b*c b^(i : ℤ))*s^i) = 0 := by
    rcases ne with ne|e
    · have geom : (∑ i ∈ range n, (c a*c b*s)^i) = 0 := by
        have bad : c a*c b*s ≠ 1 := by
          unfold s
          rw [← div_eq_mul_inv]
          exact mt (div_eq_one_iff_eq ds).mp ne
        apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr bad)
        rw [geom_sum_mul]
        simp [s,mul_pow,root]
      rw [← mul_zero (w a*r b),← geom,mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [zpow_natCast,mul_pow]
      ring
    simp [e]
  have zero : (∑ i ∈ range n, wave A c w i * wave B c r i * s^i) = 0 := by simp [prod]
  simp only [wave,sum_mul_sum] at zero
  simp only [sum_mul] at zero
  rw [sum_comm,sum_eq_single_of_mem x hx] at zero
  · rw [sum_comm,sum_eq_single_of_mem x hy] at zero
    · have eq : (∑ i ∈ range n, w x*c x^(i : ℤ)*(r x*c x^(i : ℤ))*s^i) =
          ∑ _i ∈ range n, w x*r x := by
        apply sum_congr rfl
        intro i _
        rw [zpow_natCast]
        calc
          _ = w x*r x * (c x*c x*s)^i := by rw [mul_pow,mul_pow]; ring
          _ = _ := by unfold s; rw [mul_inv_cancel₀ ds,one_pow,mul_one]
      rw [eq,sum_const,card_range,nsmul_eq_mul] at zero
      exact (mul_eq_zero.mp zero).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne _))
    · intro b hb ne
      exact aux x b (or_iff_not_imp_left.mpr fun h =>
        (iso x hx b hb (not_not.mp h)).resolve_left fun e => ne e.2)
  · intro a ha ne
    rw [sum_comm]
    apply sum_eq_zero
    intro b hb
    exact aux a b (or_iff_not_imp_left.mpr fun h =>
      (iso a ha b hb (not_not.mp h)).resolve_left fun e => ne e.1)

lemma diagonal_weight (w v : G → K) (inj : Function.Injective c)
    (nz : ∀ x, c x ≠ 0) (root : ∀ x, c x ^ n = 1)
    (sep : ∀ a b x, c a*c b = c x*c x → a+b = dbl x)
    (vn : ∀ x ∈ B, v x ≠ 0)
    (prod : ∀ i, wave A c w i * wave B c v i = 0 ∧ wave A c w i * wave B c v (i+1) = 0)
    {x : G} (hx : x ∈ A) (hy : x ∈ B) (miss : dbl x ∉ wedge A B) : w x = 0 := by
  obtain ⟨d,nd,other⟩ : ∃ d : K, c x ≠ d ∧ ∀ y, dbl y = dbl x → y ≠ x → c y = d := by
    by_cases ex : ∃ y, dbl y = dbl x ∧ y ≠ x
    · obtain ⟨y,e,ne⟩ := ex
      refine ⟨c y,fun h => ne (inj h.symm),fun z l m => ?_⟩
      exact congrArg c ((two_roots e.symm l.symm ne.symm).resolve_left m)
    exact ⟨0,nz _,fun y e ne => (ex ⟨y,e,ne⟩).elim⟩
  let r (b : G) := v b * (c b-d)
  have h (i) : wave B c r i = wave B c v (i+1) - d * wave B c v i := by
    unfold wave
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    rw [zpow_add₀ (nz b),zpow_one]
    unfold r
    ring
  refine (mul_eq_zero.mp (extract w r nz root hx hy ?_ ?_)).resolve_right
    (mul_ne_zero (vn x hy) (sub_ne_zero.mpr nd))
  · intro a ha b hb eq
    have e := sep _ _ _ eq
    have ab : a = b := by
      by_contra ne
      exact miss (mem_wedge.mpr ⟨_,ha,_,hb,ne,e⟩)
    subst b
    by_cases l : a = x
    · exact Or.inl ⟨l,l⟩
    exact Or.inr (by simp [r,other _ e l])
  · intro i
    rw [h,mul_sub,mul_left_comm _ d,(prod i).1,(prod i).2,mul_zero,sub_zero]

end Bajnok.Wang
