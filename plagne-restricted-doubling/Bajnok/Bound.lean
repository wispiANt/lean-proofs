module

public import Bajnok.Isolate
public import Bajnok.Degenerate

@[expose] public section

namespace Bajnok.Wang
open Finset
open scoped Pointwise
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    {A B : Finset (ZMod n)} {c u v : ZMod n → K}
local notation "G" => ZMod n

/-- On a missing sum the two weighted identities force every diagonal
frequency to be a root of the same monic quadratic. -/
lemma at_most_two (inj : Function.Injective c)
    (nz : ∀ x, c x ≠ 0) (root : ∀ x, c x ^ n = 1)
    (sep : ∀ a b x, c a*c b = c x*c x → a+b = dbl x)
    (un : ∀ x ∈ A, u x ≠ 0) (vn : ∀ x ∈ B, v x ≠ 0)
    (deg : Degenerate (wave A c u) (wave B c v)) :
    ((A+B) \ wedge A B).card ≤ 2 := by
  obtain ⟨b,t,recurrence⟩ := deg
  let w (x : G) := u x * (c x - b + t * (c x)⁻¹)
  have eq (i : ℤ) : wave A c w i =
      wave A c u (i+1) - b*wave A c u i + t*wave A c u (i-1) := by
    unfold wave
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [zpow_add₀ (nz x),zpow_one,sub_eq_add_neg i 1,zpow_add₀ (nz x),zpow_neg_one]
    unfold w
    ring
  have roots (z) (hz : z ∈ (A+B) \ wedge A B) :
      ∃ x, dbl x = z ∧ c x ^ 2 - b*c x + t = 0 := by
    obtain ⟨h,miss⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    have hxy : x = y := by
      by_contra ne
      exact miss (mem_wedge.mpr ⟨_,hx,_,hy,ne,rfl⟩)
    subst y
    have z := diagonal_weight w v inj nz root sep vn (fun i => by rw [eq]; exact recurrence i)
      hx hy miss
    have a := (mul_eq_zero.mp z).resolve_left (un x hx)
    refine ⟨x,rfl,?_⟩
    linear_combination c x * a - t * mul_inv_cancel₀ (nz x)
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp h
  obtain ⟨p,rfl,a⟩ := roots x hx
  obtain ⟨q,rfl,d⟩ := roots y hy
  obtain ⟨r,rfl,e⟩ := roots z hz
  have pair (s : G) (ne : dbl p ≠ dbl s) (l : c s^2-b*c s+t = 0) :
      c p + c s = b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show c p ≠ c s from
      fun h => ne (congrArg dbl (inj h))))
    linear_combination a - l
  exact yz (congrArg dbl (inj (add_left_cancel ((pair q xy d).trans (pair r xz e).symm))))

omit [NeZero n] [CharZero K] in
lemma rev_wave (A : Finset G) (c u : G → K) :
    rev (wave A c u) = wave A (fun x => (c x)⁻¹) u := by
  ext i
  simp [rev,wave]

lemma finish (inj : Function.Injective c)
    (nz : ∀ x, c x ≠ 0) (root : ∀ x, c x ^ n = 1)
    (sep : ∀ a b x, c a*c b = c x*c x → a+b = dbl x)
    (un : ∀ x ∈ A, u x ≠ 0) (vn : ∀ x ∈ B, v x ≠ 0)
    (d : BlockData n (wave A c u) (wave B c v)) :
    ((A+B) \ wedge A B).card ≤ 2 := by
  rcases dichotomy d with h|h
  · exact at_most_two inj nz root sep un vn h
  rw [rev_wave,rev_wave] at h
  have comm : wedge A B = wedge B A := by
    ext z
    rw [mem_wedge,mem_wedge]
    constructor <;> rintro ⟨x,hx,y,hy,ne,rfl⟩ <;> exact ⟨_,hy,_,hx,ne.symm,add_comm _ _⟩
  rw [comm,add_comm]
  apply at_most_two (c := fun x => (c x)⁻¹) _ _ _ _ vn un h
  · exact fun _ _ e => inj (inv_injective e)
  · exact fun x => inv_ne_zero (nz x)
  · intro x
    rw [inv_pow,root,inv_one]
  · intro x y a e
    apply sep
    apply inv_injective
    simpa only [mul_inv] using e

end Bajnok.Wang
#print axioms Bajnok.Wang.finish
