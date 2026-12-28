module

public import Joined.Tree.MarkedSlotOccupancy
public import Joined.Tree.PoolLikelihood
public import Joined.Window.Defs

@[expose] public section

open Finset LastTools Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The normalized likelihood on the actual marked non-root pool
has an exponential second-moment bound in the counting norm of the
weights. The part size cancels in the exponent. -/
theorem marked_nonroot_likelihood_second_moment {n k i j r rows b g L : ℕ}
    (I : Finset ℕ) (hIb : I.card = b) (hI : I.Nonempty) (hrows : r ≤ 3*rows)
    (hi : i ≤ (receivedSlots 0 (j+i) rows I).card) (hmarks : j+i ≤ r)
    (hr : 0 < r) (hg : 96 ≤ g) (hb : 5*b ≤ 3*r) (hL : 20*L ≤ g)
    (hn : 19*(r*g) ≤ 20*n) (hk₀ : b*(g-L) ≤ k) (hk₁ : k ≤ b*(g+L))
    (a : Fin n → ℝ) (ha : ∀ x, 0 ≤ a x) (σ B : ℝ) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hosc : ∀ x y, 128*σ*|a x-a y| ≤ B) :
    let w (x : Fin n) := 1+σ*(g : ℝ)*a x
    let C := 64*12*(1+Real.exp B+B)*16^2
    let Q (T : Row n) := Real.exp (logCellLikelihood univ w j i T)
    (𝔼 T ∈ slice n k, (Q T/smean univ k Q-1)^2) ≤ Real.exp (C*b*(σ^2*(∑ x,(a x)^2)/(r : ℝ)))-1 := by
  intro w C Q
  have hgp : 0 < g := by omega
  have hgp' : (0 : ℝ) < g := by exact_mod_cast hgp
  obtain ⟨hkn,hrest,hpool,hkscale⟩ := nonroot_tilt_pool_room r b g L n k hr hgp hb hL hn hk₀ hk₁
  have hpop : (r : ℝ)*(g : ℝ)/2 ≤ n := by
    have h : (19 : ℝ)*((r : ℝ)*g) ≤ 20*n := by exact_mod_cast hn
    linarith only [h,mul_nonneg (Nat.cast_nonneg r) hgp'.le]
  have hpool' : (I.card : ℝ)*(g : ℝ)/2 ≤ k := by rwa [hIb]
  let η := max (((j+i : ℕ) : ℝ)/n) (((receivedSlots 0 (j+i) rows I).card : ℝ)/k)
  have hη₀ : 0 ≤ η := (by positivity : (0 : ℝ) ≤ ((j+i : ℕ) : ℝ)/n).trans (le_max_left _ _)
  obtain ⟨hη,hηi,hηj,hi₂,hj₂,hi',hj'⟩ := marked_slot_occupancy_room I (g : ℝ)
    (by exact_mod_cast hg) hr hI hrows hmarks hpool' hpop hrest hi (by omega : j ≤ j+i)
  let b₀ := (g : ℝ)*B/128
  have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hw (x : Fin n) : 1 ≤ w x := by
    change 1 ≤ 1+σ*(g : ℝ)*a x
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hσ hgp'.le) (ha x))
  have hwind (x y : Fin n) : |w x-w y| ≤ b₀ := by
    have heq : w x-w y = (σ*(g : ℝ))*(a x-a y) := by dsimp only [w]; ring
    rw [heq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ σ*(g : ℝ))]
    dsimp only [b₀]
    nlinarith only [mul_le_mul_of_nonneg_right (hosc x y) hgp'.le]
  have hstep : 2*(8*η/1)*b₀ ≤ B := by
    refine (mul_le_mul_of_nonneg_right (show 2*(8*η/1) ≤ 2*(8*(8/(g : ℝ))/1) by linarith only [hη]) hb₀).trans_eq ?_
    dsimp only [b₀]
    field_simp [hgp'.ne']
    <;> ring
  have hk₁' : (k : ℝ) ≤ 2*b*(g : ℝ) := by
    have h := (show (k : ℝ) ≤ (b : ℝ)*((g : ℝ)+L) by exact_mod_cast hk₁)
    have hL' : (20 : ℝ)*L ≤ g := by exact_mod_cast hL
    nlinarith only [h,mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg (α := ℝ) b),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hgp'.le]
  have hηj' : (j : ℝ) ≤ η*n := hηj
  have hVar := pool_likelihood_second_moment (univ : Row n) w k j i 1 η b₀ B
    (by norm_num) hη₀ hb₀ (fun x _ => hw x) (fun x _ y _ => hwind x y)
    hi' (by simpa using hj') (by simpa using hrest) hi₂ (by simpa using hj₂)
    hηi (by simpa only [card_univ,Fintype.card_fin] using hηj') hstep
  have hR := pool_exposure_scale n k b r g hr hpop hk₁' hrest hkn
  have hτ := marked_pool_likelihood_scale I (g : ℝ) σ hgp' hσ hr hI hrows hmarks hpool' hpop a
  have hτ' : η^2*(∑ x,(w x-1)^2)/(r : ℝ) ≤ 64*(σ^2*(∑ x,(a x)^2)/(r : ℝ)) :=
    hτ.trans_eq (by ring)
  refine hVar.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  simp only [card_univ,Fintype.card_fin]
  calc
    _ ≤ (1+Real.exp B+B)*(2*(8*η/1))^2*(12*b/r)*∑ x,(w x-1)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)
    _ = (12*(1+Real.exp B+B)*16^2*b)*(η^2*(∑ x,(w x-1)^2)/(r : ℝ)) := by ring
    _ ≤ (12*(1+Real.exp B+B)*16^2*b)*(64*(σ^2*(∑ x,(a x)^2)/(r : ℝ))) :=
      mul_le_mul_of_nonneg_left hτ' (by positivity)
    _ = _ := by dsimp only [C]; ring

end WindowTree
