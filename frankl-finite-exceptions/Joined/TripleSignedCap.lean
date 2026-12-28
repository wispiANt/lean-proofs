module

public import Joined.DiscreteCap

@[expose] public section

open WindowRanks
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_signed_cap {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (u : Λ → ℝ) (J : Ω → ℤ) (S : Λ → ℤ) (l h : ℤ)
    (hw : ∀ o, 0 ≤ w o) (hu : ∀ o, 0 ≤ u o)
    (hlh : l ≤ h) (hunit : ∑ o, w o = 1) (hunit' : ∑ o, u o = 1)
    (hJ : ∀ o, J o ∈ Icc l h) (hS : ∀ o, S o ∈ Icc l h)
    (hdom : ∀ i ∈ Ioc l h,
      (∑ o, u o * (if i ≤ S o then 1 else 0)) ≤ ∑ o, w o * (if i ≤ J o then 1 else 0)) :
    ∃ k ∈ Icc l h, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let mass (o : Ω × Bool) := w o.1 * (if o.2 then θ else 1-θ)
      let cap (o : Ω × Bool) := min (J o.1) (k + if o.2 then 1 else 0)
      (∀ o, 0 ≤ mass o ∧ cap o ∈ Icc l h ∧ cap o ≤ J o.1) ∧
      (∑ o, mass o) = 1 ∧ (∑ o, mass o * (cap o : ℝ)) = (∑ o, u o * (S o : ℝ)) ∧
      ∀ f : ℤ → ℝ, Monotone (fun i => f (i+1)-f i) →
        (∑ o, mass o * f (cap o)) ≤ ∑ o, u o * f (S o) := by
  let X o := (J o-l).toNat
  let Y o := (S o-l).toNat
  have hX (o) : X o ≤ (h-l).toNat := by
    have := mem_Icc.mp (hJ o)
    unfold X; omega
  have hY (o) : Y o ≤ (h-l).toNat := by
    have := mem_Icc.mp (hS o)
    unfold Y; omega
  have hd (i) (hi : i < (h-l).toNat) : naturalSurvival u Y i ≤ naturalSurvival w X i := by
    have he (t : ℤ) : i < (t-l).toNat ↔ l+i+1 ≤ t := by omega
    simp only [naturalSurvival,X,Y,he]
    exact hdom _ (mem_Ioc.mpr (by omega))
  obtain ⟨k,hk,θ,hθ,hm,hc⟩ := adjacent_cap_convex_order w u X Y _ hw hu
    (hunit.trans hunit'.symm) hX hY hd
  refine ⟨l+k,mem_Icc.mpr (by omega),θ,hθ,?_⟩
  intro mass cap
  have hmass : ∑ o, mass o = 1 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun o _ => ?_) hunit
    simp [mass,Fintype.sum_bool]
    ring
  have hcap (o : Ω × Bool) :
      l + ((min (X o.1) (k + if o.2 then 1 else 0):ℕ):ℤ) = cap o := by
    have := mem_Icc.mp (hJ o.1)
    unfold X cap
    split <;> omega
  have hrow (o) : l+(Y o:ℤ) = S o := by
    have := mem_Icc.mp (hS o)
    unfold Y; omega
  refine ⟨?_,hmass,?_,?_⟩
  · intro o
    have := mem_Icc.mp (hJ o.1)
    refine ⟨mul_nonneg (hw _) (by split; exact hθ.1; exact sub_nonneg.mpr hθ.2),?_⟩
    unfold cap
    rw [mem_Icc]
    split <;> omega
  · have he (o) : (cap o:ℝ) = (l:ℝ)+((min (X o.1) (k + if o.2 then 1 else 0):ℕ):ℝ) := by
      exact_mod_cast (hcap o).symm
    have he' (o) : (S o:ℝ) = (l:ℝ)+(Y o:ℝ) := by exact_mod_cast (hrow o).symm
    simp only [he,he',mul_add,sum_add_distrib,← sum_mul,hmass,hunit']
    rw [show (∑ o, mass o * ((min (X o.1) (k + if o.2 then 1 else 0):ℕ):ℝ)) =
      ∑ o, u o * (Y o:ℝ) from hm]
  · intro f hf
    have hmono : Monotone (fun i : ℕ => f (l+((i+1:ℕ):ℤ))-f (l+i)) := by
      simp only [Nat.cast_add,Nat.cast_one,← add_assoc]
      exact fun i j hij => hf (by omega : l+(i:ℤ) ≤ l+j)
    have h := hc (fun i => f (l+i)) hmono
    simpa only [hcap,hrow,mass] using h

end Window.Pairs
