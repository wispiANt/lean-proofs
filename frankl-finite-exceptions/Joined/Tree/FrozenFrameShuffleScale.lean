module

public import Joined.Tree.FrozenThresholdShuffle

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Replacing an aggregate by the short positional shuffle
has a bound uniform over the feasible split ranks. The square
root is evaluated at the smallest actual tested size on each part. -/
theorem frozen_frame_shuffle_scale {m N : ℕ} {I : Type*}
    (R : Finset I) (A B : Row m) (C D : Row N)
    (θ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N))
    (hθ : ∀ x, (x ∈ A ↔ x ∈ B) → θ x = x)
    (hτ : ∀ y, (y ∈ C ↔ y ∈ D) → τ y = y)
    (Δ : ℕ) (hΔ₁ : (A \ B).card+(B \ A).card ≤ Δ)
    (hΔ₂ : (C \ D).card+(D \ C).card ≤ Δ)
    (X : Bool → I → Row m) (Y : Bool → I → Row N)
    (base : Bool → I → Prop) (km kn : ℕ) (hkm : 0 < km) (hkn : 0 < kn)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hroom : ∀ b : Bool, ∀ i ∈ R,
      km ≤ (X b i).card ∧ kn ≤ (Y b i).card ∧
      p*m ≤ (m : ℝ)-(X b i).card ∧ q*N ≤ (N : ℝ)-(Y b i).card)
    (test : Row m → Row N → Prop)
    (hI : ∀ U V, ∀ x ∈ U, ∀ y ∉ U, x < y → test U V → test (rightShift U x y) V)
    (hO : ∀ U V, ∀ x ∈ V, ∀ y ∉ V, x < y → test U V → test U (rightShift V x y))
    (F : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ)
    (hF : ∀ r, F r = if ∃ i ∈ R,
      (base false i ∨ test (r.1 • X false i) (r.2 • Y false i)) ∧
      (base true i ∨ test (r.1 • X true i) (r.2 • Y true i)) then 1 else 0) :
    (𝔼 r : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), |F r-F (r*(θ,τ))|) ≤
      2*(R.card : ℝ)*Δ*(2*Real.sqrt 2/(p*Real.sqrt km)+2*Real.sqrt 2/(q*Real.sqrt kn)) := by
  have hbest (a : ℝ) (ha : 0 < a) (n k d : ℕ) (hn : 0 < n) (hk : n ≤ k) (hd : d ≤ Δ) :
      (d : ℝ)*(2*Real.sqrt 2/(a*Real.sqrt k)) ≤ Δ*(2*Real.sqrt 2/(a*Real.sqrt n)) := by
    have hroot : Real.sqrt (n : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
    have hn' : 0 < a*Real.sqrt (n : ℝ) := mul_pos ha (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    refine mul_le_mul (by exact_mod_cast hd)
      (div_le_div_of_nonneg_left (by positivity) hn' (mul_le_mul_of_nonneg_left hroot ha.le))
      (by positivity) (Nat.cast_nonneg _)
  have h := frozen_threshold_shuffle_bound R A B C D θ τ hθ hτ X Y base hm hN p q hp hq
    (fun b i hi => let ⟨h₁,h₂,h₃,h₄⟩ := hroom b i hi
      ⟨hkm.trans_le h₁,hkn.trans_le h₂,h₃,h₄⟩) test hI hO F hF
  refine h.trans ?_
  calc
    _ ≤ ∑ b : Bool, ∑ _i ∈ R, (Δ : ℝ)*(2*Real.sqrt 2/(p*Real.sqrt km)+2*Real.sqrt 2/(q*Real.sqrt kn)) := by
      refine sum_le_sum fun b _ => sum_le_sum fun i hi => ?_
      rw [mul_add]
      exact add_le_add (hbest p hp km _ _ hkm (hroom b i hi).1 hΔ₁)
        (hbest q hq kn _ _ hkn (hroom b i hi).2.1 hΔ₂)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]; ring

end WindowTree
