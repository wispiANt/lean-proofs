module

public import Joined.Tree.ActualReservedAgreement
public import Joined.Tree.BoundedPairSlowClip
public import Joined.Tree.PrivatePairGainAgreement

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

theorem reserve_cutoff_inverse_sqrt_bound (k M : ℕ) (hM : 1 ≤ M) (hk : 8*M ≤ k) :
    2*Real.sqrt 2/((1/2 : ℝ)*Real.sqrt (k-M : ℕ)) ≤ 8/Real.sqrt k := by
  have ha : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < Real.sqrt (k-M : ℕ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k-M by omega))
  have hk' : 8*(M : ℝ) ≤ k := by exact_mod_cast hk
  have hs : Real.sqrt 2*Real.sqrt k ≤ 2*Real.sqrt (k-M : ℕ) := by
    have hsq : 0 ≤ (2 : ℝ)*Real.sqrt (k-M : ℕ) := by positivity
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hsq
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sq_sqrt ha.le,
      Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_sub (by omega : M ≤ k)]
    nlinarith only [hk']
  apply (div_le_div_iff₀ (by positivity : 0 < (1/2 : ℝ)*Real.sqrt (k-M : ℕ)) (Real.sqrt_pos.mpr ha)).mpr
  linarith only [hs]

/-- The actual comparison of reserved cutoff sums costs a cubic
multiple of the inverse square roots of the two central sizes.
The bound includes the actual frozen pair gain without any clip
factor on that gain. -/
theorem actual_reserved_agreement_rate {m N n : ℕ}
    (A : CompletedOrderData m N n) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hF : Shifted A.family) (hM : 1 ≤ A.M) (hclip : A.L ≤ A.M)
    (hK : 8*A.M ≤ A.K) (hg : 8*A.M ≤ A.g) (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N)
    (hδ : (1/2 : ℝ)*m ≤ (m : ℝ)-(A.K+A.M : ℕ))
    (hε : (1/2 : ℝ)*N ≤ (N : ℝ)-(A.g+A.M : ℕ)) :
    let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
    let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
    let S (U : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • I = U)
    let R (V : Row N) := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • O = V)
    (𝔼 U ∈ slice m (2*A.K), 𝔼 V ∈ slice N (2*A.g), 𝔼 p ∈ S U ×ˢ R V, 𝔼 q ∈ S U ×ˢ R V,
      if reservedCutoffSum A p ≠ reservedCutoffSum A q then (1 : ℝ) else 0) ≤
      1800*(A.M : ℝ)^3*(1/Real.sqrt A.K + 1/Real.sqrt A.g)+4*A.pairGain := by
  intro I O S R
  let Z := Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L)
  let W (z : ℤ) := ((Icc (max (-(A.M : ℤ)) (z-A.L)) (min (A.L : ℤ) (z+A.M))).card : ℝ)
  let u := 2*Real.sqrt 2/((1/2 : ℝ)*Real.sqrt (A.K-A.M : ℕ))+
    2*Real.sqrt 2/((1/2 : ℝ)*Real.sqrt (A.g-A.M : ℕ))
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hz : Z.card ≤ 4*A.M := by dsimp only [Z]; rw [Int.card_Ioc]; omega
  have hW (z : ℤ) : W z ≤ 3*A.M := by
    dsimp only [W]
    exact_mod_cast (show (Icc (max (-(A.M : ℤ)) (z-A.L)) (min (A.L : ℤ) (z+A.M))).card ≤ 3*A.M by
      rw [Int.card_Icc]
      have h₁ := le_max_left (-(A.M : ℤ)) (z-A.L)
      have h₂ := min_le_left (A.L : ℤ) (z+A.M)
      omega)
  have he (z : ℤ) : (2*(W z*(5*(A.M : ℝ)*u))+2*W z*(4*(A.M : ℝ))*u) ≤
      54*(A.M : ℝ)^2*u := by
    have hm := mul_le_mul_of_nonneg_right (hW z) (show 0 ≤ 18*(A.M : ℝ)*u by positivity)
    linarith only [hm,show W z*(18*(A.M : ℝ)*u) =
      2*(W z*(5*(A.M : ℝ)*u))+2*W z*(4*(A.M : ℝ))*u by ring,
      show 3*(A.M : ℝ)*(18*(A.M : ℝ)*u) = 54*(A.M : ℝ)^2*u by ring]
  have hsum : (∑ z ∈ Z, (2*(W z*(5*(A.M : ℝ)*u))+2*W z*(4*(A.M : ℝ))*u)) ≤
      216*(A.M : ℝ)^3*u := by
    calc
      _ ≤ ∑ _ ∈ Z, 54*(A.M : ℝ)^2*u := sum_le_sum fun z _ => he z
      _ = (Z.card : ℝ)*(54*(A.M : ℝ)^2*u) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (4*(A.M : ℝ))*(54*(A.M : ℝ)^2*u) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity)
      _ = _ := by ring
  have hu' : u ≤ 8*(1/Real.sqrt A.K + 1/Real.sqrt A.g) := by
    dsimp only [u]
    calc
      _ ≤ 8/Real.sqrt A.K+8/Real.sqrt A.g := add_le_add (reserve_cutoff_inverse_sqrt_bound A.K A.M hM hK) (reserve_cutoff_inverse_sqrt_bound A.g A.M hM hg)
      _ = _ := by ring
  have hfinal := actual_reserved_cutoff_agreement A hσ hτ hd hsep hF hclip hK hg (by omega) (by omega)
    hm hN hroomI hroomO (1/2) (1/2) (by norm_num) (by norm_num) hδ hε
  refine hfinal.trans (add_le_add hsum le_rfl) |>.trans ?_
  have he' := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 216*(A.M : ℝ)^3 by positivity)
  have hf : 0 ≤ (A.M : ℝ)^3*(1/Real.sqrt A.K+1/Real.sqrt A.g) := by positivity
  linarith only [he',hf]

end WindowTree
