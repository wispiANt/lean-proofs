module

public import GeneralPosition.Mass

@[expose] public section

open Finset
namespace Cascade.Scalar
noncomputable section
variable {ι : Type} [Fintype ι] {r : ι → ℕ} {q Z num den : ℕ}

structure Profile (r : ι → ℕ) (q Z : ℕ) (z : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ z i
  le : ∀ i, 1 ≤ i → i ≤ q → z i ≤ Z
  suffix : ∀ i, 1 ≤ i → i ≤ q →
    z i ^ 2 ≤ scale * i * ∑ j ∈ low r q i, z (r j)
  ratio : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → (i:ℝ)*z j^2 ≤ j*z i^2

theorem scale_pos : 0 < scale := by decide

theorem scaled {G : ℕ} (hf : Factor q num den)
    (hg : 0 < G) (hl : G ≤ ∑ j ∈ low r q 1, r j)
    (hz : Z*num ≤ scale*G*den) :
    ∃ (z : ℕ → ℝ) (a : ι), Profile r q Z z ∧ a ∈ low r q 1 ∧ z (r a) = Z ∧
      (↑(∑ j ∈ low r q 1, r j) : ℝ) * den * Z ≤
        num * (r a : ℝ) * ∑ j ∈ low r q (r a), z (r j) := by
  classical
  obtain ⟨v,hv⟩ := ideal_exists r q
  have hn : (low r q 1).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hl
    omega
  obtain ⟨a,ha,hm⟩ := hv.maximum hn
  let V := v (r a)
  have hp : 0 < V := hv.pos a ha
  have hmass := hf.2.2 hv hm
  have hs : (Z:ℝ) ≤ scale*V := by
    apply le_of_mul_le_mul_right _ (show 0 < (num:ℝ) by exact_mod_cast hf.2.1)
    have h1 : Z*num ≤ scale*(∑ j ∈ low r q 1, r j)*den :=
      hz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
    have h2 : (Z:ℝ)*num ≤ (scale:ℝ)*(↑(∑ j ∈ low r q 1, r j) : ℝ)*den := by exact_mod_cast h1
    change _ ≤ (num:ℝ)*V at hmass
    linarith only [h2,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) scale)]
  let t := (Z:ℝ)/V
  let z := fun i => t*v i
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ scale := (div_le_iff₀ hp).mpr hs
  have he (i) : (∑ j ∈ low r q i, z (r j)) = t * ∑ j ∈ low r q i, v (r j) :=
    (mul_sum _ _ _).symm
  have hz' : t*V = Z := div_mul_cancel₀ _ hp.ne'
  refine ⟨z,a,⟨fun i => mul_nonneg ht (hv.nn i),?_,?_,?_⟩,ha,hz',?_⟩
  · intro i hi hq
    exact (mul_le_mul_of_nonneg_left (hm i hi hq) ht).trans_eq hz'
  · intro i hi hq
    rw [he,show z i = t*v i from rfl,mul_pow,hv.eq i hi hq]
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
      (sum_nonneg (s := low r q i) (f := fun j => v (r j)) (fun _ _ => hv.nn _))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' ht) hn]
  · intro i j hi hij hj
    unfold z
    rw [mul_pow,mul_pow,mul_left_comm,mul_left_comm (j:ℝ)]
    exact mul_le_mul_of_nonneg_left (hv.ratio hi hij hj) (sq_nonneg _)
  rw [he]
  apply (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)).trans
  have hh := hv.eq (r a) ((mem_low r q).mp ha).1 ((mem_low r q).mp ha).2
  change (num:ℝ)*V*Z ≤ _
  rw [← hz']
  change V^2 = _ at hh
  exact le_of_eq (by rw [show (num:ℝ)*V*(t*V) = num*t*V^2 by ring,hh]; ring)

theorem Profile.compare {z : ℕ → ℝ} (h : Profile r q Z z)
    {i j R : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q)
    (hr : q*scale*scale ≤ i*R*R) : (scale:ℝ)*z j ≤ R*z i := by
  have h1 : (j:ℝ)*scale*scale ≤ (i:ℝ)*R*R := by
    exact_mod_cast (Nat.mul_le_mul_right scale (Nat.mul_le_mul_right scale hj)).trans hr
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (h.nn i))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < i by exact_mod_cast hi)
  linarith only [mul_le_mul_of_nonneg_right (h.ratio i j hi hij hj) (sq_nonneg (scale:ℝ)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (z i))]

end
end Cascade.Scalar
