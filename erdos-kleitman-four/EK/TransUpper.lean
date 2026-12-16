module

public import EK.TransEnergy
public import EK.LocalSpecInclusion

@[expose] public section


open Finset EMC EMC.Spec
noncomputable section
namespace EK.Trans
variable {α : Type*} [DecidableEq α] {k : ℕ}

lemma expand (hk : 0 < k) {s : Finset α} (hs : k ≤ s.card) (f g : Finset α → ℝ) :
    avg (layer k s) (fun B => avg (layer (k-1) B) (fun A => (f A - g B)^2)) =
    dot (layer (k-1) s) f f + dot (layer k s) g g -
      2 * dot (layer k s) (fun B => avg (layer (k-1) B) f) g := by
  have e (B : Finset α) (hb : B ∈ layer k s) :
      avg (layer (k-1) B) (fun A => (f A - g B)^2) =
      avg (layer (k-1) B) (fun A => f A * f A) + g B * g B -
        2 * (avg (layer (k-1) B) f * g B) := by
    have hn : (layer (k-1) B).Nonempty :=
      powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hb).2]; omega)
    simp only [sub_sq]
    simp only [sq, avg_add, avg_sub, avg_mul_right, avg_mul_left, avg_const hn]
    ring
  rw [avg_congr e, avg_sub, avg_add, avg_mul_left, avg_inc_marginal hs (by omega : k-1 ≤ k)]
  rfl

private lemma scalar {x a b c d : ℝ} (hx : 0 < x)
    (h1 : d ≤ (x-1)*(2*x)/(x*(2*x+1))*a)
    (h2 : 0 ≤ 1*(1*d+2*c)+2*(1*c+2*b)) :
    (1-x/(3*x+1))*x*(a+b-2*c) ≤
      3*x*(x/(3*x+1)*a + (1-x/(3*x+1))*b) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*x by positivity)
  linarith only [h1, mul_nonneg (show 0 ≤ x*(2*x+1) by positivity) h2]

variable [Fintype α]

lemma centered (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (i : α)
    {v : Finset α → ℝ} (hv : Van univ k 2 v) :
    avg (layer (k-1) (univ.erase i)) (fun A => v (insert i A)) = 0 := by
  have h := hv {i} (subset_univ _) (by simp)
  rw [dot, split_avg (by omega) hn i] at h
  have z : avg (layer k (univ.erase i)) (fun X => v X * inc {i} X) = 0 := by
    unfold avg
    rw [sum_eq_zero, zero_div]
    intro X hx
    have hi : i ∉ X := fun hi => notMem_erase _ _ ((mem_powersetCard.mp hx).1 hi)
    simp [inc,hi]
  rw [z, mul_zero, add_zero] at h
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  simpa [inc] using (mul_eq_zero.mp h).resolve_left (by positivity)

theorem upper (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (i : α)
    {v : Finset α → ℝ} (hv : Van univ k 2 v) :
    energy k i v ≤ 3*(k:ℝ) * dot (layer k univ) v v := by
  let s := univ.erase i
  let f := fun A => v (insert i A)
  let t := fun B => avg (layer (k-1) B) f
  let u := fun B => 1*t B + 2*v B
  have hs : s.card = 3*k := by simp [s, hn]
  have hk' : 0 < k := by omega
  have h1 := LocalSpec.inclusion_bound hk s hs f (centered hk hn i hv)
  have h2 := Spec.nonneg (layer k s) u
  unfold u at h2
  rw [Spec.add, Spec.scale, Spec.scale, Spec.comm _ t, Spec.comm _ v, Spec.add,
    Spec.add, Spec.scale, Spec.scale, Spec.scale, Spec.scale, Spec.comm _ v t] at h2
  rw [energy_eq hk' hn, expand hk' (show k ≤ s.card by omega) f v]
  conv_rhs => rw [dot, split_avg hk' hn i]
  exact scalar (by exact_mod_cast hk' : 0 < (k:ℝ)) h1 h2

end EK.Trans
