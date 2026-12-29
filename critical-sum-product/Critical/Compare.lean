module
public import Critical.Spacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace Critical.Gap
local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {u w v x : ℝ}

theorem K_deriv (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ∈ I) (hx : x ∈ I) :
    HasDerivAt (K u w v) ((C u w v - (u+w+1)*kernel (1-v) v x -
      (u+v-(u+w+1)*x)*K u w v x)/(x*(1-x))) x := by
  have e := kernel_pos hx (u+v) (w+1-v)
  have A := hx.1
  have B := sub_pos.mpr hx.2
  convert (Z_deriv hu hw hv hx).div (kernel_deriv hx (u+v) (w+1-v)) e.ne' using 1 <;> try rfl
  unfold K
  field_simp
  ring

theorem B_mem (hu : u ∈ Icc (0 : ℝ) n) (hv : v ∈ J) (hx : x ∈ I) :
    B n x u v ∈ J := by
  have h := sub_pos.mpr (F_step hx hu)
  have m := (F_strict n hx).monotoneOn
  have a : u-1+v ∈ Icc (-1 : ℝ) n := by constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  exact ⟨div_nonneg (sub_nonneg.mpr (m ⟨by linarith [hu.1],by linarith [hu.2]⟩ a
    (by linarith [hv.1]))) h.le,
    (div_le_one h).mpr (sub_le_sub_right (m a ⟨by linarith [hu.1],hu.2⟩ (by linarith [hv.2])) _)⟩

theorem B_K (hu : u ∈ Icc (0 : ℝ) n) (v : ℝ) (hx : x ∈ I) :
    B n x u v = 1-x-kernel v (1-v) x * K u (n-u) v x := by
  have e : F (n+1) x u = (1-x)*F n x u + x*F n x (u-1) := pascal hx hu
  have h : F n x u-F n x (u-1) = factor u (n-u)*kernel u (n-u) x := by
    rw [F_diff hx hu,atom,kernel,mul_assoc]
  have d : kernel (u+v) (n-u+1-v) x = kernel u (n-u) x * kernel v (1-v) x := by
    unfold kernel
    rw [mul_mul_mul_comm (x^u),← rpow_add hx.1,← rpow_add (sub_pos.mpr hx.2)]
    ring_nf
  have z : Z u (n-u) v x = (F (n+1) x u - F n x (u-1+v))/factor u (n-u) := by
    unfold Z F
    rw [Nat.cast_succ,show (n : ℝ)+1-u = n-u+1 by ring,show u-1+v+1 = u+v by ring,
      show (n : ℝ)-(u-1+v) = n-u+1-v by ring]
  have P := factor_pos hu.1 (sub_nonneg.mpr hu.2)
  have Q := kernel_pos hx u (n-u)
  have R := kernel_pos hx v (1-v)
  rw [B,h,K,d,z]
  field_simp
  linear_combination e + (1-x)*h

theorem kernel_zero (hu : 0 < u) (w : ℝ) : kernel u w 0 = 0 := by
  simp [kernel,zero_rpow hu.ne']
theorem kernel_one (u : ℝ) (hw : 0 < w) : kernel u w 1 = 0 := by
  simp [kernel,zero_rpow hw.ne']

theorem bounded_boundary {f : ℝ → ℝ} (hu : 0 < u) (hw : 0 < w)
    (e₀ : f 0 = 0) (e₁ : f 1 = 0)
    (b : ∀ x ∈ I, |f x| ≤ kernel u w x)
    (c : ∀ x ∈ I, ContinuousAt f x) : ContinuousOn f J := by
  have ck : Continuous (kernel u w) := (continuous_id'.rpow_const (fun _ => .inr hu.le)).mul
    ((continuous_const.sub continuous_id').rpow_const (fun _ => .inr hw.le))
  have h (x) (hx : x ∈ J) : ‖f x‖ ≤ kernel u w x := by
    rw [Real.norm_eq_abs]
    rcases hx.1.eq_or_lt with e|a
    · simp [← e,e₀,kernel_zero hu]
    rcases hx.2.eq_or_lt with e|d
    · simp [e,e₁,kernel_one _ hw]
    exact b x ⟨a,d⟩
  intro x hx
  by_cases g : x ∈ I
  · exact (c x g).continuousWithinAt
  have he : x = 0 ∨ x = 1 := by
    simp only [mem_Ioo,not_and] at g
    rcases hx.1.eq_or_lt with e|l
    · exact .inl e.symm
    exact .inr (le_antisymm hx.2 (not_lt.mp (g l)))
  have e : f x = 0 ∧ kernel u w x = 0 := by
    rcases he with rfl|rfl
    · exact ⟨e₀,kernel_zero hu w⟩
    exact ⟨e₁,kernel_one u hw⟩
  unfold ContinuousWithinAt
  rw [e.1,← e.2]
  have t := ck.continuousWithinAt (x := x) (s := J)
  unfold ContinuousWithinAt at t
  rw [e.2] at t ⊢
  exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono h) t

theorem kernel_split (hx : x ∈ I) (u w v : ℝ) :
    kernel (u+v) (w+1-v) x = kernel u w x * kernel v (1-v) x := by
  unfold kernel
  rw [mul_mul_mul_comm (x^u),← rpow_add hx.1,← rpow_add (sub_pos.mpr hx.2)]
  ring_nf

theorem B_strict (n : ℕ) (hx : x ∈ I) (hv : v ∈ I) :
    StrictMonoOn (fun u => B n x u v) (Icc 0 n) := by
  intro a ha b hb h
  let m := (a+b)/2
  have am : a < m := by unfold m; linarith
  have mb : m < b := by unfold m; linarith
  have A := ha.1.trans_lt am
  have D := sub_pos.mpr (mb.trans_le hb.2)
  let k := fun u => K u (n-u) v
  let c := fun u => C u (n-u) v
  let W := kernel (m+v) (n-m+1-v)
  let f := fun z => W z * (k a z - k b z)
  let g := fun z => c a - c b + (m-a)*k a z + (b-m)*k b z
  let d := fun z => W z / (z*(1-z)) * g z
  have der (z) (hz : z ∈ I) : HasDerivAt f (d z) z := by
    have d₁ := K_deriv ha.1 (sub_nonneg.mpr ha.2) hv hz
    have d₂ := K_deriv hb.1 (sub_nonneg.mpr hb.2) hv hz
    convert (kernel_deriv hz (m+v) (n-m+1-v)).mul (d₁.sub d₂) using 1
    dsimp [d,W,g,k,c]
    ring
  have E (z) (hz : z ∈ I) : f z = kernel m (n-m) z * (B n z b v - B n z a v) := by
    unfold f W k
    rw [B_K ha v hz,B_K hb v hz,kernel_split hz]
    ring
  have e₀ : f 0 = 0 := by
    unfold f W
    rw [kernel_zero (add_pos A hv.1),zero_mul]
  have e₁ : f 1 = 0 := by
    unfold f W
    rw [kernel_one _ (by linarith [hv.2]),zero_mul]
  have cont : ContinuousOn f J := by
    apply bounded_boundary A D e₀ e₁ _ (fun z hz => (der z hz).continuousAt)
    intro z hz
    have a₀ := B_mem ha (Ioo_subset_Icc_self hv) hz
    have b₀ := B_mem hb (Ioo_subset_Icc_self hv) hz
    rw [E z hz,abs_mul,abs_of_pos (kernel_pos hz m (n-m))]
    apply mul_le_of_le_one_right (kernel_pos hz _ _).le
    exact abs_le.mpr ⟨by linarith [a₀.2,b₀.1],by linarith [a₀.1,b₀.2]⟩
  have dec : StrictAntiOn g I := by
    intro y hy z hz l
    exact add_lt_add (add_lt_add_right (mul_lt_mul_of_pos_left
      (K_anti ha.1 (sub_nonneg.mpr ha.2) hv hy hz l) (sub_pos.mpr am)) _)
      (mul_lt_mul_of_pos_left (K_anti hb.1 (sub_nonneg.mpr hb.2) hv hy hz l) (sub_pos.mpr mb))
  have P (z) (hz : z ∈ I) : 0 < W z / (z*(1-z)) :=
    div_pos (kernel_pos hz _ _) (mul_pos hz.1 (sub_pos.mpr hz.2))
  have H := hump cont der e₀ e₁ (fun y hy z hz l e => mul_neg_of_pos_of_neg (P z hz)
    ((dec hy hz l).trans_le (nonpos_of_mul_nonpos_right e (P y hy)))) x hx
  rw [E x hx] at H
  exact sub_pos.mp (pos_of_mul_pos_right H (kernel_pos hx _ _).le)

end Critical.Gap
