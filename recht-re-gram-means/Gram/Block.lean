module

public import Gram.Frame

@[expose] public section

open Matrix Finset Real
noncomputable section
namespace Gram.Strings.Unsigned
open Transfer
variable {n m h k r : ℕ}

def K (r : ℕ) (s f g : ℝ) :=
  2*f*(α r s)^2 + (1+(r:ℝ)⁻¹)*g*(β r s)^2

lemma identities (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) (f g : ℝ) :
    K r s f g * (α r s)^2 = s*(2*f/√r+(1+(r:ℝ)⁻¹)*g) ∧
    K r s f g * (β r s)^2 = s*(2*f+(1+(r:ℝ)⁻¹)*√r*g) := by
  have e : (α r s)^2 * (β r s)^2 = s := by
    rw [mul_comm, ← mul_pow, coefficient hr hs]
  have a : ((α r s)^2)^2 = s/√r := by
    unfold α
    rw [sq_sqrt (by positivity), div_pow, sq_sqrt hs, sq_sqrt (by positivity)]
  have b : ((β r s)^2)^2 = s*√r := by
    unfold β
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hs, sq_sqrt (by positivity)]
  unfold K
  constructor
  · rw [add_mul, mul_assoc _ ((α _ _) ^ 2), mul_assoc _ ((β _ _) ^ 2),
      ← sq, a, mul_comm ((β _ _) ^ 2), e]
    ring
  · rw [add_mul, mul_assoc _ ((α _ _) ^ 2), mul_assoc _ ((β _ _) ^ 2), e, ← sq, b]
    ring

def left (r : ℕ) (f g : ℝ) := 2*f/√r + g
def right (r : ℕ) (f g : ℝ) := 4*f/r + 2*g/√r

lemma charges {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 < r) :
    (if r = 1 then 2 else 1 : ℝ) * (2*f/√r + (1+(r:ℝ)⁻¹)*g) ≤ c r * left r f g ∧
    2*(2*f + (1+(r:ℝ)⁻¹)*√r*g) ≤ (r : ℝ)*c r * right r f g := by
  have hp : 0 < √r := by positivity
  have e : (r : ℝ)/√r = √r := (div_eq_iff hp.ne').mpr (mul_self_sqrt (by positivity)).symm
  have hc : 1+(r:ℝ)⁻¹ ≤ c r := by
    unfold c; split
    · subst r; norm_num
    · exact le_rfl
  have hc1 : 1 ≤ c r := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) r)]
  constructor
  · unfold left
    by_cases h : r = 1
    · subst r; norm_num [c]; linarith
    rw [ite_eq_right h, one_mul, mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hc1)
      (mul_le_mul_of_nonneg_right hc hg)
  · unfold right
    have eq : (r:ℝ)*c r*(4*f/r+2*g/√r) = c r*(4*f)+2*c r*((r:ℝ)/√r)*g := by
      field_simp
    rw [eq,e]
    nlinarith [mul_le_mul_of_nonneg_right hc1 hf,
      mul_le_mul_of_nonneg_right hc (mul_nonneg hp.le hg)]

lemma block {s : Finset (Fin n)} (hc : s.card = r) (hr : 0 < r)
    (x : Fin n → ℝ) (a : ℝ) {f g L : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hl : 0 < L) :
    let u := L / (r*c r)
    K r u f g * (∑ i ∈ s, (α r u * a + β r u * ∑ j ∈ s, frame r i j * x j)^2) ≤
      L * (left r f g * a^2 + right r f g * ∑ j ∈ s, (x j)^2) := by
  intro u
  have hc' := cpos r
  have hu : 0 < u := by unfold u; positivity
  have hk : 0 ≤ K r u f g := by unfold K; positivity
  refine (mul_le_mul_of_nonneg_left (frame_bound hc x (α r u*a) (β r u)) hk).trans ?_
  obtain ⟨e1,e2⟩ := identities hr hu.le f g
  obtain ⟨a1,a2⟩ := charges hf hg hr
  have eq : u * ((r:ℝ)*c r) = L := div_mul_cancel₀ _ (by positivity)
  rw [mul_add, mul_add L, mul_pow]
  apply add_le_add
  · have e := mul_le_mul_of_nonneg_left a1 (show 0 ≤ u*r by positivity)
    have e' : K r u f g * ((if r = 1 then 2 else 1 : ℝ)*r*(α r u)^2) ≤ L * left r f g := by
      calc
        _ = u*r*((if r = 1 then 2 else 1 : ℝ)*(2*f/√r+(1+(r:ℝ)⁻¹)*g)) := by
          rw [show ∀ a b c d : ℝ, a * (b*c*d) = a*d*c*b by intros; ring, e1]; ring
        _ ≤ _ := e.trans_eq (by rw [← eq]; ring)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right e' (sq_nonneg a)
  · have e : K r u f g * (2 * (β r u)^2) ≤ L * right r f g := by
      rw [mul_left_comm, e2]
      exact (show _ = u * (2*(2*f+(1+(r:ℝ)⁻¹)*√r*g)) from mul_left_comm _ _ _).trans_le
        ((mul_le_mul_of_nonneg_left a2 hu.le).trans_eq (by rw [← eq]; ring))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right e
      (show 0 ≤ ∑ j ∈ s, (x j)^2 by positivity)
end Gram.Strings.Unsigned
