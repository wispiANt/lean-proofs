module

public import Many.Witness
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


open Finset
namespace EF
noncomputable section
variable {p : ℝ} {r n i m : ℕ}

def cdf (p : ℝ) (n i : ℕ) := p^n * S (odds p) n i
def point (p : ℝ) (n i : ℕ) := p^n * (n.choose i : ℝ) * odds p ^ i
def model (p : ℝ) (r i : ℕ) := cdf p (1+r*i) i

lemma gMass (hp : 0 < p) (hr : 0 < r) (hn : 1+r*i ≤ n) :
    μ p (G n r 1 i) = model p r i := by
  rw [(form hr hn).measure hp, single, model, cdf, ← mul_assoc,
    show 1 + odds p = p⁻¹ by unfold odds; field_simp; ring, ← Nat.sub_add_eq,
    inv_pow, ← div_eq_mul_inv]
  congr 1
  rw [div_eq_iff (by positivity)]
  rw [← pow_add, Nat.add_sub_of_le hn]

lemma point_pos (hp : 0 < p) (hu : p < 1) (hi : i ≤ n) : 0 < point p n i := by
  have := Nat.choose_pos hi
  have : 0 < 1-p := by linarith
  unfold point odds
  positivity

lemma cdf_rank (p : ℝ) (n i : ℕ) :
    cdf p n (i+1) = cdf p n i + point p n (i+1) := by
  unfold cdf S point
  rw [sum_range_succ]
  ring

lemma cdf_step (hp : 0 < p) (n i : ℕ) :
    cdf p (n+1) i = cdf p n i - (1-p)*point p n i := by
  induction i with
  | zero => simp [cdf, S, point, pow_succ]; ring
  | succ i ih =>
    rw [cdf_rank, ih, cdf_rank]
    unfold point odds
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, pow_succ]
    field_simp
    ring

lemma point_up (hp : 0 < p) (hu : p < 1) (h : (1-p)*(n+1) < i)
    (hi : i ≤ n) : point p n i < point p (n+1) i := by
  have hc : (n.choose i : ℝ) * (n+1) = ((n+1).choose i : ℝ) * ((n:ℝ)+1-i) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n i)
    push_cast [Nat.cast_sub (show i ≤ n+1 by omega)] at hh
    exact hh
  have ha : (0:ℝ) < (n:ℝ)+1-i := by
    have : (i:ℝ) ≤ n := by exact_mod_cast hi
    linarith
  apply lt_of_mul_lt_mul_right _ ha.le
  have hx := point_pos hp hu hi
  calc
    _ < point p n i * (p*(n+1)) := mul_lt_mul_of_pos_left (by linarith) hx
    _ = _ := by unfold point; rw [pow_succ]; linarith only [congrArg (fun x => p^n * odds p ^ i * p * x) hc]

lemma price (hp : 0 < p) (n i : ℕ) :
    point p (n+1) (i+1) * (i+1) = (1-p)*point p n i * (n+1) := by
  have hc : ((n:ℝ)+1) * n.choose i = ((n+1).choose (i+1) : ℝ) * (i+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  unfold point odds
  rw [pow_succ, pow_succ]
  field_simp
  linarith only [congrArg (fun x => (1-p) * ((1-p)/p)^i * x) hc]

lemma telescope (hp : 0 < p) (hu : p < 1) (hi : i ≤ m) (hm : m < n)
    (h : (1-p)*n < i) :
    cdf p m i ≤ cdf p n i + ((n:ℝ)-m)*((1-p)*point p (n-1) i) ∧
    (m+1 < n → cdf p m i < cdf p n i + ((n:ℝ)-m)*((1-p)*point p (n-1) i)) := by
  have hq : 0 < 1-p := by linarith
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cdf_step hp, Nat.succ_sub_one, Nat.cast_succ]
    by_cases e : m = n
    · subst m
      exact ⟨by linarith, by omega⟩
    have hm' : m < n := by omega
    push_cast at h
    have hh := (ih hm' (by linarith)).1
    have up : point p (n-1) i < point p n i := by
      have he : n-1+1 = n := by omega
      have he' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast he
      simpa only [he] using point_up hp hu (n := n-1) (i := i) (by rw [he']; linarith) (by omega)
    have hm'' : (m:ℝ) < n := by exact_mod_cast hm'
    have hh' := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left up hq) (sub_pos.mpr hm'')
    constructor <;> intros <;> linarith

lemma nextModel (hp : 0 < p) (hu : p < 1) (hr : 3 ≤ r)
    (h : (1-p)*(1+r*((i:ℝ)+1)) < i) :
    model p r i ≤ model p r (i+1) := by
  have ri : i ≤ r*i := Nat.le_mul_of_pos_left _ (by omega)
  have hn : 1+r*(i+1) = r*(i+1)+1 := Nat.add_comm _ _
  have hh := (telescope hp hu (by omega : i ≤ 1+r*i)
    (show 1+r*i < 1+r*(i+1) by rw [Nat.mul_add]; omega) (by push_cast; exact h)).1
  rw [hn,Nat.succ_sub_one] at hh
  have hi : (0:ℝ) < i+1 := by positivity
  unfold model
  rw [hn,cdf_rank]
  apply le_trans hh
  apply add_le_add le_rfl
  apply le_of_mul_le_mul_right _ hi
  rw [price hp]
  have hx := point_pos hp hu (show i ≤ r*(i+1) by rw [Nat.mul_add]; omega)
  push_cast
  linarith [mul_pos (sub_pos.mpr hu) hx]

lemma strictLast (hp : 0 < p) (hu : p < 1) (hr : 3 ≤ r)
    (h : (1-p)*(1+r*((i:ℝ)+1)) < i) :
    model p r i < μ p (H (r*(i+1)) r (i+1)) := by
  have ri : i ≤ r*i := Nat.le_mul_of_pos_left _ (by omega)
  have hq : 0 < 1-p := sub_pos.mpr hu
  have hh := (telescope hp hu (by omega : i ≤ 1+r*i)
    (show 1+r*i < r*(i+1) by rw [Nat.mul_add]; omega) (by push_cast; linarith)).2
      (by rw [Nat.mul_add]; omega)
  apply lt_of_lt_of_eq hh
  rw [hMass hp (by omega) (by omega), Nat.succ_sub_one, mul_add (p^_)]
  unfold cdf
  congr 1
  let N := r*(i+1)-1
  have hn : N+1 = r*(i+1) := by unfold N; rw [Nat.mul_add]; omega
  have he : (N:ℝ)+1 = r*((i:ℝ)+1) := by exact_mod_cast hn
  have hc : ((N.choose (i+1) : ℝ)) = (r-1 : ℝ)*N.choose i := by
    have hx : ((N:ℝ)+1) * N.choose i = ((N+1).choose (i+1) : ℝ) * (i+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N i
    rw [Nat.choose_succ_succ, Nat.cast_add, he] at hx
    apply mul_right_cancel₀ (show (i:ℝ)+1 ≠ 0 by positivity)
    linarith
  change _ = p^(r*(i+1)) * ((N.choose (i+1):ℝ) * odds p ^ (i+1))
  rw [hc, ← hn, pow_succ, pow_succ, Nat.succ_sub_one]
  unfold point odds
  push_cast
  rw [he]
  field_simp
  ring
