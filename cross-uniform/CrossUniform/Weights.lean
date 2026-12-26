module

public import Mathlib.Data.Nat.Choose.Basic
public import CrossUniform.Mixture
public import CrossUniform.Exponential

@[expose] public section

namespace CrossUniform.Orders

/-- W i denotes the cumulative weight at rank i−1. d is the normalized
increment indexed by the actual rank. -/
structure Weights (m h : ℕ) (W d : ℕ → ℚ) : Prop where
  start : 0 < W 0
  pos : ∀ i ≤ m, 0 < d i
  diff : ∀ i ≤ m, W (i+1) - W i = m.choose i * d i
  convex : ∀ i, i+2 ≤ m → d (i+1)*d (i+1) ≤ d i*d (i+2)
  ratio : ∀ i, 0 < i → i+h < m → Ratio m h i (W i) (W (i+1)-W i)

def child (m : ℕ) (W : ℕ → ℚ) (i : ℕ) : ℚ :=
  m*W i + i*(W (i+1)-W i)

def derived (m : ℕ) (d : ℕ → ℚ) (i : ℕ) : ℚ :=
  m*(d i + d (i+1))

def tail (d : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => d i / (d i + d (i+1))

variable {m h : ℕ} {W d : ℕ → ℚ}

theorem Weights.inc (hw : Weights m h W d) {i : ℕ} (hi : i ≤ m) : 0 < W (i+1)-W i := by
  rw [hw.diff _ hi]
  exact mul_pos (by exact_mod_cast Nat.choose_pos hi) (hw.pos i hi)

theorem Weights.positive (hw : Weights m h W d) (i : ℕ) (hi : i ≤ m+1) : 0 < W i := by
  induction i with
  | zero => exact hw.start
  | succ i ih => exact (ih (by omega)).trans (sub_pos.mp (hw.inc (by omega : i ≤ m)))

theorem Weights.tail_pos (hw : Weights m h W d) (i : ℕ) (hi : i ≤ m) : 0 < tail d i := by
  cases i with
  | zero => exact one_pos
  | succ i =>
    have hp := hw.pos i (by omega)
    exact div_pos hp (add_pos hp (hw.pos _ hi))

theorem Weights.tail_decr (hw : Weights m h W d) (i : ℕ) (hi : i < m) :
    tail d (i+1) ≤ tail d i := by
  cases i with
  | zero =>
    rw [tail,tail]
    have h0 := hw.pos 0 (by omega)
    have h1 := hw.pos 1 (by omega)
    exact (div_le_iff₀ (add_pos h0 h1)).mpr (by linarith)
  | succ i =>
    rw [tail,tail]
    have h0 := hw.pos i (by omega)
    have h1 := hw.pos (i+1) (by omega)
    have h2 := hw.pos (i+2) (by omega)
    exact (div_le_div_iff₀ (add_pos h1 h2) (add_pos h0 h1)).mpr (tails (hw.convex i hi))

theorem binomial_steps {i : ℕ} (hi : i ≤ m) :
    ((m:ℚ)+1-i)*(m+1).choose i = (m+1:ℚ)*m.choose i ∧
    ((i:ℚ)+1)*(m+1).choose (i+1) = (m+1:ℚ)*m.choose i := by
  have h1 := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_mul_succ_eq m i)
  have h2 := congrArg (fun x : ℕ => (x:ℚ)) (Nat.add_one_mul_choose_eq m i)
  push_cast [Nat.cast_sub (by omega : i ≤ m+1)] at h1 h2
  constructor <;> linarith

theorem Weights.step (hw : Weights (m+1) h W d) {i : ℕ} (hi : i ≤ m) :
    child (m+1) W (i+1) - child (m+1) W i = m.choose i * derived (m+1) d i := by
  obtain ⟨ha,hb⟩ := binomial_steps hi
  unfold child derived
  rw [hw.diff (i+1) (by omega),hw.diff i (by omega)]
  push_cast
  have he := hw.diff i (by omega)
  rw [show W (i+1) = W i + (↑((m+1).choose i) : ℚ)*d i by linarith]
  linarith only [congrArg (fun x => x*d i) ha, congrArg (fun x => x*d (i+1)) hb]

theorem Weights.inherit (hw : Weights (m+1) h W d) :
    Weights m h (child (m+1) W) (derived (m+1) d) := by
  have hm : 0 < ((m+1:ℕ):ℚ) := by exact_mod_cast Nat.succ_pos m
  refine ⟨?_,?_,fun _ hi => hw.step hi,?_,?_⟩
  · simpa only [child,Nat.cast_zero,zero_mul,add_zero] using mul_pos hm hw.start
  · intro i hi
    exact mul_pos hm (add_pos (hw.pos _ (by omega)) (hw.pos _ (by omega)))
  · intro i hi
    have hc := child_logConvex (hw.pos (i+1) (by omega)) (hw.pos (i+2) (by omega))
      (hw.convex i (by omega)) (hw.convex (i+1) (by omega))
    unfold derived
    rw [mul_mul_mul_comm,mul_mul_mul_comm _ _ _ (d (i+2)+d (i+2+1))]
    exact mul_le_mul_of_nonneg_left hc (mul_self_nonneg _)
  · intro i hp hi
    have h1 := hw.ratio i hp (by omega)
    have h2 := hw.ratio (i+1) (by omega) (by omega)
    have hh := (child_ratio (m := ((m+1:ℕ):ℚ)) (h := h) (j := i)
      (w := W (i+1)) (d := W (i+1)-W i) (e := W (i+2)-W (i+1))
      (by exact_mod_cast hp) (by push_cast; rw [add_sub_cancel_right]; exact_mod_cast (by omega : i < m))
      (by simpa using h1) (by simpa using h2)).1
    unfold Ratio at hh ⊢; unfold child
    push_cast at hh ⊢
    linarith only [hh]

/-- Sum of the m insertion weights. x and y count successful
prefixes in the two child sections. -/
def total (m : ℕ) (W : ℕ → ℚ) (x y : ℕ) :=
  if x = y then child m W x else (m:ℚ)*W x

theorem Weights.mix (hw : Weights (m+1) h W d) {x y : ℕ}
    (hx : x ≤ m+1) (h₁ : y ≤ x) (h₂ : x ≤ y+1) :
    blend (tail d) (fun b => child (m+1) W (max y (min x b))) (m+1) =
      total (m+1) W x y := by
  rw [blend_truncation _ _ hx h₁ h₂,total]
  split
  · subst x; ring
  rename_i hne
  obtain rfl : x = y+1 := by omega
  have hy : y ≤ m := by omega
  rw [hw.step hy,tail,derived]
  have hp := add_pos (hw.pos y (by omega)) (hw.pos (y+1) hx)
  have he := div_mul_cancel₀ (d y) hp.ne'
  have hh := (binomial_steps hy).1
  unfold child
  rw [hw.diff y (by omega)]
  have hl := hw.diff y (by omega)
  rw [show W (y+1) = W y + ((m+1).choose y:ℚ)*d y by linarith]
  push_cast
  linarith only [congrArg (fun z => z*((m:ℚ)+1)*m.choose y) he,congrArg (fun z => z*d y) hh]

def geometric (R : ℚ) (m i : ℕ) := (R^i*(R-1)) / m.choose i

theorem geom_step {R : ℚ} {i : ℕ} (hi : i < m) :
    ((m:ℚ)-i)*geometric R m (i+1) = R*(i+1:ℚ)*geometric R m i := by
  have hc := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_succ_right_eq m i)
  push_cast [Nat.cast_sub hi.le] at hc
  have ha : 0 < (m.choose i:ℚ) := by exact_mod_cast Nat.choose_pos hi.le
  have hb : 0 < (m.choose (i+1):ℚ) := by exact_mod_cast Nat.choose_pos hi
  unfold geometric
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff hb.ne' ha.ne',pow_succ]
  linarith only [congrArg (fun z => z*R^i*R*(R-1)) hc]

theorem geometric_weights {v : ℕ} {R : ℚ}
    (hm : m = 2*v+1+h) (hr : 1 < R)
    (hc : R*(v*(v+1 : ℚ)) ≤ ((m:ℚ)-v)*(m-v-1)) :
    Weights m h (fun i => R^i) (geometric R m) := by
  have hp : 0 < R := by linarith
  have pos (i : ℕ) (hi : i ≤ m) : 0 < geometric R m i :=
    div_pos (mul_pos (pow_pos hp _) (sub_pos.mpr hr)) (by exact_mod_cast Nat.choose_pos hi)
  refine ⟨by simp,pos,?_,?_,?_⟩
  · intro i hi
    unfold geometric
    rw [mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hi).ne' : (m.choose i:ℚ) ≠ 0),pow_succ]
    ring
  · intro i hi
    have h1 := geom_step (R := R) (show i < m by omega)
    have h2 := geom_step (R := R) (show i+1 < m by omega)
    push_cast at h2
    have ha := pos i (by omega)
    have hb := pos (i+1) (by omega)
    have hc' := pos (i+2) hi
    have hh : 0 < (m:ℚ)-i := sub_pos.mpr (by exact_mod_cast (by omega : i < m))
    apply le_of_mul_le_mul_left _ hh
    linarith only [congrArg (fun z => z*geometric R m (i+1)) h1,
      congrArg (fun z => z*geometric R m i) h2,mul_pos ha hc',mul_pos (mul_pos hp ha) hb]
  · intro i _ _
    rw [pow_succ,show R^i*R-R^i = (R-1)*R^i by ring]
    exact (exponential_ratio (h := h) i (by
      rw [show (m:ℚ) = 2*v+1+h by exact_mod_cast hm]; ring) hr (pow_pos hp i) hc).1

end CrossUniform.Orders
