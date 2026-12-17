module

public import EvenHulls.TriangleGrid

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real

theorem sin_close {x y : ℝ} (h : |x-y| ≤ 0.004) : |sin x - sin y| ≤ 0.0041 := by
  let z := (x-y)/2
  have hz : |z| ≤ 0.002 := by
    simp only [z, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  have hu := sin_bound (show |z| ≤ 1 by linarith)
  have ht : |sin z| ≤ 0.00205 := by
    have h₃ := pow_le_pow_left₀ (abs_nonneg z) hz 3
    have h₅ := pow_le_pow_left₀ (abs_nonneg z) hz 5
    rw [← abs_pow] at h₃
    rw [abs_le] at h₃ hz hu ⊢
    constructor <;> linarith
  rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

variable {n m : ℕ}

theorem radius_large (hm : 1024 ≤ m) :
    1/2 ≤ radius m ∧ radius m ≤ 0.50001 ∧ 1/2 ≤ base m := by
  have h : (1024:ℝ) ≤ m := by exact_mod_cast hm
  have ha : |alpha m| ≤ 0.002 := by
    rw [abs_of_nonneg (by unfold alpha; positivity : 0 ≤ alpha m)]
    unfold alpha
    rw [div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))]
    linarith [pi_le_four]
  have hc := cos_bound (show |alpha m| ≤ 1 by linarith)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) ha 4
  rw [sq_abs] at h₂
  rw [abs_le] at hc
  have hl : 0.99999 ≤ cos (alpha m) := by linarith
  have hpos : 0 < 2*cos (alpha m) := by linarith
  have hr : 1/2 ≤ radius m := by
    unfold radius
    rw [le_div_iff₀ hpos]
    linarith [cos_le_one (alpha m)]
  refine ⟨hr, ?_, ?_⟩
  · unfold radius
    rw [div_le_iff₀ hpos]
    linarith
  unfold base
  split <;> first | exact hr | exact le_rfl

def angle (i : Fin m) := (2 * (i.val : ℝ) + 1) * alpha m
def ideal (i : Fin n) := (i.val : ℝ) * (π/n)

theorem rounding (hm : 1024 ≤ m) (i : Fin n) :
    ∃ j : Fin m, |angle j - ideal i| ≤ 0.002 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hm' : (1024:ℝ) ≤ m := by exact_mod_cast hm
  have hd : m*i.val/n < m :=
    (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left i.isLt (by omega))
  let j : Fin m := ⟨m*i.val/n, hd⟩
  refine ⟨j, ?_⟩
  have h₁ : (j.val:ℝ)*n ≤ m*(i.val:ℝ) := by exact_mod_cast Nat.div_mul_le_self (m*i.val) n
  have h₂ : (m:ℝ)*i.val < (j.val+1:ℝ)*n := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (m*i.val/n))
  have hl : |angle j - ideal i| ≤ π/(2*m) := by
    unfold angle ideal alpha
    rw [abs_le]
    constructor
    · field_simp
      linarith only [h₂]
    · field_simp
      linarith only [h₁]
  apply hl.trans
  rw [div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))]
  linarith [pi_le_four]

def transport (p : Fin n → Fin m) (c : Fin n → ℕ) (j : Fin m) :=
  ∑ i, if p i = j then c i else 0

lemma transport_sum (p : Fin n → Fin m) (c : Fin n → ℕ) :
    ∑ j, transport p c j = ∑ i, c i := by
  unfold transport
  rw [Finset.sum_comm]
  simp

lemma weighted (p : Fin n → Fin m) (c : Fin n → ℕ) (f : Fin m → ℝ) :
    ∑ j, (transport p c j : ℝ) * f j = ∑ i, (c i : ℝ) * f (p i) := by
  simp only [transport, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma pair_form (c : Fin n → ℕ) :
    pairScore c c = (∑ i, (c i:ℝ) * ∑ j, (c j:ℝ)*|sin (angle j - angle i)|)/4 := by
  have h (i j : Fin n) : angle j - angle i = ((j.val:ℝ) - i.val) * (π/n) := by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    unfold angle alpha
    field_simp
    ring
  simp only [pairScore, h, Finset.mul_sum, mul_assoc]

lemma ideal_form (c : Fin n → ℕ) :
    pairScore c c = (∑ i, (c i:ℝ) * ∑ j, (c j:ℝ)*|sin (ideal j - ideal i)|)/4 := by
  simp only [pairScore, ideal, sub_mul, Finset.mul_sum, mul_assoc]

lemma pair_lower (c : Fin n → ℕ) (p : Fin n → Fin m)
    (hp : ∀ i, |angle (p i) - ideal i| ≤ 0.002) :
    pairScore c c - 0.0041 * (∑ i, (c i:ℝ))^2 / 4 ≤
      pairScore (transport p c) (transport p c) := by
  rw [ideal_form, pair_form, weighted, ← sub_div, sq]
  simp_rw [weighted]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_comm (0.0041:ℝ), Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sin_close (x := ideal j - ideal i) (y := angle (p j) - angle (p i))
    (by rw [abs_le]; constructor <;> linarith [(abs_le.mp (hp i)).1, (abs_le.mp (hp i)).2,
      (abs_le.mp (hp j)).1, (abs_le.mp (hp j)).2])
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h]

def projIdeal (c : Fin n → ℕ) := ∑ i, (c i:ℝ) * (sin (ideal i) / 2)

lemma proj_lower (hm : 1024 ≤ m) (c : Fin n → ℕ) (p : Fin n → Fin m)
    (hp : ∀ i, |angle (p i) - ideal i| ≤ 0.002) :
    projIdeal c - (∑ i, (c i:ℝ))*0.00205 ≤ projection (transport p c) := by
  have he : projection (transport p c) =
      ∑ j, (transport p c j:ℝ)*(radius m * sin (angle j)) := by
    simp only [projection, angle, mul_assoc]
  rw [he, weighted, projIdeal, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : 0 ≤ sin (angle (p i)) := by
    have hj : ((p i).val : ℝ) + 1 ≤ m := by exact_mod_cast (p i).isLt
    have hm' : 0 < m := by omega
    apply sin_nonneg_of_nonneg_of_le_pi
    · unfold angle alpha
      positivity
    unfold angle alpha
    field_simp
    linarith
  have h := sin_close (x := angle (p i)) (y := ideal i) ((hp i).trans (by norm_num))
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right (radius_large hm).1 hs]

def IdealBound (s : ℕ) :=
  ∃ n : ℕ, ∃ c : Fin n → ℕ, (∑ i, c i) = s ∧
    0.14537 * (s:ℝ)^2 + 0.36811 * s ≤ pairScore c c + projIdeal c

theorem round_bound {s : ℕ} (hm : 1024 ≤ m) (h : IdealBound s) :
    ∃ t ∈ scores m s, √3*((s:ℝ)^2/12 + radius m*s) ≤ base m*s + t := by
  obtain ⟨n,c,hc,hi⟩ := h
  choose p hp using rounding (n := n) hm
  refine ⟨_, ⟨transport p c, (transport_sum p c).trans hc, rfl⟩, ?_⟩
  have hq := pair_lower c p hp
  have ha := proj_lower hm c p hp
  rw [← Nat.cast_sum, hc] at hq ha
  obtain ⟨_, hr,hb⟩ := radius_large hm
  have h₁ := mul_le_mul_of_nonneg_right Six.root_bounds.2.le (sq_nonneg (s:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul Six.root_bounds.2.le hr (radius_bounds (show 4 ≤ m by omega)).1
    (by norm_num)) (Nat.cast_nonneg (α := ℝ) s)
  change _ ≤ base m * s + (pairScore _ _ + projection _)
  linarith only [hi,hq,ha,h₁,h₂, sq_nonneg (s:ℝ), Nat.cast_nonneg (α := ℝ) s,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg s)]

end EvenHulls.Triangle
