module

public import OddHulls.B.NoJump

/-! Pentagons: a best word has no jump of 3. The letters before and after the jump enter only through
their numbers `u d`, `v d` at distance `d`, so 863 words shrink to a few hundred counts, checked in integers. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {m : ℕ} {h : ℕ → ℤ} {a b : ℤ}

/-! ### Numbers of letters -/

/-- Values `0, …, 4` of `g` on `S`, with their numbers. -/
theorem tally (S : Finset ℕ) (g : ℕ → ℤ) (hg : ∀ j ∈ S, 0 ≤ g j ∧ g j ≤ 4) : ∃ u : ℕ → ℕ,
    (∀ F : ℤ → ℤ, ∑ j ∈ S, F (g j) = u 0 * F 0 + u 1 * F 1 + u 2 * F 2 + u 3 * F 3 + u 4 * F 4) ∧
    (∀ d : ℕ, 0 < u d → ∃ j ∈ S, g j = d) ∧ (∀ j ∈ S, 0 < u (g j).toNat) := by
  refine ⟨fun d => (S.filter fun j => g j = d).card, fun F => ?_, fun d hd => ?_, fun j hj => ?_⟩
  · have hm : ∀ j ∈ S, (g j).toNat ∈ range 5 := fun j hj => by
      have := hg j hj; rw [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to hm]
    have : ∀ d ∈ range 5, ∑ j ∈ S with (g j).toNat = d, F (g j) = (S.filter fun j => g j = d).card * F d := by
      intro d _
      rw [show (S.filter fun j => (g j).toNat = d) = S.filter fun j => g j = d from
        filter_congr fun j hj => by have := hg j hj; omega, sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2],
        sum_const, nsmul_eq_mul]
    rw [sum_congr rfl this]
    simp [sum_range_succ]
  · obtain ⟨j, hj⟩ := card_pos.mp hd
    exact ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
  · exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, by have := hg j hj; omega⟩⟩

def chi (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

theorem chi_sum (g : ℕ → ℤ) (n : ℕ) (c : ℤ) (hg : ∀ j < n, (g j - (j + c)) % 2 = 0) :
    ∑ j ∈ range n, chi (g j) = if n % 2 = 0 then 0 else chi c := by
  induction n with
  | zero => simp
  | succ p ih =>
    have := hg p (by omega)
    rw [sum_range_succ, ih fun j hj => hg j (by omega), chi, chi]
    split_ifs <;> omega

/-! ### Cosines at multiples of 36 degrees, in thousandths -/

def lowC (d : ℤ) : ℤ := if d = 0 then 1000 else if d = 1 then 809 else if d = 2 then 309 else if d = 3 then -310 else
  if d = 4 then -810 else -1000
def highC (d : ℤ) : ℤ := if d = 0 then 1000 else if d = 1 then 810 else if d = 2 then 310 else if d = 3 then -309 else
  if d = 4 then -809 else -1000
def lowR (d : ℤ) : ℤ := if d = 0 then 618 else if d = 1 then 500 else if d = 2 then 190 else if d = 3 then -191 else
  if d = 4 then -500 else -619
def highR (d : ℤ) : ℤ := if d = 0 then 619 else if d = 1 then 500 else if d = 2 then 191 else if d = 3 then -190 else
  if d = 4 then -500 else -618

/-- `φ = 2 cos t`, `r = φ - 1` and all sines and cosines of multiples of `t = π/5`. -/
theorem five_values : ∃ φ : ℝ, 0 < sin (ang 5) ∧ φ ^ 2 = φ + 1 ∧ 1.618 < φ ∧ φ < 1.6181 ∧ cos (ang 5) = φ / 2 ∧
    rad 5 = φ - 1 ∧ cos (2 * ang 5) = (φ - 1) / 2 ∧ cos (3 * ang 5) = -(φ - 1) / 2 ∧ cos (4 * ang 5) = -φ / 2 ∧
    cos (5 * ang 5) = -1 ∧ sin (2 * ang 5) = φ * sin (ang 5) ∧ sin (3 * ang 5) = φ * sin (ang 5) ∧
    sin (4 * ang 5) = sin (ang 5) ∧ sin (5 * ang 5) = 0 ∧ sin (6 * ang 5) = -sin (ang 5) := by
  have hkt : (5 : ℝ) * ang 5 = π := by exact_mod_cast Chains.k_ang (le_refl 5)
  have ha : ang 5 = π / 5 := by linarith
  have h5 : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 : (0 : ℝ) ≤ √5 := sqrt_nonneg 5
  have hc : cos (ang 5) = (1 + √5) / 2 / 2 := by rw [ha, cos_pi_div_five]; ring
  have hp : ((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 := by linear_combination h5 / 4
  have c2 : cos (2 * ang 5) = ((1 + √5) / 2 - 1) / 2 := by rw [cos_two_mul, hc]; linear_combination hp / 2
  have hr := Chains.ang_facts (le_refl 5)
  have s2 : sin (2 * ang 5) = (1 + √5) / 2 * sin (ang 5) := by rw [sin_two_mul, hc]; ring
  have l1 : (1.618 : ℝ) < (1 + √5) / 2 := by nlinarith
  have hr1 : 2 * rad 5 * cos (ang 5) = 1 := hr.2.2.2.2.2.2.2.2
  refine ⟨(1 + √5) / 2, ?_, hp, l1, by nlinarith, hc, ?_, c2, ?_, ?_, ?_, s2, ?_, ?_, ?_, ?_⟩
  · exact sin_pos_of_pos_of_lt_pi hr.1 (by linarith [pi_pos])
  · rw [hc] at hr1
    have : (rad 5 - ((1 + √5) / 2 - 1)) * ((1 + √5) / 2) = 0 := by linear_combination hr1 - hp
    rcases mul_eq_zero.mp this with q | q <;> linarith
  · rw [show 3 * ang 5 = π - 2 * ang 5 by linarith, cos_pi_sub, c2]; ring
  · rw [show 4 * ang 5 = π - ang 5 by linarith, cos_pi_sub, hc]; ring
  · rw [hkt, cos_pi]
  · rw [show 3 * ang 5 = π - 2 * ang 5 by linarith, sin_pi_sub, s2]
  · rw [show 4 * ang 5 = π - ang 5 by linarith, sin_pi_sub]
  · rw [hkt, sin_pi]
  · rw [show 6 * ang 5 = ang 5 + π by linarith, sin_add_pi]

theorem cos_bounds (d : ℤ) (h0 : 0 ≤ d) (h5 : d ≤ 5) :
    ((lowC d : ℝ) ≤ 1000 * cos (d * ang 5) ∧ 1000 * cos (d * ang 5) ≤ highC d) ∧
    (lowR d : ℝ) ≤ 1000 * (rad 5 * cos (d * ang 5)) ∧ 1000 * (rad 5 * cos (d * ang 5)) ≤ highR d := by
  obtain ⟨φ, _, hp, l1, l2, c1, r1, c2, c3, c4, c5, _⟩ := five_values
  interval_cases d <;> simp only [lowC, highC, lowR, highR, r1] <;> norm_num [c1, c2, c3, c4, c5] <;>
    refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩
  all_goals nlinarith

/-! ### The finite check -/

/-- Letters on one side of the jump: numbers `u`, and `p = 1` if the next letter forms a pair with the jump. -/
def Half (u0 u1 u2 u3 u4 p : ℕ) : Prop := (u0 + u2 + u4 = u1 + u3 ∨ u0 + u2 + u4 = u1 + u3 + 1) ∧ (p = 1 → 0 < u0) ∧
  (p = 0 → u0 + u1 + u2 + u3 + u4 = 0 ∨ 0 < u2 + u4)

instance (u0 u1 u2 u3 u4 p : ℕ) : Decidable (Half u0 u1 u2 u3 u4 p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The base `a`, `b`, relative to the letter before the jump, is legal. `U`, `V` are the numbers of letters. -/
def Feet (U V u4 v4 a b : ℕ) : Prop := 2 ≤ a ∧ 2 ≤ b ∧ a ≤ b + 2 ∧ b ≤ a + 2 ∧ (a + U) % 2 = 1 ∧ (b + 1 + V) % 2 = 0 ∧
  (0 < u4 → a ≤ 3 ∧ b ≤ 3) ∧ (0 < v4 → 5 ≤ a ∧ 5 ≤ b)

instance (U V u4 v4 a b : ℕ) : Decidable (Feet U V u4 v4 a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- (E1) and (E2) with rounded cosines. -/
def Stay (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q : ℕ) (a b : ℤ) : Prop :=
  (u0 : ℤ) * 1000 + u1 * 809 + u2 * 309 + u3 * (-310) + u4 * (-810) - 310 -
    (v0 * 810 + v1 * 310 + v2 * (-309) + v3 * (-809) + v4 * (-1000)) - highR (a - 1) - highR (b - 1) ≤ 428 * p ∧
  (v0 : ℤ) * 1000 + v1 * 809 + v2 * 309 + v3 * (-310) + v4 * (-810) - 310 -
    (u0 * 810 + u1 * 310 + u2 * (-309) + u3 * (-809) + u4 * (-1000)) + lowR (a - 2) + lowR (b - 2) ≤ 428 * q

instance (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q : ℕ) (a b : ℤ) : Decidable (Stay u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The words `0 3`, `0 3 2`, `1 0 3` and `1 0 3 2`. -/
def Left (w u0 v0 a b : ℕ) : Prop := w = 0 ∧ ((u0, v0, a, b) = (0, 0, 3, 5) ∨ (u0, v0, a, b) = (0, 0, 5, 3) ∨
  (u0, v0, a, b) = (0, 1, 5, 6) ∨ (u0, v0, a, b) = (1, 0, 2, 3) ∨ (u0, v0, a, b) = (1, 1, 4, 4))

instance (w u0 v0 a b : ℕ) : Decidable (Left w u0 v0 a b) := inferInstanceAs (Decidable (_ ∧ _))

def Bases (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q : ℕ) : Prop := ∀ a < 7, ∀ b < 7,
  Feet (u0 + u1 + u2 + u3 + u4) (v0 + v1 + v2 + v3 + v4) u4 v4 a b → Stay u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q a b →
    Left (u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4) u0 v0 a b

instance (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q : ℕ) : Decidable (Bases u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q) :=
  inferInstanceAs (Decidable (∀ a < 7, ∀ b < 7, _))

def After (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q : ℕ) : Prop :=
  Half v0 v1 v2 v3 v4 q → 190 * (u0 + u4 + v0 + v4) + 499 * (u1 + u3 + v1 + v3) + 618 * (u2 + v2) ≤ 1240 →
    Bases u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q

instance (u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q : ℕ) : Decidable (After u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q) :=
  inferInstanceAs (Decidable (_ → _ → _))

def All (u0 u1 u2 u3 u4 p : ℕ) : Prop := ∀ q < 2, ∀ v0 < 3, ∀ v1 < 2, ∀ v2 < 3, ∀ v3 < 2, ∀ v4 < 3,
  After u0 u1 u2 u3 u4 p v0 v1 v2 v3 v4 q

instance (u0 u1 u2 u3 u4 p : ℕ) : Decidable (All u0 u1 u2 u3 u4 p) := by unfold All; infer_instance

def Start (u0 u1 u2 u3 u4 p : ℕ) : Prop := Half u0 u1 u2 u3 u4 p → All u0 u1 u2 u3 u4 p

instance (u0 u1 u2 u3 u4 p : ℕ) : Decidable (Start u0 u1 u2 u3 u4 p) := inferInstanceAs (Decidable (_ → _))

theorem five_check : ∀ p < 2, ∀ u0 < 3, ∀ u1 < 2, ∀ u2 < 3, ∀ u3 < 2, ∀ u4 < 3, Start u0 u1 u2 u3 u4 p := by
  decide +kernel

/-! ### From the exchanges to the check -/

theorem sum_low (S : Finset ℕ) (g : ℕ → ℤ) (e : ℤ) (hg : ∀ j ∈ S, 0 ≤ g j + e ∧ g j + e ≤ 5) :
    ((∑ j ∈ S, lowC (g j + e) : ℤ) : ℝ) ≤ 1000 * ∑ j ∈ S, cos ((g j + e : ℤ) * ang 5) ∧
      1000 * ∑ j ∈ S, cos ((g j + e : ℤ) * ang 5) ≤ ((∑ j ∈ S, highC (g j + e) : ℤ) : ℝ) := by
  push_cast [mul_sum]
  exact ⟨sum_le_sum fun j hj => by simpa using (cos_bounds _ (hg j hj).1 (hg j hj).2).1.1,
    sum_le_sum fun j hj => by simpa using (cos_bounds _ (hg j hj).1 (hg j hj).2).1.2⟩

theorem xi_five : xi 5 ≤ 2 * sin (ang 5) * (428 / 1000) := by
  obtain ⟨φ, hS, hp, l1, l2, c1, r1, _⟩ := five_values
  rw [xi, ite_eq_left (by norm_num), c1, r1]
  have : sin (ang 5) - 2 * ((φ - 1) ^ 2 * sin (ang 5) * (1 - φ / 2)) = sin (ang 5) * (3 * φ - 4) := by
    linear_combination sin (ang 5) * (φ - 3) * hp
  rw [this, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hS.le

/-- (E1) and (E2) at `k = 5` in integers. `g`, `g'` are the distances of the letters before and after the jump. -/
theorem Top.integers (T : Top 5 m h a b) {i : ℕ} (hi : i + 1 < m) (hG : h (i + 1) = h i + 3) :
    ∑ j ∈ range i, lowC (h i + 1 - h j + 0) - 310 - ∑ j ∈ Ico (i + 2) m, highC (h j - h i - 2 + 1) -
      highR (a - h i - 1) - highR (b - h i - 1) ≤ 428 * (if 0 < i ∧ h i = h (i - 1) - 1 then 1 else 0 : ℕ) ∧
    ∑ j ∈ Ico (i + 2) m, lowC (h j - h i - 2 + 0) - 310 - ∑ j ∈ range i, highC (h i + 1 - h j + 1) +
      lowR (a - h i - 2) + lowR (b - h i - 2) ≤ 428 * (if i + 2 < m ∧ h (i + 2) = h (i + 1) - 1 then 1 else 0 : ℕ) := by
  have E1 := T.up le_rfl (by decide) hi (by omega)
  have E2 := T.down le_rfl (by decide) hi (by omega)
  have hS : 0 < 2 * sin (ang 5) := by obtain ⟨φ, hS, _⟩ := five_values; linarith
  have half : ∀ (x : ℝ) (p : ℕ), 2 * sin (ang 5) * x ≤ xi 5 * p → 1000 * x ≤ 428 * p := fun x p hx => by
    have := mul_le_mul_of_nonneg_right xi_five (Nat.cast_nonneg (α := ℝ) p)
    have : 2 * sin (ang 5) * x ≤ 2 * sin (ang 5) * (428 / 1000 * p) := by linarith
    have := le_of_mul_le_mul_left this hS
    linarith
  have F1 := half _ _ E1
  have F2 := half _ _ E2
  have s1 := T.adm.sorted
  have w1 := T.width
  have hb : ∀ j ∈ range i, 0 ≤ h i + 1 - h j ∧ h i + 1 - h j ≤ 4 := fun j hj => by
    have hj := mem_range.mp hj
    have := s1 j i hj (by omega); have := w1 (i + 1) j hi (by omega); push_cast at this; omega
  have ha : ∀ j ∈ Ico (i + 2) m, 0 ≤ h j - h i - 2 ∧ h j - h i - 2 ≤ 4 := fun j hj => by
    have hj := mem_Ico.mp hj
    have := s1 (i + 1) j (by omega) hj.2; have := w1 j i hj.2 (by omega); push_cast at this; omega
  have wa := (T.window (i + 1) hi).1.1
  have wb := (T.window (i + 1) hi).2.1
  have wa' := (T.window i (by omega)).1.2
  have wb' := (T.window i (by omega)).2.2
  push_cast at wa' wb'
  have b1 := (sum_low (range i) (fun j => h i + 1 - h j) 0 fun j hj => by have := hb j hj; omega).1
  have b2 := (sum_low (range i) (fun j => h i + 1 - h j) 1 fun j hj => by have := hb j hj; omega).2
  have b3 := (sum_low (Ico (i + 2) m) (fun j => h j - h i - 2) 0 fun j hj => by have := ha j hj; omega).1
  have b4 := (sum_low (Ico (i + 2) m) (fun j => h j - h i - 2) 1 fun j hj => by have := ha j hj; omega).2
  have c0 : 1000 * cos (2 * ang 5) ≤ 310 := by simpa [highC] using (cos_bounds 2 (by norm_num) (by norm_num)).1.2
  have a1 := (cos_bounds (a - h i - 1) (by omega) (by omega)).2.2
  have a2 := (cos_bounds (b - h i - 1) (by omega) (by omega)).2.2
  have a3 := (cos_bounds (a - h i - 2) (by omega) (by omega)).2.1
  have a4 := (cos_bounds (b - h i - 2) (by omega) (by omega)).2.1
  rw [sum_eq_sum_Ico_succ_bot hi, show i + 1 + 1 = i + 2 from rfl] at F1
  rw [sum_range_succ] at F2
  have hG' : (h (i + 1) : ℝ) = h i + 3 := by exact_mod_cast hG
  simp only [hG'] at F1 F2
  have e1 : ∀ j, ((h i + 1 - h j + 0 : ℤ) : ℝ) = h i + 1 - h j := fun j => by push_cast; ring
  have e2 : ∀ j, ((h i + 1 - h j + 1 : ℤ) : ℝ) = h i + 3 - 1 - h j := fun j => by push_cast; ring
  have e3 : ∀ j, ((h j - h i - 2 + 0 : ℤ) : ℝ) = h j - (h i + 3) + 1 := fun j => by push_cast; ring
  have e4 : ∀ j, ((h j - h i - 2 + 1 : ℤ) : ℝ) = h j - h i - 1 := fun j => by push_cast; ring
  simp only [e1, e2, e3, e4] at b1 b2 b3 b4
  rw [show (h i : ℝ) + 3 - h i - 1 = 2 by ring] at F1
  rw [show (h i : ℝ) + 3 - 1 - h i = 2 by ring, show (a : ℝ) - (h i + 3) + 1 = a - h i - 2 by ring,
    show (b : ℝ) - (h i + 3) + 1 = b - h i - 2 by ring] at F2
  push_cast at a1 a2 a3 a4
  constructor
  · have : ((∑ j ∈ range i, lowC (h i + 1 - h j + 0) - 310 - ∑ j ∈ Ico (i + 2) m, highC (h j - h i - 2 + 1) -
      highR (a - h i - 1) - highR (b - h i - 1) : ℤ) : ℝ) ≤ (428 * (if 0 < i ∧ h i = h (i - 1) - 1 then 1 else 0 : ℕ) : ℤ) := by
      push_cast at b1 b4 F1 ⊢; linarith
    exact_mod_cast this
  · have : ((∑ j ∈ Ico (i + 2) m, lowC (h j - h i - 2 + 0) - 310 - ∑ j ∈ range i, highC (h i + 1 - h j + 1) +
      lowR (a - h i - 2) + lowR (b - h i - 2) : ℤ) : ℝ) ≤ (428 * (if i + 2 < m ∧ h (i + 2) = h (i + 1) - 1 then 1 else 0 : ℕ) : ℤ) := by
      push_cast at b2 b3 F2 ⊢; linarith
    exact_mod_cast this

end OddHulls.B
