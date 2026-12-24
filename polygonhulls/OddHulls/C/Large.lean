module

public import OddHulls.C.Uniform
public import OddHulls.C.Range

/-! `loses_seven` for `k ≥ 31`, `n ≥ 20`, and for `9 ≤ k ≤ 29`, `n ≥ 40`: moved nodes, one analytic argument. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check (cos_ang_pos)

/-- The targets used for large `n`. -/
structure GivenLarge : Prop where
  nodes : Target.nodes_seven
  tree : Target.tree
  walk : Target.walk
  disc : Target.disc
  missing : Target.missing
  bipartite : Target.bipartite

/-- Triangle against star, in numbers. `X` stands for the two tent terms. -/
theorem triangle_num {q η ν α b X : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hν : 1 ≤ ν) (hb : 6366 / 10000 * ν ≤ b)
    (h : 313 / 1000 ≤ α ∧ ν ≤ 124 / 100 ∧ 36 ≤ q ∧ 0 ≤ X ∨ 317 / 1000 ≤ α ∧ ν ≤ 106 / 100 ∧ 17 ≤ q ∧ 4 ≤ X) :
    (q + η) ^ 2 / (2 * √3) + √3 * ν * (q + η) < α * η ^ 2 + (ν * q + α * q ^ 2 + q * b) + 2 * (ν * η) + X := by
  have s0 : (0 : ℝ) < √3 := by positivity
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s1 : √3 ≤ 17321 / 10000 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have e1 : (q + η) ^ 2 / (2 * √3) = √3 * (q + η) ^ 2 / 6 := by field_simp; linear_combination (-2 * (q + η) ^ 2) * s3
  have q0 : 0 ≤ q := by rcases h with h | h <;> linarith
  rw [e1]
  have t1 : √3 * (q + η) ^ 2 / 6 ≤ 28869 / 100000 * (q + η) ^ 2 := by
    have := mul_le_mul_of_nonneg_right s1 (sq_nonneg (q + η)); linarith [sq_nonneg (q + η)]
  have t2 : √3 * ν * (q + η) ≤ 17321 / 10000 * (ν * (q + η)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right s1 (by positivity)
  have t3 : 0 ≤ ν * η := by positivity
  have t4 : q * (6366 / 10000 * ν) ≤ q * b := mul_le_mul_of_nonneg_left hb q0
  have t5 : q * η ≤ q * 1 := mul_le_mul_of_nonneg_left hη' q0
  have t6 : η ^ 2 ≤ 1 := pow_le_one₀ hη hη'
  have t7 : 0 ≤ η ^ 2 := sq_nonneg η
  rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · have t8 := mul_le_mul_of_nonneg_right a1 (add_nonneg (sq_nonneg q) t7)
    have t9 : q * ν ≤ q * (124 / 100) := mul_le_mul_of_nonneg_left a2 q0
    have t10 : 36 * q ≤ q ^ 2 := by nlinarith only [a3, q0]
    linarith
  · have t8 := mul_le_mul_of_nonneg_right a1 (add_nonneg (sq_nonneg q) t7)
    have t9 : q * ν ≤ q * (106 / 100) := mul_le_mul_of_nonneg_left a2 q0
    have t10 : 34 * q - 289 ≤ q ^ 2 := by nlinarith only [sq_nonneg (q - 17)]
    linarith

theorem shape {k m : ℕ} (h : 9 ≤ k ∧ 39 ≤ m ∨ 31 ≤ k ∧ 19 ≤ m) {l : ℕ} (hl : 1 ≤ l) :
    eta k ≤ total' k m ∧ 3 * nu k ≤ total' k m ∧ movedTriangle k m < movedStar k m l := by
  have hk : 9 ≤ k := by omega
  have hk5 : 5 ≤ k := by omega
  have hs := si_pos hk5; have hc := co_pos hk5
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨c1, c2, c3, c4⟩ := consts hk
  have h2 : si k ^ 2 + co k ^ 2 = 1 := si_co
  have hc1 : co k ≤ 1 := cos_le_one _
  have hη1 : co k * eta k = 1 - si k / 2 - si k ^ 2 / 2 := by
    unfold eta leafMass; rw [show co k * ((1 - si k) / (2 * co k) + co k / 2) = (1 - si k) / 2 + co k ^ 2 / 2 by field_simp]; linarith
  have hC : cos (ang k) = 1 - 2 * si k ^ 2 := by
    rw [show ang k = 2 * (ang k / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
  have hs2 : si k ^ 2 ≤ 1746 / 10000 * si k := by rw [pow_two]; exact mul_le_mul_of_nonneg_right c3 hs.le
  have hcs : 1 - si k ^ 2 ≤ co k := by nlinarith only [h2, hc1, hc]
  have hη' : eta k ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hc
    rw [hη1, mul_one]
    nlinarith only [hcs, hs2, hs]
  have hη0 : 0 ≤ eta k := by
    refine le_of_mul_le_mul_left ?_ hc
    rw [hη1, mul_zero]; linarith
  have hr : 2 * rad k * (1 - 2 * si k ^ 2) = 1 := by
    rw [← hC]; have := (cos_ang_pos hk5).ne'; unfold rad; field_simp
  have hr1 : 1 ≤ 2 * rad k := by
    have : 0 < rad k := by have := cos_ang_pos hk5; unfold rad; positivity
    nlinarith only [hr, sq_nonneg (si k), this]
  have hν : 1 ≤ nu k := by unfold nu; linarith
  have hα : alpha k = co k / (2 * (k * si k)) := by unfold alpha; field_simp
  have hb : 6366 / 10000 * nu k ≤ nu k / (k * si k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ nu k), hν]
  have ht : 0 ≤ tan (ang k / 2) := by rw [tan_eq_sin_div_cos]; exact div_nonneg hs.le hc.le
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have small : si k * (1 - si k) / co k ≤ 18 / 100 := by
    rw [div_le_iff₀ hc]; nlinarith only [hcs, c3, hs, hs2]
  -- the numbers in the two ranges
  have num : 313 / 1000 ≤ alpha k ∧ nu k ≤ 124 / 100 ∧ 36 ≤ total' k m - eta k ∨
      317 / 1000 ≤ alpha k ∧ nu k ≤ 106 / 100 ∧ 17 ≤ total' k m - eta k ∧ 97 / 100 ≤ eta k * co k := by
    rcases h with ⟨-, h⟩ | ⟨h31, h⟩
    · left
      have hm : (39 : ℝ) ≤ m := by exact_mod_cast h
      have hc2 : 984 / 1000 ≤ co k := by nlinarith only [h2, hc1, hc, c3, hs]
      refine ⟨?_, ?_, ?_⟩
      · rw [hα, le_div_iff₀ (by positivity)]; linarith
      · unfold nu; nlinarith only [hr, hs2, c3, hr1, hs]
      · unfold total'; nlinarith only [small, hη', mul_le_mul hc2 hm (by norm_num) hc.le]
    · right
      have c5 := c4 h31
      have hm : (19 : ℝ) ≤ m := by exact_mod_cast h
      have hs3 : si k ^ 2 ≤ 507 / 10000 * si k := by rw [pow_two]; exact mul_le_mul_of_nonneg_right c5 hs.le
      have hc2 : 998 / 1000 ≤ co k := by nlinarith only [h2, hc1, hc, c5, hs]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hα, le_div_iff₀ (by positivity)]; linarith
      · unfold nu; nlinarith only [hr, hs3, c5, hr1, hs]
      · unfold total'; nlinarith only [small, hη', mul_le_mul hc2 hm (by norm_num) hc.le]
      · rw [mul_comm, hη1]; linarith
  set q := total' k m - eta k with hq
  have eW : total' k m = q + eta k := by rw [hq]; ring
  have q17 : 17 ≤ q := by rcases num with h | h <;> linarith [h.2.2]
  have ν2 : nu k ≤ 124 / 100 := by rcases num with h | h <;> linarith [h.2.1]
  refine ⟨by linarith, by linarith, ?_⟩
  -- the tents
  set b := nu k / (k * si k) with hbd
  have hb0 : 0 ≤ b := by positivity
  set X := 2 * (eta k * co k * (q * l / k)) + (eta k * co k) ^ 2 * (1 / (l * sin (ang k))) with hX
  have X0 : 0 ≤ X := by have : 0 ≤ q := by linarith
                        positivity
  have key := triangle_num (q := q) (α := alpha k) (X := X) hη0 hη' hν hb (by
    rcases num with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩
    · exact .inl ⟨a1, a2, a3, X0⟩
    · refine .inr ⟨a1, a2, a3, ?_⟩
      set e := eta k * co k
      have e0 : 0 < e := by linarith
      set z := (l : ℝ) / k with hz
      have z0 : 0 < z := by positivity
      have e1 : (l : ℝ) * sin (ang k) = 2 * z * (k * si k) * co k := by rw [sin_ang, hz]; field_simp
      have e2 : 1 / (2 * z * (15708 / 10000)) ≤ 1 / (l * sin (ang k)) := by
        refine one_div_le_one_div_of_le (by rw [e1]; positivity) ?_
        rw [e1]
        calc 2 * z * (k * si k) * co k ≤ 2 * z * (k * si k) := mul_le_of_le_one_right (by positivity) hc1
          _ ≤ _ := mul_le_mul_of_nonneg_left c2 (by positivity)
      have e3 : 94 / 100 ≤ e ^ 2 := by nlinarith only [a4]
      have f1 : 32 * z ≤ 2 * (e * (q * l / k)) := by
        rw [mul_div_assoc, ← hz]
        have : 97 / 100 * 17 ≤ e * q := mul_le_mul a4 a3 (by norm_num) e0.le
        linarith [mul_le_mul_of_nonneg_right this z0.le]
      have f2 : 94 / 100 * (1 / (2 * z * (15708 / 10000))) ≤ e ^ 2 * (1 / (l * sin (ang k))) :=
        mul_le_mul e3 e2 (by positivity) (sq_nonneg e)
      have f3 : 4 ≤ 32 * z + 94 / 100 * (1 / (2 * z * (15708 / 10000))) := by
        have : 32 * z + 94 / 100 * (1 / (2 * z * (15708 / 10000))) - 4 = (32 * z ^ 2 - 4 * z + 94 / 100 / (2 * (15708 / 10000))) / z := by field_simp; ring
        have h3 : 0 ≤ (32 * z ^ 2 - 4 * z + 94 / 100 / (2 * (15708 / 10000))) / z := div_nonneg (by norm_num; nlinarith only [sq_nonneg (z - 1 / 16)]) z0.le
        linarith
      linarith)
  unfold movedTriangle movedStar
  dsimp only
  rw [← hbd, ← hq, eW]
  have g1 : 0 ≤ k * tan (ang k / 2) * b ^ 2 / 2 := by positivity
  have g2 : 0 ≤ 2 * (eta k * co k * (k * tan (ang k / 2) * b * l / k)) := by positivity
  have g3 : 0 ≤ (eta k * co k) ^ 2 * (2 * (k * tan (ang k / 2)) * (l / k) ^ 2) := by positivity
  have g4 : lift k b q * l / k = q * l / k + k * tan (ang k / 2) * b * l / k := by unfold lift; ring
  rw [g4]
  unfold base
  linarith

/-- Any lower bound that beats the moved star. -/
theorem loses_of (g : GivenLarge) {k m l : ℕ} (hk : 7 ≤ k) (ho : Odd k) (h2 : 2 ≤ m) (hl : 1 ≤ l) (hq : eta k ≤ total' k m)
    (hW : 3 * nu k ≤ total' k m) {Y : ℝ} (hY : Reaches k m Y) (h1 : movedStar k m l < Y) (h3 : movedTriangle k m < Y) : Loses k m :=
  fun _ _ hA hO => ⟨Y, (moved g.nodes g.tree g.walk g.disc g.missing g.bipartite hk ho h2 hA hO hl hq hW).elim (·.trans_lt h1) (·.trans_lt h3), hY⟩

theorem loses_large (g : GivenLarge) (hu : Target.uniform) (hb : Target.block) {k m : ℕ} (ho : Odd k)
    (h : 9 ≤ k ∧ 39 ≤ m ∧ k ≤ m ∨ 31 ≤ k ∧ 19 ≤ m) : Loses k m := by
  have sh := fun l (hl : 1 ≤ l) => shape (k := k) (m := m) (by omega) hl
  by_cases hm : m + 1 ≤ k
  · have hl : 1 ≤ (k + 12) / 13 := by omega
    obtain ⟨a, b, c⟩ := sh _ hl
    have s := star_lt_uniform (k := k) (m := m) (by omega) (by omega) hm hl (by omega) (by omega)
    exact loses_of g (by omega) ho (by omega) hl a b (hu k m (by omega) ho (by omega) hm) s (c.trans s)
  · obtain ⟨l, hl, l1, l2⟩ : ∃ l : ℕ, 1 ≤ l ∧ 5 * k ≤ 100 * l ∧ 10000 * l ≤ 1112 * k := by
      rcases Nat.lt_or_ge k 21 with h21 | h21
      · exact ⟨1, le_rfl, by omega, by omega⟩
      · exact ⟨(k + 19) / 20, by omega, by omega, by omega⟩
    obtain ⟨a, b, c⟩ := sh _ hl
    obtain ⟨f, Q, hf, hQ⟩ : ∃ f Q, f ≤ 1 ∧ m = k + f + 2 * Q := ⟨(m - k) % 2, (m - k) / 2, by omega, by omega⟩
    have s := star_lt_block (k := k) (by omega) hf hQ hl l1 l2 (by omega)
    refine loses_of g (by omega) ho (by omega) hl a b (Y := lowerBlock k (f + 1) Q) ?_ s (c.trans s)
    have := hb k Q (by omega) ho
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hf with rfl | rfl
    · rw [hQ]; exact this.1
    · rw [hQ]; exact this.2

end OddHulls.C
