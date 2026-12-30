module
public import SignBounds.ParityArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace QuadraticSigns.Parity
open Finset
variable {n : ℕ}

def avg (f : Cube n → ℝ) := (∑ x, f x) / Fintype.card (Cube n)
def hit (a : ℝ) : ℝ := if 0 ≤ a then 1 else 0
def above (a : ℝ) : ℝ := if 0 < a then 1 else 0
def gain (a : ℝ) : ℝ := max a 0
def branch (f : Cube n → ℝ) (b : ℝ) : Branch :=
  ⟨avg (fun x => hit (f x)), b, avg (fun x => gain (f x))⟩

theorem avg_mono (f g : Cube n → ℝ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_add (f g : Cube n → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : Cube n → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by simp [avg, sum_sub_distrib, sub_div]

theorem avg_mul (c : ℝ) (f : Cube n → ℝ) :
    avg (fun x => c * f x) = c * avg f := by rw [avg, ← mul_sum, mul_div_assoc, avg]

theorem avg_const (c : ℝ) : avg (n := n) (fun _ => c) = c := by
  have h : (0:ℝ) < Fintype.card (Cube n) := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_flip (f : Cube n → ℝ) (i : Fin n) : avg (fun x => f (flip i x)) = avg f := by
  unfold avg
  exact congrArg (fun z : ℝ => z / Fintype.card (Cube n)) (Equiv.sum_comp (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i)) f)

def Quad (f : Cube n → ℝ) := ∃ B : Mat n, ∀ x, f x = form B x

theorem Quad.sum {α : Type} [Fintype α] (F : α → Cube n → ℝ) (h : ∀ i, Quad (F i)) :
    Quad (fun x => ∑ i, F i x) := by
  unfold Quad at h
  choose M hM using h
  refine ⟨fun i j => ∑ k, M k i j, ?_⟩
  intro x
  simp_rw [hM, form, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

theorem Quad.pair (i j : Fin n) (b : ℝ) :
    Quad (fun x => sign (x i) * b * sign (x j)) := by
  refine ⟨fun k l => if i = k then if j = l then b else 0 else 0, ?_⟩
  intro x
  simp [form, mul_ite, ite_mul]

theorem Quad.subst (B : Mat n) (g : Cube n → Cube n)
    (h : ∀ i, ∃ j : Fin n, ∃ c : ℝ, ∀ x, sign (g x i) = c * sign (x j)) :
    Quad (fun x => centered B (g x)) := by
  have hs (i : Fin n) (x : Cube n) :
      B i i = sign (g x i) * B i i * sign (g x i) := by cases g x i <;> simp [sign]
  have he (x : Cube n) : centered B (g x) =
      ∑ i, ∑ j, sign (g x i) * (B i j - if i = j then B i i else 0) * sign (g x j) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte]
    unfold centered form
    congr 1
    exact sum_congr rfl fun i _ => hs i x
  simp_rw [he]
  refine Quad.sum (fun i x => ∑ j, sign (g x i) *
    (B i j - if i = j then B i i else 0) * sign (g x j)) ?_
  intro i
  refine Quad.sum (fun j x => sign (g x i) *
    (B i j - if i = j then B i i else 0) * sign (g x j)) ?_
  intro j
  obtain ⟨k,c,hk⟩ := h i
  obtain ⟨l,d,hl⟩ := h j
  convert Quad.pair k l (c * (B i j - if i = j then B i i else 0) * d) using 1
  funext x
  rw [hk, hl]
  ring

theorem Quad.center {f : Cube n → ℝ} (h : Quad f) :
    ∃ B : Mat n, ∀ x, f x = centered B x + avg f := by
  obtain ⟨B,hB⟩ := h
  have hm : avg f = B.trace := by
    have he : avg (fun x => f x - B.trace) = 0 := by
      simp_rw [hB]
      change avg (centered B) = 0
      simp [avg, mean_zero]
    rw [avg_sub f (fun _ => B.trace), avg_const] at he
    exact sub_eq_zero.mp he
  exact ⟨B, fun x => by rw [hm,hB,centered]; ring⟩

theorem Quad.lower (box : LinearBox n) {f : Cube n → ℝ} (h : Quad f) (hm : 0 ≤ avg f) :
    1/8 ≤ avg (fun x => hit (f x)) := by
  obtain ⟨B,hB⟩ := h.center
  by_cases hn : ∃ x, centered B x ≠ 0
  · apply (open_lower box B hn).trans
    unfold prob
    apply avg_mono (fun x => if centered B x > 0 then 1 else 0)
    intro x
    unfold hit
    split_ifs <;> norm_num; linarith [hB x]
  · push Not at hn
    simp_rw [hB, hn, zero_add, hit, ite_eq_left hm, avg_const]
    norm_num

/-- Shifted second moment in the low-mass regime. -/
def Shifted (n : ℕ) : Prop :=
  ∀ (B : Mat n) (c : ℝ), 0 < c →
    let f := fun x => gain (centered B x - c)
    avg (fun x => hit (centered B x - c)) ≤ 1/8 →
    avg (fun x => f x ^ 2) ≤ 8*(avg f)^2 + 7*c*avg f

theorem Quad.shift {f : Cube n → ℝ} (h : Quad f) (shift : Shifted n) (hb : avg f < 0)
    (hp : avg (fun x => hit (f x)) ≤ 1/8) :
    avg (fun x => gain (f x)) ≤ avg (fun x => hit (f x)) *
      (8 * avg (fun x => gain (f x)) - 7 * avg f) := by
  obtain ⟨B,hB⟩ := h.center
  have hm (x) : centered B x - -avg f = f x := by rw [sub_neg_eq_add, ← hB]
  have h2 := shift B (-avg f) (neg_pos.mpr hb)
  dsimp only at h2
  simp_rw [hm] at h2
  have hg (x) : hit (f x) * gain (f x) = gain (f x) := by
    unfold hit gain
    split
    · simp
    · rename_i h'
      simp [max_eq_right (le_of_not_ge h')]
  have hi (x) : hit (f x)^2 = hit (f x) := by unfold hit; split <;> simp
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun x => hit (f x)) (fun x => gain (f x))
  simp_rw [hg, hi] at hs
  have hc : avg (fun x => gain (f x)) ^ 2 ≤
      avg (fun x => hit (f x)) * avg (fun x => gain (f x)^2) := by
    unfold avg
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hs (sq_nonneg _)
  have hpos : 0 ≤ avg (fun x => hit (f x)) :=
    (avg_const (n:=n) 0).symm.le.trans (avg_mono _ _ fun x => by unfold hit; split <;> norm_num)
  have hnn : 0 ≤ avg (fun x => gain (f x)) :=
    (avg_const (n:=n) 0).symm.le.trans (avg_mono _ _ fun x => le_max_right _ _)
  rcases hnn.eq_or_lt with e | e
  · rw [← e]
    apply mul_nonneg hpos
    linarith
  · apply le_of_mul_le_mul_left _ e
    linarith only [hc, mul_le_mul_of_nonneg_left (h2 hp) hpos]
end QuadraticSigns.Parity

namespace QuadraticSigns.Parity
open Finset
variable {n : ℕ}

theorem avg_hit_nonneg (f : Cube n → ℝ) : 0 ≤ avg (fun x => hit (f x)) :=
  (avg_const (n:=n) 0).symm.le.trans (avg_mono _ _ fun x => by unfold hit; split <;> norm_num)

theorem branch_valid (box : LinearBox n) (shift : Shifted n) (d : Fin n) (f T : Cube n → ℝ)
    (b : ℝ) (h : Quad f) (hz : avg T = 0)
    (he : ∀ x, f x + f (flip d x) = 2*(T x + b)) :
    Valid (avg (fun x => gain (T x))) (avg (fun x => above (T x))) (branch f b) := by
  have hm : avg f = b := by
    have e : avg (fun x => f x + f (flip d x)) = avg (fun x => 2*(T x + b)) :=
      congrArg avg (funext he)
    rw [avg_add, avg_flip, avg_mul, avg_add T (fun _ => b), avg_const, hz] at e
    linarith
  refine ⟨avg_hit_nonneg f, fun hb => h.lower box (hm.symm ▸ hb : 0 ≤ avg f), ?_, ?_⟩
  · change 0 < b → _
    intro hb
    have hq := avg_mono (fun x => above (T x))
      (fun x => hit (f x) + hit (f (flip d x))) (by
        intro x; unfold above hit; split_ifs <;> linarith [he x])
    have hd := avg_mono (fun x => b*(1-(hit (f x)+hit (f (flip d x)))))
      (fun x => gain (T x) - T x) (by
        intro x; unfold gain hit; split_ifs <;> linarith [he x, le_max_left (T x) 0, le_max_right (T x) 0])
    have ha : avg (fun x => hit (f (flip d x))) = avg (fun x => hit (f x)) :=
      avg_flip (fun x => hit (f x)) d
    rw [avg_add, ha] at hq
    rw [avg_mul, avg_sub (fun _ => 1) _, avg_const, avg_add, ha, avg_sub _ T, hz] at hd
    dsimp only [branch]
    exact ⟨by linarith, by linarith⟩
  · change b < 0 → _
    intro hb
    have ha := avg_mono (fun x => 2*(gain (T x) + b * above (T x)))
      (fun x => gain (f x) + gain (f (flip d x))) (by
        intro x
        unfold gain above
        split
        · rename_i hp
          rw [max_eq_left hp.le]
          linarith [he x, le_max_left (f x) 0, le_max_left (f (flip d x)) 0]
        · rename_i hn
          rw [max_eq_right (le_of_not_gt hn)]
          linarith [le_max_right (f x) 0, le_max_right (f (flip d x)) 0])
    have hh : avg (fun x => gain (f (flip d x))) = avg (fun x => gain (f x)) :=
      avg_flip (fun x => gain (f x)) d
    rw [avg_mul, avg_add, avg_mul, avg_add, hh] at ha
    dsimp only [branch]
    refine ⟨by linarith, ?_⟩
    rw [← hm]
    exact h.shift shift (hm.trans_lt hb)

theorem branch_pair (box : LinearBox n) (f g k : Cube n → ℝ) (b c : ℝ)
    (h : Quad k) (hf : avg f = b) (hg : avg g = c)
    (he : ∀ F : ℝ → ℝ, 2 * avg (fun x => F (k x)) =
      avg (fun x => F (f x)) + avg (fun x => F (g x))) :
    Pair (branch f b) (branch g c) := by
  unfold Pair
  dsimp only [branch]
  intro hb
  have hm := he (fun x => x)
  have hk : 0 ≤ avg k := by linarith
  linarith [h.lower box hk, he hit]

end QuadraticSigns.Parity
