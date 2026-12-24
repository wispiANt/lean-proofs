module

public import OddHulls.Assembly
public import Chains.Hops

/-! Cells whose centres are far apart in one direction have disjoint interiors, and a lower bound for such distances
along a word without long jumps. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot)

variable {k : ℕ}

/-! ### Supports of a cell -/

theorem dot_units (x y : ℝ) : dot (unit x) (unit y) = cos (x - y) := by simp only [dot, unit, cos_sub]

theorem cos_odd (hk : 5 ≤ k) (n : ℤ) (hn : n % 2 = 1) : cos (n * ang k) ≤ cos (ang k) := by
  have h0 := (ang_facts hk).1
  have hkt := Chains.k_ang hk
  have hz : (0 : ℤ) < 2 * k := by omega
  have m0 := Int.emod_nonneg (n + k) hz.ne'
  have m1 := Int.emod_lt_of_pos (n + k) hz
  have m2 := Int.emod_add_mul_ediv (n + k) (2 * k)
  set w := (n + k) / (2 * k)
  set l := (n + k) % (2 * k) - k with hl
  have e : n = l + 2 * (k * w) := by rw [hl]; linear_combination -m2
  have e1 : (n : ℝ) * ang k = l * ang k + w * (2 * π) := by rw [e, ← hkt]; push_cast; ring
  rw [e1, cos_add_int_mul_two_pi, ← cos_abs, abs_mul, abs_of_pos h0]
  have a1 : (1 : ℝ) ≤ |(l : ℝ)| := by
    have : l ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have a2 : |(l : ℝ)| ≤ k := by exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
  exact cos_le_cos_of_nonneg_of_le_pi h0.le (by rw [← hkt]; gcongr) (by nlinarith)

/-- `C` bounds the cell in direction `x`, seen from its centre. -/
def Support (k : ℕ) (z : ℤ) (x C : ℝ) : Prop := ∀ p, ∀ q ∈ tile k p z, dot (unit x) (q - p) ≤ C

theorem support_of {z : ℤ} {x C : ℝ} (h : ∀ j : ℤ, (j - z) % 2 = 1 → rad k * cos (x - j * ang k) ≤ C) :
    Support k z x C := by
  intro p q hq
  have hc : Convex ℝ {q : Point | dot (unit x) (q - p) ≤ C} := by
    intro u hu v hv s t hs ht hst
    have e : dot (unit x) (s • u + t • v - p) = s * dot (unit x) (u - p) + t * dot (unit x) (v - p) := by
      obtain rfl : t = 1 - s := by linarith
      simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hu : dot (unit x) (u - p) ≤ C := hu
    have hv : dot (unit x) (v - p) ≤ C := hv
    change dot (unit x) (s • u + t • v - p) ≤ C
    rw [e]
    calc _ ≤ s * C + t * C := by gcongr
      _ = C := by rw [← add_mul, hst, one_mul]
  refine convexHull_min ?_ hc hq
  rintro _ ⟨j, hj, rfl⟩
  change dot (unit x) (p + rad k • unit (j * ang k) - p) ≤ C
  have e : dot (unit x) (p + rad k • unit (j * ang k) - p) = rad k * dot (unit x) (unit (j * ang k)) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e, dot_units]; exact h j hj

theorem support_rad (hk : 5 ≤ k) (z : ℤ) (x : ℝ) : Support k z x (rad k) := support_of fun j _ => by
  have hr := (ang_facts hk).2.2.2.2.2.2.2.1
  nlinarith [cos_le_one (x - j * ang k)]

theorem support_side (hk : 5 ≤ k) {z j : ℤ} (hj : (j - z) % 2 = 0) : Support k z (j * ang k) (1 / 2) :=
  support_of fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, hr, hr1⟩ := ang_facts hk
    have := cos_odd hk (j - i) (by omega)
    push_cast at this
    rw [← sub_mul]
    nlinarith

theorem apart {p q : Point} {z z' : ℤ} {x C C' : ℝ} (h : Support k z x C) (h' : Support k z' (x + π) C')
    (hd : C + C' ≤ dot (unit x) (q - p)) : Disjoint (interior (tile k p z)) (interior (tile k q z')) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have ho : IsOpen {s : ℝ | y + s • unit x ∈ interior (tile k p z)} :=
    isOpen_interior.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ {s : ℝ | y + s • unit x ∈ interior (tile k p z)} := by simpa using hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hm : ε / 2 ∈ {s : ℝ | y + s • unit x ∈ interior (tile k p z)} :=
    hb (by rw [Metric.mem_ball, dist_zero_right, norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have a1 := h p _ (interior_subset hm)
  have a2 := h' q _ (interior_subset hy')
  have := sin_sq_add_cos_sq x
  simp only [dot, unit, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, cos_add_pi, sin_add_pi] at *
  nlinarith

/-! ### Projection of a word -/

theorem centre_dot (h : ℕ → ℤ) (x : ℝ) {i j : ℕ} (hij : i ≤ j) :
    dot (unit x) (centre k h j - centre k h i) = ∑ l ∈ Finset.Ico i j, cos (h l * ang k - x) := by
  rw [centre, centre, ← Finset.sum_Ico_eq_sub _ hij]
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← cos_neg, neg_sub, ← dot_units]; rfl

theorem twice (f : ℕ → ℝ) {i n : ℕ} (hin : i ≤ n) : ∑ l ∈ Finset.Ico i n, (f l + f (l + 1)) =
    2 * ∑ l ∈ Finset.Ico i (n + 1), f l - f i - f n := by
  induction n, hin using Nat.le_induction with
  | base => simp; ring
  | succ n hin ih =>
    rw [Finset.sum_Ico_succ_top hin, ih, Finset.sum_Ico_succ_top (show i ≤ n + 1 by omega)]; ring

/-- The lower bound for a projection, multiplied by the sine of `z = J t / 2`. -/
theorem projected {t z M : ℝ} (ht : 0 < t) (hz : 0 < z) (hz' : z ≤ π / 2) {i n u v : ℕ} (x : ℕ → ℝ) {lo hi : ℝ}
    (hM : M = (lo + hi) / 2) (hW : (hi - lo - 1) * t ≤ π) (h1 : ∀ l, i ≤ l → l ≤ n → lo ≤ x l ∧ x l ≤ hi)
    (h2 : ∀ l, i ≤ l → l < n → |x (l + 1) - x l| * t ≤ 2 * z ∧ 1 ≤ |x (l + 1) - x l|)
    (hu : i ≤ u ∧ u ≤ n ∧ x u = lo) (hv : i ≤ v ∧ v ≤ n ∧ x v = hi) :
    2 * cos z * sin ((hi - lo) * t / 2) ≤
      sin z * (2 * ∑ l ∈ Finset.Ico i (n + 1), cos ((x l - M) * t) - cos ((x i - M) * t) - cos ((x n - M) * t)) := by
  have hpi := pi_pos
  have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have hcz : 0 ≤ cos z := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hz'
  have step : ∀ l ∈ Finset.Ico i n, cos z * dist (sin ((x l - M) * t)) (sin ((x (l + 1) - M) * t)) ≤
      sin z * (cos ((x l - M) * t) + cos ((x (l + 1) - M) * t)) := by
    intro l hl
    obtain ⟨l1, l2⟩ := Finset.mem_Ico.mp hl
    obtain ⟨a1, a2⟩ := h1 l l1 l2.le
    obtain ⟨b1, b2⟩ := h1 (l + 1) (by omega) l2
    obtain ⟨d1, d2⟩ := h2 l l1 l2
    set d := x (l + 1) - x l with hd
    set y := ((x l + x (l + 1)) / 2 - M) * t with hy
    have e1 : (x l - M) * t = y - d * t / 2 := by rw [hy, hd]; ring
    have e2 : (x (l + 1) - M) * t = y + d * t / 2 := by rw [hy, hd]; ring
    rw [e1, e2, dist_eq, sin_sub, sin_add, cos_sub, cos_add]
    have hyc : 0 ≤ cos y := by
      have : |y| ≤ π / 2 := by
        rw [hy, abs_mul, abs_of_pos ht]
        have : |(x l + x (l + 1)) / 2 - M| ≤ (hi - lo - 1) / 2 := by
          rw [abs_le, hM]
          rcases abs_cases d with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, hd] at d2 <;> constructor <;> linarith
        nlinarith
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp this).1 (abs_le.mp this).2
    have ha : 0 ≤ |d| * t / 2 := by positivity
    have e3 : |sin (d * t / 2)| = sin (|d| * t / 2) := by
      rcases abs_cases d with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at ha d1 ⊢
      · exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ha (by linarith))
      · rw [show -d * t / 2 = -(d * t / 2) by ring, sin_neg] at *
        refine abs_of_nonpos ?_
        rw [← neg_nonneg, ← sin_neg]
        exact sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
    have e4 : cos (d * t / 2) = cos (|d| * t / 2) := by
      rw [← cos_abs, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have e5 : sin y * cos (d * t / 2) - cos y * sin (d * t / 2) - (sin y * cos (d * t / 2) + cos y * sin (d * t / 2)) =
        -(2 * (cos y * sin (d * t / 2))) := by ring
    have e6 : cos y * cos (d * t / 2) + sin y * sin (d * t / 2) + (cos y * cos (d * t / 2) - sin y * sin (d * t / 2)) =
        2 * (cos y * cos (d * t / 2)) := by ring
    rw [e5, e6, abs_neg, abs_mul, abs_mul, abs_of_nonneg hyc, abs_of_pos (show (0 : ℝ) < 2 by norm_num), e3, e4]
    have key : 0 ≤ sin (z - |d| * t / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub] at key
    nlinarith
  have sum := Finset.sum_le_sum step
  rw [← Finset.mul_sum, ← Finset.mul_sum, twice (fun l => cos ((x l - M) * t)) (hu.1.trans hu.2.1)] at sum
  refine le_trans ?_ sum
  have tele : ∀ a b, i ≤ a → a ≤ b → b ≤ n → dist (sin ((x a - M) * t)) (sin ((x b - M) * t)) ≤
      ∑ l ∈ Finset.Ico i n, dist (sin ((x l - M) * t)) (sin ((x (l + 1) - M) * t)) := fun a b h1 h2 h3 =>
    (dist_le_Ico_sum_dist (fun l => sin ((x l - M) * t)) h2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h3) fun _ _ _ => dist_nonneg)
  have val : 2 * sin ((hi - lo) * t / 2) ≤ dist (sin ((x u - M) * t)) (sin ((x v - M) * t)) := by
    rw [hu.2.2, hv.2.2, hM, show (lo - (lo + hi) / 2) * t = -((hi - lo) * t / 2) by ring,
      show (hi - (lo + hi) / 2) * t = (hi - lo) * t / 2 by ring, sin_neg, dist_eq, ← abs_neg]
    refine le_trans (le_of_eq ?_) (le_abs_self _); ring
  have : dist (sin ((x u - M) * t)) (sin ((x v - M) * t)) ≤
      ∑ l ∈ Finset.Ico i n, dist (sin ((x l - M) * t)) (sin ((x (l + 1) - M) * t)) := by
    rcases le_total u v with h | h
    · exact tele u v hu.1 h hv.2.1
    · rw [dist_comm]; exact tele v u hv.1 h hu.2.1
  nlinarith

end OddHulls.B
