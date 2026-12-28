module

public import Joined.LastStretch.Avg

@[expose] public section

open Finset
namespace LastStretch
variable {V : Finset ℕ} {a : ℕ} {c : ℕ → ℝ}

def lin (c : ℕ → ℝ) (A : Finset ℕ) : ℝ := ∑ i ∈ A, c i
/-- power sums -/
def ps (c : ℕ → ℝ) (V : Finset ℕ) (j : ℕ) : ℝ := ∑ i ∈ V, c i ^ j

noncomputable def pi1 (a M : ℝ) : ℝ := a / M
noncomputable def pi2 (a M : ℝ) : ℝ := a / M * pi1 (a-1) (M-1)
noncomputable def pi3 (a M : ℝ) : ℝ := a / M * pi2 (a-1) (M-1)
noncomputable def pi4 (a M : ℝ) : ℝ := a / M * pi3 (a-1) (M-1)

theorem ps_erase {x : ℕ} (hx : x ∈ V) (j : ℕ) : ps c (V.erase x) j = ps c V j - c x ^ j := by
  unfold ps; rw [← add_sum_erase _ _ hx]; ring

theorem ps_def (c : ℕ → ℝ) (V : Finset ℕ) (j : ℕ) : ∑ i ∈ V, c i ^ j = ps c V j := rfl

theorem moment_succ (h : a + 1 ≤ V.card) (G : ℝ → ℝ) :
    avg V (a+1) (fun S => lin c S * G (lin c S)) =
      (a+1) / V.card * ∑ x ∈ V, c x * avg (V.erase x) a (fun A => G (c x + lin c A)) := by
  have h1 := avg_mem h (fun S x => c x * G (lin c S))
  rw [avg_congr (g := fun S => ∑ x ∈ S, c x * G (lin c S)) fun S _ _ => by rw [lin, sum_mul]]
  rw [h1]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← avg_mul_left]
  refine avg_congr fun A hA _ => ?_
  rw [lin, sum_insert fun h => (mem_erase.mp (hA h)).1 rfl]; rfl

theorem cast_erase {x : ℕ} (hx : x ∈ V) : ((V.erase x).card : ℝ) = V.card - 1 := by
  have := card_erase_add_one hx
  rw [← this]; push_cast; ring

theorem mean1 (h : a ≤ V.card) : avg V a (lin c) = pi1 a V.card * ps c V 1 := by
  rcases a with _ | a
  · simp [avg_zero, lin, pi1]
  · have h1 := moment_succ (c := c) h (fun _ => 1)
    simp only [mul_one] at h1
    rw [show avg V (a+1) (lin c) = avg V (a+1) (fun S => lin c S) from rfl, h1, pi1, ps]
    push_cast
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [avg_const (by rw [card_erase_of_mem hx]; omega)]; ring

theorem mean2 (h : a ≤ V.card) : avg V a (fun A => lin c A ^ 2) =
    pi1 a V.card * ps c V 2 + pi2 a V.card * (ps c V 1 ^ 2 - ps c V 2) := by
  rcases a with _ | a
  · simp [avg_zero, lin, pi1, pi2]
  · have h1 := moment_succ (c := c) h (fun t => t)
    simp only [← pow_two] at h1
    rw [h1, pi1, pi2]
    push_cast
    have h2 : ∀ x ∈ V, c x * avg (V.erase x) a (fun A => c x + lin c A) =
        c x ^ 2 + pi1 a (V.card - 1) * (ps c V 1 * c x ^ 1 - c x ^ 2) := by
      intro x hx
      have hc : a ≤ (V.erase x).card := by rw [card_erase_of_mem hx]; omega
      rw [avg_add, avg_const hc, mean1 hc, cast_erase hx, ps_erase hx]; ring
    rw [sum_congr rfl h2, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]
    simp only [ps_def]
    rw [show (a:ℝ) + 1 - 1 = a by ring]
    ring

theorem mean3 (h : a ≤ V.card) : avg V a (fun A => lin c A ^ 3) =
    pi1 a V.card * ps c V 3 + 3 * pi2 a V.card * (ps c V 1 * ps c V 2 - ps c V 3) +
      pi3 a V.card * (ps c V 1 ^ 3 - 3 * ps c V 1 * ps c V 2 + 2 * ps c V 3) := by
  rcases a with _ | a
  · simp [avg_zero, lin, pi1, pi2, pi3]
  · have h1 := moment_succ (c := c) h (fun t => t ^ 2)
    rw [avg_congr (g := fun S => lin c S * lin c S ^ 2) fun S _ _ => by ring]
    rw [h1, pi1, pi3, pi2]
    push_cast
    rw [show (a:ℝ) + 1 - 1 = a by ring]
    have h2 : ∀ x ∈ V, c x * avg (V.erase x) a (fun A => (c x + lin c A) ^ 2) =
        c x ^ 3 + 2 * pi1 a (V.card - 1) * (ps c V 1 * c x ^ 2 - c x ^ 3) +
        (pi1 a (V.card - 1) * (ps c V 2 * c x ^ 1 - c x ^ 3) + pi2 a (V.card - 1) *
          (ps c V 1 ^ 2 * c x ^ 1 - 2 * ps c V 1 * c x ^ 2 + 2 * c x ^ 3 - ps c V 2 * c x ^ 1)) := by
      intro x hx
      have hc : a ≤ (V.erase x).card := by rw [card_erase_of_mem hx]; omega
      rw [avg_congr (g := fun A => c x ^ 2 + 2 * c x * lin c A + lin c A ^ 2) fun S _ _ => by ring]
      rw [avg_add, avg_add, avg_mul_left, avg_const hc, show avg (V.erase x) a (fun A => lin c A) =
        avg (V.erase x) a (lin c) from rfl, mean1 hc, mean2 hc, cast_erase hx, ps_erase hx,
        ps_erase hx]; ring
    rw [sum_congr rfl h2]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp only [ps_def]
    ring

theorem mean4 (h : a ≤ V.card) (h0 : ps c V 1 = 0) : avg V a (fun A => lin c A ^ 4) =
    (pi1 a V.card - 7 * pi2 a V.card + 12 * pi3 a V.card - 6 * pi4 a V.card) * ps c V 4 +
      3 * (pi2 a V.card - 2 * pi3 a V.card + pi4 a V.card) * ps c V 2 ^ 2 := by
  rcases a with _ | a
  · simp [avg_zero, lin, pi1, pi2, pi3, pi4]
  · have h1 := moment_succ (c := c) h (fun t => t ^ 3)
    rw [avg_congr (g := fun S => lin c S * lin c S ^ 3) fun S _ _ => by ring]
    rw [h1, pi1, pi4, pi3, pi2]
    push_cast
    rw [show (a:ℝ) + 1 - 1 = a by ring]
    have h2 : ∀ x ∈ V, c x * avg (V.erase x) a (fun A => (c x + lin c A) ^ 3) =
        c x ^ 4 - 3 * pi1 a (V.card - 1) * c x ^ 4 +
        3 * (pi1 a (V.card - 1) * (ps c V 2 * c x ^ 2 - c x ^ 4) + pi2 a (V.card - 1) *
          (2 * c x ^ 4 - ps c V 2 * c x ^ 2)) +
        (pi1 a (V.card - 1) * (ps c V 3 * c x ^ 1 - c x ^ 4) +
          3 * pi2 a (V.card - 1) * (2 * c x ^ 4 - ps c V 2 * c x ^ 2 - ps c V 3 * c x ^ 1) +
          pi3 a (V.card - 1) * (-6 * c x ^ 4 + 3 * ps c V 2 * c x ^ 2 + 2 * ps c V 3 * c x ^ 1)) := by
      intro x hx
      have hc : a ≤ (V.erase x).card := by rw [card_erase_of_mem hx]; omega
      rw [avg_congr (g := fun A => c x ^ 3 + 3 * c x ^ 2 * lin c A + 3 * c x * lin c A ^ 2 +
        lin c A ^ 3) fun S _ _ => by ring]
      rw [avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_const hc,
        show avg (V.erase x) a (fun A => lin c A) =
        avg (V.erase x) a (lin c) from rfl, mean1 hc, mean2 hc, mean3 hc, cast_erase hx, ps_erase hx,
        ps_erase hx, ps_erase hx, h0]; ring
    rw [sum_congr rfl h2]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp only [ps_def, h0]
    ring

/-- the numbers `π_j` for `a ≤ M/2` -/
theorem pi_facts (h : 2 * a ≤ V.card) (h0 : 0 < a) :
    let p := pi1 a V.card
    0 ≤ pi4 a V.card ∧ pi4 a V.card ≤ pi3 a V.card ∧ 2 * pi3 a V.card ≤ pi2 a V.card ∧
      pi2 a V.card ≤ p ^ 2 := by
  intro p
  have h1 : (2:ℝ) * a ≤ V.card := by exact_mod_cast h
  have h2 : (1:ℝ) ≤ a := by exact_mod_cast h0
  have hM : (0:ℝ) < V.card := by linarith
  have key : ∀ x y : ℝ, 0 ≤ x → 0 < y → 2 * x ≤ y → 0 ≤ x / y ∧ x / y ≤ 1/2 := by
    intro x y hx hy hxy
    exact ⟨by positivity, by rw [div_le_iff₀ hy]; linarith⟩
  obtain ⟨p0, p1⟩ := key a V.card (by linarith) hM h1
  obtain ⟨q0, q1⟩ := key (a-1) (V.card-1) (by linarith) (by linarith) (by linarith)
  have q2 : ((a:ℝ)-1)/(V.card-1) ≤ a / V.card := by
    rw [div_le_div_iff₀ (by linarith) hM]; nlinarith
  rcases Nat.lt_or_ge a 2 with h3 | h3
  · have : a = 1 := by omega
    subst this
    simp only [p, pi4, pi3, pi2, pi1, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul]
    exact ⟨le_rfl, le_rfl, le_rfl, by positivity⟩
  have h3' : (2:ℝ) ≤ a := by exact_mod_cast h3
  obtain ⟨r0, r1⟩ := key (a-1-1) (V.card-1-1) (by linarith) (by linarith) (by linarith)
  have s : 0 ≤ ((a:ℝ)-1-1-1)/(V.card-1-1-1) ∧ ((a:ℝ)-1-1-1)/(V.card-1-1-1) ≤ 1 ∨
      ((a:ℝ)-1-1)/(V.card-1-1) = 0 := by
    rcases Nat.lt_or_ge a 3 with h4 | h4
    · right
      have : a = 2 := by omega
      subst this; norm_num
    · left
      have h4' : (3:ℝ) ≤ a := by exact_mod_cast h4
      exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  simp only [p, pi4, pi3, pi2, pi1]
  set P := (a:ℝ)/V.card
  set Q := ((a:ℝ)-1)/(V.card-1)
  set R := ((a:ℝ)-1-1)/(V.card-1-1)
  set S := ((a:ℝ)-1-1-1)/(V.card-1-1-1)
  have hPQ : 0 ≤ P * Q := mul_nonneg p0 q0
  have hPQR : 0 ≤ P * Q * R := mul_nonneg hPQ r0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases s with ⟨s0, -⟩ | s0
    · positivity
    · rw [s0]; simp
  · rcases s with ⟨s0, s1⟩ | s0
    · nlinarith
    · rw [s0]; simp
  · nlinarith
  · nlinarith

/-- **Lemma 4**, both parts: `E L⁴ ≤ κ E L²` and the resulting bound on the positive part.
`y` plays the role of `√κ`. -/
theorem fourth (h : 2 * a ≤ V.card) (h0 : 0 < a) (hs : ps c V 1 = 0) {γ : ℝ}
    (hγ : ∀ i ∈ V, |c i| ≤ γ) :
    (1 - pi1 a V.card) ^ 2 * avg V a (fun A => lin c A ^ 4) ≤
      ((1 - pi1 a V.card) * γ ^ 2 + 3 * avg V a (fun A => lin c A ^ 2)) *
        avg V a (fun A => lin c A ^ 2) := by
  obtain ⟨h4, h43, h32, h2⟩ := pi_facts h h0
  rw [mean4 (by omega) hs, mean2 (by omega), hs]
  have hM : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have hp0 : 0 ≤ pi1 a V.card := by unfold pi1; positivity
  have hp1 : pi1 a V.card ≤ 1/2 := by
    unfold pi1; rw [div_le_iff₀ hM]
    have : (2:ℝ) * a ≤ V.card := by exact_mod_cast h
    linarith
  have hs2 : 0 ≤ ps c V 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs4 : 0 ≤ ps c V 4 := sum_nonneg fun _ _ => by positivity
  have hs42 : ps c V 4 ≤ γ ^ 2 * ps c V 2 := by
    unfold ps; rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have : c i ^ 2 ≤ γ ^ 2 := by
      rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ i hi) 2
    nlinarith [sq_nonneg (c i)]
  set p := pi1 a V.card
  set q2 := pi2 a V.card
  set q3 := pi3 a V.card
  set q4 := pi4 a V.card
  set s2 := ps c V 2
  set s4 := ps c V 4
  have e1 : (p - 7*q2 + 12*q3 - 6*q4) * s4 + 3 * (q2 - 2*q3 + q4) * s2^2 ≤ p * s4 + 3 * p^2 * s2^2 := by
    have a1 : (p - 7*q2 + 12*q3 - 6*q4) * s4 ≤ p * s4 := by gcongr; linarith
    have a2 : 3 * (q2 - 2*q3 + q4) * s2^2 ≤ 3 * p^2 * s2^2 := by gcongr; linarith
    linarith
  have e2 : p * (1-p) * s2 ≤ p * s2 + q2 * (0^2 - s2) := by nlinarith
  have hq : 0 ≤ 1 - p := by linarith
  set σ := p * s2 + q2 * (0^2 - s2)
  have hσ : 0 ≤ p * (1-p) * s2 := by positivity
  have hσ' : 0 ≤ 3 * σ := by linarith
  calc (1-p)^2 * _ ≤ (1-p)^2 * (p * s4 + 3 * p^2 * s2^2) := by gcongr
    _ ≤ (1-p)^2 * (p * (γ^2 * s2) + 3 * p^2 * s2^2) := by gcongr
    _ = (1-p) * γ^2 * (p*(1-p)*s2) + 3 * (p*(1-p)*s2) * (p*(1-p)*s2) := by ring
    _ ≤ (1-p) * γ^2 * σ + 3 * σ * σ := by gcongr
    _ = _ := by ring

theorem pos_part (h : a ≤ V.card) (hs : ps c V 1 = 0) {y : ℝ} (hy : 0 < y)
    (h4 : avg V a (fun A => lin c A ^ 4) ≤ y ^ 2 * avg V a (fun A => lin c A ^ 2)) :
    avg V a (fun A => lin c A ^ 2) ≤ 2 * y * avg V a (fun A => max (lin c A) 0) := by
  have h1 : avg V a (fun A => |lin c A|) = 2 * avg V a (fun A => max (lin c A) 0) := by
    have e : ∀ A ⊆ V, A.card = a → |lin c A| = 2 * max (lin c A) 0 - lin c A := by
      intro A _ _
      rcases le_total 0 (lin c A) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    have := mean1 (c := c) h
    rw [avg_congr e, avg_sub, avg_mul_left, show avg V a (fun A => lin c A) = avg V a (lin c) from rfl,
      this, hs]; ring
  have h2 : avg V a (fun A => 3 * y^2 * lin c A ^ 2 - lin c A ^ 4) ≤ avg V a (fun A => 2 * y^3 * |lin c A|) := by
    refine avg_mono fun A _ _ => ?_
    have e4 : lin c A ^ 4 = |lin c A| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [e4, ← sq_abs (lin c A)]
    set z := |lin c A|
    have hz : 0 ≤ z := abs_nonneg _
    have : 0 ≤ z * (z - y)^2 * (z + 2*y) := by positivity
    linarith
  rw [avg_sub, avg_mul_left, avg_mul_left, h1] at h2
  have hy2 : 0 < 2 * y ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hy2
  linarith

end LastStretch
