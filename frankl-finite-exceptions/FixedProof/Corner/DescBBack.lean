module

public import FixedProof.Corner.DescBCube

@[expose] public section

/-! From a comparison of cube measures to a comparison of radii: `F_cube(X) ≤ F_cube(Y) + 3χ w(k)` gives `X ≤ Y + 16χ`. -/
open Finset
namespace Corner

theorem cube_back {m k : ℕ} {Q X Y χ : ℝ} (hm : k + 2 < m) (hk : 3 ≤ k) (h0 : 0 < Q) (h1 : Q ≤ 1 / 2)
    (hs : ((k:ℝ) + 2) ≤ (m + 1) * Q) (hu : ((m:ℝ) + 1) * Q ≤ 1.5 * (k - 1)) (X0 : (k:ℝ) - 1 ≤ X) (X1 : X ≤ k)
    (hY : Y ∈ Set.Ioo (-1:ℝ) m) (χ0 : 0 < χ) (χ1 : 16 * χ ≤ 1) (hF : cubeF m Q X ≤ cubeF m Q Y + 3 * χ * ca m Q k) : X ≤ Y + 16 * χ := by
  have q1 : Q < 1 := by linarith
  have hm1 : 1 ≤ m := by omega
  have km : (k:ℝ) + 2 < m := by exact_mod_cast hm
  have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  by_contra hc; push Not at hc
  set Z := X - 16 * χ with hZ
  have Z0 : (k:ℝ) - 2 ≤ Z := by linarith
  -- the density increases up to `k`
  have inc : ∀ {x y : ℝ}, -1 < x → x ≤ y → y ≤ k → deriv (cubeF m Q) x ≤ deriv (cubeF m Q) y := fun {x y} h2 h3 h4 => by
    have := cube_slope hm1 h0 q1 (k := k) (ℓ := 0) km (by rw [Real.exp_zero, one_mul]; linarith) h2 h3 h4
    simpa using this
  have der : ∀ {x : ℝ}, (0:ℝ) ≤ x → x ≤ k → HasDerivAt (cubeF m Q) (deriv (cubeF m Q) x) x := fun {x} h2 h3 =>
    cubeF_der hm1 h0 q1 ⟨by linarith, by linarith⟩
  -- the density at `k - 2` is at least the atom
  have a1 : ca m Q (k - 2) ≤ deriv (cubeF m Q) (k - 2) := by
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (cubeF m Q) (deriv (cubeF m Q)) (show (k:ℝ) - 2 - 1 < k - 2 by linarith)
      (fun z hz => (der (by linarith [hz.1]) (by linarith [hz.2])).continuousAt.continuousWithinAt)
      (fun z hz => der (by linarith [hz.1]) (by linarith [hz.2]))
    have s := cubeF_step h0 q1 (m := m) (x := (k:ℝ) - 2) ⟨by linarith, by linarith⟩
    change _ = ca m Q (k - 2) at s
    rw [s, show (k:ℝ) - 2 - (k - 2 - 1) = 1 by ring, div_one] at e
    rw [← e]; exact inc (by linarith [hc.1]) hc.2.le (by linarith)
  -- the atoms at `k` and `k - 2`
  have st : ∀ {x : ℝ}, (k:ℝ) - 2 ≤ x → x + 1 ≤ k → ca m Q (x + 1) ≤ 2 * ca m Q x := fun {x} h2 h3 => by
    have s := ca_step h0 q1 (m := m) (x := x)
    have p := ca_pos h0 q1 (m := m) (x := x) (by linarith) (by linarith)
    have d : 0 < (x + 1) * (1 - Q) := mul_pos (by linarith) (by linarith)
    refine le_of_mul_le_mul_right ?_ d
    rw [s]
    have : (m - x) * Q ≤ 2 * ((x + 1) * (1 - Q)) := by
      have : (x + 1) * Q ≤ (x + 1) * (1 / 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left this p.le
    linarith
  have a2 : ca m Q k ≤ 4 * ca m Q (k - 2) := by
    have s1 := st (x := (k:ℝ) - 1) (by linarith) (by linarith)
    have s2 := st (x := (k:ℝ) - 2) (by linarith) (by linarith)
    rw [sub_add_cancel] at s1
    rw [show (k:ℝ) - 2 + 1 = k - 1 by ring] at s2
    linarith
  have p2 := ca_pos h0 q1 (m := m) (x := (k:ℝ) - 2) (by linarith) (by linarith)
  -- the increase between `Z` and `X`
  obtain ⟨c, hcc, e⟩ := exists_hasDerivAt_eq_slope (cubeF m Q) (deriv (cubeF m Q)) (show Z < X by linarith)
      (fun z hz => (der (by linarith [hz.1]) (by linarith [hz.2])).continuousAt.continuousWithinAt)
      (fun z hz => der (by linarith [hz.1]) (by linarith [hz.2]))
  have b1 : ca m Q (k - 2) ≤ deriv (cubeF m Q) c := a1.trans (inc (by linarith) (by linarith [hcc.1]) (by linarith [hcc.2]))
  rw [show X - Z = 16 * χ by rw [hZ]; ring, eq_div_iff (by positivity)] at e
  have b2 : cubeF m Q Y < cubeF m Q Z := (cubeF_mono hm1 h0 q1).1 hY ⟨by linarith, by linarith⟩ (by linarith)
  have b3 := mul_le_mul_of_nonneg_right b1 (show 0 ≤ 16 * χ by linarith)
  have b4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 3 * χ by linarith)
  have b5 := mul_pos χ0 p2
  linarith

/-- the measure of a nonempty family without the full set is strictly between `0` and `1` -/
theorem cubeMu_mem {m : ℕ} {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset) (hne : T.Nonempty)
    (hf : ∀ I ∈ T, I.card ≠ m) : 0 < cubeMu m Q T ∧ cubeMu m Q T < 1 := by
  have q : 0 < 1 - Q := by linarith
  refine ⟨sum_pos (fun I _ => by positivity) hne, ?_⟩
  rw [cubeMu_prop hT]
  have e : ∑ a ∈ range (m + 1), (m.choose a : ℝ) * Q ^ a * (1 - Q) ^ (m - a) = 1 := by
    have := add_pow Q (1 - Q) m
    rw [add_sub_cancel, one_pow] at this
    exact (sum_congr rfl fun a _ => by ring).trans this.symm
  refine lt_of_lt_of_eq ?_ e
  refine sum_lt_sum (fun a _ => mul_le_of_le_one_right (by positivity) (prop_le_one hT a)) ⟨m, self_mem_range_succ m, ?_⟩
  rw [prop_zero hf, mul_zero, Nat.choose_self]; positivity

end Corner
