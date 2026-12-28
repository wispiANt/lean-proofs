module

public import Joined.RankGeometric
public import Joined.RankStatements

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1000000 in
/-- Uniform feasibility and population bounds after moving the cut by o(r).
The outside population contains the whole row size for all sufficiently
large indices because (g) is bounded below by a positive multiple of (K). -/
theorem shifted_rank_populations (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r)) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let v := shiftedSplit a (K i) (b i)
      0 < a.d ∧ a.d + v.m ≤ a.n ∧ v.K ≤ a.d ∧ 100 ≤ a.r ∧
        (v.m : ℝ) ≤ 2 * a.r * v.K ∧ (a.r : ℝ) * v.g ≤ 2 * v.N := by
  obtain ⟨hbase, hr, _, hwidth, ⟨hK, hg, hz, _⟩, _⟩ := h
  let p i := Split.pure (s.params i) (K i)
  let G : ℝ := 1 / c₁
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (max 100 (2 * (G + 1)))
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max 200 (4 * G))
  have hri := (tendsto_atTop.mp hr) R
  have hki := (tendsto_atTop.mp hK) Q
  have hzi := (tendsto_order.mp hz).2 (1 / 4) (by norm_num)
  have hbi := hb 1 (by norm_num)
  filter_upwards [hbase, hwidth, hri, hki, hzi, hg, hbi] with i H W HR HK HS HG HB
  dsimp only
  let a := s.params i
  let w := p i
  let v := shiftedSplit a (K i) (b i)
  change K i ≤ a.d ∧ width a (K i) < a.n at W
  change a.Valid ∧ _ at H
  change 0 < a.d ∧ a.d + v.m ≤ a.n ∧ v.K ≤ a.d ∧ 100 ≤ a.r ∧ _
  have hK₀ : (Q : ℝ) ≤ K i := by exact_mod_cast HK
  have hKsmall : (200 : ℝ) ≤ K i := ((le_max_left _ _).trans hQ.le).trans hK₀
  have hKpos : (0 : ℝ) < K i := by linarith only [hKsmall]
  have hrcast : (R : ℝ) ≤ a.r := by exact_mod_cast HR
  have hr100 : (100 : ℝ) ≤ a.r := ((le_max_left _ _).trans hR.le).trans hrcast
  have hrr : (0 : ℝ) < a.r := by linarith only [hr100]
  have hsol : 2 * (G + 1) ≤ (a.r : ℝ) := ((le_max_right _ _).trans hR.le).trans hrcast
  have hgK : (K i : ℝ) ≤ G * w.g := by
    unfold G
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ hc₁).mpr
    linarith only [HG]
  have hg₄ : (4 : ℝ) ≤ w.g := by
    apply le_of_mul_le_mul_left _ hG
    calc
      G * 4 = 4 * G := mul_comm _ _
      _ ≤ K i := ((le_max_right _ _).trans hQ.le).trans hK₀
      _ ≤ G * w.g := hgK
  have hα₀ : 0 ≤ w.α := by
    have hmp : (a.r : ℝ) * K i ≤ (w.m : ℝ) := by
      exact_mod_cast (show a.r * K i ≤ width a (K i) by unfold width; omega)
    have hm₀ : (0 : ℝ) < w.m := (mul_pos hrr hKpos).trans_le hmp
    change 0 ≤ 1 - (a.r : ℝ) * ((K i : ℝ) / w.m)
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_one hm₀).mpr hmp)
  have hN₀ : (0 : ℝ) < w.N := by exact_mod_cast Nat.sub_pos_of_lt W.2
  have hβ : w.β ≤ 1 / 4 := by linarith only [HS, hα₀]
  have hrgN : (a.r : ℝ) * w.g ≤ (5 / 4) * w.N := by
    unfold Split.β Split.e at hβ
    rw [← mul_div_assoc] at hβ
    apply (div_le_iff₀ hN₀).mp
    linarith only [hβ]
  have hbR : (b i : ℝ) ≤ a.r := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] using HB
  have hbRG : (b i : ℝ) ≤ (a.r : ℝ) * w.g / 4 := by
    nlinarith only [hbR, mul_le_mul_of_nonneg_left hg₄ hrr.le]
  have hbN : (b i : ℝ) < w.N := by
    linarith only [hbRG, hrgN, hN₀]
  have hb' : b i < w.N := by exact_mod_cast hbN
  have hmv : width a (K i) + b i < a.n := by
    change b i < a.n - width a (K i) at hb'
    omega
  have hNN : (w.N : ℝ) = (v.N : ℝ) + b i := by
    exact_mod_cast (show w.N = v.N + b i by
      change a.n - width a (K i) = a.n - (width a (K i) + b i) + b i; omega)
  have hNV : (a.r : ℝ) * v.g ≤ 2 * (v.N : ℝ) := by
    change (a.r : ℝ) * w.g ≤ _
    linarith only [hrgN, hbRG, hNN, hN₀]
  have hsum : (a.d : ℝ) = K i + w.g := by
    exact_mod_cast (show a.d = K i + w.g by change a.d = K i + (a.d - K i); omega)
  have hroomR : (a.d : ℝ) ≤ v.N := by
    have hh := mul_le_mul_of_nonneg_right hsol (show (0 : ℝ) ≤ w.g by positivity)
    change (a.r : ℝ) * w.g ≤ 2 * (v.N : ℝ) at hNV
    linarith only [hsum, hgK, hh, hNV]
  have hroom : a.d ≤ v.N := by exact_mod_cast hroomR
  have hNrg : (w.N : ℝ) ≤ (a.r : ℝ) * w.g := by
    have ht : a.n ≤ a.r * a.d := by
      have ht := H.2.2.1
      unfold Parameters.u at ht
      exact_mod_cast sub_nonneg.mp ht
    have he : a.r * a.d = a.r * K i + a.r * w.g := by
      unfold w p Split.pure Split.g
      rw [← Nat.mul_add, Nat.add_sub_of_le W.1]
    exact_mod_cast (show w.N ≤ a.r * w.g by change a.n - width a (K i) ≤ _; unfold width; omega)
  have hβ₀ : 0 ≤ w.β := by
    change 0 ≤ (a.r : ℝ) * ((w.g : ℝ) / w.N) - 1
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((le_div_iff₀ hN₀).mpr (by simpa using hNrg))
  have hα : w.α ≤ 1 / 4 := by linarith only [HS, hβ₀]
  have hmp₀ : (0 : ℝ) < w.m := by
    exact_mod_cast (show 0 < width a (K i) by have := H.1.2.1; unfold width; omega)
  have hmp : (3 / 4) * (w.m : ℝ) ≤ (a.r : ℝ) * K i := by
    change 1 - (a.r : ℝ) * ((K i : ℝ) / w.m) ≤ 1 / 4 at hα
    rw [← mul_div_assoc] at hα
    exact (le_div_iff₀ hmp₀).mp (by linarith only [hα])
  refine ⟨by exact (show 0 < K i by exact_mod_cast hKpos).trans_le W.1,
    by change a.d + (width a (K i) + b i) ≤ a.n; change a.d ≤ a.n - (width a (K i) + b i) at hroom; omega,
    W.1, by exact_mod_cast hr100, ?_, hNV⟩
  change ((width a (K i) + b i : ℕ) : ℝ) ≤ 2 * a.r * K i
  push_cast
  change (w.m : ℝ) + b i ≤ 2 * a.r * K i
  linarith only [hmp, hbR, mul_le_mul_of_nonneg_left hKsmall hrr.le, hrr]


/-- The geometric remainder in §22.3(4), keeping the starting rank
and the strict convention for the finite upper-tail function explicit. -/
theorem upper_geometric_past_window {a : Parameters} (v : Split a) (D : Family a.n)
    (J L : ℕ) (hJ : J ≤ v.g) (hL : J < L)
    (hstep : ∀ j : ℕ, J ≤ j →
      v.W (j + 1 : ℕ) * v.p D (j + 1 : ℕ) ≤ (v.W j * v.p D j) / 2) :
    v.upper D (L - 1) ≤ (2 * v.W J * v.p D J) / (2 : ℝ)^(L - J) := by
  let w := v.W J * v.p D J
  have haux (j : ℕ) : v.upper D (J + j) ≤ w / (2 : ℝ)^j := by
    induction j with
    | zero => simpa only [Nat.add_zero, pow_zero, div_one, w] using
        upper_le_endpoint_mass v D J hJ hstep
    | succ j ih =>
      have hh := upper_halving_of_rank_halving v D (J + j) (by
        intro q hq _
        have hq₀ : 0 ≤ q := by omega
        have hcast := Int.toNat_of_nonneg hq₀
        have hh := hstep q.toNat (by omega)
        push_cast at hh
        rwa [hcast] at hh)
      calc
        v.upper D (J + (j+1)) ≤ v.upper D (J + j) / 2 := hh
        _ ≤ (w / (2 : ℝ)^j) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = w / (2 : ℝ)^(j+1) := by rw [pow_succ, div_div]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show L - J ≠ 0 by omega)
  rw [hj, show L - 1 = J + j by omega]
  refine (haux j).trans_eq ?_
  rw [pow_succ]
  unfold w
  ring

/-- The separate remainder bound of §22.3(4) holds on its full
eventual domain, without a small-acceptance hypothesis. -/
theorem rank_tail_geometric_remainder (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r)) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let v := shiftedSplit a (K i) (b i)
      let J := min v.g (a.r * K i / 10)
      ∀ L : ℕ, J < L →
        v.upper (s.family i) (L - 1) ≤
          (2 * v.W J * v.p (s.family i) J) / (2 : ℝ)^(L - J) := by
  filter_upwards [h.1, shifted_rank_populations c₁ hc₁ s K b h hb] with i H Hpop
  intro a v J L hL
  obtain ⟨hd, hroom, hK, hr, hin, hout⟩ := Hpop
  exact upper_geometric_past_window v (s.family i) J L (min_le_left _ _) hL
    (fun j hj => weighted_acceptance_halving v (s.family i) H.2.2.2.2.1 H.2.2.2.2.2.1
      hd hroom hK hr hin hout j hj)

end WindowRanks
