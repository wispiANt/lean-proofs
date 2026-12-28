module

public import Joined.DriftNumerics
public import Joined.PositiveRankTail
public import Joined.RankCompareWindow

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

/-- The common comparison scale is the smaller of the two central
part sizes. It controls all four denominators of the log expansion. -/
structure RankWindowNumbers {a : Parameters} (v : Split a) (η : ℝ) : Prop where
  width_le : v.m ≤ a.n
  count_le : v.K ≤ a.d
  r_large : 100 ≤ a.r
  K_large : 8 ≤ v.K
  g_large : 8 ≤ v.g
  inside_gap : (v.K : ℝ) ≤ (v.m : ℝ) - v.K
  outside_gap : (v.g : ℝ) ≤ (v.N : ℝ) - v.g
  relative_g : η * v.K ≤ v.g

set_option maxHeartbeats 1000000 in
/-- All the population bounds needed for the comparison follow
from the paper's boundary setting, also after moving the cut. -/
theorem rank_window_numbers (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r)) :
    ∀ᶠ i in atTop, RankWindowNumbers (shiftedSplit (s.params i) (K i) (b i)) (min 1 c₁) := by
  have hA := h.2.2.2.2.1
  obtain ⟨hK, hg, _, _⟩ := hA
  obtain ⟨k, hk⟩ := exists_nat_gt (max 8 (8 / c₁))
  filter_upwards [shifted_rank_populations c₁ hc₁ s K b h hb,
    (tendsto_atTop.mp hK) k, hg] with i H HK HG
  let a := s.params i
  let v := shiftedSplit a (K i) (b i)
  obtain ⟨_, hroom, hcount, hr, _, hgpop⟩ := H
  have hkr : (k : ℝ) ≤ K i := by exact_mod_cast HK
  have hK' : 8 ≤ v.K := by
    have hle : (8 : ℝ) ≤ K i := ((le_max_left _ _).trans hk.le).trans hkr
    exact_mod_cast hle
  have hG' : 8 ≤ v.g := by
    have hh : 8 / c₁ ≤ (K i : ℝ) := ((le_max_right _ _).trans hk.le).trans hkr
    have hle := ((div_le_iff₀ hc₁).mp hh).trans (by linarith only [HG])
    exact_mod_cast hle
  have hr' : (100 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hmg : (a.r : ℝ) * v.K ≤ v.m := by
    exact_mod_cast (show a.r * K i ≤ width a (K i) + b i by unfold width; omega)
  have hi : (v.K : ℝ) ≤ (v.m : ℝ) - v.K := by
    have hmon := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ a.r by linarith only [hr'])
      (Nat.cast_nonneg (α := ℝ) v.K)
    linarith only [hmon, hmg]
  have ho : (v.g : ℝ) ≤ (v.N : ℝ) - v.g := by
    have hmon := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ a.r by linarith only [hr'])
      (Nat.cast_nonneg (α := ℝ) v.g)
    linarith only [hmon, hgpop]
  exact ⟨by omega, hcount, hr, hK', hG', hi, ho,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans HG⟩

set_option maxHeartbeats 1000000 in
/-- The negative comparison index falls inside the short window for
both central part sizes, even when their ratio is unbounded. -/
theorem rank_comparison_envelopes {a : Parameters} (v : Split a) (η : ℝ) (hη : η ∈ Set.Ioc 0 1)
    (H : RankWindowNumbers v η) (b j : ℕ)
    (hj : j ≤ min v.g (a.r * v.K / 10)) :
    let l := comparisonIndex a.r b j
    v.W j ≤ v.W 0 * Real.exp (v.ell * j -
      (j : ℝ) / 4 * Real.log (1 + (j : ℝ) / v.K)) ∧
    v.W 0 ≤ v.W (-(l : ℤ)) * Real.exp
      (v.ell * l + (8 / η) * ((l : ℝ) + (l : ℝ)^2) / v.K) ∧
    l ≤ v.K ∧ (l : ℝ) * ((a.r - 1 : ℕ) : ℝ) ≤ j := by
  let l := comparisonIndex a.r b j
  let d : ℝ := min (v.K : ℝ) v.g
  let q := a.r - 1
  have hK : (8 : ℝ) ≤ v.K := by exact_mod_cast H.K_large
  have hg : (8 : ℝ) ≤ v.g := by exact_mod_cast H.g_large
  have hK₀ : (0 : ℝ) < v.K := by linarith
  have hg₀ : (0 : ℝ) < v.g := by linarith
  have hd : 0 < d := lt_min hK₀ hg₀
  have hde : η * v.K ≤ d :=
    le_min (by simpa using mul_le_mul_of_nonneg_right hη.2 hK₀.le) H.relative_g
  have hmul : l * q ≤ j := by
    have hh := Nat.div_mul_le_self (j - b - 1) q
    exact hh.trans (by omega)
  have hmul' : (l : ℝ) * (q : ℝ) ≤ j := by exact_mod_cast hmul
  have hrg := H.r_large
  have hq : 4 ≤ q := by unfold q; omega
  have hKg : j ≤ v.g := hj.trans (min_le_left _ _)
  have hjK : j ≤ a.r * v.K / 10 := hj.trans (min_le_right _ _)
  have hjK' : 10 * j ≤ a.r * v.K := by
    have h := Nat.mul_le_mul_left 10 hjK
    exact h.trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
  have hqK : a.r ≤ 2 * q := by unfold q; omega
  have hlK : 4 * l ≤ v.K := by
    have h₀ := Nat.mul_le_mul_left 10 hmul
    have h₁ := Nat.mul_le_mul_right v.K hqK
    have h₂ : (10 * l) * q ≤ (2 * v.K) * q := by
      rw [Nat.mul_assoc]
      apply h₀.trans (hjK'.trans _)
      rwa [show (2 * v.K) * q = (2 * q) * v.K by ring]
    have hh := Nat.le_of_mul_le_mul_right h₂ (by omega : 0 < q)
    omega
  have hlg : 4 * l ≤ v.g := by
    have hh := (Nat.mul_le_mul_left l hq).trans (hmul.trans hKg)
    simpa only [Nat.mul_comm 4 l] using hh
  have hld : (l : ℝ) + 1 ≤ d / 2 := by
    have h₁ : (4 : ℝ) * l ≤ v.K := by exact_mod_cast hlK
    have h₂ : (4 : ℝ) * l ≤ v.g := by exact_mod_cast hlg
    have hh : 4 * (l : ℝ) ≤ d := le_min h₁ h₂
    have hh' : 8 ≤ d := le_min hK hg
    linarith only [hh, hh']
  refine ⟨rank_positive_log_envelope v H.width_le H.count_le hK₀
    (hK₀.trans_le H.inside_gap) hg₀ (hg₀.trans_le H.outside_gap) j, ?_, by omega, hmul'⟩
  have hn := rank_negative_log_envelope v H.width_le H.count_le d l hd
    ((min_le_left _ _).trans H.inside_gap) (min_le_left _ _) (min_le_right _ _)
    ((min_le_right _ _).trans H.outside_gap) hld
  refine hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold Split.W; positivity))
  apply add_le_add_right _ (v.ell * l)
  calc
    _ ≤ 8 * ((l : ℝ) + (l : ℝ)^2) / (η * v.K) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hη.1 hK₀) hde
    _ = _ := by ring


set_option maxHeartbeats 950000 in
/-- Moving o(r) labels does not affect the small-log-odds limit. -/
theorem shifted_ell_small (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let v := shiftedSplit (s.params i) (K i) (b i)
      0 ≤ v.ell ∧ v.ell ≤ ε := by
  intro ε hε
  let p i := Split.pure (s.params i) (K i)
  obtain ⟨hK, hg, hz, _⟩ := h.2.2.2.2.1
  let ε' := min (ε / 12) (1 / 12)
  have he' : 0 < ε' := lt_min (by positivity) (by norm_num)
  obtain ⟨T, hT⟩ := exists_nat_gt (max (1 / ε') ((8 / ε') / c₁))
  have hs := (tendsto_order.mp hz).2 ε' he'
  have hk := (tendsto_atTop.mp hK) T
  have hbi := hb 1 (by norm_num)
  filter_upwards [h.1, h.2.2.2.1, shifted_rank_populations c₁ hc₁ s K b h hb,
    rank_window_numbers c₁ hc₁ s K b h hb, hs, hk, hg, hbi] with i H W P D HS HK HG HB
  let a := s.params i
  let v := shiftedSplit a (K i) (b i)
  let w := p i
  change 0 ≤ v.ell ∧ v.ell ≤ ε
  obtain ⟨hposd, hroom, hcount, hrg, _, hrgN⟩ := P
  change 0 < a.d at hposd
  change K i ≤ a.d at hcount
  change (a.r : ℝ) * v.g ≤ 2 * (v.N : ℝ) at hrgN
  have hK₀ : (0 : ℝ) < v.K := by exact_mod_cast (show 0 < v.K from Nat.lt_of_lt_of_le (by decide) D.K_large)
  have hg₀ : (0 : ℝ) < v.g := by exact_mod_cast (show 0 < v.g from Nat.lt_of_lt_of_le (by decide) D.g_large)
  have hr' : (100 : ℝ) ≤ a.r := by exact_mod_cast hrg
  have hr : 0 < a.r := Nat.lt_of_lt_of_le (by decide) hrg
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hbR : b i ≤ a.r := by
    have hbb : (b i : ℝ) ≤ a.r := by
      simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] using HB
    exact_mod_cast hbb
  have hn : width a (K i) + b i < a.n := by
    change a.d + (width a (K i) + b i) ≤ a.n at hroom
    omega
  have hNN : (v.N : ℝ) ≤ w.N := by
    exact_mod_cast (show v.N ≤ w.N by
      change a.n - (width a (K i) + b i) ≤ a.n - width a (K i)
      omega)
  have hVn : (0 : ℝ) < v.N := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hmp : (a.r : ℝ) * v.K ≤ v.m := by
    exact_mod_cast (show a.r * K i ≤ width a (K i) + b i by unfold width; omega)
  have hm₀ : (0 : ℝ) < v.m := (mul_pos hr₀ hK₀).trans_le hmp
  have hNat : a.n ≤ a.r * a.d := by
    have ht := H.2.2.1
    unfold Parameters.u at ht
    exact_mod_cast sub_nonneg.mp ht
  have hNrg : (v.N : ℝ) ≤ (a.r : ℝ) * v.g := by
    have he : a.r * a.d = a.r * K i + a.r * v.g := by
      change a.r * a.d = a.r * K i + a.r * (a.d - K i)
      rw [← Nat.mul_add, Nat.add_sub_of_le hcount]
    exact_mod_cast (show v.N ≤ a.r * v.g by
      change a.n - (width a (K i) + b i) ≤ _
      unfold width
      omega)
  have hα : 0 ≤ v.α := by
    unfold Split.α Split.a
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_one hm₀).mpr hmp)
  have hβ : 0 ≤ v.β := by
    unfold Split.β Split.e
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((le_div_iff₀ hVn).mpr (by simpa using hNrg))
  have hout : (a.r : ℝ) * w.g ≤ 2 * w.N := by
    change (a.r : ℝ) * v.g ≤ _
    linarith only [hrgN, hNN]
  have hrgN' : (a.r : ℝ) * w.g ≤ 4 * (v.N : ℝ) := by
    change (a.r : ℝ) * v.g ≤ _
    linarith only [hrgN, hVn]
  obtain ⟨_, hαdif, _, hβdif⟩ := shifted_imbalance_change (K i) (b i) hr
    (by exact_mod_cast hK₀) hbR hn hout hrgN'
  have ht : (T : ℝ) ≤ K i := by exact_mod_cast HK
  have hInvK : 1 / (K i : ℝ) ≤ ε' := by
    have h₁ : 1 / ε' ≤ (K i : ℝ) := ((le_max_left _ _).trans hT.le).trans ht
    have hKpos : (0 : ℝ) < K i := hK₀
    exact (div_le_iff₀ hKpos).mpr (by simpa only [mul_comm] using (div_le_iff₀ he').mp h₁)
  have hInvG : 8 / (w.g : ℝ) ≤ ε' := by
    have h₁ : (8 / ε') / c₁ ≤ (K i : ℝ) := ((le_max_right _ _).trans hT.le).trans ht
    have h₂ : 8 / ε' ≤ w.g := by linarith only [(div_le_iff₀ hc₁).mp h₁, HG]
    have hwg : (0 : ℝ) < w.g := hg₀
    exact (div_le_iff₀ hwg).mpr (by simpa only [mul_comm] using (div_le_iff₀ he').mp h₂)
  have hαdif' : v.α - w.α ≤ 1 / (K i : ℝ) := hαdif
  have hβdif' : v.β - w.β ≤ 8 / (w.g : ℝ) := hβdif
  change w.α + w.β < ε' at HS
  have hsum : v.α + v.β ≤ 3 * ε' := by
    linarith only [hαdif', hβdif', HS, hInvK, hInvG]
  have he₁ : ε' ≤ (1 / 12 : ℝ) := min_le_right _ _
  have he₂ : ε' ≤ ε / 12 := min_le_left _ _
  have ha : 0 < v.a := div_pos hK₀ hm₀
  have he : 0 < v.e := div_pos hg₀ hVn
  have ha1 : v.a < 1 := by
    have hh := (div_le_iff₀ hm₀).mpr (show (v.K : ℝ) ≤ (1 / 2) * v.m by linarith only [D.inside_gap])
    exact hh.trans_lt (by norm_num)
  have hehalf : v.e ≤ 1 / 2 := by
    exact (div_le_iff₀ hVn).mpr (by linarith only [D.outside_gap])
  have hhalf : (1 / 2 : ℝ) ≤ (a.r : ℝ) * v.a := by
    have hh : v.α ≤ 1 / 4 := by linarith only [hsum, hβ, he₁]
    unfold Split.α at hh
    linarith only [hh]
  obtain ⟨hEl, hEu⟩ := ell_le_four_imbalance v ⟨ha, ha1⟩
    ⟨he, hehalf.trans_lt (by norm_num)⟩ hα hβ hhalf hehalf
  exact ⟨hEl, by linarith only [hEu, hsum, he₂]⟩

end WindowRanks
