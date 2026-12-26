module

public import CancellativeFive.Eventual
public import CancellativeFive.AvgAPI
public import Mathlib.Topology.Order.LocalExtr

@[expose] public section

namespace CancellativeFive.Weighted
open Finset Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

omit [DecidableEq V] in
/-- A sufficiently small step on any continuous path preserving the total
mass is feasible at a positive vector. Include a linear remainder bound. -/
private theorem local_step (pos : ∀ i, 0 < x i)
    (hm : IsLocalMaxOn (poly H) (Simplex V) x) (y : ℝ → V → ℝ)
    (ct : Continuous y) (zero : y 0 = x) (total : ∀ u, ∑ i, y u i = 1)
    (k b : ℝ) (hb : 0 < b) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u*k < b ∧ poly H (y u) ≤ poly H x := by
  have hnear : ∀ᶠ v in 𝓝 x, v ∈ Simplex V → poly H v ≤ poly H x :=
    eventually_nhdsWithin_iff.mp hm
  have ct0 : Tendsto y (𝓝 0) (𝓝 x) := zero ▸ ct.continuousAt (x := 0)
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, 0 < y u i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).continuousAt.tendsto.comp ct0).eventually
      (eventually_gt_nhds (pos i))
  have hk : ∀ᶠ u in 𝓝 (0 : ℝ), u*k < b :=
    (continuous_id.mul (continuous_const (y := k))).continuousAt.tendsto.eventually
      (eventually_lt_nhds (by simpa using hb))
  have hall := (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).and
    (hk.and (hpos.and (ct0.eventually hnear)))
  have hright : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,hu1,huk,hp,hl⟩ := (hright.and (hall.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,hu,hu1,huk,hl ⟨fun i => (hp i).le,total u⟩⟩

private theorem local_d_le (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hm : IsLocalMaxOn (poly H) (Simplex V) x) (i j : V) :
    dpoly H x j ≤ dpoly H x i := by
  by_cases hij : j = i
  · rw [hij]
  by_contra! h
  have ct : Continuous (shift x j i) := by
    apply continuous_pi
    intro k
    unfold shift
    split_ifs
    · exact continuous_const.add continuous_id
    · exact continuous_const.sub continuous_id
    · exact continuous_const
  have hzero : shift x j i 0 = x := by
    ext k
    unfold shift
    split_ifs <;> simp_all
  have total (u : ℝ) : ∑ k, shift x j i u k = 1 := by
    have e : ∀ k, shift x j i u k = x k + (if k = j then u else 0) - (if k = i then u else 0) := by
      intro k; unfold shift; split_ifs <;> simp_all
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hx.2]
    ring
  obtain ⟨u,hu,_,hk,hle⟩ := local_step pos hm _ ct hzero total (d2poly H x j i)
    (dpoly H x j - dpoly H x i) (sub_pos.mpr h)
  rw [poly_shift2 H x hij] at hle
  linarith only [hle, mul_lt_mul_of_pos_left hk hu]

theorem local_stationary (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hm : IsLocalMaxOn (poly H) (Simplex V) x) (i : V) : dpoly H x i = 5 * poly H x := by
  have h (j : V) := le_antisymm (local_d_le hx pos hm i j) (local_d_le hx pos hm j i)
  calc
    _ = ∑ j, x j * dpoly H x i := by rw [← sum_mul,hx.2,one_mul]
    _ = ∑ j, x j * dpoly H x j := sum_congr rfl fun j _ => by rw [h j]
    _ = _ := euler hc.1 x

theorem local_cap (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x) (i : V) :
    x i ≤ 1/5 := by
  have h := through_le (H := H) hx.1 i
  rw [local_stationary hc hx pos hm i] at h
  nlinarith only [h,hp]

theorem avgE_edge_sum (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x) (a : V → ℝ) :
    avgE H x (fun E => ∑ i ∈ E, a i) = 5 * ∑ i, x i * a i := by
  rw [avgE,edge_sum,div_eq_iff hp.ne',mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [local_stationary hc hx pos hm i]
  ring

/-- At order at least twenty, the shadow estimate is already below 19/20. -/
private theorem shadow_twenty {t : ℝ} (ht : 20 ≤ t) :
    625*20*((t-1)*(t-2)*(t-3)) < 19*24*t^4 := by
  obtain ⟨u,hu,rfl⟩ : ∃ u, 0 ≤ u ∧ t = 20+u := ⟨t-20, by linarith, by ring⟩
  rw [← sub_pos]
  ring_nf
  positivity

theorem local_card_le_19 (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V)
    (pos : ∀ i, 0 < x i) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (hl : 19/20 ≤ 3125 * poly H x) : Fintype.card V ≤ 19 := by
  by_contra! h
  have h20 : (20 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 20 ≤ Fintype.card V by omega)
  let t := (Fintype.card V : ℝ)
  have ht : 0 < t := by unfold t; linarith only [h20]
  have sh := (sum_dpoly_le hc hu hx.1).trans
    (maclaurin_on univ 4 (fun i _ => hx.1 i) hx.2)
  simp only [local_stationary hc hx pos hm, sum_const, card_univ, nsmul_eq_mul] at sh
  have q := (le_div_iff₀ (pow_pos ht 4)).mp sh
  have a := mul_le_mul_of_nonneg_left hl (show 0 ≤ t^5 by positivity)
  have b := mul_lt_mul_of_pos_left (shadow_twenty h20) ht
  linarith only [q, a, b, choose4 (Fintype.card V)]

/-- Local version of the second variation from Variation. The remainder
estimate only needs to hold at a sufficiently small positive step. -/
private theorem local_second_var (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x) (a : V → ℝ)
    (ha : ∑ i, x i * a i = 0) :
    ∑ E ∈ H, (∏ k ∈ E, x k) * ((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) ≤ 0 := by
  choose K hK using fun E : Finset V => prod_expand E a
  set C := ∑ E ∈ H, (∏ k ∈ E, x k) * ((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2)
  set KT := ∑ E ∈ H, (∏ k ∈ E, x k) * K E
  have c1 := avgE_edge_sum hc hx pos hp hm a
  rw [avgE,ha,mul_zero,div_eq_iff hp.ne',zero_mul] at c1
  by_contra! hC
  let y := fun (u : ℝ) (i : V) => x i * (1 + u * a i)
  have ct : Continuous y := continuous_pi fun _ =>
    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
  have hzero : y 0 = x := by ext i; simp [y]
  have total (u : ℝ) : ∑ i, y u i = 1 := by
    simp only [y, mul_add, mul_one, sum_add_distrib, hx.2]
    have h : ∑ i, x i * (u * a i) = u * ∑ i, x i * a i := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [h,ha,mul_zero,add_zero]
  obtain ⟨u,u0,u1,uk,hle⟩ := local_step pos hm y ct hzero total KT (C/2) (by positivity)
  have lo : ∀ E ∈ H, (∏ k ∈ E, x k) * (1 + u * ∑ i ∈ E, a i
      + u^2 * (((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) / 2) - u^3 * K E)
      ≤ ∏ i ∈ E, y u i := by
    intro E _
    unfold y
    rw [prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun k _ => hx.1 k)
    linarith only [(abs_le.mp (hK E u u0.le u1.le)).1]
  have ex : ∑ E ∈ H, (∏ k ∈ E, x k) * (1 + u * ∑ i ∈ E, a i
      + u^2 * (((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) / 2) - u^3 * K E)
      = poly H x + u * ∑ E ∈ H, (∏ k ∈ E, x k) * ∑ i ∈ E, a i
        + u^2 / 2 * C - u^3 * KT := by
    unfold poly C KT
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun E _ => by ring
  have h := (sum_le_sum lo).trans hle
  rw [ex,c1] at h
  linarith only [h,mul_lt_mul_of_pos_left uk (pow_pos u0 2)]

theorem avgE_variance (hc : Canc H) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hp : 0 < poly H x) (hm : IsLocalMaxOn (poly H) (Simplex V) x) (a : V → ℝ)
    (ha : ∑ i, x i * a i = 0) :
    avgE H x (fun E => (∑ i ∈ E, a i)^2) ≤ 5 * ∑ i, x i * (a i)^2 := by
  have h := local_second_var hc hx pos hp hm a ha
  rw [← avgE_edge_sum hc hx pos hp hm (fun i => (a i)^2), ← sub_nonpos, ← avgE_sub]
  exact div_nonpos_of_nonpos_of_nonneg h hp.le

end CancellativeFive.Weighted
