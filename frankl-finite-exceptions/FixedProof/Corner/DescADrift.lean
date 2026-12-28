module

public import FixedProof.Corner.DescAFacts
public import FixedProof.Corner.DescBDef

@[expose] public section

set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

theorem low_succ' {P : Dat r} {κ : ℝ} {k : ℕ} {x : Nd r} (hx : P.Ok x) :
    P.low κ (k + 1) x = ∑ i, P.pr x i * P.low κ k (P.child κ x i) := by
  conv_lhs => unfold Dat.low
  rw [ite_eq_left hx]

namespace Env
variable {δ C B κ : ℝ} {P : Dat r} (E : Env δ C P) (S : Sh B P)
include E S

/-- the mean of the deviation of row `l` falls by at most `14 a h` -/
theorem drift {x : Nd r} (hx : P.Ok x) (he : era B C δ ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (l : Fin r) :
    P.dv x l - 14 * era B C δ * P.h ≤ ∑ i, P.pr x i * P.dv (P.child κ x i) l := by
  have N := E.N
  have h0 := N.h0; have et0 := N.et0; have d0 := N.d0; have χ0 := N.chi0
  have C1 := E.K.C1; have B1 := E.B1 S
  have hh : P.h ≤ 1 / 100 := N.hle.trans N.d1
  obtain ⟨z0, z1⟩ := E.erz_le S
  have a0 : 0 ≤ era B C δ := z0.trans z1
  have M := E.mean_low S hx he hκ hκ1 l
  obtain ⟨X1, T1, -, y0, -⟩ := E.rowA S hx he l
  obtain ⟨l0, l1⟩ := E.ll_mem hx l
  have ab := E.abs_e hx l
  obtain ⟨p0, p1⟩ := E.pp_mem hx
  have p2 := E.pp2 hx
  have cc := E.Cchi'
  have hχ : C * P.chi ≤ erz B C P / 4 ∧ P.chi ≤ erz B C P / 4 := by
    unfold erz
    have : 0 ≤ B * P.chi := by positivity
    have : 1 * P.chi ≤ C * P.chi := by gcongr
    constructor <;> linarith
  have zh : erz B C P ≤ era B C δ * P.h / 2 := by
    unfold erz era
    have := mul_le_mul_of_nonneg_left E.chi_dh (show 0 ≤ 4 * (B + C) by linarith)
    linarith
  -- `H` near `1/r`
  have hH : ∀ j, |P.H (x.m - 1) x.D (P.zz x j) - 1 / r| ≤ era B C δ * P.h / 8 := fun j => by
    refine (E.K.H1 (E.win_pred hx) (E.rk_z hx j)).trans ?_
    have : C * P.et ≤ (B + C) * δ := mul_le_mul (by linarith) N.et1 et0.le (by linarith)
    have := mul_le_mul_of_nonneg_right this h0.le
    unfold era; linarith
  have b1 := E.avg_le hx fun j => (show P.H (x.m - 1) x.D (P.zz x j) ≤ 1 / r + era B C δ * P.h / 8 by linarith [(abs_le.mp (hH j)).2])
  have b2 := E.le_avg hx fun j => (show 1 / r - era B C δ * P.h / 8 ≤ P.H (x.m - 1) x.D (P.zz x j) by linarith [(abs_le.mp (hH j)).1])
  have b3 := abs_le.mp (hH l)
  have hEb : (∑ j, (1 - P.ll x j)) / r = 1 - P.pp x := by
    rw [E.pp_eq hx, sum_sub_distrib, sub_div]; simp [P.r0.ne']
  have hpr : P.pr x l = 1 / r + (P.H (x.m - 1) x.D (P.zz x l) - (∑ j, P.H (x.m - 1) x.D (P.zz x j)) / r)
      + 1 / 20 * P.h * ((1 - P.ll x l) - (1 - P.pp x)) := by unfold Dat.pr; rw [hEb]
  -- the lift costs nothing
  have I0 : -P.chi ≤ (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l) := by
    have q0 := E.pr_nonneg hx l
    have q1 : P.pr x l ≤ 1 := by have := (abs_le.mp (E.pr_near hx l)).2; have := P.r_inv; linarith
    have k1 : κ * P.h * P.pp x ≤ 1 := by
      calc κ * P.h * P.pp x ≤ 1 / 2 * 1 * 2 := by gcongr; linarith
        _ = 1 := by norm_num
    have k0 : 0 ≤ κ * P.h * P.pp x := by positivity
    have k2 : 0 ≤ (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) k0)
    have k3 : (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x)) ≤ 1 * (1 * 1) :=
      mul_le_mul (by linarith) (mul_le_mul (by linarith) k1 k0 zero_le_one) (mul_nonneg (by linarith) k0) zero_le_one
    have := mul_le_mul_of_nonneg_left y0 k2
    have := mul_le_mul_of_nonneg_right k3 χ0.le
    linarith
  have hsum : ∑ i, P.pr x i * P.dv (P.child κ x i) l = ∑ i, P.pr x i * P.XX (P.child κ x i) l - (P.x x.m - 1 / r) := by
    have hm : P.x (x.m - 1) = P.x x.m - 1 / r := by
      obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
      rw [hs, Nat.add_sub_cancel, P.x_succ]; ring
    have : ∀ i, P.pr x i * P.dv (P.child κ x i) l = P.pr x i * P.XX (P.child κ x i) l - (P.x x.m - 1 / r) * P.pr x i := fun i => by
      change P.pr x i * (P.XX (P.child κ x i) l - P.x (x.m - 1)) = _; rw [hm]; ring
    simp_rw [this]
    rw [sum_sub_distrib, ← mul_sum, pr_sum, mul_one]
  rw [hsum]
  unfold Dat.dv
  set l' := P.ll x l with hl
  set Hl := P.H (x.m - 1) x.D (P.zz x l) with hHl
  set Hm := (∑ j, P.H (x.m - 1) x.D (P.zz x j)) / r with hHm
  have ah : 0 ≤ era B C δ * P.h := by positivity
  have l2 : l' ≤ 2 := by linarith
  have c1 : -(era B C δ * P.h / 8) ≤ (1 - l') * (1 / r - Hl) := by
    have : |(1 - l') * (1 / r - Hl)| ≤ 1 * (era B C δ * P.h / 8) := by
      rw [abs_mul, abs_sub_comm (1 / (r:ℝ))]; exact mul_le_mul ab (hH l) (abs_nonneg _) zero_le_one
    linarith [(abs_le.mp this).1]
  have c2 : l' * (Hl - Hm) ≤ era B C δ * P.h := by
    have : l' * (Hl - Hm) ≤ l' * (era B C δ * P.h / 4) := mul_le_mul_of_nonneg_left (by linarith) l0
    have := mul_le_mul_of_nonneg_right l2 (show 0 ≤ era B C δ * P.h / 4 by positivity)
    linarith
  have c3 : -erz B C P ≤ P.h * (l' * (1 - l')) := by
    have d1 : -(2 * (C * P.chi)) ≤ l' * (1 - l') := by
      rcases le_total l' 1 with h | h
      · have := mul_nonneg l0 (by linarith : 0 ≤ 1 - l')
        have : 0 ≤ C * P.chi := by positivity
        linarith
      · have : l' * (l' - 1) ≤ 2 * (C * P.chi) := mul_le_mul l2 (by linarith) (by linarith) (by norm_num)
        linarith
    have d2 := mul_le_mul_of_nonneg_left d1 h0.le
    have d3 : P.h * (2 * (C * P.chi)) ≤ 1 * (2 * (C * P.chi)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hχ.1]
  have c4 : -erz B C P ≤ P.h * l' * (1 - P.pp x) := by
    have d1 : P.h * l' * (P.pp x - 1) ≤ P.h * l' * (C * P.chi) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d2 : P.h * l' ≤ 1 := by have := mul_le_mul hh l2 l0 (by norm_num); linarith
    have d3 := mul_le_mul_of_nonneg_right d2 (show 0 ≤ C * P.chi by positivity)
    linarith [hχ.1]
  have c5 : era B C δ * P.h * (l' * |1 - l'|) ≤ 2 * (era B C δ * P.h) := by
    have : l' * |1 - l'| ≤ 2 * 1 := mul_le_mul l2 ab (abs_nonneg _) (by norm_num)
    have := mul_le_mul_of_nonneg_left this ah
    linarith
  have c6 := mul_le_mul_of_nonneg_left l2 ah
  rw [hpr] at M I0
  linarith [hχ.2]

/-- one step of the potential of the lower deviations -/
theorem pot_low {x : Nd r} (hx : P.Ok x) (he : era B C δ ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    ∑ i, P.pr x i * ∑ l, Real.exp (-(θ * P.dv (P.child κ x i) l)) ≤
      Real.exp (θ * (14 * era B C δ * P.h) + 4 * θ ^ 2) * ∑ l, Real.exp (-(θ * P.dv x l)) := by
  have hpr0 := E.pr_nonneg hx
  have hpr1 := pr_sum P x
  have e : ∑ i, P.pr x i * ∑ l, Real.exp (-(θ * P.dv (P.child κ x i) l)) =
      ∑ l, ∑ i, P.pr x i * Real.exp (-(θ * P.dv (P.child κ x i) l)) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [e, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hub : ∀ i ∈ (univ : Finset (Fin r)), |P.dv x l - P.dv (P.child κ x i) l| ≤ 2 := fun i _ => by
    have a1 := E.dv_child hx hκ hκ1 i l
    obtain ⟨l0, l1⟩ := E.ll_mem hx l
    have cc := E.Cchi'
    have hq := P.r_inv
    have a2 : |P.ll x l * (1 / r - if l = i then 1 else 0)| ≤ 1.1 * 1 := by
      rw [abs_mul, abs_of_nonneg l0]
      refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by norm_num)
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have a3 : C * P.h ≤ 1 / 3000 := (mul_le_mul_of_nonneg_left E.N.hle E.C0.le).trans E.Cd
    obtain ⟨b1, b2⟩ := abs_le.mp a1; obtain ⟨b3, b4⟩ := abs_le.mp a2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmean : ∑ i, P.pr x i * (P.dv x l - P.dv (P.child κ x i) l) ≤ 14 * era B C δ * P.h := by
    have := E.drift S hx he hκ hκ1 l
    have e : ∀ i, P.pr x i * (P.dv x l - P.dv (P.child κ x i) l) = P.dv x l * P.pr x i - P.pr x i * P.dv (P.child κ x i) l :=
      fun i => by ring
    simp_rw [e]
    rw [sum_sub_distrib, ← mul_sum, hpr1]; linarith
  have ex := exp_avg univ (P.pr x) _ (fun i _ => hpr0 i) hpr1 hθ0 hθ hub hmean
  calc _ = Real.exp (-(θ * P.dv x l)) * ∑ i, P.pr x i * Real.exp (θ * (P.dv x l - P.dv (P.child κ x i) l)) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-(θ * P.dv x l)) * _ := mul_le_mul_of_nonneg_left ex (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- the weight of the low paths against the potential -/
theorem low_pot (he : era B C δ ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (k : ℕ) (x : Nd r) :
    P.low κ k x ≤ Real.exp (-(θ * (P.ep * P.t / (16 * r)))) *
      (Real.exp ((θ * (14 * era B C δ * P.h) + 4 * θ ^ 2) * k) * ∑ l, Real.exp (-(θ * P.dv x l))) := by
  have nn : ∀ (k : ℕ) (x : Nd r), 0 ≤ Real.exp (-(θ * (P.ep * P.t / (16 * r)))) *
      (Real.exp ((θ * (14 * era B C δ * P.h) + 4 * θ ^ 2) * k) * ∑ l, Real.exp (-(θ * P.dv x l))) := fun k x => by positivity
  induction k generalizing x with
  | zero =>
    unfold Dat.low
    split
    · rename_i h
      obtain ⟨-, i, hi⟩ := h
      have a1 : Real.exp (θ * (P.ep * P.t / (16 * r))) ≤ Real.exp (-(θ * P.dv x i)) := by
        rw [Real.exp_le_exp, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by unfold Dat.dv; linarith) hθ0
      have a2 := single_le_sum (f := fun l => Real.exp (-(θ * P.dv x l))) (fun l _ => (Real.exp_pos _).le) (mem_univ i)
      have a3 := mul_le_mul_of_nonneg_left (a1.trans a2) (Real.exp_pos (-(θ * (P.ep * P.t / (16 * r))))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at a3
      simpa using a3
    · exact nn 0 x
  | succ k ih =>
    by_cases hx : P.Ok x
    · rw [low_succ' hx]
      set β := θ * (14 * era B C δ * P.h) + 4 * θ ^ 2 with hβ
      set A := Real.exp (-(θ * (P.ep * P.t / (16 * r)))) with hA
      calc _ ≤ ∑ i, P.pr x i * (A * (Real.exp (β * k) * ∑ l, Real.exp (-(θ * P.dv (P.child κ x i) l)))) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (E.pr_nonneg hx i)
        _ = A * (Real.exp (β * k) * ∑ i, P.pr x i * ∑ l, Real.exp (-(θ * P.dv (P.child κ x i) l))) := by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ A * (Real.exp (β * k) * (Real.exp β * ∑ l, Real.exp (-(θ * P.dv x l)))) := by
            gcongr; exact E.pot_low S hx he hκ hκ1 hθ0 hθ
        _ = _ := by
            rw [← mul_assoc (Real.exp (β * k)), ← Real.exp_add]; push_cast; ring_nf
    · unfold Dat.low
      rw [ite_eq_right hx]; exact nn _ x

end Env

set_option maxHeartbeats 1000000 in
/-- **the drift bound**: after `⌊εw⌋` steps no radius is below `x_m - εt/(16r)`, except on paths of tiny weight. The start is
that of `descent`. -/
theorem desc_drift (r : ℕ) (K : ℝ) (hK : 0 < K) : Ev r fun P => ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / 2 →
    ∀ (m : ℕ) (S : Fin r → Finset (Finset ℕ)), |(m : ℝ) - P.w| ≤ K * P.sg * P.w → Tm P.t m S →
    (∀ i, ∀ I ∈ S i, (I.card : ℝ) ≤ P.x m + K * P.sg * P.t) →
    (∀ i, |P.XX ⟨m, P.d, S⟩ i - P.x m| ≤ K * P.sg * P.t) →
    P.low κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (P.w ^ 200)⁻¹ := by
  by_cases hr : 3 ≤ r
  swap
  · exact Ev.of fun P => absurd P.r3 hr
  obtain ⟨C, hC, henv⟩ := env r hr
  obtain ⟨B, hB, hsh⟩ := sh r
  obtain ⟨C₁, hC₁, hdat⟩ := dat_bounds r
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (20000 * r * (B + C) * (K + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : 20000 * (r * (B + C) * δ) * (K + 1) = 1 := by rw [hδ]; field_simp
  have u0 : 0 < r * (B + C) * δ := by positivity
  have hu : 20000 * (r * (B + C) * δ) ≤ 1 := by
    have : 20000 * (r * (B + C) * δ) * 1 ≤ 20000 * (r * (B + C) * δ) * (K + 1) := by gcongr; linarith
    linarith
  have hrC : 0 ≤ r * C * δ := by positivity
  have hrB : 0 ≤ r * B * δ := by positivity
  have hd : 1000 * r * C * δ ≤ 1 := by linarith
  have hKδ : 128 * r * (K * δ) ≤ 1 := by
    have h1 : r * 1 * δ ≤ r * (B + C) * δ := by gcongr; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K + 1 by linarith)
    have : 0 ≤ r * δ := by positivity
    have : 0 ≤ r * (K * δ) := by positivity
    linarith
  have era8 : r * era B C δ = 8 * (r * (B + C) * δ) := by unfold era; ring
  have her : 128 * r * (14 * era B C δ) ≤ 1 := by linarith
  have he0 : 0 ≤ era B C δ := by unfold era; positivity
  have he : era B C δ ≤ 1 := by
    have : 1 * era B C δ ≤ r * era B C δ := by gcongr; linarith
    linarith
  have hδ' : 0 < 1 / (500000 * r ^ 2 * C₁) := by positivity
  refine (((((henv δ δ0 hd).and hsh).and hdat).and (ev_et r hδ')).and (ev_t r r)).imp fun P ⟨⟨⟨⟨E, Sh⟩, hv⟩, hη⟩, hrt⟩ => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlog, -⟩ := hv
  obtain ⟨-, -, s2, s3, s4, -⟩ := hη
  intro κ hκ hκ1 m S _ _ _ hrx
  have N := E.N
  have h0 := N.h0; have w0 := N.w0; have t0 := P.t0; have s0 := N.sg0; have e0 := N.et0; have ep0 := N.ep0
  have d0 := N.d0; have d1 := N.d1; have r0 := P.r0
  have w100 := N.w100
  -- the scales
  have epw : 1 ≤ P.ep * P.w := by
    have a := N.sw
    have b : P.sg ≤ P.ep := N.see.trans (mul_le_of_le_one_left ep0.le (by linarith))
    have c : δ * (P.sg * P.w) ≤ P.sg * P.w := mul_le_of_le_one_left (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_right b w0.le
    linarith
  set k₀ := ⌊P.ep * P.w⌋₊ with hk₀
  have k1 : (k₀ : ℝ) ≤ P.ep * P.w := Nat.floor_le (by positivity)
  have k2 : P.ep * P.w < k₀ + 1 := Nat.lt_floor_add_one _
  have k3 : (1:ℝ) ≤ k₀ := by
    have : 1 ≤ k₀ := Nat.le_floor (by simpa using epw)
    exact_mod_cast this
  have k4 : P.ep * P.w ≤ 2 * k₀ := by linarith
  have wh0 : 0 < P.w * P.h := mul_pos w0 h0
  have tge : 2 * (P.w * P.h) ≤ P.t := by
    have a := N.t2
    rw [le_div_iff₀ r0] at a
    have b : 2 ≤ (1 - δ) * r := by nlinarith only [r3, d1]
    have := mul_le_mul_of_nonneg_left b wh0.le
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = P.ep * P.t / (16 * r) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have hLr : 16 * r * L = P.ep * P.t := by rw [hL]; field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = L / (16 * k₀) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    have a1 : P.ep * P.t ≤ P.ep * P.w := mul_le_mul_of_nonneg_left N.tw ep0.le
    have a2 : 16 * 3 * L ≤ 16 * r * L := by gcongr
    linarith
  have hlow := E.low_pot Sh he hκ hκ1 θ0.le hθ1 k₀ ⟨m, P.d, S⟩
  rw [← hL] at hlow
  -- the start
  have hpot : ∑ l, Real.exp (-(θ * P.dv ⟨m, P.d, S⟩ l)) ≤ r * Real.exp (θ * (K * P.sg * P.t)) := by
    have : (r:ℝ) * Real.exp (θ * (K * P.sg * P.t)) = ∑ _l : Fin r, Real.exp (θ * (K * P.sg * P.t)) := by simp
    rw [this]
    refine sum_le_sum fun l _ => Real.exp_le_exp.2 ?_
    have d := abs_le.mp (hrx l)
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by unfold Dat.dv; linarith) θ0.le
  have hexp : -(θ * L) + (θ * (14 * era B C δ * P.h) + 4 * θ ^ 2) * k₀ + θ * (K * P.sg * P.t) ≤ -(θ * L / 2) := by
    have a1 : 14 * era B C δ * P.h * k₀ ≤ L / 8 := by
      have b1 : P.h * k₀ ≤ P.ep * P.t := by
        have := mul_le_mul_of_nonneg_left k1 h0.le
        have := mul_le_mul_of_nonneg_left tge ep0.le
        have : 0 ≤ P.ep * (P.w * P.h) := by positivity
        linarith
      have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 14 * era B C δ by positivity)
      have b3 := mul_le_mul_of_nonneg_right her L0.le
      rw [← hLr] at b2
      linarith
    have a2 : 4 * θ ^ 2 * k₀ = θ * L / 4 := by rw [hθ]; field_simp; ring
    have a3 : K * P.sg * P.t ≤ L / 8 := by
      have b1 : K * P.sg * P.t ≤ K * (δ * P.ep) * P.t := by gcongr; exact N.see
      have b3 := mul_le_mul_of_nonneg_right hKδ L0.le
      have b4 : K * (δ * P.ep) * P.t = K * δ * (16 * r * L) := by rw [hLr]; ring
      rw [b4] at b1; linarith
    have := mul_le_mul_of_nonneg_left a1 θ0.le
    have := mul_le_mul_of_nonneg_left a3 θ0.le
    linarith
  have hlarge : 201 * Real.log P.w ≤ θ * L / 2 := by
    have lw : 0 ≤ Real.log P.w := Real.log_nonneg (by linarith)
    have e : θ * L / 2 = L ^ 2 / (32 * k₀) := by rw [hθ]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    -- `log w ≤ C₁ σ² w h²`, `σ² ≤ ε · ε`
    have c1 : 500000 * r ^ 2 * C₁ * P.ep ≤ 1 := by
      have := s2.trans s3
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have ep1 : P.ep ≤ 1 := by linarith [s2, N.et1]
    have c2 : P.sg ^ 2 ≤ P.ep * P.ep := by
      rw [← s4]
      have : P.ep ^ 2 ≤ P.ep := by rw [sq]; exact mul_le_of_le_one_left ep0.le ep1
      calc (P.ep ^ 2) ^ 2 ≤ P.ep ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = _ := sq _
    have c3 : 500000 * r ^ 2 * Real.log P.w ≤ P.ep * (P.w * P.h ^ 2) := by
      calc _ ≤ 500000 * r ^ 2 * (C₁ * P.sg ^ 2 * (P.w * P.h ^ 2)) := by gcongr
        _ ≤ 500000 * r ^ 2 * (C₁ * (P.ep * P.ep) * (P.w * P.h ^ 2)) := by gcongr
        _ = (500000 * r ^ 2 * C₁ * P.ep) * (P.ep * (P.w * P.h ^ 2)) := by ring
        _ ≤ 1 * (P.ep * (P.w * P.h ^ 2)) := by gcongr
        _ = _ := one_mul _
    have c4 : (P.ep * (2 * (P.w * P.h))) ^ 2 ≤ (P.ep * P.t) ^ 2 := by gcongr
    have c5 : 201 * Real.log P.w * (32 * k₀) ≤ 201 * Real.log P.w * (32 * (P.ep * P.w)) := by gcongr
    have c6 := mul_le_mul_of_nonneg_right c3 (show 0 ≤ P.ep * P.w by positivity)
    have c7 : 0 ≤ r ^ 2 * Real.log P.w * (P.ep * P.w) := by positivity
    have c8 : 256 * r ^ 2 * (201 * Real.log P.w * (32 * (P.ep * P.w))) ≤ 256 * r ^ 2 * L ^ 2 := by
      have : 256 * r ^ 2 * L ^ 2 = (P.ep * P.t) ^ 2 := by rw [← hLr]; ring
      rw [this]
      linarith
    exact c5.trans (le_of_mul_le_mul_left c8 (by positivity))
  calc P.low κ k₀ ⟨m, P.d, S⟩ ≤ _ := hlow
    _ ≤ Real.exp (-(θ * L)) * (Real.exp ((θ * (14 * era B C δ * P.h) + 4 * θ ^ 2) * k₀) * (r * Real.exp (θ * (K * P.sg * P.t)))) := by
        gcongr
    _ = r * Real.exp (-(θ * L) + (θ * (14 * era B C δ * P.h) + 4 * θ ^ 2) * k₀ + θ * (K * P.sg * P.t)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ P.w * Real.exp (-(201 * Real.log P.w)) := by
        gcongr
        · exact hrt.trans N.tw
        · linarith
    _ = (P.w ^ 200)⁻¹ := by
        rw [Real.exp_neg, ← Real.log_rpow w0, Real.exp_log (by positivity)]
        rw [show (201:ℝ) = ((201:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp

end Corner
