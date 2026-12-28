module

public import FixedProof.Corner.MainStep

@[expose] public section

set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- one step of an exponential potential (Hoeffding's lemma in the form `e^x ≤ 1 + x + x²`) -/
theorem exp_avg {ι : Type*} (s : Finset ι) (π u : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ π i) (h1 : ∑ i ∈ s, π i = 1)
    {θ μ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hu : ∀ i ∈ s, |u i| ≤ 2) (hμ : ∑ i ∈ s, π i * u i ≤ μ) :
    ∑ i ∈ s, π i * Real.exp (θ * u i) ≤ Real.exp (θ * μ + 4 * θ ^ 2) := by
  have key : ∀ i ∈ s, π i * Real.exp (θ * u i) ≤ π i * (1 + θ * u i + 4 * θ ^ 2) := fun i hi => by
    have a := hu i hi
    have a0 := abs_nonneg (u i)
    have hx : |θ * u i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hθ0]
      calc θ * |u i| ≤ 1 / 2 * 2 := mul_le_mul hθ a a0 (by norm_num)
        _ = 1 := by norm_num
    have := Real.abs_exp_sub_one_sub_id_le hx
    have h2 : (θ * u i) ^ 2 ≤ 4 * θ ^ 2 := by
      rw [mul_pow]
      have : u i ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg θ]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 this).2]) (h0 i hi)
  refine (sum_le_sum key).trans ?_
  have e : ∑ i ∈ s, π i * (1 + θ * u i + 4 * θ ^ 2) = (∑ i ∈ s, π i) * (1 + 4 * θ ^ 2) + θ * ∑ i ∈ s, π i * u i := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, h1]
  have := Real.add_one_le_exp (θ * μ + 4 * θ ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left hμ hθ0]

namespace Dat
variable (P : Dat r)

/-- deviation of the radius of row `l` from `x_m` -/
noncomputable def dv (x : Nd r) (l : Fin r) : ℝ := P.XX x l - P.x x.m
/-- the size ceiling of row `l` above `x_m`, cut at `-1` -/
noncomputable def cap (x : Nd r) (l : Fin r) : ℝ := max ((((x.S l).sup Finset.card : ℕ) : ℝ) - P.x x.m) (-1)
/-- the potential of a node -/
noncomputable def pot (θ : ℝ) (x : Nd r) : ℝ :=
  ∑ l, (Real.exp (θ * P.dv x l) + Real.exp (-(θ * P.dv x l)) + Real.exp (θ * P.cap x l))

theorem pot_nonneg (θ : ℝ) (x : Nd r) : 0 ≤ P.pot θ x := sum_nonneg fun _ _ => by positivity

end Dat

theorem sup_plus (s : ℕ) (T : Finset (Finset ℕ)) : (plus s T).sup Finset.card ≤ T.sup Finset.card - 1 := by
  refine Finset.sup_le fun J hJ => ?_
  simp only [plus, mem_filter, mem_powerset] at hJ
  have hs : s ∉ J := fun h => by have := hJ.1 h; simp at this
  have := Finset.le_sup (f := Finset.card) hJ.2
  rw [card_insert_of_notMem hs] at this
  omega

theorem sup_minus (s : ℕ) (T : Finset (Finset ℕ)) : (minus s T).sup Finset.card ≤ T.sup Finset.card := by
  refine Finset.sup_le fun J hJ => ?_
  simp only [minus, mem_filter, mem_powerset] at hJ
  exact Finset.le_sup (f := Finset.card) hJ.2

namespace Env
variable {δ C κ : ℝ} {P : Dat r} (E : Env δ C P)
include E
variable {x : Nd r} (hx : P.Ok x)
include hx

theorem chi_h : C * P.chi ≤ P.h / 3000 := by
  have h1 := E.N.chi_le 1 (by norm_num)
  rw [pow_one, ← one_div] at h1
  have h2 := E.N.inv_w'
  have h3 := E.Cd
  have h4 : C * P.chi ≤ C * (δ * P.h) := mul_le_mul_of_nonneg_left (h1.trans h2) E.C0.le
  have h0 := E.N.h0
  nlinarith

theorem dv_child (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (i l : Fin r) :
    |P.dv (P.child κ x i) l - P.dv x l - P.ll x l * (1 / r - if l = i then 1 else 0)| ≤ 3 * C * P.h := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hs1 : x.m - 1 = s := by omega
  have a1 := (E.child_X hx hκ hκ1 i l).1
  have a2 := E.X_z hx l
  have a3 := E.K.H1 (E.win_pred hx) (E.rk_z hx l)
  have he := E.abs_e hx l
  have hc := E.chi_h hx
  have h0 := E.N.h0
  have C0 := E.C0
  have ce := E.Ce'
  obtain ⟨p0, -⟩ := E.pp_mem hx
  have p2 := E.pp2 hx
  have hxm : P.x x.m = P.x (P.child κ x i).m + 1 / r := by
    change P.x x.m = P.x (x.m - 1) + 1 / r; rw [hs1, hs, P.x_succ]
  have hmin : min (P.ll x l) |1 - P.ll x l| ≤ 1 := (min_le_right _ _).trans he
  have b1 : C * (κ * P.h * P.pp x) * |1 - P.ll x l| ≤ C * P.h := by
    have k1 : κ * P.pp x ≤ 1 := by nlinarith
    have : κ * P.h * P.pp x ≤ P.h := by nlinarith
    calc _ ≤ C * P.h * 1 := by gcongr
      _ = _ := mul_one _
  have b2 : C * P.h * min (P.ll x l) |1 - P.ll x l| ≤ C * P.h := by
    calc _ ≤ C * P.h * 1 := by gcongr
      _ = _ := mul_one _
  have b3 : |(1 - P.ll x l) * (P.H (x.m - 1) x.D (P.zz x l) - 1 / r)| ≤ C * P.et * P.h := by
    rw [abs_mul]
    calc _ ≤ 1 * (C * P.et * P.h) := mul_le_mul he a3 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have b4 : C * P.et * P.h ≤ P.h / 3000 := by nlinarith
  unfold Dat.dv
  rw [hxm]
  have key : ∀ Y : ℝ, P.XX (P.child κ x i) l - P.x (P.child κ x i).m - (P.XX x l - (P.x (P.child κ x i).m + 1 / r)) -
      P.ll x l * (1 / r - if l = i then 1 else 0) = (P.XX (P.child κ x i) l - Y) -
      (P.XX x l - P.zz x l - (1 - P.ll x l) * P.H (x.m - 1) x.D (P.zz x l)) - (1 - P.ll x l) * (P.H (x.m - 1) x.D (P.zz x l) - 1 / r)
      + (Y - (P.zz x l - if l = i then P.ll x l else 0)) := fun Y => by split_ifs <;> ring
  have a1' : |P.XX (P.child κ x i) l - (if l = i then P.zz x l - P.ll x l else P.zz x l)| ≤ C * P.h + C * P.chi :=
    a1.trans (by linarith)
  rw [key (if l = i then P.zz x l - P.ll x l else P.zz x l)]
  have e0 : (if l = i then P.zz x l - P.ll x l else P.zz x l) - (P.zz x l - if l = i then P.ll x l else 0) = 0 := by
    split_ifs <;> ring
  rw [e0, add_zero]
  obtain ⟨c1, c2⟩ := abs_le.mp a2; obtain ⟨c3, c4⟩ := abs_le.mp b3; obtain ⟨c5, c6⟩ := abs_le.mp a1'
  have C1 := E.K.C1
  have : P.h ≤ C * P.h := by nlinarith
  rw [abs_le]; constructor <;> linarith

theorem cap_child (i l : Fin r) :
    P.cap (P.child κ x i) l ≤ max (P.cap x l + (1 / r - if l = i then 1 else 0)) (-1) := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hs1 : x.m - 1 = s := by omega
  have hx10 := (E.x_le (E.win_pred hx)).2.1
  have ett := E.ett
  rw [hs1] at hx10
  have hxm : P.x (P.child κ x i).m = P.x x.m - 1 / r := by
    change P.x (x.m - 1) = _; rw [hs1, hs, P.x_succ]; ring
  have hS : (P.child κ x i).S l = if l = i then plus s (x.S l) else minus s (x.S l) := by
    change (if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = _
    rw [hs1]
  unfold Dat.cap
  have hcap : (((x.S l).sup Finset.card : ℕ) : ℝ) - P.x x.m ≤ max ((((x.S l).sup Finset.card : ℕ) : ℝ) - P.x x.m) (-1) :=
    le_max_left _ _
  rw [hS, hxm]
  have hxs : P.x x.m - 1 / r = P.x s := by rw [hs, P.x_succ]; ring
  by_cases hli : l = i
  · rw [if_pos hli, if_pos hli]
    have h1 := sup_plus s (x.S l)
    refine max_le ?_ (le_max_right _ _)
    by_cases h2 : 1 ≤ (x.S l).sup Finset.card
    · have h3 : ((((plus s (x.S l)).sup Finset.card) : ℕ) : ℝ) ≤ (((x.S l).sup Finset.card : ℕ) : ℝ) - 1 := by
        have : (plus s (x.S l)).sup Finset.card + 1 ≤ (x.S l).sup Finset.card := by omega
        have : ((((plus s (x.S l)).sup Finset.card) : ℕ) : ℝ) + 1 ≤ (((x.S l).sup Finset.card : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact le_max_of_le_left (by linarith)
    · have h3 : (plus s (x.S l)).sup Finset.card = 0 := by omega
      rw [h3, Nat.cast_zero]
      exact le_max_of_le_right (by linarith)
  · rw [if_neg hli, if_neg hli]
    have h1 : ((((minus s (x.S l)).sup Finset.card) : ℕ) : ℝ) ≤ (((x.S l).sup Finset.card : ℕ) : ℝ) := by
      exact_mod_cast sup_minus s (x.S l)
    refine max_le ?_ (le_max_right _ _)
    exact le_max_of_le_left (by linarith)

/-- **one step of the potential** -/
theorem pot_step (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    ∑ i, P.pr x i * P.pot θ (P.child κ x i) ≤ Real.exp (θ * (4 * C * P.h) + 4 * θ ^ 2) * P.pot θ x + r := by
  have hpr0 := E.pr_nonneg hx
  have hpr1 := pr_sum P x
  have h0 := E.N.h0
  have C1 := E.K.C1
  set β := θ * (4 * C * P.h) + 4 * θ ^ 2 with hβ
  -- the two radius terms
  have rad1 : ∀ l : Fin r, ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
      ∑ i, P.pr x i * Real.exp (sg * (θ * P.dv (P.child κ x i) l)) ≤ Real.exp β * Real.exp (sg * (θ * P.dv x l)) := by
    intro l sg hsg
    have hsg1 : |sg| = 1 := by rcases hsg with h | h <;> simp [h]
    set u : Fin r → ℝ := fun i => sg * (P.ll x l * (1 / r - if l = i then 1 else 0)) with hu
    have hl := E.ll_mem hx l
    have cc := E.Cchi'
    have hq := P.r_inv
    have hub : ∀ i ∈ (univ : Finset (Fin r)), |u i| ≤ 2 := fun i _ => by
      simp only [hu, abs_mul, hsg1, one_mul]
      have : |1 / (r:ℝ) - if l = i then 1 else 0| ≤ 1 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      rw [abs_of_nonneg hl.1]
      calc _ ≤ 2 * 1 := mul_le_mul (by linarith) this (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hmean : ∑ i, P.pr x i * u i ≤ P.h / 5 := by
      have e : ∑ i, P.pr x i * u i = sg * P.ll x l * (1 / r - P.pr x l) := by
        simp only [hu]
        have : ∀ i, P.pr x i * (sg * (P.ll x l * (1 / r - if l = i then 1 else 0))) =
            sg * P.ll x l * (1 / r * P.pr x i - if l = i then P.pr x i else 0) := fun i => by split_ifs <;> ring
        simp only [this, ← mul_sum, sum_sub_distrib, ← mul_sum, hpr1, Finset.sum_ite_eq, mem_univ, if_true]
        ring
      rw [e]
      have a := E.pr_near hx l
      have : |sg * P.ll x l * (1 / r - P.pr x l)| ≤ 2 * (P.h / 10) := by
        rw [abs_mul, abs_mul, hsg1, one_mul, abs_of_nonneg hl.1, abs_sub_comm]
        exact mul_le_mul (by linarith) a (abs_nonneg _) (by norm_num)
      linarith [(abs_le.1 this).2]
    have ex := exp_avg univ (P.pr x) u (fun i _ => hpr0 i) hpr1 hθ0 hθ hub hmean
    have step : ∀ i, Real.exp (sg * (θ * P.dv (P.child κ x i) l)) ≤
        Real.exp (sg * (θ * P.dv x l)) * Real.exp (θ * (3 * C * P.h)) * Real.exp (θ * u i) := fun i => by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have d := E.dv_child hx hκ hκ1 i l
      have d2 : sg * (P.dv (P.child κ x i) l - P.dv x l - P.ll x l * (1 / r - if l = i then 1 else 0)) ≤ 3 * C * P.h := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hsg1, one_mul]; exact d
      have : θ * (sg * (P.dv (P.child κ x i) l - P.dv x l - P.ll x l * (1 / r - if l = i then 1 else 0))) ≤ θ * (3 * C * P.h) :=
        mul_le_mul_of_nonneg_left d2 hθ0
      simp only [hu]
      nlinarith
    calc ∑ i, P.pr x i * Real.exp (sg * (θ * P.dv (P.child κ x i) l))
        ≤ ∑ i, P.pr x i * (Real.exp (sg * (θ * P.dv x l)) * Real.exp (θ * (3 * C * P.h)) * Real.exp (θ * u i)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hpr0 i)
      _ = Real.exp (sg * (θ * P.dv x l)) * Real.exp (θ * (3 * C * P.h)) * ∑ i, P.pr x i * Real.exp (θ * u i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ Real.exp (sg * (θ * P.dv x l)) * Real.exp (θ * (3 * C * P.h)) * Real.exp (θ * (P.h / 5) + 4 * θ ^ 2) := by
          gcongr
      _ = Real.exp (sg * (θ * P.dv x l)) * Real.exp (θ * (3 * C * P.h) + (θ * (P.h / 5) + 4 * θ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp (sg * (θ * P.dv x l)) * Real.exp β := by
          gcongr
          rw [hβ]
          have : θ * (3 * C * P.h + P.h / 5) ≤ θ * (4 * C * P.h) := mul_le_mul_of_nonneg_left (by nlinarith) hθ0
          linarith
      _ = _ := mul_comm _ _
  -- the size term
  have cap1 : ∀ l : Fin r, ∑ i, P.pr x i * Real.exp (θ * P.cap (P.child κ x i) l) ≤ Real.exp β * Real.exp (θ * P.cap x l) + 1 := by
    intro l
    set u : Fin r → ℝ := fun i => 1 / r - if l = i then 1 else 0 with hu
    have hq := P.r_inv
    have hub : ∀ i ∈ (univ : Finset (Fin r)), |u i| ≤ 2 := fun i _ => by
      simp only [hu]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hmean : ∑ i, P.pr x i * u i ≤ P.h / 10 := by
      have e : ∑ i, P.pr x i * u i = 1 / r - P.pr x l := by
        simp only [hu]
        have : ∀ i, P.pr x i * (1 / (r:ℝ) - if l = i then 1 else 0) = 1 / r * P.pr x i - if l = i then P.pr x i else 0 :=
          fun i => by split_ifs <;> ring
        simp only [this, sum_sub_distrib, ← mul_sum, hpr1, Finset.sum_ite_eq, mem_univ, if_true]
        ring
      rw [e]
      have a := E.pr_near hx l
      rw [abs_sub_comm] at a
      linarith [(abs_le.1 a).2]
    have ex := exp_avg univ (P.pr x) u (fun i _ => hpr0 i) hpr1 hθ0 hθ hub hmean
    have step : ∀ i, Real.exp (θ * P.cap (P.child κ x i) l) ≤ Real.exp (θ * P.cap x l) * Real.exp (θ * u i) + 1 := fun i => by
      have c := E.cap_child hx (κ := κ) i l
      rw [← Real.exp_add]
      rcases le_total (P.cap x l + u i) (-1) with h | h
      · rw [max_eq_right h] at c
        have : Real.exp (θ * P.cap (P.child κ x i) l) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        linarith [Real.exp_pos (θ * P.cap x l + θ * u i)]
      · rw [max_eq_left h] at c
        have : Real.exp (θ * P.cap (P.child κ x i) l) ≤ Real.exp (θ * P.cap x l + θ * u i) := by
          rw [Real.exp_le_exp]; nlinarith
        linarith
    calc ∑ i, P.pr x i * Real.exp (θ * P.cap (P.child κ x i) l)
        ≤ ∑ i, P.pr x i * (Real.exp (θ * P.cap x l) * Real.exp (θ * u i) + 1) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hpr0 i)
      _ = Real.exp (θ * P.cap x l) * ∑ i, P.pr x i * Real.exp (θ * u i) + 1 := by
          simp only [mul_add, sum_add_distrib, mul_one, hpr1, mul_sum]
          congr 1; exact sum_congr rfl fun i _ => by ring
      _ ≤ Real.exp (θ * P.cap x l) * Real.exp (θ * (P.h / 10) + 4 * θ ^ 2) + 1 := by gcongr
      _ ≤ Real.exp (θ * P.cap x l) * Real.exp β + 1 := by
          gcongr
          rw [hβ]
          have : θ * (P.h / 10) ≤ θ * (4 * C * P.h) := mul_le_mul_of_nonneg_left (by nlinarith) hθ0
          linarith
      _ = _ := by ring
  -- sum up
  unfold Dat.pot
  have e : ∑ i, P.pr x i * ∑ l, (Real.exp (θ * P.dv (P.child κ x i) l) + Real.exp (-(θ * P.dv (P.child κ x i) l)) +
      Real.exp (θ * P.cap (P.child κ x i) l)) = ∑ l, (∑ i, P.pr x i * Real.exp (1 * (θ * P.dv (P.child κ x i) l)) +
      ∑ i, P.pr x i * Real.exp (-1 * (θ * P.dv (P.child κ x i) l)) + ∑ i, P.pr x i * Real.exp (θ * P.cap (P.child κ x i) l)) := by
    simp only [mul_sum, one_mul, neg_one_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  have e2 : (r:ℝ) = ∑ _l : Fin r, (1:ℝ) := by simp
  rw [e2, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have a1 := rad1 l 1 (Or.inl rfl)
  have a2 := rad1 l (-1) (Or.inr rfl)
  have a3 := cap1 l
  simp only [one_mul, neg_one_mul] at a1 a2 ⊢
  linarith

end Env
end Corner
