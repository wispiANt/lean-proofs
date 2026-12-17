module

public import Inducibility.Regime
public import Inducibility.ConditionalInsertion
public import Inducibility.Scalar

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Filter Topology

private lemma choose3_lower {t : ℕ} (ht : 10 ≤ t) :
    (t : ℝ)^3 / 10 ≤ (t.choose 3 : ℝ) := by
  have h₁ : (t.choose 2 : ℝ) * 2 = t * ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_succ_right_eq t 1 :
      t.choose 2 * 2 = t * (t - 1))
  have h₂ : (t.choose 3 : ℝ) * 3 = (t.choose 2 : ℝ) * ((t - 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq t 2
  rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h₁
  rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h₂
  have ht' : (10:ℝ) ≤ t := by exact_mod_cast ht
  have h₃ := mul_nonneg (sq_nonneg (t:ℝ)) (sub_nonneg.mpr ht')
  have h₄ := congrArg (fun y : ℝ => y * ((t:ℝ)-2)) h₁
  linarith only [h₂,h₃,h₄,sq_nonneg (t:ℝ),ht']

variable {α : Type} [Fintype α] (M : Model α)

theorem loss_bound {t : ℕ} {Δ : ℝ} (ht : 10 ≤ t) (hd : ∀ v, M.d v ≤ Δ)
    (hs : (t:ℝ)*Δ ≤ 1/10000000) (hp : (t:ℝ)^2 * M.p ≤ 3)
    (hg : Real.exp (-1) - 1/1000 ≤ G t M.p) (hf : F t M.p ≤ Real.exp (-1) + 1/1000) :
    M.S t ≤ F t M.p - (1/100)*(t:ℝ)^3*M.R := by
  have ins : ∀ n < t, 2 ≤ n → M.Insertion n Δ := fun n _ hn => M.insertion n hn hd
  have hsm : (t:ℝ)*Δ ≤ 1/16 := by linarith
  have a := M.reg_insertion_bounds hd hsm ins
  have hr : 0 ≤ M.R := add_nonneg a.hv a.hd
  have hΔ := a.hp.trans a.hΔ
  have hR : (t:ℝ)^3 * M.R ≤ 1/100000 := by
    calc
      _ ≤ (t:ℝ)^3 * (2*Δ*M.p) := mul_le_mul_of_nonneg_left (M.reg_R hd) (by positivity)
      _ = 2 * ((t:ℝ)*Δ) * ((t:ℝ)^2 * M.p) := by ring
      _ ≤ 2 * (1/10000000) * 3 := by
        have := a.hp
        gcongr
      _ ≤ _ := by norm_num
  have he : size (M.H t - baseline t M.p - (t.choose 3 : ℝ) • M.Q (M.H t)) ≤
      (1/100) * ((t:ℝ)^3 * M.R) := by
    refine (M.expansion_of_insertion (by omega) hd hsm hp ins).trans ?_
    rw [show 26480 * (t:ℝ)^4 * Δ * M.R = (26480 * ((t:ℝ)*Δ)) * ((t:ℝ)^3 * M.R) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (by positivity)
  have hc : size (M.H t - baseline t M.p) ≤ 1/1000 := by
    let q := (t.choose 3 : ℝ) • M.Q (M.H t)
    have hq : size q ≤ (t:ℝ)^3 * (5*M.R*1) := by
      unfold q
      rw [rec_smul (by positivity)]
      exact mul_le_mul (rec_choose le_rfl 3)
        ((M.rec_Q a.hv a.hd _).trans (mul_le_mul_of_nonneg_left (a.norm t le_rfl)
          (by positivity))) (rec_pos _) (by positivity)
    have h := rec_add (M.H t - baseline t M.p - q) q
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add he hq).trans (by linarith only [hR]))
  simp only [size, baseline, Prod.fst_sub, Prod.snd_sub] at hc
  have hb : Real.exp (-1) - 2/1000 ≤ (M.H t).1 := by
    linarith only [hc, hg, neg_le_abs ((M.H t).1 - G t M.p), abs_nonneg ((M.H t).2 - F t M.p)]
  have hS : (M.H t).2 ≤ Real.exp (-1) + 2/1000 := by
    linarith only [hc, hf, le_abs_self ((M.H t).2 - F t M.p), abs_nonneg ((M.H t).1 - G t M.p)]
  have hq : (M.Q (M.H t)).2 ≤ -(1/5) * M.R := by
    simp only [Q, Prod.snd_add, Prod.smul_snd, smul_eq_mul, R, mul_add]
    have e : (1:ℝ)/4 ≤ Real.exp (-1) := by
      rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (-1/2)]
    apply add_le_add
    · rw [mul_comm M.V]
      exact mul_le_mul_of_nonneg_right (by linarith only [hb,hS,e]) a.hv
    · rw [mul_comm M.D]
      exact mul_le_mul_of_nonneg_right (by linarith only [hb,hS,e]) a.hd
  have hqe := mul_le_mul_of_nonneg_left hq (show 0 ≤ (t.choose 3 : ℝ) by positivity)
  have hk := mul_le_mul_of_nonneg_right (choose3_lower ht) hr
  have h : (M.H t).2 - F t M.p - (t.choose 3 : ℝ) * (M.Q (M.H t)).2 ≤
      (1/100) * ((t:ℝ)^3 * M.R) :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
  unfold S
  linarith only [h,hqe,hk]

theorem eventual_loss {ι : Type*} {l : Filter ι} {t : ι → ℕ} {β : ι → Type}
    [∀ i, Fintype (β i)] (N : ∀ i, Model (β i)) {Δ : ι → ℝ}
    (ht : Tendsto t l atTop) (hp : Tendsto (fun i => (t i : ℝ)^2 * (N i).p) l (𝓝 2))
    (hd : ∀ᶠ i in l, ∀ v, (N i).d v ≤ Δ i)
    (hs : Tendsto (fun i => (t i : ℝ) * Δ i) l (𝓝 0)) :
    ∀ᶠ i in l, (N i).S (t i) ≤ F (t i) (N i).p - (1/100)*(t i:ℝ)^3*(N i).R := by
  have hg := Scalar.G_limit (p := fun i => (N i).p) ht hp
  have hf := Scalar.F_limit (p := fun i => (N i).p) ht hp
  filter_upwards [ht.eventually (eventually_ge_atTop 10), hd,
    hp.eventually_lt_const (show (2:ℝ) < 3 by norm_num),
    hs.eventually_lt_const (show (0:ℝ) < 1/10000000 by norm_num),
    hg.eventually_const_lt (show Real.exp (-1) - 1/1000 < Real.exp (-1) by linarith),
    hf.eventually_lt_const (show Real.exp (-1) < Real.exp (-1) + 1/1000 by linarith)]
      with i hi di pi si gi fi
  exact (N i).loss_bound hi di si.le pi.le gi.le fi.le

end Inducibility.Model
