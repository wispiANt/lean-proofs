module

public import FixedProof.Locate.Block
public import FixedProof.LastTools.Atoms2

@[expose] public section

/-! Local information for the hypergeometric atom at the cut (Lemma 50). -/

open Finset LastTools
open scoped BigOperators

namespace Locate

private lemma cdf_band {n d m i j : ℕ} (hm : m ≤ n) (hi : i ≤ j) (hj : j ≤ d) :
    E d (fun X : Finset (Fin n) => if ((X ∩ Last.inside n m).card : ℝ) ≤ j then 1 else 0) -
        E d (fun X : Finset (Fin n) => if ((X ∩ Last.inside n m).card : ℝ) ≤ i then 1 else 0) =
      ∑ k ∈ Ioc i j, hyp n m d k := by
  rw [← E_sub]
  have eq : ∀ k : ℕ, ((if (k : ℝ) ≤ j then 1 else 0) - (if (k : ℝ) ≤ i then 1 else 0) : ℝ) =
      if k ∈ Ioc i j then 1 else 0 := by
    intro k
    simp only [Nat.cast_le, mem_Ioc]
    by_cases a : k ≤ i
    · simp [a, a.trans hi, not_lt.2 a]
    · simp [a, lt_of_not_ge a]
  simp only [eq]
  unfold E
  rw [smean_card_inter (subset_univ (Last.inside n m)) d (fun k => if k ∈ Ioc i j then (1 : ℝ) else 0)]
  simp only [card_univ, Fintype.card_fin, LastClose.card_inside hm, mul_ite, mul_one, mul_zero,
    ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  exact Nat.lt_succ_of_le ((mem_Ioc.1 h).2.trans hj)

lemma atom_sdev {n d m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    hsd n m d = √((m : ℝ) * (1 - m / n)) * √(vf n d) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hL : 0 ≤ (m : ℝ) * (1 - m / n) :=
    mul_nonneg (by positivity) (sub_nonneg.2 ((div_le_one hn').2 hm'))
  rw [← Real.sqrt_mul hL]
  unfold hsd vf
  congr 1
  field_simp

private lemma atom_near_mode {n d m k₀ k : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (hd : 0 < d) (hdn : d < n) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (hσ : 6 ≤ hsd n m d) (σa : 1 ≤ a * hsd n m d)
    (hk₀d : k₀ ≤ d) (hk₀p : 0 < hyp n m d k₀) (hk₀ : ∀ j, hyp n m d j ≤ hyp n m d k₀)
    (hk₀m : |(k₀ : ℝ) - d * m / n| ≤ 1) (hkk : |(k : ℝ) - k₀| ≤ a * hsd n m d) :
    Real.exp (-(4 * a ^ 2)) * hyp n m d k₀ ≤ hyp n m d k := by
  let σ := hsd n m d
  have σ0 : 0 < σ := by linarith
  have hv : a * σ ≤ 2 * σ :=
    mul_le_mul_of_nonneg_right (a1.trans (by norm_num)) σ0.le
  have lower (l : ℕ) (hl : (l : ℝ) ≤ a * σ) :
      Real.exp (-(4 * a ^ 2)) ≤ Real.exp (-(2 * l * (l + 1) / σ ^ 2)) := by
    apply Real.exp_le_exp.2
    apply neg_le_neg
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul hl (show (l : ℝ) + 1 ≤ 2 * (a * σ) by linarith)
      (by positivity) (by positivity)
    nlinarith
  rcases le_total k₀ k with h | h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    have hl : (l : ℝ) ≤ a * σ := by
      simpa only [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l)] using hkk
    exact (mul_le_mul_of_nonneg_right (lower l hl) hk₀p.le).trans
      (hyp_right hn hm hd (by omega) (A := 1) le_rfl (by norm_num; exact hσ)
        hk₀p hk₀ hk₀m (by norm_num; exact hl.trans hv))
  · obtain ⟨l, hkl⟩ := Nat.exists_eq_add_of_le h
    have hl : (l : ℝ) ≤ a * σ := by
      rw [hkl, Nat.cast_add, show (k : ℝ) - (k + l) = -(l : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l)] at hkk
      exact hkk
    have Href := hsd_reflect (s := d) (by omega : 0 < n) hm
    have Hpos : 0 < hyp n (n - m) d (d - k₀) := by rwa [hyp_reflect hm hk₀d]
    have Hmax (j : ℕ) : hyp n (n - m) d j ≤ hyp n (n - m) d (d - k₀) := by
      rw [hyp_reflect hm hk₀d]
      rcases le_or_gt j d with hj | hj
      · have eq := hyp_reflect (s := d) (k := d - j) hm (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hj] at eq
        rw [eq]; exact hk₀ _
      · rw [hyp_eq_zero hj]; exact hk₀p.le
    have Hmean : |((d - k₀ : ℕ) : ℝ) - d * ((n - m : ℕ) : ℝ) / n| ≤ 1 := by
      rw [Nat.cast_sub hk₀d, Nat.cast_sub hm, show (d : ℝ) - k₀ - d * (n - m) / n =
        -((k₀ : ℝ) - d * m / n) by have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                                   field_simp
                                   <;> ring, abs_neg]
      exact hk₀m
    have H := hyp_right hn (Nat.sub_le n m) hd (by omega) (A := 1) le_rfl
      (by rw [Href]; norm_num; exact hσ) Hpos Hmax Hmean (l := l)
      (by rw [Href]; norm_num; exact hl.trans hv)
    rw [Href, hyp_reflect hm hk₀d, show d - k₀ + l = d - k by omega, hyp_reflect hm (h.trans hk₀d)] at H
    exact (mul_le_mul_of_nonneg_right (lower l hl) hk₀p.le).trans H

set_option maxHeartbeats 2000000 in
/-- Local central limit estimate, obtained from the CDF on a short one-sided band. -/
theorem atom_local {n d m k : ℕ} (hd : 0 < d) (hdn : d < n) (hm : 0 < m) (hmn : m < n)
    {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 4) {σ : ℝ} (hσ : σ = hsd n m d)
    (hlarge : 2 ≤ η * σ) (hcenter : |(k : ℝ) - d * m / n| ≤ η * σ) :
    |σ * hyp n m d k - phi 0| ≤ 20 * η ^ 2 + 80 / (η * σ) +
      16 * η ^ 2 * Real.exp 3 := by
  have hn : 2 ≤ n := by omega
  have σ0 : 0 < σ := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos η0.le h]
  have σ8 : 8 ≤ σ := by nlinarith [mul_le_mul_of_nonneg_right η1 σ0.le]
  have σ6 : 6 ≤ hsd n m d := by linarith
  obtain ⟨k₀, hk₀d, hk₀p, hk₀, hk₀m⟩ := hyp_mode (by omega : 0 < n) hmn.le hdn.le
  let l := ⌊η * σ⌋₊
  have hl : (l : ℝ) ≤ η * σ := Nat.floor_le (by positivity)
  have hl' : η * σ ≤ (l : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hl2 : η * σ / 2 ≤ (l : ℝ) := by linarith
  have hld : k₀ + l ≤ d := by
    have hw := hyp_window hn hmn.le hd (by omega) (A := 1) le_rfl
      (by norm_num; exact σ6) (k := ((k₀ + l : ℕ) : ℝ)) (by
        rw [Nat.cast_add, ← hσ]
        have h1 := (abs_le.1 hk₀m).1
        have h2 := (abs_le.1 hk₀m).2
        rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_right η1 σ0.le])
    exact_mod_cast (show ((k₀ + l : ℕ) : ℝ) ≤ d by linarith [hw.2.1])
  let U := ∑ i ∈ Ioc k₀ (k₀ + l), hyp n m d i
  let W := hyp n m d k₀
  have W0 : 0 ≤ W := hk₀p.le
  have Wb : σ * W ≤ Real.exp 3 := by
    have b := hyp_le hn hmn.le hd (by omega) σ6 k₀
    rw [← hσ, le_div_iff₀ σ0] at b
    simpa [W, mul_comm] using b
  have hnear (i : ℕ) (hi : |(i : ℝ) - k₀| ≤ (2 * η) * σ) :
      (1 - 16 * η ^ 2) * W ≤ hyp n m d i := by
    have H := atom_near_mode hn hmn.le hd hdn (a := 2 * η) (by positivity) (by linarith)
      σ6 (by rw [← hσ]; nlinarith) hk₀d hk₀p hk₀ hk₀m (by rwa [← hσ])
    have e : -(4 * (2 * η) ^ 2) = -(16 * η ^ 2) := by ring
    rw [e] at H
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(16 * η ^ 2))]) W0).trans H
  have hknear : |(k : ℝ) - k₀| ≤ (2 * η) * σ := by
    have h := abs_sub_le ((k : ℝ) - d * m / n) 0 ((k₀ : ℝ) - d * m / n)
    rw [sub_zero, zero_sub, abs_neg, sub_sub_sub_cancel_right] at h
    linarith
  have bandU : U ≤ (l : ℝ) * W := by
    unfold U
    calc _ ≤ ∑ _ ∈ Ioc k₀ (k₀ + l), W := sum_le_sum fun i _ => hk₀ i
      _ = _ := by simp [Nat.card_Ioc, W]
  have bandL : (l : ℝ) * ((1 - 16 * η ^ 2) * W) ≤ U := by
    unfold U
    calc _ = ∑ _ ∈ Ioc k₀ (k₀ + l), (1 - 16 * η ^ 2) * W := by simp [Nat.card_Ioc]
      _ ≤ _ := sum_le_sum fun i hi => by
        have hh := mem_Ioc.1 hi
        have h₁ : (k₀ : ℝ) ≤ i := by exact_mod_cast hh.1.le
        have h₂ : (i : ℝ) ≤ ((k₀ + l : ℕ) : ℝ) := by exact_mod_cast hh.2
        push_cast at h₂
        exact hnear i (by rw [abs_of_nonneg (sub_nonneg.2 h₁)]; nlinarith)
  have n0 : 0 < n := by omega
  have σeq : σ = √((m : ℝ) * (1 - m / n)) * √(vf n d) := hσ.trans (atom_sdev hn hmn.le)
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have L0 : 0 < √((m : ℝ) * (1 - m / n)) :=
    Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hm) (sub_pos.2 ((div_lt_one nR).2 hmn')))
  have p0 : 0 < √((d : ℝ) / n * (1 - d / n)) :=
    Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.2 ((div_lt_one nR).2 (by exact_mod_cast hdn))))
  have vfB : √(vf n d) ≤ 2 * √((d : ℝ) / n * (1 - d / n)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (vf_pos hd hdn).le, Real.sq_sqrt (Real.sqrt_pos.1 p0).le]
    unfold vf
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have dh : (d : ℝ) ≤ n := by exact_mod_cast hdn.le
    have : (n : ℝ) - 1 > 0 := by linarith
    field_simp
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ d by positivity)
      (mul_nonneg (show (0 : ℝ) ≤ n - d by linarith) (show (0 : ℝ) ≤ 3 * n - 4 by linarith))]
  have errB : 10 / √((m : ℝ) * (1 - m / n)) / √((d : ℝ) / n * (1 - d / n)) ≤ 20 / σ := by
    rw [div_div, div_le_div_iff₀ (mul_pos L0 p0) σ0, σeq]
    nlinarith [mul_le_mul_of_nonneg_left vfB L0.le]
  let u := (((k₀ + l : ℕ) : ℝ) - (d : ℝ) * m / n) / σ
  let v := ((k₀ : ℝ) - (d : ℝ) * m / n) / σ
  have C₁ := (prefix_cdf hd hdn hm hmn ((k₀ + l : ℕ) : ℝ)).trans errB
  have C₀ := (prefix_cdf hd hdn hm hmn (k₀ : ℝ)).trans errB
  rw [← σeq] at C₁ C₀
  have hC : |U - (Phi u - Phi v)| ≤ 40 / σ := by
    unfold U
    rw [← cdf_band hmn.le (by omega : k₀ ≤ k₀ + l) hld]
    dsimp [u, v] at *
    rcases abs_le.1 C₁ with ⟨a, b⟩
    rcases abs_le.1 C₀ with ⟨c, e⟩
    rw [show (40 : ℝ) / σ = 20 / σ + 20 / σ by ring, abs_le]
    constructor <;> linarith
  have hv : |v| ≤ η := by
    dsimp [v]
    rw [abs_div, abs_of_pos σ0, div_le_iff₀ σ0]
    exact hk₀m.trans (by linarith)
  have hu : |u| ≤ 2 * η := by
    dsimp [u]
    rw [abs_div, abs_of_pos σ0, div_le_iff₀ σ0, Nat.cast_add, abs_le]
    rcases abs_le.1 hk₀m with ⟨a, b⟩
    constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hspan : u - v = l / σ := by dsimp [u, v]; push_cast; ring
  have hN : |Phi u - Phi v - phi 0 * (l / σ)| ≤ 9 * η ^ 3 := by
    have hu' := (Phi_taylor u).trans (pow_le_pow_left₀ (abs_nonneg _) hu 3)
    have hv' := (Phi_taylor v).trans (pow_le_pow_left₀ (abs_nonneg _) hv 3)
    rcases abs_le.1 hu' with ⟨a, b⟩
    rcases abs_le.1 hv' with ⟨c, e⟩
    rw [← hspan, abs_le]
    constructor <;> linarith [show phi 0 * (u - v) = phi 0 * u - phi 0 * v by ring]
  have hmass : |U - phi 0 * (l / σ)| ≤ 9 * η ^ 3 + 40 / σ := by
    calc _ ≤ |U - (Phi u - Phi v)| + |Phi u - Phi v - phi 0 * (l / σ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have l0 : (0 : ℝ) < l := by linarith
  let M := σ / l * U
  have hM : |M - phi 0| ≤ 20 * η ^ 2 + 80 / (η * σ) := by
    have equ : M - phi 0 = (σ / l) * (U - phi 0 * (l / σ)) := by dsimp [M]; field_simp
    rw [equ, abs_mul, abs_of_pos (div_pos σ0 l0)]
    have H : σ / l ≤ 2 / η := by
      rw [div_le_div_iff₀ l0 η0]; linarith
    calc _ ≤ (2 / η) * (9 * η ^ 3 + 40 / σ) :=
      mul_le_mul H hmass (abs_nonneg _) (by positivity)
      _ ≤ _ := by field_simp; nlinarith
  have hML : (1 - 16 * η ^ 2) * (σ * W) ≤ M := by
    have H := mul_le_mul_of_nonneg_left bandL (div_nonneg σ0.le l0.le)
    have e : (σ / l) * ((l : ℝ) * ((1 - 16 * η ^ 2) * W)) = (1 - 16 * η ^ 2) * (σ * W) := by
      field_simp
      <;> ring
    rwa [e] at H
  have hMU : M ≤ σ * W := by
    have H := mul_le_mul_of_nonneg_left bandU (div_nonneg σ0.le l0.le)
    have e : (σ / l) * ((l : ℝ) * W) = σ * W := by field_simp
    rwa [e] at H
  have hK := mul_le_mul_of_nonneg_left (hnear k hknear) σ0.le
  have hK' := mul_le_mul_of_nonneg_left (hk₀ k) σ0.le
  have herr := mul_le_mul_of_nonneg_left Wb (show 0 ≤ 16 * η ^ 2 by positivity)
  rw [abs_le] at hM ⊢
  rcases hM with ⟨hM₁, hM₂⟩
  constructor <;> nlinarith

end Locate
