module

public import FixedProof.Locate.Atom
public import FixedProof.Locate.Asymptotic
public import FixedProof.Locate.Block2

@[expose] public section

/-! The atom at offset zero in Lemma 50. -/

open Finset LastTools LastClose

namespace Locate

lemma weight_eq_hyp (n d m k : ℕ) : Last.weight n d m k = hyp n m d k := by
  unfold Last.weight hyp
  split_ifs <;> push_cast <;> rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
/-- **Lemma 50**, second part. The normalization is `√(m(1-m/n)) σ₀/φ(0)`. -/
theorem block_atom {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ ε > 0, ∃ T δ : ℝ, 0 < δ ∧ ∀ (x : Last.Data r) (K : ℕ),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      |(x.m K : ℝ) / x.w - 1| ≤ δ → x.h * x.P K ≤ δ →
      |Last.weight x.n x.d (x.m K) K *
        (√((x.m K : ℝ) * (1 - (x.m K : ℝ) / x.n)) * sig x / phi 0) - 1| ≤ ε := by
  intro ε hε
  have φ0 := phi_pos 0
  let B := 20 + 16 * Real.exp 3
  have B0 : 0 < B := by dsimp [B]; positivity
  let η := min (1 / 4) (√(ε * phi 0 / (3 * B)))
  have η0 : 0 < η := by dsimp [η]; positivity
  have η4 : η ≤ 1 / 4 := min_le_left _ _
  have ηB : B * η ^ 2 ≤ ε * phi 0 / 3 := by
    have h := pow_le_pow_left₀ η0.le (min_le_right (1 / 4) (√(ε * phi 0 / (3 * B)))) 2
    rw [Real.sq_sqrt (by positivity)] at h
    rw [le_div_iff₀ (by positivity : 0 < 3 * B)] at h
    nlinarith
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let δ := min (1 / 8) (η / (12 * r))
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have δ8 : δ ≤ 1 / 8 := min_le_left _ _
  have δr : 12 * r * δ ≤ η := by
    have h := (le_div_iff₀ (by positivity : 0 < 12 * (r : ℝ))).1
      (min_le_right (1 / 8) (η / (12 * r)))
    linarith
  obtain ⟨T₀, -, H₀⟩ := pow64_of_log hξ
  let L := max (2 / η) (240 / (η * (ε * phi 0)))
  refine ⟨max T₀ (max (8 * r + 8) (max (8 * r * L) (3 * Real.exp 3 / (ε * phi 0)))),
    δ, δ0, fun x K ht hl hm hh => ?_⟩
  have h64 := H₀ x.t x.w ((le_max_left _ _).trans ht) (data_w_pos x) hl
  have ht' := (le_max_right _ _).trans ht
  have t8 : 8 * (r : ℝ) + 8 ≤ x.t := (le_max_left _ _).trans ht'
  have tL : 8 * (r : ℝ) * L ≤ x.t := (le_max_left _ _).trans ((le_max_right _ _).trans ht')
  have tn : 3 * Real.exp 3 / (ε * phi 0) ≤ x.t := (le_max_right _ _).trans ((le_max_right _ _).trans ht')
  obtain ⟨hnR, t1, _, hw, _⟩ := data_reals x
  have hn := data_n_pos x
  have hdn : x.d < x.n := by have := x.ht; have := x.htd; omega
  have hd : 0 < x.d := by
    have h := x.hd
    by_contra! hd
    rw [Nat.eq_zero_of_le_zero hd, mul_zero] at h
    omega
  have hw3 : (x.t : ℝ) ^ 3 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans h64
  have hw8 : 8 * (x.t : ℝ) ≤ x.w := by
    have ht : (8 : ℝ) ≤ x.t := by linarith
    have h := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ x.t by positivity)
    have h' := pow_le_pow_right₀ t1 (by norm_num : 2 ≤ (3 : ℕ))
    nlinarith only [h, h', hw3]
  let m := x.m K
  have hwn : 2 * x.w ≤ x.n := by linarith [data_w_le_half_n x]
  have ⟨hm0, hmn⟩ := width_interior hw hwn δ8 hm
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmw : x.w / 2 ≤ (m : ℝ) := by
    have h := (le_div_iff₀ hw).1 (show 1 - δ ≤ (m : ℝ) / x.w by linarith [(abs_le.1 hm).1])
    nlinarith only [h, mul_le_mul_of_nonneg_right δ8 hw.le, hw]
  have hmN : (m : ℝ) ≤ 3 * x.n / 4 := by
    have h := (div_le_iff₀ hw).1 (show (m : ℝ) / x.w ≤ 1 + δ by linarith [(abs_le.1 hm).2])
    nlinarith only [h, mul_le_mul_of_nonneg_right δ8 hw.le, hwn, hw]
  have ht2 : (x.t : ℝ) ^ 2 ≤ x.w :=
    (pow_le_pow_right₀ t1 (by norm_num : 2 ≤ (3 : ℕ))).trans hw3
  have hmt : (x.t : ℝ) / 2 ≤ √(m : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [ht2, hmw, hw]
  let R := √((m : ℝ) * (1 - m / x.n))
  have hR : √(m : ℝ) / 2 ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt m0.le]
    have he : 1 / 4 ≤ 1 - (m : ℝ) / x.n := by rw [le_sub_comm, div_le_iff₀ hnR]; linarith
    nlinarith only [mul_le_mul_of_nonneg_right he m0.le]
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  let σ := hsd x.n m x.d
  have σeq : σ = R * √(vf x.n x.d) := atom_sdev (by omega) hmn.le
  obtain ⟨sgv, vsg⟩ := sig_vf hr x hw8 (by omega) hd hdn
  have sigr : 1 / (2 * (r : ℝ)) ≤ sig x := by
    have sb := sig_bounds hr x hw8
    have h := (div_le_iff₀ sb.1).1 sb.2.2.1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have σm : √(m : ℝ) / (4 * (r : ℝ)) ≤ σ := by
    rw [σeq, show √(m : ℝ) / (4 * r) = (√(m : ℝ) / 2) * (1 / (2 * r)) by ring]
    exact mul_le_mul hR (sigr.trans sgv) (by positivity) R0.le
  have σt : (x.t : ℝ) / (8 * r) ≤ σ := by
    calc _ = ((x.t : ℝ) / 2) / (4 * r) := by ring
      _ ≤ √(m : ℝ) / (4 * r) := div_le_div_of_nonneg_right hmt (by positivity)
      _ ≤ _ := σm
  have σL : L ≤ σ := ((le_div_iff₀ (by positivity : 0 < 8 * (r : ℝ))).2
    (by simpa only [mul_comm] using tL)).trans σt
  have σe : 2 ≤ η * σ := by
    have H : 2 / η ≤ σ := (le_max_left _ _).trans σL
    linarith [(div_le_iff₀ η0).1 H]
  have σB : 80 / (η * σ) ≤ ε * phi 0 / 3 := by
    have H : 240 / (η * (ε * phi 0)) ≤ σ := (le_max_right _ _).trans σL
    rw [div_le_iff₀ (by positivity)] at H ⊢
    nlinarith only [H]
  have σ0 : 0 < σ := lt_of_lt_of_le (by positivity) σt
  have hprod : x.h * x.w * r = x.t := by
    have e := (data_reals x).2.2.2.2
    unfold Last.Data.h
    calc _ = x.w * (2 * x.t + x.u) / x.n := by field_simp
         _ = _ := by rw [e]; field_simp
  have hpos : 0 ≤ x.h := by unfold Last.Data.h; positivity
  have hc : (x.d : ℝ) * m / x.n - K = x.t / (r : ℝ) + (x.u / (r * x.n) : ℝ) * m := by
    have e1 : (x.d : ℝ) = (x.n + x.u) / r := by rw [eq_div_iff r0.ne']; linarith [data_u_real x]
    have e2 : (m : ℝ) = x.t + (r : ℝ) * K := by dsimp [m, Last.Data.m]; push_cast; ring
    have e3 : (K : ℝ) = (m - x.t) / r := by rw [eq_div_iff r0.ne', e2]; ring
    rw [e1, e3]
    field_simp
    <;> ring
  have hc0 : 0 ≤ (x.d : ℝ) * m / x.n - K := by rw [hc]; positivity
  have hu : (x.u : ℝ) / (r * x.n) ≤ x.h := by
    unfold Last.Data.h
    rw [mul_comm (r : ℝ)]
    gcongr <;> linarith only [t1]
  have hcH : |(K : ℝ) - x.d * m / x.n| ≤ 3 * x.h * m := by
    rw [abs_of_nonpos (by linarith), neg_sub, hc]
    have a := mul_le_mul_of_nonneg_left hmw hpos
    have b := mul_le_mul_of_nonneg_right hu m0.le
    have e : (x.t : ℝ) / r = x.h * x.w := (div_eq_iff r0.ne').2 hprod.symm
    linarith
  have hcenter : |(K : ℝ) - x.d * m / x.n| ≤ η * σ := by
    have hq : x.h * √(m : ℝ) ≤ δ := hh
    have hq' := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (m : ℝ))
    rw [mul_assoc, Real.mul_self_sqrt m0.le] at hq'
    have ht' := mul_le_mul_of_nonneg_right δr σ0.le
    have hb := (div_le_iff₀ (show 0 < 4 * (r : ℝ) by positivity)).1 σm
    have hu := mul_le_mul_of_nonneg_left hb δ0.le
    nlinarith only [hcH, hq', ht', hu]
  have hlocal := atom_local hd hdn hm0 hmn η0 η4 (σ := σ) rfl σe hcenter
  have hlocal' : |σ * hyp x.n m x.d K - phi 0| ≤ 2 * (ε * phi 0) / 3 := by
    refine hlocal.trans ?_
    dsimp [B] at ηB
    linarith [show (20 + 16 * Real.exp 3) * η ^ 2 = 20 * η ^ 2 + 16 * η ^ 2 * Real.exp 3 by ring]
  have s6 : 6 ≤ hsd x.n m x.d := by change 6 ≤ σ; nlinarith only [σe, mul_le_mul_of_nonneg_right η4 σ0.le]
  have hW := hyp_le (by omega : 2 ≤ x.n) hmn.le hd (by omega) s6 K
  change hyp x.n m x.d K ≤ Real.exp 3 / σ at hW
  let W := hyp x.n m x.d K
  have hW0 : 0 ≤ W := hyp_nonneg _ _ _ _
  have hnorm : 0 ≤ σ - R * sig x := by
    rw [σeq, sub_nonneg]
    exact mul_le_mul_of_nonneg_left sgv R0.le
  have hnorm' : σ - R * sig x ≤ σ / x.n := by
    rw [σeq]
    have h := mul_le_mul_of_nonneg_left vsg R0.le
    ring_nf at h ⊢
    linarith
  have eW : |R * sig x * W - σ * W| ≤ Real.exp 3 / x.n := by
    rw [← sub_mul, abs_mul, abs_of_nonpos (by linarith), abs_of_nonneg hW0, neg_sub]
    calc _ ≤ (σ / x.n) * (Real.exp 3 / σ) := mul_le_mul hnorm' hW hW0 (by positivity)
      _ = _ := by field_simp
  have tn' : 3 * Real.exp 3 / (ε * phi 0) ≤ x.n :=
    tn.trans (by exact_mod_cast (show x.t ≤ x.n from Nat.le_trans (Nat.le_add_right _ _) x.htd))
  have tn'' : Real.exp 3 / (x.n : ℝ) ≤ ε * phi 0 / 3 := by
    rw [div_le_iff₀ (by positivity)] at tn' ⊢
    nlinarith only [tn']
  have final : |R * sig x * W - phi 0| ≤ ε * phi 0 :=
    (abs_sub_le _ (σ * W) _).trans (by linarith)
  rw [weight_eq_hyp]
  change |W * (R * sig x / phi 0) - 1| ≤ ε
  rw [show W * (R * sig x / phi 0) - 1 = (R * sig x * W - phi 0) / phi 0 by field_simp,
    abs_div, abs_of_pos φ0, div_le_iff₀ φ0]
  exact final

end Locate
