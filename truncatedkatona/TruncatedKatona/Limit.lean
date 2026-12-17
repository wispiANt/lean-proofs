module
public import TruncatedKatona.Endpoint
public import TruncatedKatona.BinomialLimit

@[expose] public section

open Finset Filter Topology Real
namespace TruncatedKatona
variable {n t k : ℕ}

theorem first_rank (hw : Wins n t k) : (coreSize n t + t)/2 ≤ k := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin n)).card by simpa using hw.1.trans hw.2.1)
  have hF : Admissible t k ({A} : Family n) := by
    simp [Admissible, ha, hw.1]
  obtain ⟨B,hB⟩ := card_pos.mp ((card_pos.mpr (singleton_nonempty A)).trans_le
    (hw.2.2.2 _ hF))
  have hb := mem_katona.mp hB
  exact hb.2.trans ((card_le_card inter_subset_left).trans hb.1)

theorem eventual_below (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : c < 1/2) :
    ∀ᶠ n : ℕ in atTop, c < deviation n t := by
  obtain ⟨p,hp,hp'⟩ := exists_between (max_lt hc (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨hcp,hp₀⟩ := max_lt_iff.mp hp
  filter_upwards [KatonaLower.eventual_loss t ht p hp₀ hp',
    KatonaLower.scale_small (1/2) (by norm_num), eventually_ge_atTop (2*t)] with n h hs hn
  have htn : t ≤ n := by omega
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have htn' : 2*(t:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_pos hn'
  have hw : Wins n t (threshold n t) := (least (by omega) htn).1
  have he : ((n:ℝ)+t)/2 + p*√((n:ℝ)*log n) < threshold n t := by
    by_contra! he
    apply h
    apply persists hw (Nat.le_floor he) _ (first_rank hw)
    apply Nat.floor_le_of_le
    nlinarith [sqrt_nonneg ((n:ℝ)*log n)]
  apply hcp.trans
  rw [deviation, lt_div_iff₀ (by positivity)]
  linarith

noncomputable def upperRank (n t : ℕ) : ℕ := ⌈((n:ℝ)+t)/2 + √((n:ℝ)*log n)/2⌉₊

theorem from_upper (t : ℕ) (ht : 2 ≤ t)
    (hu : ∀ᶠ n in atTop, Wins n t (upperRank n t)) :
    (∀ᶠ n in atTop, IsLeast {k | Wins n t k} (threshold n t)) ∧
    Tendsto (fun n => deviation n t) atTop (𝓝 (1 / 2 : ℝ)) := by
  refine ⟨(eventually_ge_atTop t).mono fun n hn => least (by omega) hn,
    tendsto_order.mpr ⟨eventual_below t ht, ?_⟩⟩
  intro c hc
  filter_upwards [hu, KatonaLower.scale_large (c-1/2) (by linarith),
    eventually_ge_atTop t] with n hw hh hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₁ : (1:ℝ) ≤ √n := by rw [le_sqrt (by norm_num) (by positivity)]; linarith
  have hl := log_pos hn'
  have hk : (threshold n t:ℝ) ≤ upperRank n t := by
    exact_mod_cast (show threshold n t ≤ upperRank n t from (least (by omega) hn).2 hw)
  have he : (upperRank n t:ℝ) < ((n:ℝ)+t)/2 + √((n:ℝ)*log n)/2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [deviation, div_lt_iff₀ (by positivity)]
  linarith

theorem upper_test {n t : ℝ} (hn : 0 < n) (hl : 25 ≤ log n) (ht : 2 ≤ t) :
    let d := √(n*log n)/2
    0 < d ∧ n ≤ 2*d^2 ∧ n*exp (-2*d^2/n)/(exp 1*d) < (t-1)/2 := by
  intro d
  have hl' : 0 < log n := by linarith
  have hd : 0 < d := by unfold d; positivity
  have e : d^2 = n * log n / 4 := by
    unfold d
    rw [div_pow, sq_sqrt (by positivity)]
    ring
  refine ⟨hd, by rw [e]; nlinarith, ?_⟩
  have hh : n*exp (-2*d^2/n) = √n := by
    rw [e, show -2*(n*log n/4)/n = -(log n/2) by field_simp; ring,
      exp_neg, ← log_sqrt hn.le, exp_log (by positivity), ← div_eq_mul_inv,
      div_eq_iff (by positivity), ← sq, sq_sqrt hn.le]
  have hr : 5 ≤ √(log n) := (le_sqrt (by norm_num) hl'.le).mpr (by linarith)
  have hd' : 2*√n < d := by
    unfold d
    rw [sqrt_mul hn.le]
    nlinarith [sqrt_pos.mpr hn]
  rw [hh, div_lt_iff₀ (by positivity)]
  have he : d ≤ exp 1 * d :=
    le_mul_of_one_le_left hd.le (one_le_exp_iff.mpr zero_le_one)
  nlinarith

theorem upper_grid (t : ℕ) : ∀ᶠ n in atTop,
    t ≤ upperRank n t ∧ upperRank n t ≤ n ∧ 25 ≤ log n ∧ t ≤ n ∧ 0 < n := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop 25, KatonaLower.scale_small (1/2) (by norm_num),
    eventually_ge_atTop (2*t+1)] with n hl hs hn
  have ht : (2:ℝ)*t+1 ≤ n := by exact_mod_cast hn
  refine ⟨?_, Nat.ceil_le.mpr (by linarith), hl, by omega, by omega⟩
  have he : ((n:ℝ)+t)/2 + √((n:ℝ)*log n)/2 ≤ upperRank n t := Nat.le_ceil _
  exact_mod_cast (show (t:ℝ) ≤ upperRank n t by linarith [sqrt_nonneg ((n:ℝ)*log n)])
end TruncatedKatona
