module

public import Joined.Long.Shift

@[expose] public section

/-! Finite relations used repeatedly in §33.4. -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

/-- Sizes and rates of one member of a long sequence, up to a tolerance `τ`. -/
structure LongFacts (a : Parameters) (K : ℕ) (q : PrecisionScore a.n) (C τ : ℝ) : Prop where
  r_pos : (0 : ℝ) < a.r
  r_le : (a.r : ℝ) ≤ 100 * a.t
  u_nonneg : (0 : ℝ) ≤ a.u
  K_pos : (1 : ℝ) ≤ K
  m_le : width a K ≤ a.n
  m_eq : ((Split.pure a K).m : ℝ) = a.t + a.r * K
  alpha_eq : (Split.pure a K).α * (Split.pure a K).m = a.t
  beta_eq : (Split.pure a K).β * (Split.pure a K).N = a.t + a.u
  outside_eq : (a.r : ℝ) * (Split.pure a K).g = (Split.pure a K).N + a.t + a.u
  g_ge : (K : ℝ) / 3 ≤ (Split.pure a K).g
  N_pos : (0 : ℝ) < (Split.pure a K).N
  alpha_pos : 0 < (Split.pure a K).α
  beta_pos : 0 < (Split.pure a K).β
  rates : (Split.pure a K).α + (Split.pure a K).β ≤ τ
  scale_pos : 0 < q.scale
  scale_le : q.scale^2 ≤ τ * K
  coeff_le : ∀ x, |q.coeff x| ≤ C
  signed_le : ∀ x, signedCoeff (width a K) q.coeff x ≤ 1
  sum_in : ∑ x ∈ initialSegment a.n (Split.pure a K).m, q.coeff x = 0
  sum_out : ∑ x ∈ (initialSegment a.n (Split.pure a K).m)ᶜ, q.coeff x = 0
  sum_sq : ∑ x, (q.coeff x)^2 = a.r * q.scale^2

theorem sum_signed_in {n m : ℕ} (c : Fin n → ℝ) (h : ∑ x ∈ initialSegment n m, c x = 0) :
    ∑ x ∈ initialSegment n m, signedCoeff m c x = 0 := by
  rw [← h]
  exact sum_congr rfl fun x hx => ite_eq_left (mem_filter.mp hx).2

theorem sum_signed_out {n m : ℕ} (c : Fin n → ℝ) (h : ∑ x ∈ (initialSegment n m)ᶜ, c x = 0) :
    ∑ x ∈ (initialSegment n m)ᶜ, signedCoeff m c x = 0 := by
  have : ∑ x ∈ (initialSegment n m)ᶜ, signedCoeff m c x = ∑ x ∈ (initialSegment n m)ᶜ, -c x :=
    sum_congr rfl fun x hx => ite_eq_right fun h =>
      (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [this, sum_neg_distrib, h, neg_zero]

theorem signed_sq {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) :
    (signedCoeff m c x)^2 = (c x)^2 := by
  unfold signedCoeff; split <;> ring

theorem signed_abs {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) :
    |signedCoeff m c x| = |c x| := by
  unfold signedCoeff; split
  · rfl
  · exact abs_neg _

/-- In a centred part of coefficients whose differences across the parts are at most one,
no signed coefficient exceeds one. -/
theorem signed_le_one {n m : ℕ} (c : Fin n → ℝ) (hm : 0 < m) (hmn : m < n)
    (h₁ : ∑ x ∈ initialSegment n m, c x = 0) (h₂ : ∑ x ∈ (initialSegment n m)ᶜ, c x = 0)
    (hcross : ∀ x y : Fin n, x.val < m → m ≤ y.val → c x - c y ≤ 1) (x : Fin n) :
    signedCoeff m c x ≤ 1 := by
  unfold signedCoeff
  have mem_in (z : Fin n) : z ∈ initialSegment n m ↔ z.val < m := by
    simp [initialSegment]
  split
  · rename_i hx
    -- average over the outside part
    have hne : ((initialSegment n m)ᶜ).Nonempty :=
      ⟨⟨m, hmn⟩, mem_compl.mpr fun h => lt_irrefl m ((mem_in _).mp h)⟩
    obtain ⟨y, hy, hle⟩ := exists_le_of_sum_le (f := c) (g := fun _ => (0 : ℝ)) hne
      (by rw [h₂, sum_const_zero])
    have := hcross x y hx (not_lt.mp fun h => mem_compl.mp hy ((mem_in _).mpr h))
    linarith
  · rename_i hx
    have hne : (initialSegment n m).Nonempty := ⟨⟨0, by omega⟩, (mem_in _).mpr hm⟩
    obtain ⟨y, hy, hle⟩ := exists_le_of_sum_le (f := fun _ => (0 : ℝ)) (g := c) hne
      (by rw [h₁, sum_const_zero])
    have := hcross y x ((mem_in _).mp hy) (not_lt.mp hx)
    linarith

private theorem rate_mul (r k : ℝ) {m : ℝ} (hm : m ≠ 0) : (1 - r * (k / m)) * m = m - r * k := by
  field_simp

theorem long_facts {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop, LongFacts (s.params i) (K i) (q i) C τ := by
  obtain ⟨hs, -, hCase, -, hLoc, -, hq, -, hL, -⟩ := h
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  obtain ⟨C, hC, hProps⟩ := hq.1
  obtain ⟨c, C', -, -, hComp⟩ := location_rank_comparison hs hCase hLoc
  refine ⟨C, hC, fun τ hτ => ?_⟩
  filter_upwards [hProps, hComp, hLoc.1, pure_width_rates_pos hs hLoc.1, hA.1.eventually_ge_atTop 1,
    hA.2.2.1.eventually (gt_mem_nhds hτ), hq.2.1 τ hτ,
    (long_scale_tendsto hs hCase hLoc hL).eventually_gt_atTop 0]
    with i hProps hComp hPure hPos hK hRates hScale hS
  obtain ⟨-, hIn, hOut, hMax, -, hCross, -, hVar⟩ := hProps
  obtain ⟨hv, hrt, hu, -⟩ := hs.1 i
  set a := s.params i
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by decide : 0 < 3).trans_le hv.1
  have hKr : (1 : ℝ) ≤ K i := by exact_mod_cast hK
  have hmEq : ((Split.pure a (K i)).m : ℝ) = a.t + a.r * K i := by simp [Split.pure, width]
  have hN : (0 : ℝ) < (Split.pure a (K i)).N := by exact_mod_cast Nat.sub_pos_of_lt hPure.2
  have hNe : ((Split.pure a (K i)).N : ℝ) = a.n - (Split.pure a (K i)).m := by
    change ((a.n - width a (K i) : ℕ) : ℝ) = a.n - (width a (K i) : ℕ)
    exact Nat.cast_sub hPure.2.le
  have hge : ((Split.pure a (K i)).g : ℝ) = a.d - K i := by
    change ((a.d - K i : ℕ) : ℝ) = _
    exact Nat.cast_sub hPure.1
  have hue : (a.u : ℝ) = a.r * a.d - a.n := by unfold Parameters.u; push_cast; ring
  have hout : (a.r : ℝ) * (Split.pure a (K i)).g = (Split.pure a (K i)).N + a.t + a.u := by
    rw [hge, hNe, hue, hmEq]; ring
  have hm0 : (0 : ℝ) < (Split.pure a (K i)).m := by rw [hmEq]; positivity
  have hOut' : ∑ x ∈ (initialSegment a.n (Split.pure a (K i)).m)ᶜ, (q i).coeff x = 0 := by
    rwa [compl_eq_univ_sdiff]
  exact
  { r_pos := hr
    r_le := by exact_mod_cast hrt
    u_nonneg := by exact_mod_cast hu
    K_pos := hKr
    m_le := hPure.2.le
    m_eq := hmEq
    alpha_eq := by
      have h := rate_mul (a.r : ℝ) (K i : ℝ) hm0.ne'
      refine h.trans ?_
      rw [hmEq]; ring
    beta_eq := by
      have h := rate_mul (a.r : ℝ) ((Split.pure a (K i)).g : ℝ) hN.ne'
      have e : (Split.pure a (K i)).β * (Split.pure a (K i)).N =
          -((1 - (a.r : ℝ) * ((Split.pure a (K i)).g / (Split.pure a (K i)).N)) *
            (Split.pure a (K i)).N) := by unfold Split.β Split.e; ring
      rw [e, h, hout]; ring
    outside_eq := hout
    g_ge := hComp.2.2.1
    N_pos := hN
    alpha_pos := hPos.1
    beta_pos := hPos.2
    rates := hRates.le
    scale_pos := hS
    scale_le := by
      rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hScale
    coeff_le := fun x => (abs_le_maxAbs _ x).trans hMax
    signed_le := signed_le_one _ (by exact_mod_cast hm0) hPure.2 hIn hOut' hCross
    sum_in := hIn
    sum_out := hOut'
    sum_sq := by rw [hVar]; exact (mul_div_cancel₀ _ hr.ne').symm }

/-- Cauchy–Schwarz for the absolute sum on a part. -/
theorem sum_abs_le_of_sq {α : Type*} (M : Finset α) (y : α → ℝ) {V θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∑ x ∈ M, (y x)^2 ≤ V) (hV : V ≤ θ^2 * M.card) : ∑ x ∈ M, |y x| ≤ θ * M.card := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := M) (f := fun x => |y x|)
  simp only [sq_abs] at h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ ≤ (M.card : ℝ) * ∑ x ∈ M, (y x)^2 := h1
    _ ≤ M.card * (θ^2 * M.card) := by gcongr; exact h.trans hV
    _ = _ := by ring

end WindowLong
