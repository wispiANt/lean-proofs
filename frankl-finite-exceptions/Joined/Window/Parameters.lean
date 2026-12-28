module

public import Joined.Window.Statements

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem parameter_setup {a : Parameters} (h : a.Valid) :
    0 < (a.n : ℝ) ∧ 0 < (a.r : ℝ) ∧ 0 < (a.t : ℝ) ∧ 0 < (a.N₀ : ℝ) ∨
      a.d = 0 := by
  by_cases hD : a.d = 0
  · exact Or.inr hD
  · left
    unfold Parameters.Valid at h
    unfold Parameters.N₀
    exact ⟨by exact_mod_cast (by omega : 0 < a.n),
      by exact_mod_cast (by omega : 0 < a.r), by exact_mod_cast (by omega : 0 < a.t),
      by exact_mod_cast (by omega : 0 < a.n - a.t)⟩

theorem width_parameters {a : Parameters} (hv : a.Valid) (hu : 0 ≤ a.u) :
    0 < a.θ ∧ 0 < a.ϑ ∧ a.θ * (1 - a.θ) ≤ a.ϑ ∧ a.ϑ ≤ a.θ + a.θ ∧
    a.w = (a.n : ℝ) * a.t / ((a.t : ℝ) + a.t + a.u) ∧ a.w ≤ (a.n : ℝ) / 2 ∧
    a.Zsq = 4 * a.lam * ((a.t : ℝ) + a.u) / (((a.n : ℝ) + a.u) * (1 - a.p)) := by
  have hd : 0 < a.d := by
    unfold Parameters.u at hu
    by_contra! hd
    have hz : a.d = 0 := by omega
    simp [hz] at hu
    have ht := hv.2.1
    have hn := hv.2.2
    omega
  obtain ⟨hn, hr, ht, hN⟩ := (parameter_setup hv).resolve_right hd.ne'
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have hNn : (a.N₀ : ℝ) = (a.n : ℝ) - a.t := Nat.cast_sub (by have := hv.2.2; omega)
  have hθ : 0 < a.θ := div_pos (by linarith) hN
  have hϑ : 0 < a.ϑ := div_pos (by linarith) hn
  have hθn : (a.t : ℝ) / a.n ≤ a.θ := by
    apply (div_le_iff₀ hn).mpr
    have eq : a.θ * a.N₀ = (a.t : ℝ) + a.u := div_mul_cancel₀ _ hN.ne'
    nlinarith
  have eq : a.θ * (1 - (a.t : ℝ) / a.n) = ((a.t : ℝ) + a.u) / a.n := by
    unfold Parameters.θ
    rw [hNn]
    have he : (a.n : ℝ) - a.t ≠ 0 := hNn ▸ hN.ne'
    field_simp [he]
  have hmid : a.θ * (1 - (a.t : ℝ) / a.n) ≤ a.ϑ := by
    rw [eq]
    unfold Parameters.ϑ
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  refine ⟨hθ, hϑ, (mul_le_mul_of_nonneg_left (by linarith) hθ.le).trans hmid, ?_, ?_, ?_, ?_⟩
  · have hfactor : (1 - (a.t : ℝ) / a.n) ≤ 1 := by
      linarith [div_nonneg ht.le hn.le]
    have hθ' : ((a.t : ℝ) + a.u) / a.n ≤ a.θ := by
      rw [← eq]
      nlinarith
    have hdecomp : a.ϑ = (a.t : ℝ) / a.n + ((a.t : ℝ) + a.u) / a.n := by
      unfold Parameters.ϑ
      ring
    rw [hdecomp]
    exact add_le_add hθn hθ'
  · unfold Parameters.w Parameters.W Parameters.lam Parameters.ϑ
    field_simp
  · have he : a.w = (a.n : ℝ) * a.t / ((a.t : ℝ) + a.t + a.u) := by
      unfold Parameters.w Parameters.W Parameters.lam Parameters.ϑ
      field_simp
    rw [he]
    apply (div_le_iff₀ (by linarith : 0 < (a.t : ℝ) + a.t + a.u)).mpr
    nlinarith
  · have huEq : (a.u : ℝ) = (a.r : ℝ) * a.d - a.n := by simp [Parameters.u]
    have hp : (a.p : ℝ) < 1 := by
      have hdn : (a.d : ℝ) < a.n := by exact_mod_cast (by have := hv.2.1; have := hv.2.2; omega : a.d < a.n)
      exact (div_lt_one hn).mpr hdn
    have hd' : (0 : ℝ) < a.d := by exact_mod_cast hd
    unfold Parameters.Zsq Parameters.lam Parameters.p at *
    rw [huEq]
    field_simp
    ring

theorem Sequence.theta_pos {s : Sequence} (h : s.Base) (i : ℕ) :
    0 < (s.params i).θ := (width_parameters (h.1 i).1 (h.1 i).2.2.1).1

theorem Sequence.lambda_lower {s : Sequence} (h : s.Base) (i : ℕ) :
    (1 / 100 : ℝ) ≤ (s.params i).lam := by
  have hr : 0 < ((s.params i).r : ℝ) := by
    exact_mod_cast (by have := (h.1 i).1.1; omega : 0 < (s.params i).r)
  have hi : ((s.params i).r : ℝ) ≤ 100 * (s.params i).t := by exact_mod_cast (h.1 i).2.1
  exact (le_div_iff₀ hr).mpr (by linarith)

theorem Sequence.width_tendsto {s : Sequence} (h : s.Base) :
    Tendsto (fun i => (s.params i).W) atTop atTop := by
  have hϑ : Tendsto (fun i => (s.params i).ϑ) atTop (𝓝 0) := by
    have hb i := width_parameters (h.1 i).1 (h.1 i).2.2.1
    have hs := h.2.2.add h.2.2
    rw [add_zero] at hs
    exact tendsto_const_nhds.squeeze hs (fun i => (hb i).2.1.le)
      (fun i => (hb i).2.2.2.1)
  refine tendsto_atTop.mpr fun C => ?_
  have hp := div_pos (show (0 : ℝ) < 1 / 100 by norm_num)
    (show 0 < max 1 C by positivity)
  have hsmall := hϑ.eventually (gt_mem_nhds hp)
  filter_upwards [hsmall] with i hi
  have hpos := (width_parameters (h.1 i).1 (h.1 i).2.2.1).2.1
  have hB : max 1 C * (s.params i).ϑ ≤ 1 / 100 := by
    have := (lt_div_iff₀ (show 0 < max 1 C by positivity)).mp hi
    linarith
  exact (le_max_right 1 C).trans ((le_div_iff₀ hpos).mpr (hB.trans (Sequence.lambda_lower h i)))

theorem Sequence.Zsq_nonneg {s : Sequence} (h : s.Base) (i : ℕ) :
    0 ≤ (s.params i).Zsq := by
  let a := s.params i
  have hv : a.Valid := (h.1 i).1
  have hu : (0 : ℝ) ≤ a.u := by exact_mod_cast (h.1 i).2.2.1
  have hp : a.p ≤ 1 := by
    have hn : 0 < (a.n : ℝ) := by exact_mod_cast (by have := hv.2.1; have := hv.2.2; omega : 0 < a.n)
    exact (div_le_one hn).mpr (by exact_mod_cast (by have := hv.2.2; omega : a.d ≤ a.n))
  unfold Parameters.Zsq
  exact div_nonneg (by positivity)
    (mul_nonneg (by unfold Parameters.p; positivity) (sub_nonneg.mpr hp))


theorem width_identities {a : Parameters} (hv : a.Valid) (K : ℕ)
    (hm : width a K < a.n) (hK : K ≤ a.d) :
    let b := Split.pure a K
    b.α = (a.t : ℝ) / b.m ∧
      b.β = ((a.t : ℝ) + a.u) / b.N := by
  let b := Split.pure a K
  have hMpos : (0 : ℝ) < b.m := by
    have hp : 0 < a.t + a.r * K := Nat.add_pos_left hv.2.1 _
    exact_mod_cast hp
  have hNpos : (0 : ℝ) < b.N := by
    exact_mod_cast Nat.sub_pos_of_lt hm
  have hM : (b.m : ℝ) = a.t + (a.r : ℝ) * K := by simp [b, Split.pure, width]
  have hN : (b.N : ℝ) = a.n - b.m := Nat.cast_sub hm.le
  have hG : (b.g : ℝ) = a.d - K := Nat.cast_sub hK
  have hK' : b.K = K := rfl
  have hu : (a.u : ℝ) = (a.r : ℝ) * a.d - a.n := by simp [Parameters.u]
  change b.α = _ ∧ b.β = _
  constructor
  · unfold Split.α Split.a
    apply (eq_div_iff hMpos.ne').mpr
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hMpos.ne', hM, hK']
    ring
  · unfold Split.β Split.e
    apply (eq_div_iff hNpos.ne').mpr
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hNpos.ne', hN, hM, hG, hu]
    ring

theorem rate_bound {a : Parameters} (hv : a.Valid) (hu : 0 ≤ a.u) :
    0 ≤ (a.u : ℝ) / a.n ∧ (a.u : ℝ) / a.n ≤ a.θ ∧ a.lam ≤ a.θ * a.d ∧
      (a.r : ℝ) * a.p = 1 + (a.u : ℝ) / a.n := by
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have hd : 0 < a.d := by
    by_contra! hz
    have hd₀ : a.d = 0 := by omega
    have ht := hv.2.1
    have hm := hv.2.2
    simp [Parameters.u, hd₀] at hu
    omega
  obtain ⟨hn, hr, ht, hN⟩ := (parameter_setup hv).resolve_right hd.ne'
  have hθ := (width_parameters hv hu).1
  have he : a.θ * a.N₀ = (a.t : ℝ) + a.u := div_mul_cancel₀ _ hN.ne'
  have hNle : (a.N₀ : ℝ) ≤ a.n := by exact_mod_cast Nat.sub_le a.n a.t
  have ht' : (a.t : ℝ) ≤ a.θ * a.n := by nlinarith
  have hrd : (a.n : ℝ) ≤ a.r * (a.d : ℝ) := by
    have heq : (a.u : ℝ) = (a.r : ℝ) * a.d - a.n := by simp [Parameters.u]
    linarith
  refine ⟨div_nonneg hu' hn.le, (div_le_iff₀ hn).mpr (by nlinarith), ?_, ?_⟩
  · apply (div_le_iff₀ hr).mpr
    nlinarith
  · unfold Parameters.p
    rw [show (a.u : ℝ) = (a.r : ℝ) * a.d - a.n by simp [Parameters.u]]
    field_simp
    ring

theorem parameter_growth {s : Sequence} (hs : s.Base) :
    Tendsto (fun i => ((s.params i).r : ℝ) * (s.params i).p) atTop (𝓝 1) ∧
      Tendsto (fun i => (s.params i).d) atTop atTop := by
  have hB i := rate_bound (hs.1 i).1 (hs.1 i).2.2.1
  have hu := tendsto_const_nhds.squeeze hs.2.2 (fun i => (hB i).1) (fun i => (hB i).2.1)
  constructor
  · have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add hu
    rw [add_zero] at h
    exact h.congr fun i => (hB i).2.2.2.symm
  · refine tendsto_atTop.mpr fun C => ?_
    have hsmall := hs.2.2.eventually (gt_mem_nhds
      (div_pos (show (0 : ℝ) < 1 / 100 by norm_num) (show 0 < (C : ℝ) + 1 by positivity)))
    filter_upwards [hsmall] with i hi
    have hs' := (lt_div_iff₀ (show 0 < (C : ℝ) + 1 by positivity)).mp hi
    have hl := (Sequence.lambda_lower hs i).trans (hB i).2.2.1
    have hθ := Sequence.theta_pos hs i
    exact_mod_cast (show (C : ℝ) ≤ (s.params i).d by nlinarith)


theorem rough_zsq_bounds {a : Parameters} (hv : a.Valid) (hu : 0 ≤ a.u)
    (hθsmall : a.θ ≤ 1 / 4) : a.lam * a.θ ≤ a.Zsq ∧ a.Zsq ≤ 8 * (a.lam * a.θ) := by
  have hθ := (width_parameters hv hu).1
  have hz := (width_parameters hv hu).2.2.2.2.2.2
  have hd : 0 < a.d := by
    by_contra! hd
    have hz : a.d = 0 := by omega
    simp [Parameters.u, hz] at hu
    have := hv.2.1
    have := hv.2.2
    omega
  obtain ⟨hn, hr, ht, hN⟩ := (parameter_setup hv).resolve_right hd.ne'
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have hθN : a.θ * a.N₀ = (a.t : ℝ) + a.u := div_mul_cancel₀ _ hN.ne'
  have hNn : (a.N₀ : ℝ) = a.n - (a.t : ℝ) := Nat.cast_sub (by have := hv.2.2; omega)
  have hNle : (a.N₀ : ℝ) ≤ (a.n : ℝ) := by linarith
  have hθbound : (a.t : ℝ) + a.u ≤ a.θ * a.n := by
    rw [← hθN]
    gcongr
  have hTsmall : (a.t : ℝ) ≤ (a.n : ℝ) / 4 := by nlinarith
  have hUsmall : (a.n : ℝ) + a.u ≤ 5 * (a.n : ℝ) / 4 := by nlinarith
  have hp₀ : 0 ≤ a.p := by unfold Parameters.p; positivity
  have hr₃ : (3 : ℝ) ≤ a.r := by exact_mod_cast hv.1
  have hp₁ : a.p ≤ 1 / 2 := by
    have h := (rate_bound hv hu).2.2.2
    have he := (rate_bound hv hu).2.1
    nlinarith
  let den := ((a.n : ℝ) + a.u) * (1 - a.p)
  have hden : 0 < den := mul_pos (by linarith) (by linarith)
  have hdenU : den ≤ 5 * (a.n : ℝ) / 4 := by
    exact (mul_le_of_le_one_right (by linarith) (by linarith)).trans hUsmall
  have hdenL : (a.n : ℝ) / 2 ≤ den := by
    calc
      _ = (a.n : ℝ) * (1 / 2) := by ring
      _ ≤ den := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hlamθ : 0 ≤ a.lam * a.θ := mul_nonneg (div_pos ht hr).le hθ.le
  rw [hz, ← hθN, show 4 * a.lam * (a.θ * a.N₀) = (a.lam * a.θ) * (4 * a.N₀) by ring]
  change a.lam * a.θ ≤ (a.lam * a.θ) * (4 * a.N₀) / den ∧
    (a.lam * a.θ) * (4 * a.N₀) / den ≤ 8 * (a.lam * a.θ)
  constructor
  · exact (le_div_iff₀ hden).mpr
      (mul_le_mul_of_nonneg_left (by linarith) hlamθ)
  · apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ (a.lam * a.θ) * (8 * den) :=
        mul_le_mul_of_nonneg_left (by linarith) hlamθ
      _ = _ := by ring

theorem caseC_G2_condition {s : Sequence} (hs : s.Base) (hC : CaseC s) :
    Tendsto (fun i => (s.params i).lam * (s.params i).θ /
      Real.log (1 / (s.params i).θ)) atTop atTop := by
  have hθ₀ := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hlog := Real.tendsto_log_atTop.comp hC.1
  have hratio := hC.2
  let ratio i := (s.params i).Zsq / Real.log (s.params i).lam
  have hrat : Tendsto ratio atTop atTop := hratio
  have hrat₈ := hrat.eventually_ge_atTop 8
  have hlog₁ := hlog.eventually_ge_atTop 1
  have hcmp : ∀ᶠ i in atTop,
      ratio i / 8 ≤ (s.params i).lam * (s.params i).θ /
        Real.log (1 / (s.params i).θ) := by
    filter_upwards [hθ₀, hrat₈, hlog₁] with i hiθ hir hil
    let a := s.params i
    change 1 ≤ Real.log a.lam at hil
    change 8 ≤ a.Zsq / Real.log a.lam at hir
    have hz := (rough_zsq_bounds (hs.1 i).1 (hs.1 i).2.2.1 (by exact hiθ.le)).2
    have ht := Sequence.theta_pos hs i
    have hlogp : 0 < Real.log a.lam := by linarith
    have hl : 0 < a.lam := lt_of_lt_of_le (by norm_num) (Sequence.lambda_lower hs i)
    have hL := (le_div_iff₀ hlogp).mp hir
    have hlθ : 1 ≤ a.lam * a.θ := by linarith
    have hinv : 1 / a.θ ≤ a.lam := (div_le_iff₀ ht).mpr hlθ
    have hθi : a.θ < 1 := hiθ.trans (by norm_num)
    have hlogθ : 0 < Real.log (1 / a.θ) :=
      Real.log_pos ((lt_div_iff₀ ht).2 (by linarith))
    have hlogdown := Real.log_le_log (div_pos zero_lt_one ht) hinv
    change a.Zsq / Real.log a.lam / 8 ≤ _
    calc
      _ = (a.Zsq / 8) / Real.log a.lam := by ring
      _ ≤ (a.lam * a.θ) / Real.log a.lam :=
        div_le_div_of_nonneg_right (by linarith) hlogp.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hl.le ht.le) hlogθ hlogdown
  have hscaled : Tendsto (fun i => ratio i / 8) atTop atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    exact (hrat.eventually_ge_atTop (C * 8)).mono fun i hi =>
      (le_div_iff₀ (by norm_num)).mpr hi
  exact tendsto_atTop_mono' _ hcmp hscaled


theorem local_width_ratios {a : Parameters} (hv : a.Valid) (hu : 0 ≤ a.u)
    (K : ℕ) (hm : width a K < a.n) (hK : K ≤ a.d) :
    let b := Split.pure a K
    (K : ℝ) / a.W = (b.m : ℝ) / a.w - a.ϑ ∧
    b.α / a.ϑ = a.w / b.m ∧
    b.β / a.ϑ = 1 + ((b.m : ℝ) - a.w) / b.N := by
  let b := Split.pure a K
  obtain ⟨hθ, hϑ, _, _, hw, _, _⟩ := width_parameters hv hu
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have := hv.2.1; omega : 0 < a.t)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by have := hv.1; omega : 0 < a.r)
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (by have := hv.2.1; have := hv.2.2; omega : 0 < a.n)
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have hW : 0 < a.W := div_pos (div_pos ht hr) hϑ
  have hwpos : 0 < a.w := mul_pos hr hW
  have hN : (b.N : ℝ) = a.n - (b.m : ℝ) := Nat.cast_sub hm.le
  have hNp : 0 < (b.N : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hM : (b.m : ℝ) = a.t + (a.r : ℝ) * K := by simp [b, Split.pure, width]
  have htEq : a.w * a.ϑ = a.t := by
    change (a.r : ℝ) * (((a.t : ℝ) / a.r) / a.ϑ) * a.ϑ = a.t
    field_simp
  have hUeq : (a.t : ℝ) + a.u = ((a.n : ℝ) - a.w) * a.ϑ := by
    rw [sub_mul, htEq]
    unfold Parameters.ϑ
    field_simp
    ring
  obtain ⟨hα, hβ⟩ := width_identities hv K hm hK
  change (K : ℝ) / a.W = (b.m : ℝ) / a.w - a.ϑ ∧
    b.α / a.ϑ = a.w / b.m ∧ b.β / a.ϑ = _
  constructor
  · apply eq_sub_iff_add_eq.mpr
    rw [hM, ← htEq]
    have hratio : (a.r : ℝ) * K / a.w = (K : ℝ) / a.W := by
      unfold Parameters.w
      field_simp
    rw [add_div, mul_div_cancel_left₀ _ hwpos.ne', hratio]
    ring
  · constructor
    · change b.α = (a.t : ℝ) / b.m at hα
      rw [hα, ← htEq]
      have hmpos : (0 : ℝ) < b.m := by rw [hM]; positivity
      field_simp
    · change b.β / a.ϑ = 1 + ((b.m : ℝ) - a.w) / b.N
      change b.β = ((a.t : ℝ) + a.u) / b.N at hβ
      rw [hβ, hUeq]
      calc
        _ = ((a.n : ℝ) - a.w) / (b.N : ℝ) := by field_simp
        _ = _ := by field_simp; linarith

end Window
