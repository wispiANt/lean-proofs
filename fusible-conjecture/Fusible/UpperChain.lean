module
public import Fusible.UpperRange
public import Fusible.LimFacts
public import Fusible.LemmaEH

@[expose] public section

namespace FusibleNumber.UpperChain

open FusibleNumber GapA2 Cell SE1 RunWords FusibleNumber.Splits

/-- One canonical step: find the last fusible base below the point minus one,
then use its exact-window partner. -/
def Step (F ρ G σ : ℚ) : Prop :=
  InW F ρ ∧ IsBase ρ G ∧ ∃ p, InIv G (G + gapOf G) ρ p ∧
    σ = partner G (G + gapOf G) ρ p

/-- A finite prefix of the canonical descent, allowed to continue after the
comparison point has stopped. -/
inductive Chain : ℚ → ℚ → ℕ → ℚ → ℚ → Prop where
  | nil (F ρ : ℚ) : Chain F ρ 0 F ρ
  | cons {F ρ G σ Y t : ℚ} {j : ℕ} :
      Step F ρ G σ → Chain G σ j Y t → Chain F ρ (j + 1) Y t

/-- Extend a prefix by a further canonical step, whether or not `b` has stopped. -/
theorem Chain.snoc {F ρ Y t G σ : ℚ} {j : ℕ} (hc : Chain F ρ j Y t)
    (hs : Step Y t G σ) : Chain F ρ (j + 1) G σ := by
  induction hc with
  | nil => exact .cons hs (.nil _ _)
  | cons hstep _ ih => exact .cons hstep (ih hs)

theorem Step.out {F ρ G σ u : ℚ} (hs : Step F ρ G σ) (hIH : IH u)
    (hF : IsFusible F) (hρ : IsFusible ρ) (hρu : ρ < u) :
    IsFusible G ∧ IsFusible σ ∧ InW G σ ∧ σ < ρ ∧ hmax ρ = hmax σ + 1 ∧
      F - 2 * gapOf F ≤ G ∧ G < F := by
  obtain ⟨hW, hG, p, hp, rfl⟩ := hs
  obtain ⟨hlo, hhi, -, -⟩ := cell_setup hF hW hG
  obtain ⟨hσ, hh⟩ := cell_exact hIH hρ hρu hp
  obtain ⟨-, -, -, hWσ, hlt⟩ := descent_value hp
  exact ⟨hG.1, hσ, hWσ, hlt, hh, hlo, by linarith [gapOf_pos G]⟩

/-- Every frame's residual is still in its window and below the induction
point; its height is the original height minus the number of steps. -/
theorem Chain.exact {F ρ Y t u : ℚ} {j : ℕ} (hc : Chain F ρ j Y t)
    (hIH : IH u) (hF : IsFusible F) (hρ : IsFusible ρ) (hW : InW F ρ) (hρu : ρ < u) :
    IsFusible Y ∧ IsFusible t ∧ InW Y t ∧ t < u ∧ hmax ρ = hmax t + j := by
  induction hc with
  | nil => exact ⟨hF, hρ, hW, hρu, by simp⟩
  | cons hs _ ih =>
    obtain ⟨hG, hσ, hWs, hlt, hh, -, -⟩ := hs.out hIH hF hρ hρu
    obtain ⟨hY, ht, hWt, htu, he⟩ := ih hG hσ hWs (hlt.trans hρu)
    exact ⟨hY, ht, hWt, htu, by omega⟩

private theorem base_unique {ρ G Y : ℚ} (hG : IsBase ρ G) (hY : IsBase ρ Y) : G = Y :=
  le_antisymm (hY.2.2 G hG.1 hG.2.1) (hG.2.2 Y hY.1 hY.2.1)

/-- The canonical step has a unique next frame and residual. -/
theorem Step.unique {F ρ G σ G' σ' : ℚ} (hs : Step F ρ G σ) (ht : Step F ρ G' σ') :
    G = G' ∧ σ = σ' := by
  obtain ⟨_, hG, p, hp, rfl⟩ := hs
  obtain ⟨_, hG', q, hq, rfl⟩ := ht
  have eG := base_unique hG hG'
  subst G'
  exact ⟨rfl, by
    have hP := descent_value hp
    have hQ := descent_value hq
    have he : p = q := by
      rcases lt_trichotomy p q with h | h | h
      · have := pw_le (show p + 1 ≤ q by omega)
        linarith [hP.1, hQ.2.1]
      · exact h
      · have := pw_le (show q + 1 ≤ p by omega)
        linarith [hQ.1, hP.2.1]
    rw [he]⟩

/-- A successor frame leaves through its predecessor. -/
theorem Step.succ_eq {F ρ G σ : ℚ} (h : Step F ρ G σ) (hs : IsSucc F) : F = G + gapOf G := by
  obtain ⟨p, hp, he, hg, -⟩ := MonP.succ_facts hs
  have hb := MonP.base_of_succ hp he hg (MonP.InW.wc h.1)
  rwa [base_unique h.2.1 hb]

/-- If all earlier frames were successors, the original frame is the
corresponding run point above the final frame. -/
theorem Chain.succ_run {F ρ Y t : ℚ} {j : ℕ} (hc : Chain F ρ j Y t) (hF : IsFusible F)
    (hs : ∀ i G σ, i < j → Chain F ρ i G σ → IsSucc G) : F = sj Y j := by
  induction hc with
  | nil => rw [sj_zero]
  | @cons F ρ G σ Y t j hst htail ih =>
    have hY : IsFusible Y := by
      have hG := hst.2.1.1
      clear ih hs hF hst
      induction htail with
      | nil => exact hG
      | cons hs _ ih => exact ih hs.2.1.1
    have hsF := hs 0 F ρ (by omega) (.nil F ρ)
    have hr := ih hst.2.1.1 (fun i P s hi hp => hs (i + 1) P s (by omega) (.cons hst hp))
    rw [hst.succ_eq hsF, hr, sj_succ hY]

/-- Every residual in a positive frame has a next step, independently of `b`. -/
theorem step_exists {F ρ : ℚ} (hF : IsFusible F) (h0 : 0 < F) (hW : InW F ρ) :
    ∃ G σ, Step F ρ G σ := by
  have hlo : IsFusible (F - 2 * gapOf F) := by
    rw [two_gapOf]
    exact (fusH_hmax hF).sub (hmax_pos hF h0)
  obtain ⟨G, hG⟩ : ∃ G, IsBase ρ G := exists_pred (t := ρ - 1) (by linarith [hlo.nonneg, hW.1])
  obtain ⟨p, hp⟩ := cell_iv hG
  exact ⟨G, _, hW, hG, p, hp, rfl⟩

/-- A first stopping prefix: every departure is from a frame whose window
lies above `b`, and whose next top is still strictly above `b`. -/
inductive EntryPrefix (b : ℚ) : ℚ → ℚ → ℕ → ℚ → ℚ → Prop where
  | nil (F ρ : ℚ) : EntryPrefix b F ρ 0 F ρ
  | cons {F ρ G σ Y t : ℚ} {j : ℕ} :
      Step F ρ G σ → b ≤ F + 1 - 2 * gapOf F → b < G + 1 →
      EntryPrefix b G σ j Y t → EntryPrefix b F ρ (j + 1) Y t

theorem EntryPrefix.chain {b F ρ Y t : ℚ} {j : ℕ} (hc : EntryPrefix b F ρ j Y t) :
    Chain F ρ j Y t := by
  induction hc with
  | nil => exact .nil _ _
  | cons hs _ _ _ ih => exact .cons hs ih

private theorem stop {b u F ρ : ℚ} (hb : 1 ≤ b) (hIH : IH u) (hF : IsFusible F)
    (hρ : IsFusible ρ) (hW : InW F ρ) (hρu : ρ < u) (hbF : b < F + 1) :
    ∃ j Y t, EntryPrefix b F ρ j Y t ∧
      (InW Y b ∨ ∃ G σ, Step Y t G σ ∧ b = G + 1 ∧ b = Y + 1 - 2 * gapOf Y) := by
  induction h : hmax ρ using Nat.strong_induction_on generalizing F ρ with
  | _ k ih =>
    by_cases he : F + 1 - 2 * gapOf F < b
    · exact ⟨0, F, ρ, .nil _ _, Or.inl ⟨he, hbF⟩⟩
    obtain ⟨G, σ, hs⟩ := step_exists hF (by linarith) hW
    obtain ⟨hG, hσ, hWs, hlt, hh, hlo, -⟩ := hs.out hIH hF hρ hρu
    rcases lt_or_ge b (G + 1) with hbg | hbg
    · obtain ⟨j, Y, t, hc, he'⟩ := ih (hmax σ) (by omega) hG hσ hWs (hlt.trans hρu) hbg rfl
      exact ⟨j + 1, Y, t, .cons hs (le_of_not_gt he) hbg hc, he'⟩
    · exact ⟨0, F, ρ, .nil _ _, Or.inr ⟨G, σ, hs, by linarith, by linarith⟩⟩

private theorem high_window {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) :
    InW x r ∧ r < uOf x n r ∧ b < uOf x n r ∧ b < x + 1 ∧ 1 ≤ b := by
  have hH := H_le_gap x hS.hn
  have hp : (0 : ℚ) < 1 / 2 ^ (hmax x + n) := by positivity
  have hg := gapOf_pos x
  have hru : r < uOf x n r := by unfold uOf; linarith [hS.hrhi]
  obtain ⟨hz, hz0, hzns⟩ := runlim_ns hS.hx
  have hz1 := R2.limit_ge_one hz hz0 hzns
  exact ⟨⟨by linarith [hS.hrlo], hS.hrhi⟩, hru, by linarith [hS.hbw],
    by linarith [hS.hbw, hS.hrhi], by linarith [hS.hza, hS.hab]⟩

/-- Every HIGH split stops at its first ordinary entry or at an open bottom
of the canonical chain of `r`. The bottom is also the next frame's top. -/
theorem entry_or_bottom {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r)) :
    ∃ j F ρ, EntryPrefix b x r j F ρ ∧
      (InW F b ∨ ∃ G σ, Step F ρ G σ ∧ b = G + 1 ∧ b = F + 1 - 2 * gapOf F) := by
  obtain ⟨hW, hru, -, hbF, hb⟩ := high_window hS
  exact stop hb hIH hS.hx hS.hr hW hru hbF

private theorem pw_closed {D : ℚ} (hD : D ≤ 2) : Pw 2 D := by
  intro i hi
  have hi0 : i ≤ 0 := by
    by_contra! h
    have hp : (2 : ℚ) ≤ 2 ^ i := by
      simpa using zpow_le_zpow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ i by omega)
    have hz : cnt D i = 0 := by
      unfold cnt
      have hc : ⌈D / (2 : ℚ) ^ i⌉ ≤ 1 := Int.ceil_le.mpr (by
        simpa using (div_le_one (zpow_pos (by norm_num) i)).2 (hD.trans hp))
      have : (⌈D / (2 : ℚ) ^ i⌉ - 1).toNat = 0 := by omega
      rw [this, pc_zero]
    omega
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, i = -(s : ℤ) := ⟨(-i).toNat, by omega⟩
  rw [show -(s : ℤ) - 1 = -((s + 1 : ℕ) : ℤ) by push_cast; ring, cnt_neg, cnt_neg]
  have hceil (k : ℕ) : ⌈(2 : ℚ) * 2 ^ k⌉ = ((2 ^ (k + 1) : ℕ) : ℤ) := by
    rw [show (2 : ℚ) * 2 ^ k = (((2 ^ (k + 1) : ℕ) : ℤ) : ℚ) by push_cast; ring, Int.ceil_intCast]
  have h1 : (⌈(2 : ℚ) * 2 ^ (s + 1)⌉ - 1).toNat = 2 ^ (s + 2) - 1 := by
    rw [hceil, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub (Nat.one_le_two_pow (n := s + 2)), Int.toNat_natCast]
  have h2 : (⌈D * 2 ^ s⌉ - 1).toNat < 2 ^ (s + 1) := by
    have hh := Int.ceil_mono (mul_le_mul_of_nonneg_right hD (show (0 : ℚ) ≤ 2 ^ s by positivity))
    rw [hceil] at hh
    have := Nat.one_le_two_pow (n := s + 1)
    omega
  rw [h1, pc_pow_sub_one]
  have := UpperRange.pc_lt_pow _ _ h2
  omega

/-- At any closed lower window endpoint, including an open bottom of the
chain, the upper part is bounded by the residual's height. -/
theorem upper_bottom {x r a b F ρ : ℚ} {n j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hc : Chain x r j F ρ) (hb : b = F + 1 - 2 * gapOf F) : hmax b + j ≤ hmax r := by
  obtain ⟨hW, hru, hbu, -, -⟩ := high_window hS
  obtain ⟨hF, hρ, hWρ, hρu, hh⟩ := hc.exact hIH hS.hx hS.hr hW hru
  have hg := gapOf_pos F
  have hb2 : Edef F b = 2 := by rw [hb]; unfold Edef; field_simp; ring
  have hD : Edef F ρ ≤ 2 := by unfold Edef; rw [div_le_iff₀ hg]; linarith [hWρ.1]
  have hp : Pw (Edef F b) (Edef F ρ) := hb2 ▸ pw_closed hD
  have := MonP.main hIH F hF b ρ hS.hb hρ hWρ (by linarith) (Or.inr hb.ge) hbu hρu hp
  omega

-- Strong R2 in the cutoff range: the two families land at 3/2 and 13/8.
private theorem r2_range {y : ℚ} (hy : IsFusible y) (hy0 : 0 < y) (hns : ¬ IsSucc y)
    (hy1 : y ≠ 1) (hycut : y < 13 / 8) (ht : IsFusible (y + 4 * gapOf y)) :
    hmax (y + 4 * gapOf y) ≤ hmax y + 1 := by
  rcases LimFacts.limits_below_thirteen_eighths.mp ⟨hy, hy0, hns, hycut⟩ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi : i ≠ 0 := by rintro rfl; exact hy1 (by norm_num [LimFacts.Y])
    have hh := (LimFacts.Y_facts i).2.2.2
    have he : LimFacts.Y i + 4 * gapOf (LimFacts.Y i) = 3 / 2 := by
      rw [gapOf_eq, hh, LimFacts.Y, show 2 + i + 1 = (i + 1) + 2 by omega, pow_add (2 : ℚ) (i + 1) 2]
      field_simp; ring
    rw [he, RangeC.hmax_three_halves, hh]
    omega
  · have hh := (LimFacts.X_facts i).2.2.2
    have he : LimFacts.X i + 4 * gapOf (LimFacts.X i) = 13 / 8 := by
      rw [gapOf_eq, hh, LimFacts.X, show 4 + i + 1 = (i + 3) + 2 by omega, pow_add (2 : ℚ) (i + 3) 2]
      field_simp; ring
    rw [he] at ht ⊢
    have hk := lemmaH ht 3 3 (by decide) (by decide) (by norm_num)
    have hd : pc 3 + Nat.log 2 3 = 3 := by decide
    rw [hh]
    omega

private theorem fa_half {a : ℚ} (ha : IsFusible a) (h2 : a < 3 / 2) :
    ∃ N K : ℕ, (2 - a) / (1 / 4) = (N : ℚ) / 2 ^ K ∧ pc N ≤ 3 := by
  obtain ⟨k, hk⟩ := rep_two_sub ha (by linarith)
  obtain ⟨N, hN, hn⟩ := hk (k + 2) (by omega)
  have e : 2 - a = (N : ℚ) / 2 ^ (k + 2) := by rw [hn]; field_simp
  have hn' : 2 ^ (k + 1) ≤ N := by
    have hp : (0 : ℚ) < 2 ^ (k + 1) := by positivity
    have : (2 : ℚ) ^ (k + 1) ≤ N := by rw [hn, pow_succ (2 : ℚ) (k + 1)]; nlinarith
    exact_mod_cast this
  have hl := Nat.log_mono_right (b := 2) hn'
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  have hfa := fa_good ha (by linarith) (k + 2) N hN e
  unfold fv at hfa
  refine ⟨N, k, ?_, by omega⟩
  rw [e, pow_add]; norm_num; ring

private theorem fa_one {a : ℚ} (ha : IsFusible a) (hlo : 3 / 2 ≤ a) (hhi : a < 7 / 4) :
    ∃ N K : ℕ, (7 / 4 - a) / (1 / 8) = (N : ℚ) / 2 ^ K ∧ pc N ≤ 3 := by
  obtain ⟨k, hk⟩ := rep_two_sub ha (by linarith)
  obtain ⟨N, hN, hn⟩ := hk (k + 3) (by omega)
  have e : 2 - a = (N : ℚ) / 2 ^ (k + 3) := by rw [hn]; field_simp
  have hp : (0 : ℚ) < 2 ^ (k + 1) := by positivity
  have hlo' : 2 ^ (k + 1) ≤ N := by
    have : (2 : ℚ) ^ (k + 1) ≤ N := by rw [hn, show k + 3 = k + 1 + 2 by omega, pow_add (2 : ℚ) (k + 1) 2]; norm_num; nlinarith
    exact_mod_cast this
  have hhi' : N ≤ 2 * 2 ^ (k + 1) := by
    have : (N : ℚ) ≤ 2 * 2 ^ (k + 1) := by
      rw [hn, show k + 3 = k + 1 + 2 by omega, pow_add (2 : ℚ) (k + 1) 2]; norm_num; nlinarith
    exact_mod_cast this
  have hl := Nat.log_mono_right (b := 2) hlo'
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  have hfa := fa_good ha (by linarith) (k + 3) N hN e
  unfold fv at hfa
  let M := N - 2 ^ (k + 1)
  have hNM : N = 2 ^ (k + 1) * 1 + M := by dsimp [M]; omega
  have hpc : pc M ≤ 3 := by
    rcases lt_or_ge M (2 ^ (k + 1)) with h | h
    · have hs := pc_split (k + 1) 1 M h
      rw [← hNM, pc_one] at hs
      omega
    · have he : M = 2 ^ (k + 1) := by dsimp [M] at *; omega
      rw [he, pc_pow]; decide
  have hcat : (N : ℚ) = 2 ^ (k + 1) + M := by exact_mod_cast (show N = 2 ^ (k + 1) + M by omega)
  refine ⟨M, k, ?_, hpc⟩
  rw [hcat, show k + 3 = k + 1 + 2 by omega, pow_add (2 : ℚ) (k + 1) 2,
    pow_succ (2 : ℚ) k] at e
  field_simp at e ⊢
  nlinarith

/-- The reflection region for arbitrary successor-only entry. Unlike the
frame-one region, its upper half can reach the whole band below `y + 6G`. -/
private theorem succ_region {y a : ℚ} (hy : IsFusible y) (hy0 : 0 < y) (ha : IsFusible a)
    (hlo : y + 2 * gapOf y ≤ a) (hhi : a < y + 6 * gapOf y) (hay : a < y + 1)
    (hycut : y < 13 / 8) :
    ∃ N K : ℕ, (y + 6 * gapOf y - a) / gapOf y = (N : ℚ) / 2 ^ K ∧ pc N ≤ 3 := by
  by_cases hyh : y = 1 / 2
  · subst y
    have hg : gapOf (1 / 2 : ℚ) = 1 / 4 := by rw [gapOf_eq, SE1.hmax_half]; norm_num
    obtain ⟨N, K, he, hw⟩ := fa_half ha (by linarith)
    exact ⟨N, K, by rw [hg]; norm_num; exact he, hw⟩
  have hg := gapOf_pos y
  set z := y + 2 * gapOf y with hz
  set p := y + 4 * gapOf y with hp
  by_cases ha4 : a < p
  · obtain ⟨N, K, he, hw, -⟩ := UpperRange.u0_region hy hy0 ha hlo ha4
    refine ⟨2 ^ (K + 1) + N, K, ?_, ?_⟩
    · push_cast; rw [pow_succ]; field_simp at he ⊢; nlinarith
    · have hw' := pc_add (2 ^ (K + 1)) N
      rw [pc_pow] at hw'; omega
  have ha4 : p ≤ a := le_of_not_gt ha4
  by_cases hy1 : y = 1
  · subst y
    rw [R2.gapOf_one] at hp hhi
    obtain ⟨N, K, he, hw⟩ := fa_one ha (by linarith) (by linarith)
    exact ⟨N, K, by rw [R2.gapOf_one]; norm_num; exact he, hw⟩
  obtain ⟨hzF, hz0, hzns, hzh, hzcase⟩ := kz hy hy0
  change IsFusible z at hzF
  change 0 < z at hz0
  change ¬ IsSucc z at hzns
  rcases lt_or_ge (hmax y) (hmax z) with h | h
  · change hmax z ≤ hmax y + 1 at hzh
    have hh' : hmax z = hmax y + 1 := by omega
    have hgz := gap_half hh'
    have ep : z + 4 * gapOf z = p := by rw [hgz, hz, hp]; ring
    have hpF : IsFusible p := ep ▸ chain_top_fus hzF hz0 hzns
    have hpns : ¬ IsSucc p := ep ▸ chain_top_ns hzF hz0 hzns
    have hyns := (hzcase hh').resolve_right hyh
    have hph : hmax p ≤ hmax y + 1 := r2_range hy hy0 hyns hy1 hycut hpF
    rcases eq_or_lt_of_le hph with hq' | hq'
    · have e := gap_half hq'
      obtain ⟨i, j, hj, -⟩ := chain_mem hpF (by linarith) hpns ha ha4 (by rw [e]; linarith)
      refine ⟨2 ^ j + 1, i + j, ?_, by have := pc_add (2 ^ j) 1; rw [pc_pow, pc_one] at this; omega⟩
      rw [hj, e]; push_cast; rw [pow_add]; field_simp; nlinarith
    · rcases eq_or_lt_of_le (show hmax p ≤ hmax y by omega) with hq'' | hq''
      · have e := gap_eq' hq''
        obtain ⟨j, hj, -⟩ := run_mem hpF ha ha4 (by rw [e]; linarith)
        refine ⟨2, j, ?_, by decide⟩
        rw [hj, e, hp]; field_simp; ring
      · have e := gap_two_le (show hmax p + 1 ≤ hmax y by omega)
        have hpA : p = a := by
          apply le_antisymm ha4
          by_contra! hlt
          exact gap hpF a ha ⟨hlt, by change a < p + gapOf p; linarith⟩
        refine ⟨2, 0, ?_, by decide⟩
        rw [← hpA, hp]; norm_num; field_simp; ring
  · rcases eq_or_lt_of_le h with h | h
    · have e := gap_eq' h
      have ep : z + 2 * gapOf z = p := by rw [e, hz, hp]; ring
      obtain ⟨hpF, hp0, hpns⟩ := runlim_ns hzF
      rw [ep] at hpF hp0 hpns
      have hph := lim_full hzF hz0 hzns
      rw [ep, h] at hph
      have hgp := gap_half hph
      obtain ⟨i, j, hj, -⟩ := chain_mem hpF hp0 hpns ha ha4 (by rw [hgp]; linarith)
      refine ⟨2 ^ j + 1, i + j, ?_, by have := pc_add (2 ^ j) 1; rw [pc_pow, pc_one] at this; omega⟩
      rw [hj, hgp]; push_cast; rw [pow_add]; field_simp; nlinarith
    · have e := gap_two_le (show hmax z + 1 ≤ hmax y by omega)
      have ez : gapOf z = 2 * gapOf y := by
        rcases eq_or_lt_of_le (show hmax z + 1 ≤ hmax y by omega) with he | he
        · exact gap_two he
        · have h4 := gap_four_le (show hmax z + 2 ≤ hmax y by omega)
          exfalso
          exact gap hzF a ha ⟨by linarith, by change a < z + gapOf z; linarith⟩
      obtain ⟨j, hj, -⟩ := run_mem hzF ha (by linarith) (by rw [ez]; linarith)
      refine ⟨4, j, ?_, by decide⟩
      rw [hj, ez, hz]; field_simp; ring

private theorem cnt_succ_target {D : ℚ} (j m : ℕ) (hj : 1 ≤ j) (hD0 : 0 < D)
    (hD1 : D ≤ 1 / 2 ^ m) (i : ℤ) (hi : 1 ≤ cnt D i) :
    cnt (2 ^ (j + 1) + 2 + 1 / 2 ^ m + D) i = cnt D i + 3 := by
  obtain ⟨hilt, -⟩ := UpperRange.cnt_target m hD0 hD1 i hi
  let A : ℕ := 2 ^ (m + j + 1) + 2 ^ (m + 1) + 1
  have hA : pc A = 3 := by
    dsimp [A]
    rw [pc_two_pow_add (m + j + 1) (m + 1) 1 (by omega) (Nat.one_lt_two_pow (by omega)), pc_one]
  have hDm : D * 2 ^ m ≤ 1 := (le_div_iff₀ (by positivity)).mp hD1
  have e : (2 : ℚ) ^ (j + 1) + 2 + 1 / 2 ^ m + D =
      ((A : ℚ) + D * 2 ^ m) * 2 ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    dsimp [A]; push_cast
    rw [show m + j + 1 = m + (j + 1) by omega, pow_add, pow_succ (2 : ℚ) m]
    field_simp; ring
  rw [e, cnt_mul_zpow, cnt_nat_add _ (by positivity) hDm,
    show (i - -(m : ℤ)).toNat = 0 by omega, pow_zero, Nat.div_one, hA]
  rw [← zpow_natCast, cnt_mul_zpow, show i - -(m : ℤ) - (m : ℤ) = i by ring]
  omega

/-- Ordinary entry after `j` successor steps in the cutoff range. The all-
 successor itinerary is expressed as `x = sj F j`: the windows of these
 successor frames are single cells, so their next bases are forced. -/
theorem upper_succ_entry {x r a b F : ℚ} {n j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hxcut : x < 13 / 8) (hj : 1 ≤ j) (hF : IsFusible F) (hx : x = sj F j)
    (hb : InW F b) : hmax b + j ≤ hmax r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hS.hn; omega⟩
  obtain ⟨hW, hru, hbu, -, hb1⟩ := high_window hS
  obtain ⟨t, ht, hWt, htu, htr, hcnt⟩ := succ_chain hIH hF j r hS.hr hru (hx ▸ hW)
  rw [← hx] at hcnt
  have hxh : hmax x = hmax F + j := by rw [hx, (sj_fus hF j).2]
  have he := gap_pow j hxh
  have hG : gapOf F = 2 ^ j * gapOf x := by rw [he]; field_simp
  have hp := gapOf_pos x
  have hg := gapOf_pos F
  have hn : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hxe : x = F + 2 * gapOf F - 2 * gapOf x := by
    have eg : 2 * gapOf x = (1 / 2 ^ hmax F) / 2 ^ j := by
      rw [two_gapOf, hxh, pow_add]; field_simp
    calc
      x = sj F j := hx
      _ = F + 2 * gapOf F - 2 * gapOf x := by rw [sj_eq, two_gapOf F, eg]
  have hFx : F ≤ x := by nlinarith
  have hH : (1 : ℚ) / 2 ^ (hmax x + (m + 1)) = gapOf x / 2 ^ m := by
    rw [gapOf_eq, show hmax x + (m + 1) = (hmax x + 1) + m by omega, pow_add]
    field_simp
  have hh := hS.hsum
  rw [hH] at hh
  have ha_hi : a < F + 6 * gapOf F := by
    have hH0 : (0 : ℚ) < gapOf x / 2 ^ m := by positivity
    linarith [hb.1, hS.hrhi]
  obtain ⟨N, K, hC, hw⟩ := succ_region hF (by linarith [hb.2]) hS.ha
    (by linarith [hS.hza]) ha_hi (lt_of_le_of_lt hS.hab hb.2) (hFx.trans_lt hxcut)
  let D := Edef x r
  let X := (F + 1 - b) / gapOf x
  have hD0 : 0 < D := div_pos (by linarith [hS.hrhi]) hp
  have hD1 : D ≤ 1 / 2 ^ m := by
    dsimp [D, Edef]; rw [div_le_iff₀ hp, div_mul_eq_mul_div, one_mul]
    have hrlo := hS.hrlo
    rw [hH] at hrlo
    linarith
  have hX0 : 0 < X := div_pos (by linarith [hb.2]) hp
  have hs : X + ((2 ^ j * N : ℕ) : ℚ) / 2 ^ K = 2 ^ (j + 1) + 2 + 1 / 2 ^ m + D := by
    have hc' : ((2 ^ j * N : ℕ) : ℚ) / 2 ^ K = (F + 6 * gapOf F - a) / gapOf x := by
      push_cast; rw [mul_div_assoc, ← hC, hG]; field_simp
    have hkey : (F + 1 - b) + (F + 6 * gapOf F - a) =
        2 * gapOf F + 2 * gapOf x + gapOf x / 2 ^ m + (x + 1 - r) := by linarith
    rw [hc']; dsimp [X, D, Edef]; rw [← add_div, hkey, hG, pow_succ]
    field_simp
  have hw' : pc (2 ^ j * N) ≤ 3 := by rwa [pc_pow_mul]
  have heX : Edef F b = X / 2 ^ j := by
    dsimp [X, Edef]; rw [hG, div_div, mul_comm (gapOf x)]
  change ∀ i, cnt (Edef F t) i = cnt D i - j at hcnt
  have hP : Pw (Edef F b) (Edef F t) := by
    intro i hi
    rw [hcnt] at hi ⊢
    rw [heX, cnt_scale, show i - 1 + (j : ℤ) = i + (↑(j - 1) : ℤ) by
      rw [Nat.cast_sub hj]; push_cast; ring]
    have hle := cnt_le_add D i (j - 1)
    have hi' : 1 ≤ cnt D (i + (↑(j - 1) : ℤ)) := by omega
    have hsub := cnt_add_dyadic X hX0 (2 ^ j * N) K (i + (↑(j - 1) : ℤ))
    rw [hs, cnt_succ_target j m hj hD0 hD1 _ hi'] at hsub
    omega
  have := MonP.monP _ hIH F hF b t hS.hb ht hb hWt hbu htu hP
  omega

/-- The remaining `HighUpper21` cases must be ordinary entries with a
non-successor departure. Frame zero, open bottoms and successor-only chains
are already bounded, without using the GAP-A2 corner exclusion. -/
theorem upper_or_limit_entry {x r a b : ℚ} {n : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hxcut : x < 13 / 8) :
    hmax b ≤ hmax r ∨ ∃ j F ρ, EntryPrefix b x r j F ρ ∧ InW F b ∧
      ∃ i G σ, i < j ∧ Chain x r i G σ ∧ ¬ IsSucc G := by
  obtain ⟨j, F, ρ, hc, hb | ⟨G, σ, _, _, he⟩⟩ := entry_or_bottom hS hIH
  swap
  · left
    have := upper_bottom hS hIH hc.chain he
    omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · cases hc
    exact Or.inl (UpperRange.upperU0 hS hIH hb.1.le)
  by_cases hs : ∀ i G σ, i < j → Chain x r i G σ → IsSucc G
  · left
    obtain ⟨hW, hru, -, -, -⟩ := high_window hS
    have hF := (hc.chain.exact hIH hS.hx hS.hr hW hru).1
    have := upper_succ_entry hS hIH hxcut hj hF (hc.chain.succ_run hS.hx hs) hb
    omega
  · push Not at hs
    exact Or.inr ⟨j, F, ρ, hc, hb, hs⟩

end FusibleNumber.UpperChain
