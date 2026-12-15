module

public import Mathlib
public import ErdosRothschild.UpperEstimate
public import ErdosRothschild.Statement
public import ErdosRothschild.HostBounds

@[expose] public section

/-!
# Conjecture 1.14 from `Hyp52 r ∧ Upper r` for every `r ≥ 2`

Per residue `j < r` at the peak `Ls` (the `j = r` case is moved to `j = 0`):
`B d ≤ X d` from `h* ≤ N ≤ F ≤ Fmax` along the balanced sizes (no stability), and for every extremal
host `a d · X d ≤ f`, with `a d · X d ≤ (1 - γ) f` off the winning orbit (`Hyp52`, `Upper`, `norm_main`).
`a → 1`, `B → f > 0` exclude the second bound eventually and squeeze `X` between `B` and `f / a`.
No limit of `X` is used to prove `B ≤ X`; only `N ≤ F` (never `F ≤ N`) is used.
-/

namespace ErdosRothschild.Assembly

open ErdosRothschild Filter Topology

/-- `a(n) = 1 - 2^(-ε n)` along `n = r d + j` tends to `1`. -/
theorem a_tendsto {ε : ℝ} (hε : 0 < ε) (r j : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun d : ℕ => 1 - (2 : ℝ) ^ (-(ε * ((r * d + j : ℕ) : ℝ)))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun d : ℕ => r * d + j) atTop atTop :=
    tendsto_atTop_mono (fun d => show d ≤ r * d + j by nlinarith) tendsto_id
  have h1 : Tendsto (fun d : ℕ => ((r * d + j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h0
  have h2 : Tendsto (fun d : ℕ => -(ε * ((r * d + j : ℕ) : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hε)
  have h3 := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp h2
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  rw [sub_zero] at h4
  exact h4

/-- **Lower bound, no stability.** Eventually `h*(mbal)/2^t ≤ Fmax/2^t` along `n = r d + j`. -/
theorem lower_le {r j L : ℕ} (hj : j < r) (hL : L ≤ r) :
    ∀ᶠ d in atTop,
      ((Normalisation.hStar L (Normalisation.mbal r j L d) / 2 ^ SimpleGraph.turanNumber (r * d + j) r : ℚ) : ℝ) ≤
        (Fmax (r + 1) (r * d + j) : ℝ) / 2 ^ SimpleGraph.turanNumber (r * d + j) r := by
  filter_upwards [HostCount.hStar_le_N_mbal (r := r) j L, eventually_ge_atTop 1] with d hle hd
  have hs := Normalisation.mbal_sum (r := r) (j := j) (L := L) hj.le hL hd
  have hc : Fintype.card (Σ o : Option (Fin r), Fin (sz L (Normalisation.mbal r j L d) o)) = r * d + j := by
    rw [card_host]; unfold Normalisation.M at hs; omega
  have h1 := HostCount.N_le_F L (Normalisation.mbal r j L d)
  have h2 := F_le_Fmax (r + 1) hc (host L (Normalisation.mbal r j L d))
  have h3 : Normalisation.hStar L (Normalisation.mbal r j L d) ≤ (Fmax (r + 1) (r * d + j) : ℚ) :=
    hle.trans (by exact_mod_cast h1.trans h2)
  have h3R : ((Normalisation.hStar L (Normalisation.mbal r j L d) : ℚ) : ℝ) ≤ (Fmax (r + 1) (r * d + j) : ℝ) := by
    exact_mod_cast h3
  push_cast
  exact div_le_div_of_nonneg_right h3R (by positivity)

/-- Both goals for one residue `j < r` at its peak. -/
theorem goals_lt {r j Ls : ℕ} (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j Ls)
    (h52 : Hyp52 r) (hU : Upper r) : GoalExt r j Ls ∧ GoalLim r j Ls := by
  obtain ⟨Ls', γ, h2', hle', hγ0, hγ1, hpeak', hnorm⟩ := Normalisation.norm_main hr hj
  obtain rfl : Ls' = Ls := peak_unique ⟨h2', hle', hpeak'⟩ hp
  obtain ⟨n0, _C, h52⟩ := h52
  obtain ⟨N0, ε, hε, hU⟩ := hU
  set f : ℝ := ((Optimisation.f r j Ls' : ℚ) : ℝ) with hf_def
  have hf : 0 < f := by
    have := Optimisation.f_pos (r := r) (j := j) (by omega) hj.le Ls'
    rw [hf_def]; exact_mod_cast this
  set T : ℕ → ℝ := fun d => (2 : ℝ) ^ SimpleGraph.turanNumber (r * d + j) r with hT_def
  set X : ℕ → ℝ := fun d => (Fmax (r + 1) (r * d + j) : ℝ) / T d with hX_def
  set a : ℕ → ℝ := fun d => 1 - (2 : ℝ) ^ (-(ε * ((r * d + j : ℕ) : ℝ))) with ha_def
  set B : ℕ → ℝ := fun d =>
    ((Normalisation.hStar Ls' (Normalisation.mbal r j Ls' d) / 2 ^ SimpleGraph.turanNumber (r * d + j) r : ℚ) : ℝ)
    with hB_def
  have hT : ∀ d, 0 < T d := fun d => by positivity
  have ha : Tendsto a atTop (𝓝 1) := a_tendsto hε r j (by omega)
  have hB : Tendsto B atTop (𝓝 f) := Normalisation.hStar_limit hj hle'
  have hBX : ∀ᶠ d in atTop, B d ≤ X d := lower_le hj hle'
  have ha0 : ∀ᶠ d in atTop, 0 < a d := ha.eventually (lt_mem_nhds one_pos)
  -- every large extremal host: `a X ≤ f`, and it has the winning shape or `a X ≤ (1 - γ) f`
  have key : ∀ᶠ d in atTop, ∀ G : SimpleGraph (Fin (r * d + j)),
      F (r + 1) G = Fmax (r + 1) (r * d + j) →
      a d * X d ≤ f ∧ (WinShape r Ls' G ∨ a d * X d ≤ (1 - (γ : ℝ)) * f) := by
    filter_upwards [eventually_gt_atTop n0, eventually_ge_atTop N0] with d hd1 hd2 G hG
    have hdn : d ≤ r * d + j := by nlinarith
    obtain ⟨L, m, hL2, hL, hLm, hsp, ⟨e⟩⟩ := (h52 (r * d + j) (by omega)).1 G hG
    have hcard := card_of_iso e
    rw [Fintype.card_fin] at hcard
    have hFh : F (r + 1) (host L m) = Fmax (r + 1) (r * d + j) := by
      rw [← F_iso (r + 1) e]; exact hG
    have hup := hU (r * d + j) (by omega) L m hcard hL2 hL hLm hFh
    have hsum : Normalisation.M m + L = r * d + j := by unfold Normalisation.M; omega
    obtain ⟨hdom, -, hgap⟩ := hnorm d L m hsum hL2 hL (fun i t => by have := hsp i t; omega)
    have haX : a d * X d ≤ (Normalisation.h L m : ℝ) / T d := by
      rw [hX_def, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hup (hT d).le
    have hdomR : (Normalisation.h L m : ℝ) / T d ≤ f := by
      have := (Rat.cast_le (K := ℝ)).2 hdom
      push_cast at this; exact this
    refine ⟨haX.trans hdomR, ?_⟩
    by_cases horb : L = Ls' ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, (m i : ℤ) = d + Optimisation.bal r j Ls' (σ i)
    · obtain ⟨rfl, σ, hσ⟩ := horb
      refine Or.inl ⟨m, fun i h => ?_, ⟨e⟩⟩
      have h1 := BoxDominance.bal_spread r j L (σ i) (σ h)
      have h2 := hσ i
      have h3 := hσ h
      omega
    · right
      have := (Rat.cast_le (K := ℝ)).2 (hgap horb)
      push_cast at this
      exact haX.trans this
  -- the off-orbit bound is eventually impossible
  have haB : Tendsto (fun d => a d * B d) atTop (𝓝 f) := by
    simpa using ha.mul hB
  have hγf : (1 - (γ : ℝ)) * f < f := by
    have : (0 : ℝ) < γ := by exact_mod_cast hγ0
    nlinarith
  have hev : ∀ᶠ d in atTop, (1 - (γ : ℝ)) * f < a d * B d := haB.eventually (lt_mem_nhds hγf)
  have hExt : ∀ᶠ d in atTop, ∀ G : SimpleGraph (Fin (r * d + j)),
      F (r + 1) G = Fmax (r + 1) (r * d + j) → WinShape r Ls' G := by
    filter_upwards [key, hBX, hev, ha0] with d hk hbx hv hpos G hG
    rcases (hk G hG).2 with hw | hle
    · exact hw
    · exfalso
      have := mul_le_mul_of_nonneg_left hbx hpos.le
      linarith
  refine ⟨?_, ?_⟩
  · -- GoalExt: from eventual `d` to all large `n ≡ j [MOD r]`
    obtain ⟨D, hD⟩ := eventually_atTop.1 hExt
    refine ⟨r * D, fun n hn hmod G => ?_⟩
    have hnr : n % r = j := by rw [hmod]; exact Nat.mod_eq_of_lt hj
    obtain ⟨d, hd, rfl⟩ : ∃ d, D ≤ d ∧ n = r * d + j := by
      refine ⟨n / r, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hn), ?_⟩
      rw [← hnr]; exact (Nat.div_add_mod n r).symm
    constructor
    · exact hD d hd G
    · intro hw
      obtain ⟨G', hG'⟩ := Fmax_attained (r + 1) (r * d + j)
      obtain ⟨φ⟩ := winShape_unique (by omega) rfl hw (hD d hd G' hG')
      rw [F_iso (r + 1) φ]; exact hG'
  · -- GoalLim: squeeze `B ≤ X ≤ f / a`
    have hXu : ∀ᶠ d in atTop, X d ≤ f / a d := by
      filter_upwards [key, ha0] with d hk hpos
      obtain ⟨G, hG⟩ := Fmax_attained (r + 1) (r * d + j)
      rw [le_div_iff₀ hpos, mul_comm]
      exact (hk G hG).1
    have hfa : Tendsto (fun d => f / a d) atTop (𝓝 f) := by
      have h := (tendsto_const_nhds (x := f)).div ha one_ne_zero
      rw [div_one] at h
      exact h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hB hfa hBX hXu

/-- **Assembly.** Conjecture 1.14 (`k = r + 1`) follows from `Hyp52 r ∧ Upper r` for every `r ≥ 2`.
The hypotheses are only used at `r ≥ 2` (`Hyp52 0` and `Hyp52 1` are false). -/
theorem conj114_of_upper (H : ∀ r, 2 ≤ r → Hyp52 r ∧ Upper r) : Conj114 := by
  rw [conj_iff]
  intro r j Ls hr hj hp
  rcases hj.lt_or_eq with hlt | rfl
  · exact goals_lt hr hlt hp (H r hr).1 (H r hr).2
  · rw [goalExt_r_iff, goalLim_r_iff hp.2.1]
    exact goals_lt hr (by omega) (peak_r_iff.1 hp) (H j hr).1 (H j hr).2

end ErdosRothschild.Assembly
