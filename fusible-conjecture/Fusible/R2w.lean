module
public import Fusible.SE1Struct
public import Fusible.SE1Main

@[expose] public section

/-!
# Weak R2, and the closed GAP-A2 corner

`R2w`: for a limit `y` (fusible, `y > 0`, not a successor), `h(y + 4m(y)) ≤ h(y) + 2`.
(At `y = 1`, `h(3/2) = 4 = h(1) + 2`, so the bound `+ 2` is attained.)

Proof (with target `h(p) ≤ n + 1` for the children, `n = h(y)`):
* `y = 1`: the trees of `3/2` are listed (`child_32`).
* `y > 1`, `n = m + 1 ≥ 3`, `Y = y + 2^-m`, a tree `Y = p ~ o` with `h(p) ≥ n + 2`:
  - WINDOW (`win_of`): with partner `o*`, `ρ = 2Y - 1 - o*`, every fusible `v` with
    `0 < ρ - v < 2^(1-m)` and a valid fusion `v ~ o*` has `ρ - v = 2^-α + 2^-β`, `m ≤ α ≤ β`, `h(v) ≤ β`;
  - CHAIN (`chain`, `start` (C0)-(C3)): pushing `v ↦ v - 2^-h(v)` from a strong start ends at
    (L) `ρ - w = 2^(1-m)`, `h(w) ≥ m - 1`, or (E) `ρ - w = 2^-m + 2^-β` (`β > m`), `h(w) = m`;
  - Cases I/II (partner `o`, `ρ = p`): (L) via `kz` (Lemma Z), the induction hypothesis at a smaller limit,
    or the run lemma; (E) via Lemma X (`limit_fuse_ns`) and the run lemma;
  - Case III (partner `y`): (L) Lemma T (`hmax_add_one`), (E) ENX Cor 2.7 against Cor 2.17.
-/

namespace FusibleNumber.R2

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.SE1

/-! ### Powers of two -/

theorem pw_lt {a b : ℕ} (h : a < b) : (1 : ℚ) / 2 ^ b < 1 / 2 ^ a :=
  one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)

theorem pw_pred {a : ℕ} (h : 1 ≤ a) : (1 : ℚ) / 2 ^ (a - 1) = 2 * (1 / 2 ^ a) := by
  have := pw_two (a - 1); rwa [show a - 1 + 1 = a by omega] at this

theorem pw_inj {a b : ℕ} (h : (1 : ℚ) / 2 ^ a = 1 / 2 ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have := pw_lt hab; linarith
  · exact hab
  · have := pw_lt hab; linarith

/-- A two-digit word `2^-α + 2^-β` (`α ≤ β`) determines `α` and `β`. -/
theorem two_rep {α β α' β' : ℕ} (h1 : α ≤ β) (h2 : α' ≤ β')
    (h : (1 : ℚ) / 2 ^ α + 1 / 2 ^ β = 1 / 2 ^ α' + 1 / 2 ^ β') : α = α' ∧ β = β' := by
  have k1 := pw_le h1
  have k2 := pw_le h2
  have p1 := pw_pos β
  have p2 := pw_pos β'
  have hα : α = α' := by
    rcases lt_trichotomy α α' with h3 | h3 | h3
    · have := pw_le (show α + 1 ≤ α' by omega); have := pw_two α; linarith
    · exact h3
    · have := pw_le (show α' + 1 ≤ α by omega); have := pw_two α'; linarith
  subst hα
  exact ⟨rfl, pw_inj (by linarith)⟩

/-- A three-digit word is not a two-digit word. -/
theorem three_ne {α κ β α' β' : ℕ} (h1 : α < κ) (h2 : κ < β) (h3 : α' ≤ β')
    (h : (1 : ℚ) / 2 ^ α + 1 / 2 ^ κ + 1 / 2 ^ β = 1 / 2 ^ α' + 1 / 2 ^ β') : False := by
  have k1 := pw_le (show α + 1 ≤ κ by omega)
  have k2 := pw_lt (show α + 1 < β by omega)
  have k3 := pw_le h3
  have e1 := pw_two α
  have p1 := pw_pos κ
  have p2 := pw_pos β
  have p3 := pw_pos β'
  have hα : α = α' := by
    rcases lt_trichotomy α α' with h4 | h4 | h4
    · have := pw_le (show α + 1 ≤ α' by omega); have := pw_two α'; linarith
    · exact h4
    · have := pw_le (show α' + 1 ≤ α by omega); have := pw_two α'; linarith
  subst hα
  have h5 : (1 : ℚ) / 2 ^ κ + 1 / 2 ^ β = 1 / 2 ^ β' := by linarith
  have k4 := pw_lt h2
  have e2 := pw_two κ
  rcases le_or_gt κ β' with h6 | h6
  · have := pw_le h6; linarith
  · have := pw_le (show β' + 1 ≤ κ by omega)
    have := pw_two β'
    have := pw_le (show β' ≤ κ by omega)
    -- 1/2^β' ≥ 2 · 2^-κ > 2^-κ + 2^-β
    have : (2 : ℚ) * (1 / 2 ^ κ) ≤ 1 / 2 ^ β' := by
      have := pw_le (show β' + 1 ≤ κ by omega); linarith
    linarith

/-! ### Small facts -/

theorem hmax_one_eq : hmax (1 : ℚ) = 2 := by
  apply le_antisymm hmax_one
  have hF : FusH (1 / 2 : ℚ) 1 := by
    have := fusH_hmax half_fus; rwa [SE1.hmax_half] at this
  have := FusH.fuse _ _ _ _ hF hF (by norm_num)
  norm_num at this
  exact le_hmax this

theorem one_fus : IsFusible (1 : ℚ) := by simpa using add_one IsFusible.zero

theorem one_lim : 0 < (1 : ℚ) ∧ ¬ IsSucc (1 : ℚ) := by
  obtain ⟨-, h1, h2⟩ := runlim_ns IsFusible.zero
  rw [one_eq] at h1 h2
  exact ⟨h1, h2⟩

theorem gapOf_one : gapOf (1 : ℚ) = 1 / 8 := by rw [gapOf_eq, hmax_one_eq]; norm_num

/-- A limit is at least 1. -/
theorem limit_ge_one {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) : 1 ≤ y := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := lt_one_iff hy hc
  rcases k with _ | k
  · rw [hk] at hpos; norm_num at hpos
  · apply hns
    refine ⟨1 - 1 / 2 ^ k, one_sub, ?_⟩
    rw [gapOf_eq, MonP.hmax_one_sub, hk, pow_succ]; field_simp; ring

/-- A limit above 1 has height at least 3. -/
theorem three_le_hmax {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) (h1 : 1 < y) :
    3 ≤ hmax y := by
  have h2 := two_le_hmax hy hpos (ns_form hns)
  by_contra hc
  have he : hmax y = 2 := by omega
  obtain ⟨a, b, i, j, ha, hb, -, hab, hk⟩ := (fusH_hmax hy).inv (by omega)
  have := low_height ha (by omega)
  have := low_height hb (by omega)
  linarith

/-- Lemma T: `h(t + 1) ≥ h(t) + 3` for fusible `t > 0`. -/
theorem hmax_add_one {t : ℚ} (ht : IsFusible t) (hpos : 0 < t) : hmax t + 3 ≤ hmax (t + 1) := by
  set k := hmax t with hk
  have hk1 : 1 ≤ k := hmax_pos ht hpos
  have hT := fusH_hmax ht
  obtain ⟨k', hk', hA⟩ := hT.sub (by omega) |> fun _ => (fusH_hmax ht).sub_high (by omega)
  have hB := hT.add
  have p1 : (1 : ℚ) / 2 ^ k ≤ 1 / 2 := pw_half hk1
  have p2 := pw_two k
  have p3 := pw_pos (k + 1)
  have v1 : |t - 1 / 2 ^ k - (t + 1 / 2 ^ (k + 1))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have v2 : |t - (t + 1 / 2 ^ (k + 1))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have h1 := FusH.fuse _ _ _ _ hA hB v1
  have h2 := FusH.fuse _ _ _ _ hT hB v2
  have v3 : |(t - 1 / 2 ^ k + (t + 1 / 2 ^ (k + 1)) + 1) / 2 - (t + (t + 1 / 2 ^ (k + 1)) + 1) / 2| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have h3 := FusH.fuse _ _ _ _ h1 h2 v3
  have e : ((t - 1 / 2 ^ k + (t + 1 / 2 ^ (k + 1)) + 1) / 2 + (t + (t + 1 / 2 ^ (k + 1)) + 1) / 2 + 1) / 2
      = t + 1 := by linarith
  rw [e] at h3
  have := le_hmax h3
  have : k + 2 ≤ max k' (k + 1) + 1 := by have := le_max_right k' (k + 1); omega
  have : k + 2 ≤ max k (k + 1) + 1 := by have := le_max_right k (k + 1); omega
  have : k + 3 ≤ max (max k' (k + 1) + 1) (max k (k + 1) + 1) + 1 := by
    have := le_max_left (max k' (k + 1) + 1) (max k (k + 1) + 1); omega
  omega

/-- Lemma X: a fusion with a limit child is not a successor. -/
theorem limit_fuse_ns {a b : ℚ} (ha : IsFusible a) (hpos : 0 < a) (hns : ¬ IsSucc a)
    (hb : IsFusible b) (hab : |a - b| < 1) : ¬ IsSucc ((a + b + 1) / 2) := by
  have hll := EnxLimit.leftLim_of_lim ha hpos hns
  have hF := IsFusible.fuse a b ha hb hab
  set d : ℚ := 1 - |a - b| with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hll2 : LeftLim (((a + b + 1) / 2 : ℚ) : ℝ) := by
    intro ε hε
    obtain ⟨q, hq, h1, h2⟩ := hll (min ε (d : ℝ)) (lt_min hε (by exact_mod_cast hd0))
    have hm1 := min_le_left ε (d : ℝ)
    have hm2 := min_le_right ε (d : ℝ)
    have hq1 : q < a := by exact_mod_cast h2
    have hq2 : a - d < q := by
      have : ((a - d : ℚ) : ℝ) < q := by push_cast; linarith
      exact_mod_cast this
    have hqb : |q - b| < 1 := by
      have := le_abs_self (a - b)
      have := neg_abs_le (a - b)
      rw [abs_lt]; constructor <;> linarith
    refine ⟨(q + b + 1) / 2, IsFusible.fuse q b hq hb hqb, ?_, ?_⟩ <;> push_cast <;> linarith
  exact (EnxLimit.lim_of_leftLim hF hll2).2

/-- The run lemma: a fusible within half a run length above `x0` has height at most `h(x0) + 1`. -/
theorem above_run {x0 p : ℚ} (hx : IsFusible x0) (hp : IsFusible p) (h1 : x0 < p)
    (h2 : p - x0 ≤ 1 / 2 ^ (hmax x0 + 1)) : hmax p ≤ hmax x0 + 1 := by
  have hg := gapOf_eq x0
  obtain ⟨j, hj, hh⟩ := run_mem hx hp h1.le (by rw [hg]; have := pw_pos (hmax x0 + 1); linarith)
  rw [hh]
  by_contra hc
  have hj2 : 2 ≤ j := by omega
  have : (1 : ℚ) / 2 ^ j ≤ 1 / 4 := by
    have := pw_le hj2; norm_num at this ⊢; linarith
  rw [hj, hg] at h2
  have := pw_pos (hmax x0 + 1)
  nlinarith

/-- `hmax (1/2) = 1`, so a point of height `≥ 2` is not `1/2`. -/
theorem ne_half {w : ℚ} (h : 2 ≤ hmax w) : w ≠ 1 / 2 := by
  rintro rfl; rw [SE1.hmax_half] at h; omega

/-- Run limit of a successor `w ≠ 1/2`: `h(w + 2m(w)) ≤ h(w)` (from `kz`). -/
theorem kz_succ {w : ℚ} (hw : IsFusible w) (hpos : 0 < w) (hs : IsSucc w) (h2 : 2 ≤ hmax w) :
    hmax (w + 2 * gapOf w) ≤ hmax w := by
  obtain ⟨-, -, -, hle, heq⟩ := kz hw hpos
  by_contra hc
  rcases heq (by omega) with h | h
  · exact h hs
  · exact ne_half h2 h

/-! ### The window and the chain -/

/-- `Win ρ m`: the window lemma read through a partner (see the module doc). -/
def Win (ρ : ℚ) (m : ℕ) : Prop :=
  ∀ v, IsFusible v → 0 < ρ - v → ρ - v < 2 * (1 / 2 ^ m) →
    ∃ α β : ℕ, m ≤ α ∧ α ≤ β ∧ ρ - v = 1 / 2 ^ α + 1 / 2 ^ β ∧ hmax v ≤ β

/-- The two endings (L) and (E) of the chain. -/
def Ends (ρ : ℚ) (m : ℕ) : Prop :=
  ∃ w, IsFusible w ∧ ((ρ - w = 2 * (1 / 2 ^ m) ∧ m - 1 ≤ hmax w) ∨
    (∃ β, m + 1 ≤ β ∧ ρ - w = 1 / 2 ^ m + 1 / 2 ^ β ∧ hmax w = m))

theorem win_of {y o : ℚ} {m : ℕ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y)
    (hm : hmax y = m + 1) (ho : IsFusible o)
    (hV : ∀ v, 0 < (2 * (y + 4 * gapOf y) - 1 - o) - v →
      (2 * (y + 4 * gapOf y) - 1 - o) - v < 2 * (1 / 2 ^ m) → |v - o| < 1) :
    Win (2 * (y + 4 * gapOf y) - 1 - o) m := by
  intro v hv hD0 hD1
  have hval := hV v hD0 hD1
  have hg : gapOf y = 1 / 2 ^ (m + 2) := by rw [gapOf_eq, hm]
  have h4 : 4 * gapOf y = 1 / 2 ^ m := by rw [hg, pow_add]; field_simp; norm_num
  have ht := IsFusible.fuse v o hv ho hval
  obtain ⟨i, j, hij, hh⟩ := chain_mem hy hpos hns ht (by linarith) (by linarith)
  refine ⟨m + i, m + i + j, by omega, by omega, ?_, ?_⟩
  · have e1 : (2 * (y + 4 * gapOf y) - 1 - o) - v = 2 * (y + 4 * gapOf y - (v + o + 1) / 2) := by ring
    rw [e1, hij, hg, pow_add, pow_add, pow_add]; field_simp; ring
  · have := fuse_bound (fusH_hmax hv) ho hval
    omega

/-- The chain ((C1)-(C3)), by induction on `α + β`. -/
theorem chain {ρ : ℚ} {m : ℕ} (hm : 2 ≤ m) (hW : Win ρ m) :
    ∀ s v α β, α + β = s → IsFusible v → m ≤ α → α ≤ β → ρ - v = 1 / 2 ^ α + 1 / 2 ^ β →
      α ≤ hmax v + 1 → (α < β → α ≤ hmax v) → ρ - v < 2 * (1 / 2 ^ m) → Ends ρ m := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro v α β hs hv hmα hαβ hD hs1 hs2 hD8
  have hpα := pw_pos α
  have hpβ := pw_pos β
  obtain ⟨α', β', -, hαβ', hD', hkb'⟩ := hW v hv (by rw [hD]; positivity) hD8
  have hkb : hmax v ≤ β := by
    have := (two_rep hαβ hαβ' (hD.symm.trans hD')).2; omega
  obtain ⟨k, hkdef⟩ : ∃ k, hmax v = k := ⟨_, rfl⟩
  rw [hkdef] at hs1 hs2 hkb
  have hk1 : 0 < k := by omega
  obtain ⟨k', hk', hF'⟩ := (fusH_hmax hv).sub_high (by omega)
  rw [hkdef] at hk' hF'
  have hv' := hF'.isFusible
  have hk'' : k - 1 ≤ hmax (v - 1 / 2 ^ k) := le_trans hk' (le_hmax hF')
  have hD2 : ρ - (v - 1 / 2 ^ k) = 1 / 2 ^ α + 1 / 2 ^ β + 1 / 2 ^ k := by rw [← hD]; ring
  have pm := pw_pos m
  clear hD' hkb' hαβ' α' β'
  rcases lt_or_eq_of_le hαβ with hlt | heq
  · have hka := hs2 hlt
    rcases eq_or_lt_of_le hka with hka | hka
    · -- k = α
      subst hka
      by_cases hαm : α = m
      · subst hαm
        exact ⟨v, hv, Or.inr ⟨β, by omega, hD, hkdef⟩⟩
      · have e : ρ - (v - 1 / 2 ^ α) = 1 / 2 ^ (α - 1) + 1 / 2 ^ β := by
          rw [hD2, pw_pred (show 1 ≤ α by omega)]; ring
        refine ih (α - 1 + β) (by omega) _ (α - 1) β rfl hv' (by omega) (by omega) e (by omega)
          (fun _ => by omega) ?_
        rw [e]
        have := pw_le (show m ≤ α - 1 by omega)
        have := pw_lt (show m < β by omega)
        linarith
    · rcases eq_or_lt_of_le hkb with hkb | hkb
      · -- k = β
        subst hkb
        by_cases hab1 : α + 1 = k
        · subst hab1
          have e : ρ - (v - 1 / 2 ^ (α + 1)) = 1 / 2 ^ α + 1 / 2 ^ α := by
            rw [hD2, pw_two α]; ring
          by_cases hαm : α = m
          · subst hαm
            exact ⟨_, hv', Or.inl ⟨by rw [e]; ring, by omega⟩⟩
          · refine ih (α + α) (by omega) _ α α rfl hv' hmα le_rfl e (by omega)
              (fun h => absurd h (lt_irrefl _)) ?_
            rw [e]
            have := pw_lt (show m < α by omega)
            linarith
        · have e : ρ - (v - 1 / 2 ^ k) = 1 / 2 ^ α + 1 / 2 ^ (k - 1) := by
            rw [hD2, pw_pred (show 1 ≤ k by omega)]; ring
          refine ih (α + (k - 1)) (by omega) _ α (k - 1) rfl hv' hmα (by omega) e (by omega)
            (fun _ => by omega) ?_
          rw [e]
          have := pw_le hmα
          have := pw_lt (show m < k - 1 by omega)
          linarith
      · -- α < k < β: three digits
        exfalso
        have k1 := pw_le hmα
        have k2 := pw_le (show m + 1 ≤ k by omega)
        have k3 := pw_lt (show m + 1 < β by omega)
        have e2 := pw_two m
        obtain ⟨α'', β'', -, h2, h3, -⟩ := hW _ hv' (by rw [hD2]; positivity) (by rw [hD2]; linarith)
        exact three_ne hka hkb h2 (by rw [← h3, hD2]; ring)
  · -- one digit: α = β
    subst heq
    have hαm : m < α := by
      by_contra hc
      have : α = m := by omega
      subst this
      rw [hD] at hD8; linarith
    rcases (show k + 1 = α ∨ k = α by omega) with hk | hk
    · -- k = α - 1
      have e : ρ - (v - 1 / 2 ^ k) = 1 / 2 ^ (α - 1) + 1 / 2 ^ (α - 1) := by
        rw [hD2, show k = α - 1 by omega, pw_pred (show 1 ≤ α by omega)]; ring
      by_cases hαm1 : α - 1 = m
      · exact ⟨_, hv', Or.inl ⟨by rw [e, hαm1]; ring, by omega⟩⟩
      · refine ih (α - 1 + (α - 1)) (by omega) _ (α - 1) (α - 1) rfl hv' (by omega) le_rfl e
          (by omega) (fun h => absurd h (lt_irrefl _)) ?_
        rw [e]
        have := pw_lt (show m < α - 1 by omega)
        linarith
    · -- k = α
      subst hk
      have e : ρ - (v - 1 / 2 ^ k) = 1 / 2 ^ (k - 1) + 1 / 2 ^ k := by
        rw [hD2, pw_pred (show 1 ≤ k by omega)]; ring
      refine ih (k - 1 + k) (by omega) _ (k - 1) k rfl hv' (by omega) (by omega) e (by omega)
        (fun _ => by omega) ?_
      rw [e]
      have := pw_le (show m ≤ k - 1 by omega)
      have := pw_lt hαm
      linarith

/-- The weak start (C0): from `ρ` itself, of height `≥ m + 2`. -/
theorem start {ρ : ℚ} {m : ℕ} (hm : 2 ≤ m) (hW : Win ρ m) (hρ : IsFusible ρ)
    (hK : m + 2 ≤ hmax ρ) : Ends ρ m := by
  obtain ⟨K, hKdef⟩ : ∃ K, hmax ρ = K := ⟨_, rfl⟩
  rw [hKdef] at hK
  have pm := pw_pos m
  have e2 := pw_two m
  obtain ⟨k1, hk1, hF1⟩ := (fusH_hmax hρ).sub_high (by omega)
  rw [hKdef] at hk1 hF1
  have hv1 := hF1.isFusible
  have hh1 : K - 1 ≤ hmax (ρ - 1 / 2 ^ K) := le_trans hk1 (le_hmax hF1)
  have hD1 : ρ - (ρ - 1 / 2 ^ K) = 1 / 2 ^ (K + 1) + 1 / 2 ^ (K + 1) := by
    have := pw_two K; linarith
  have hb1 : ρ - (ρ - 1 / 2 ^ K) < 2 * (1 / 2 ^ m) := by
    have := pw_lt (show m < K by omega); linarith
  by_cases c1 : K ≤ hmax (ρ - 1 / 2 ^ K)
  · exact chain hm hW _ _ (K + 1) (K + 1) rfl hv1 (by omega) le_rfl hD1 (by omega)
      (fun h => absurd h (lt_irrefl _)) hb1
  · set P1 := ρ - 1 / 2 ^ K with hP1
    have hP1h : hmax P1 = K - 1 := by omega
    obtain ⟨k2, hk2, hF2⟩ := (fusH_hmax hv1).sub_high (by omega)
    rw [hP1h] at hk2 hF2
    have hv2 := hF2.isFusible
    have hh2 : K - 1 - 1 ≤ hmax (P1 - 1 / 2 ^ (K - 1)) := le_trans hk2 (le_hmax hF2)
    have pK := pw_pred (show 1 ≤ K by omega)
    have hD2 : ρ - (P1 - 1 / 2 ^ (K - 1)) = 1 / 2 ^ (K - 1) + 1 / 2 ^ K := by rw [hP1]; ring
    by_cases c2 : K - 1 ≤ hmax (P1 - 1 / 2 ^ (K - 1))
    · refine chain hm hW _ _ (K - 1) K rfl hv2 (by omega) (by omega) hD2 (by omega) (fun _ => c2) ?_
      rw [hD2]
      have := pw_le (show m + 1 ≤ K - 1 by omega)
      have := pw_lt (show m + 1 < K by omega)
      have := pw_two m
      linarith
    · exfalso
      set P2 := P1 - 1 / 2 ^ (K - 1) with hP2
      have hP2h : hmax P2 = K - 2 := by omega
      obtain ⟨k3, hk3, hF3⟩ := (fusH_hmax hv2).sub_high (by omega)
      rw [hP2h] at hF3
      have hv3 := hF3.isFusible
      have hD3 : ρ - (P2 - 1 / 2 ^ (K - 2)) = 1 / 2 ^ (K - 2) + 1 / 2 ^ (K - 1) + 1 / 2 ^ K := by
        rw [hP2, hP1]; ring
      have q1 := pw_le (show m ≤ K - 2 by omega)
      have q2 := pw_le (show m + 1 ≤ K - 1 by omega)
      have q3 := pw_lt (show m + 1 < K by omega)
      obtain ⟨α'', β'', -, h2, h3, -⟩ := hW _ hv3 (by rw [hD3]; positivity) (by rw [hD3]; linarith)
      exact three_ne (show K - 2 < K - 1 by omega) (show K - 1 < K by omega) h2 (by rw [← h3, hD3])

/-! ### `y = 1` -/

theorem eq32 {i j m' : ℕ} (h : (1 : ℚ) / 2 ^ m' = 1 / 2 - 1 / 4 * (1 / 2 ^ i) - 1 / 4 * (1 / 2 ^ (i + j))) :
    m' ≤ 3 ∧ i + j ≤ 1 := by
  have pm := pw_pos m'
  have pi := pw_pos i
  have pj := pw_pos j
  have pij := pw_pos (i + j)
  have lij := pw_le (show i ≤ i + j by omega)
  have l0 : (1 : ℚ) / 2 ^ i ≤ 1 := by
    have := pw_le (Nat.zero_le i); rwa [pow_zero, div_one] at this
  have c16 : (1 : ℚ) / 2 ^ 4 = 1 / 16 := by norm_num
  have c8 : (1 : ℚ) / 2 ^ 3 = 1 / 8 := by norm_num
  have c4 : (1 : ℚ) / 2 ^ 2 = 1 / 4 := by norm_num
  have c2 : (1 : ℚ) / 2 ^ 1 = 1 / 2 := by norm_num
  constructor
  · by_contra hc
    have hm4 := pw_le (show 4 ≤ m' by omega)
    rcases Nat.eq_zero_or_pos i with hi | hi
    · have e0 : (1 : ℚ) / 2 ^ i = 1 := by rw [hi]; norm_num
      have e1 : (1 : ℚ) / 2 ^ (i + j) = 1 / 2 ^ j := by rw [hi, zero_add]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have : (1 : ℚ) / 2 ^ j = 1 := by rw [hj]; norm_num
        linarith
      · have := pw_le (show 1 ≤ j by omega); linarith
    · have := pw_le (show 1 ≤ i by omega); linarith
  · by_contra hc
    have h2 := pw_le (show 2 ≤ i + j by omega)
    rcases Nat.eq_zero_or_pos i with hi | hi
    · have e0 : (1 : ℚ) / 2 ^ i = 1 := by rw [hi]; norm_num
      have e1 : (1 : ℚ) / 2 ^ (i + j) = 1 / 2 ^ j := by rw [hi, zero_add]
      have := pw_le (show 2 ≤ j by omega)
      rcases (show m' ≤ 2 ∨ 3 ≤ m' by omega) with hm | hm
      · have := pw_le hm; linarith
      · have := pw_le hm; linarith
    · have := pw_le (show 1 ≤ i by omega)
      rcases (show m' ≤ 1 ∨ 2 ≤ m' by omega) with hm | hm
      · have := pw_le hm; linarith
      · have := pw_le hm; linarith

/-- The children of `3/2` have height at most 3. -/
theorem chain_one_eq {i j : ℕ} {t : ℚ}
    (hij : t = 1 + 4 * (1 / 8) - 4 * (1 / 8) / 2 ^ i + 2 * (1 / 8 / 2 ^ i) * (1 - 1 / 2 ^ j)) :
    t = 3 / 2 - 1 / 4 * (1 / 2 ^ i) - 1 / 4 * (1 / 2 ^ (i + j)) := by
  rw [hij, pow_add]; field_simp; ring

theorem child_32 {a b : ℚ} (ha : IsFusible a) (hb : IsFusible b) (hab : |a - b| < 1)
    (hs : a + b = 2) : hmax a ≤ 3 := by
  have h1F := one_fus
  have h1p := one_lim.1
  have h1ns := one_lim.2
  have hg := gapOf_one
  have habs := abs_lt.mp hab
  rcases lt_or_ge a 1 with ha1 | ha1
  · obtain ⟨m', hm'⟩ := lt_one_iff ha ha1
    rw [hm', MonP.hmax_one_sub]
    obtain ⟨i, j, hij, -⟩ := chain_mem h1F h1p h1ns hb (by rw [hm'] at hs; have := pw_pos m'; linarith)
      (by rw [hg]; linarith)
    rw [hg] at hij
    have e := chain_one_eq hij
    have : (1 : ℚ) / 2 ^ m' = 1 / 2 - 1 / 4 * (1 / 2 ^ i) - 1 / 4 * (1 / 2 ^ (i + j)) := by
      rw [hm'] at hs; linarith
    exact (eq32 this).1
  · rcases lt_or_ge b 1 with hb1 | hb1
    · obtain ⟨i, j, hij, hh⟩ := chain_mem h1F h1p h1ns ha ha1 (by rw [hg]; linarith)
      rw [hh, hmax_one_eq]
      obtain ⟨m', hm'⟩ := lt_one_iff hb hb1
      rw [hg] at hij
      have e := chain_one_eq hij
      have : (1 : ℚ) / 2 ^ m' = 1 / 2 - 1 / 4 * (1 / 2 ^ i) - 1 / 4 * (1 / 2 ^ (i + j)) := by
        rw [hm'] at hs; linarith
      have := (eq32 this).2
      omega
    · have ha1' : a = 1 := by linarith
      rw [ha1', hmax_one_eq]; omega

theorem r2w_one : hmax ((1 : ℚ) + 4 * gapOf 1) ≤ hmax (1 : ℚ) + 2 := by
  rw [gapOf_one, hmax_one_eq]
  have hF : IsFusible ((1 : ℚ) + 4 * (1 / 8)) := by
    have := chain_top_fus one_fus one_lim.1 one_lim.2; rwa [gapOf_one] at this
  apply hmax_le hF
  intro k hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  · obtain ⟨a, b, i, j, ha, hb, hab, he, rfl⟩ := hk.inv h0
    have h1 := child_32 ha.isFusible hb.isFusible hab (by linarith)
    have h2 := child_32 hb.isFusible ha.isFusible (by rwa [abs_sub_comm]) (by linarith)
    have := le_hmax ha
    have := le_hmax hb
    have : max i j ≤ 3 := max_le (by omega) (by omega)
    omega

/-! ### `y > 1` -/

/-- Endings for Cases I and II (partner `o`, `ρ = p`). -/
theorem ends_IorII {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) {m : ℕ}
    (hm : hmax y = m + 1) (hm2 : 2 ≤ m)
    (IH : ∀ P, IsFusible P → 0 < P → ¬ IsSucc P → P < y → hmax (P + 4 * gapOf P) ≤ hmax P + 2)
    {p o : ℚ} (hp : IsFusible p) (ho : IsFusible o)
    (hY : (p + o + 1) / 2 = y + 4 * gapOf y) (hK : m + 1 + 1 < hmax p) (hE : Ends p m)
    (hV8 : ∀ v, 0 < p - v → p - v ≤ 2 * (1 / 2 ^ m) → |v - o| < 1) : False := by
  have hg : gapOf y = 1 / 2 ^ (m + 2) := by rw [gapOf_eq, hm]
  have h4 : 4 * gapOf y = 1 / 2 ^ m := by rw [hg, pow_add]; field_simp; norm_num
  have pm := pw_pos m
  have e2 := pw_two m
  obtain ⟨w, hw, ⟨hpw, hwh⟩ | ⟨β, hβ, hpw, hwh⟩⟩ := hE
  · -- (L)
    have hval := hV8 w (by rw [hpw]; positivity) hpw.le
    have hwo : (w + o + 1) / 2 = y := by linarith
    have hb := fuse_bound (fusH_hmax hw) ho hval
    rw [hwo, hm] at hb
    have hw0 : 0 < w := by
      rcases hw.nonneg.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, hmax_zero] at hwh; omega
    rcases (show hmax w = m - 1 ∨ hmax w = m by omega) with h1 | h1
    · have e : p = w + 2 * gapOf w := by
        rw [two_gapOf, h1, pw_pred (show 1 ≤ m by omega)]; linarith
      have := (kz hw hw0).2.2.2.1
      rw [← e, h1] at this
      omega
    · have e1 : 2 * gapOf w = 1 / 2 ^ m := by rw [two_gapOf, h1]
      by_cases hs : IsSucc w
      · obtain ⟨hx0, hx00, -⟩ := runlim_ns hw
        have hk := kz_succ hw hw0 hs (by omega)
        rw [h1] at hk
        have ep : p = (w + 2 * gapOf w) + 1 / 2 ^ m := by rw [e1]; linarith
        rcases eq_or_lt_of_le hk with hk | hk
        · have e3 : 2 * gapOf (w + 2 * gapOf w) = 1 / 2 ^ m := by rw [two_gapOf, hk]
          have := (kz hx0 hx00).2.2.2.1
          have ep' : w + 2 * gapOf w + 2 * gapOf (w + 2 * gapOf w) = p := by rw [e3]; linarith
          rw [ep', hk] at this
          omega
        · have := above_run hx0 hp (by rw [ep]; linarith) (by
            rw [ep]; have := pw_le (show hmax (w + 2 * gapOf w) + 1 ≤ m by omega); linarith)
          omega
      · have hwy : w < y := by rw [← hwo]; exact fuse_gt_left hval
        have := IH w hw hw0 hs hwy
        have e : w + 4 * gapOf w = p := by linarith
        rw [e, h1] at this
        omega
  · -- (E)
    have hval := hV8 w (by rw [hpw]; positivity) (by
      rw [hpw]; have := pw_lt (show m < β by omega); linarith)
    have hwo : (w + o + 1) / 2 = y + 1 / 2 ^ (m + 1) - 1 / 2 ^ (β + 1) := by
      have := pw_two (m + 1); have := pw_two β; linarith
    obtain ⟨hpF, hph⟩ := rp hy hm (show m + 1 ≤ β by omega)
    have hts : IsSucc ((w + o + 1) / 2) := by
      refine ⟨_, hpF, ?_⟩
      rw [gapOf_eq, hph, hwo]; have := pw_two β; linarith
    have hw0 : 0 < w := by
      rcases hw.nonneg.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, hmax_zero] at hwh; omega
    have hs : IsSucc w := by
      by_contra hs
      exact limit_fuse_ns hw hw0 hs ho hval hts
    obtain ⟨hx0, -, -⟩ := runlim_ns hw
    have hk := kz_succ hw hw0 hs (by omega)
    rw [hwh] at hk
    have e1 : 2 * gapOf w = 1 / 2 ^ m := by rw [two_gapOf, hwh]
    have ep : p = (w + 2 * gapOf w) + 1 / 2 ^ β := by rw [e1]; linarith
    have := above_run hx0 hp (by rw [ep]; have := pw_pos β; linarith) (by
      rw [ep]; have := pw_le (show hmax (w + 2 * gapOf w) + 1 ≤ β by omega); linarith)
    omega

/-- The main claim: every child of `Y = y + 4m(y)` has height at most `h(y) + 1`. -/
theorem r2_main {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) (hy1 : 1 < y)
    (IH : ∀ P, IsFusible P → 0 < P → ¬ IsSucc P → P < y → hmax (P + 4 * gapOf P) ≤ hmax P + 2)
    {p o : ℚ} (hp : IsFusible p) (ho : IsFusible o) (hpo : |p - o| < 1)
    (hY : (p + o + 1) / 2 = y + 4 * gapOf y) : hmax p ≤ hmax y + 1 := by
  have h3 := three_le_hmax hy hpos hns hy1
  obtain ⟨m, hm⟩ : ∃ m, hmax y = m + 1 := ⟨hmax y - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  rw [hm]
  by_contra hK
  push Not at hK
  have hg : gapOf y = 1 / 2 ^ (m + 2) := by rw [gapOf_eq, hm]
  have h4 : 4 * gapOf y = 1 / 2 ^ m := by rw [hg, pow_add]; field_simp; norm_num
  have pm := pw_pos m
  have e2 := pw_two m
  have e3 := pw_two (m + 1)
  have hm8 : 2 * (1 / 2 ^ m : ℚ) ≤ 1 / 2 := by
    have := pw_le (show 1 ≤ m - 1 by omega)
    have := pw_pred (show 1 ≤ m by omega)
    norm_num at *; linarith
  have hpo' := abs_lt.mp hpo
  have hYdef : 2 * (y + 4 * gapOf y) - 1 - o = p := by linarith
  rcases lt_or_ge p o with hlt | hI
  · by_cases hoy : o < y
    · -- Case II
      have hV : ∀ v, 0 < (2 * (y + 4 * gapOf y) - 1 - o) - v →
          (2 * (y + 4 * gapOf y) - 1 - o) - v < 2 * (1 / 2 ^ m) → |v - o| < 1 := by
        intro v h1 h2; rw [hYdef] at h1 h2; rw [abs_lt]; constructor <;> linarith
      have hW := win_of hy hpos hns hm ho hV
      rw [hYdef] at hW
      have hE := start hm2 hW hp (by omega)
      exact ends_IorII hy hpos hns hm hm2 IH hp ho hY hK hE (fun v h1 h2 => by
        rw [abs_lt]; constructor <;> linarith)
    · -- Case III
      push Not at hoy
      set ρ := 2 * (y + 4 * gapOf y) - 1 - y with hρ
      have hρ' : ρ = y - 1 + 2 * (1 / 2 ^ m) := by rw [hρ]; linarith
      have hV : ∀ v, 0 < ρ - v → ρ - v < 2 * (1 / 2 ^ m) → |v - y| < 1 := by
        intro v h1 h2; rw [abs_lt]; constructor <;> linarith
      have hW := win_of hy hpos hns hm hy hV
      have hoY : o < y + 4 * gapOf y := by rw [← hY]; exact fuse_gt_right hpo
      have hc : ρ - p = o - y := by linarith
      have hE : Ends ρ m := by
        rcases hoy.lt_or_eq with hoy' | hoy'
        · obtain ⟨α, β, hmα, hαβ, hcab, hpb⟩ := hW p hp (by linarith) (by linarith)
          obtain ⟨i, j, hij, -⟩ := chain_mem hy hpos hns ho hoy hoY
          have hcij : o - y = 1 / 2 ^ m * (1 - 1 / 2 ^ i) +
              1 / 2 ^ (m + 1) * (1 / 2 ^ i) * (1 - 1 / 2 ^ j) := by
            rw [hij, hg, pow_add, pow_add]; field_simp; ring
          have hc4 : 1 / 2 ^ (m + 2) ≤ o - y := by
            have q1 := pw_pos i
            have q2 := pw_pos j
            have l2 := pw_two (m + 1)
            have l1 := pw_two m
            have pm1 := pw_pos (m + 1)
            have c2 : (1 : ℚ) / 2 ^ 1 = 1 / 2 := by norm_num
            have lj : (1 : ℚ) / 2 ^ j ≤ 1 := by
              have := pw_le (Nat.zero_le j); rwa [pow_zero, div_one] at this
            rcases Nat.eq_zero_or_pos i with hi | hi
            · have eA : (1 : ℚ) / 2 ^ i = 1 := by rw [hi]; norm_num
              rw [eA, mul_one, sub_self, mul_zero, zero_add] at hcij
              rcases Nat.eq_zero_or_pos j with hj | hj
              · have eB : (1 : ℚ) / 2 ^ j = 1 := by rw [hj]; norm_num
                rw [eB] at hcij; linarith
              · have hB := pw_le (show 1 ≤ j by omega)
                have := mul_le_mul_of_nonneg_left hB pm1.le
                have e5 : (1 : ℚ) / 2 ^ (m + 1) * (1 - 1 / 2 ^ j) =
                    1 / 2 ^ (m + 1) - 1 / 2 ^ (m + 1) * (1 / 2 ^ j) := by ring
                linarith
            · have hA := pw_le (show 1 ≤ i by omega)
              have := mul_le_mul_of_nonneg_left hA pm.le
              have q3 : (0 : ℚ) ≤ 1 - 1 / 2 ^ j := by linarith
              have : (0 : ℚ) ≤ 1 / 2 ^ (m + 1) * (1 / 2 ^ i) * (1 - 1 / 2 ^ j) := by positivity
              have e5 : (1 : ℚ) / 2 ^ m * (1 - 1 / 2 ^ i) = 1 / 2 ^ m - 1 / 2 ^ m * (1 / 2 ^ i) := by ring
              linarith
          have hα3 : α ≤ m + 3 := by
            by_contra hc3
            have := pw_le (show m + 4 ≤ α by omega)
            have := pw_le hαβ
            have := pw_two (m + 2)
            have := pw_two (m + 3)
            linarith
          exact chain hm2 hW _ p α β rfl hp hmα hαβ hcab (by omega) (fun _ => by omega) (by linarith)
        · have hρp : ρ = p := by linarith
          have hW' : Win p m := by rw [← hρp]; exact hW
          rw [hρp]
          exact start hm2 hW' hp (by omega)
      obtain ⟨w, hw, ⟨hpw, hwh⟩ | ⟨β, hβ, hpw, hwh⟩⟩ := hE
      · have hw1 : w = y - 1 := by linarith
        have hy0 : 0 < y - 1 := by linarith
        have := hmax_add_one (hw1 ▸ hw) hy0
        rw [show y - 1 + 1 = y by ring, hm, ← hw1] at this
        omega
      · obtain ⟨P', hP'⟩ := (fusH_hmax hw).dyadic_self
        obtain ⟨P, hP⟩ := EnxLimit.enxLimitDyadic y hy hpos hns
        rw [hm, show m + 1 - 1 = m by omega] at hP
        rw [hwh] at hP'
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hβ
        have e1 : (1 : ℚ) / 2 ^ (m + 1 + t) = y - 1 + 1 / 2 ^ m - w := by linarith
        rw [hP, hP'] at e1
        have e2 : (1 : ℚ) = ((P - 2 ^ m + 1 - P' : ℤ) : ℚ) * 2 ^ (t + 1) := by
          push_cast
          have h2m : (0 : ℚ) < 2 ^ m := by positivity
          have : (2 : ℚ) ^ (m + 1 + t) = 2 ^ m * 2 ^ (t + 1) := by ring
          rw [this] at e1
          field_simp at e1
          linarith
        have e3 : (1 : ℤ) = 2 * ((P - 2 ^ m + 1 - P') * 2 ^ t) := by
          have h5 : (1 : ℤ) = (P - 2 ^ m + 1 - P') * 2 ^ (t + 1) := by exact_mod_cast e2
          calc (1 : ℤ) = (P - 2 ^ m + 1 - P') * 2 ^ (t + 1) := h5
            _ = 2 * ((P - 2 ^ m + 1 - P') * 2 ^ t) := by ring
        generalize (P - 2 ^ m + 1 - P') * 2 ^ t = W at e3
        omega
  · -- Case I
    have hV : ∀ v, 0 < (2 * (y + 4 * gapOf y) - 1 - o) - v →
        (2 * (y + 4 * gapOf y) - 1 - o) - v < 2 * (1 / 2 ^ m) → |v - o| < 1 := by
      intro v h1 h2; rw [hYdef] at h1 h2; rw [abs_lt]; constructor <;> linarith
    have hW := win_of hy hpos hns hm ho hV
    rw [hYdef] at hW
    have hE := start hm2 hW hp (by omega)
    exact ends_IorII hy hpos hns hm hm2 IH hp ho hY hK hE (fun v h1 h2 => by
      rw [abs_lt]; constructor <;> linarith)

/-! ### `R2w` and the closed corner -/

theorem r2w : R2w := by
  intro y hy hpos hns
  have main : ∀ x : {z : ℚ // IsFusible z}, 0 < x.1 → ¬ IsSucc x.1 →
      hmax (x.1 + 4 * gapOf x.1) ≤ hmax x.1 + 2 := by
    intro x
    refine WellFounded.induction (C := fun x : {z : ℚ // IsFusible z} => 0 < x.1 → ¬ IsSucc x.1 →
      hmax (x.1 + 4 * gapOf x.1) ≤ hmax x.1 + 2) wellFounded_lt x ?_
    rintro ⟨y, hy⟩ ih hpos hns
    dsimp only at hpos hns ⊢
    rcases (limit_ge_one hy hpos hns).lt_or_eq with h1 | h1
    · have IH : ∀ P, IsFusible P → 0 < P → ¬ IsSucc P → P < y →
          hmax (P + 4 * gapOf P) ≤ hmax P + 2 := fun P hP h0 hs hlt => ih ⟨P, hP⟩ hlt h0 hs
      apply hmax_le (chain_top_fus hy hpos hns)
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · omega
      · obtain ⟨a, b, i, j, ha, hb, hab, he, rfl⟩ := hk.inv h0
        have h2 := r2_main hy hpos hns h1 IH ha.isFusible hb.isFusible hab he.symm
        have h3 := r2_main hy hpos hns h1 IH hb.isFusible ha.isFusible (by rwa [abs_sub_comm])
          (by rw [he]; ring)
        have := le_hmax ha
        have := le_hmax hb
        have : max i j ≤ hmax y + 1 := max_le (by omega) (by omega)
        omega
    · rw [← h1]; exact r2w_one
  exact main ⟨y, hy⟩ hpos hns

/-- `GapA2.SuccEntry1`, with no hypotheses. -/
theorem succEntry1 : SuccEntry1 := SE1.succEntry1 r2w

/-- GAP-A2: the corner configuration of a HIGH split is impossible (no hypotheses left). -/
theorem gapA2_corner_closed {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hcorner : a = x + 4 * gapOf x - 1 / 2 ^ hmax r) : False :=
  gapA2_corner_impossible MonP.monStar succEntry1 EnxLimit.enxLimitDyadic hS hIH hcorner

end FusibleNumber.R2
