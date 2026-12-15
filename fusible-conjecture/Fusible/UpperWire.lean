module
public import Fusible.UpperChain
public import Fusible.UpperN1
public import Fusible.UpperDigits
public import Fusible.Assembly21

@[expose] public section

/-!
# Wiring the canonical chain to N1 / X1, and the final case split for `HighUpper21`

* Chain utilities: `Chain.append`, `Chain.split`, `Chain.unique`, `EntryPrefix.missed`.
* `step_cnt`, `chain_cnt_succ`: the count formula along the chain (`UpperN1.step_cnt_abs`), with
  head `N = 0` at every successor frame.
* `run_start`, `above_run`: every fusible is `s^w(R)` with `R` a run start; a non-successor above
  a run point is at or above the run limit.
* `one_limit_upper`: exactly one limit departure before ordinary entry, `x < 13/8`: the frame
  matching (landing run `R`, `L = z(R)`, one-bit head) and `UpperN1.n1_upper` / `x1_upper`.
* `height98`, `itinerary98`, `upper98`: the 9/8 theorem: formula (3) from the
  chain count, the itinerary bound (4) (visits `3/2, 11/8, 5/4`, `≥ k - 2` steps and one head bit
  per segment), and `h(b) + (k - 2) ≤ h(r)` with `UpperDigits.b_bound_98`.
* `highUpper21`: `HighUpper21` from the two multi-limit range statements `UpperMulti 0 (25/16)`
  and `UpperMulti (25/16) (13/8)`; `conj_below_21_8'`.
-/

namespace FusibleNumber.UpperWire

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.SE1 FusibleNumber.RunWords
  FusibleNumber.Splits FusibleNumber.UpperChain

/-! ### Chain utilities -/

theorem Chain.append {F ρ G σ Y t : ℚ} {i k : ℕ} (h1 : Chain F ρ i G σ) (h2 : Chain G σ k Y t) :
    Chain F ρ (i + k) Y t := by
  induction h1 with
  | nil => simpa using h2
  | @cons F ρ G' σ' Y' t' j hs _ ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    exact .cons hs (ih h2)

theorem Chain.split {F ρ Y t : ℚ} {j : ℕ} (hc : Chain F ρ j Y t) :
    ∀ i, i ≤ j → ∃ G σ, Chain F ρ i G σ ∧ Chain G σ (j - i) Y t := by
  induction hc with
  | nil F ρ =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨F, ρ, .nil _ _, .nil _ _⟩
  | @cons F ρ G σ Y t j hs htail ih =>
    intro i hi
    rcases i with _ | i
    · exact ⟨F, ρ, .nil _ _, by simpa using Chain.cons hs htail⟩
    · obtain ⟨G', σ', h1, h2⟩ := ih i (by omega)
      exact ⟨G', σ', .cons hs h1, by rwa [show j + 1 - (i + 1) = j - i by omega]⟩

theorem Chain.unique {F ρ G σ G' σ' : ℚ} {i : ℕ} (h1 : Chain F ρ i G σ) (h2 : Chain F ρ i G' σ') :
    G = G' ∧ σ = σ' := by
  induction h1 generalizing G' σ' with
  | nil => cases h2; exact ⟨rfl, rfl⟩
  | cons hs _ ih =>
    cases h2 with
    | cons hs' t' =>
      obtain ⟨rfl, rfl⟩ := hs.unique hs'
      exact ih t'

/-- Every frame departed in an entry prefix has `b` at or below its window. -/
theorem EntryPrefix.missed {b F ρ Y t : ℚ} {j : ℕ} (hc : EntryPrefix b F ρ j Y t) :
    ∀ i G σ, i < j → Chain F ρ i G σ → b ≤ G + 1 - 2 * gapOf G := by
  induction hc with
  | nil => intro i G σ hi; omega
  | @cons F ρ G σ Y t j hs hb1 _ _ ih =>
    intro i G' σ' hi hc'
    rcases i with _ | i
    · cases hc'; exact hb1
    · cases hc' with
      | cons hs' t' =>
        obtain ⟨rfl, rfl⟩ := hs.unique hs'
        exact ih i _ _ (by omega) t'

/-! ### Counts along the chain -/

theorem step_next {F ρ G σ : ℚ} (hs : Step F ρ G σ) : IsFusible G ∧ InW G σ := by
  obtain ⟨-, hG, p, hp, rfl⟩ := hs
  exact ⟨hG.1, (descent_value hp).2.2.2.1⟩

theorem step_cnt {F ρ G σ : ℚ} (hs : Step F ρ G σ) (hF : IsFusible F) :
    ∃ N : ℕ, F = G + gapOf G + N * gapOf G ∧
      ∀ i : ℤ, cnt (G + 1 - σ) i = cnt (F + 1 - ρ) (i - 1) - (pc N + 1) := by
  obtain ⟨hW, hG, p, hp, rfl⟩ := hs
  exact UpperN1.step_cnt_abs hF hW hG hp

theorem step_cnt_succ {F ρ G σ : ℚ} (hs : Step F ρ G σ) (hF : IsFusible F) (hsF : IsSucc F) :
    ∀ i : ℤ, cnt (G + 1 - σ) i = cnt (F + 1 - ρ) (i - 1) - 1 := by
  obtain ⟨N, hN, hc⟩ := step_cnt hs hF
  have he := hs.succ_eq hsF
  have hg := gapOf_pos G
  have hN0 : (N : ℚ) * gapOf G = 0 := by linarith
  have : N = 0 := by
    rcases mul_eq_zero.mp hN0 with h | h
    · exact_mod_cast h
    · linarith
  subst this
  intro i; rw [hc i, pc_zero]

/-- Successor-only chain: every step deletes exactly the obligatory bit. -/
theorem chain_cnt_succ {F ρ Y t : ℚ} {j : ℕ} (hc : Chain F ρ j Y t) (hF : IsFusible F)
    (hs : ∀ i G σ, i < j → Chain F ρ i G σ → IsSucc G) :
    ∀ i : ℤ, cnt (Y + 1 - t) i = cnt (F + 1 - ρ) (i - j) - j := by
  induction hc with
  | nil => intro i; simp
  | @cons F ρ G σ Y t j hst htail ih =>
    have hsF := hs 0 F ρ (by omega) (.nil F ρ)
    have h1 := step_cnt_succ hst hF hsF
    have h2 := ih (step_next hst).1 (fun i P s hi hp => hs (i + 1) P s (by omega) (.cons hst hp))
    intro i
    rw [h2 i, h1]
    push_cast
    rw [show i - (j : ℤ) - 1 = i - ((j : ℤ) + 1) by ring]
    omega

/-! ### Runs -/

theorem sj_add {R : ℚ} (hR : IsFusible R) (u v : ℕ) : sj (sj R u) v = sj R (u + v) := by
  induction v with
  | zero => rw [sj_zero]; rfl
  | succ v ih =>
    rw [sj_succ (sj_fus hR u).1, ih, ← add_assoc, sj_succ hR]

theorem sj_bounds {R : ℚ} (w : ℕ) : R ≤ sj R w ∧ sj R w < R + 2 * gapOf R := by
  rw [sj_eq, ← two_gap]
  have hg := gapOf_pos R
  have hp : (0 : ℚ) < 2 * gapOf R / 2 ^ w := by positivity
  have hle : 2 * gapOf R / 2 ^ w ≤ 2 * gapOf R := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  constructor <;> linarith

/-- Every fusible is a finite successor iterate of a run start (a non-successor). -/
theorem run_start {y : ℚ} (hy : IsFusible y) :
    ∃ R : ℚ, ∃ w : ℕ, IsFusible R ∧ ¬ IsSucc R ∧ y = sj R w := by
  have key : ∀ s : {z : ℚ // IsFusible z},
      ∃ R : ℚ, ∃ w : ℕ, IsFusible R ∧ ¬ IsSucc R ∧ s.1 = sj R w := by
    intro s
    refine wellFounded_lt.induction (C := fun t : {z : ℚ // IsFusible z} =>
      ∃ R : ℚ, ∃ w : ℕ, IsFusible R ∧ ¬ IsSucc R ∧ t.1 = sj R w) s ?_
    intro s ih
    by_cases hs : IsSucc s.1
    · obtain ⟨p, hp, he⟩ := hs
      obtain ⟨R, w, hR, hRns, hpR⟩ := ih ⟨p, hp⟩ (by
        show p < s.1; rw [he]; linarith [gapOf_pos p])
      refine ⟨R, w + 1, hR, hRns, ?_⟩
      rw [he, sj_succ hR, ← hpR]
    · exact ⟨s.1, 0, s.2, hs, by rw [sj_zero]⟩
  exact key ⟨y, hy⟩

/-- A non-successor above a point of the run of `R` is at or above the run limit `z(R)`. -/
theorem above_run {R y : ℚ} {w : ℕ} (hR : IsFusible R) (hy : IsFusible y) (hns : ¬ IsSucc y)
    (hlt : sj R w < y) : R + 2 * gapOf R ≤ y := by
  by_contra hc
  push Not at hc
  have hRy : R ≤ y := (sj_bounds w).1.trans hlt.le
  obtain ⟨k, hk, -⟩ := run_mem hR hy hRy hc
  have hk' : y = sj R k := by rw [hk, sj_eq, ← two_gap]; ring
  rcases k with _ | k
  · rw [sj_zero] at hk'; linarith [(sj_bounds (R := R) w).1]
  · exact hns ⟨sj R k, (sj_fus hR k).1, by rw [hk', sj_succ hR]⟩

/-- The head at a departure from the run limit `L = z(R)` to `Z = s^w(R)` is one bit, `N = 1`. -/
theorem head_one {R Z L : ℚ} {w N : ℕ} (hR : IsFusible R) (hZ : Z = sj R w)
    (hL : L = R + 2 * gapOf R) (hN : L = Z + gapOf Z + N * gapOf Z) : N = 1 := by
  have hgZ : gapOf Z = gapOf R / 2 ^ w := by rw [hZ]; exact gap_pow w (sj_fus hR w).2
  have hZe : Z = R + 2 * gapOf R - 2 * gapOf Z := by
    rw [hgZ, hZ, sj_eq, ← two_gap]; ring
  have hg := gapOf_pos Z
  have h1 : ((N : ℚ) - 1) * gapOf Z = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h | h
  · have : (N : ℚ) = 1 := by linarith
    exact_mod_cast this
  · linarith


/-! ### Exactly one limit departure before entry (N1 / X1 frame matching) -/

theorem high_inW {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) : InW x r ∧ r < uOf x n r := by
  have hH := H_le_gap x hS.hn
  have hg := gapOf_pos x
  refine ⟨⟨by linarith [hS.hrlo], hS.hrhi⟩, ?_⟩
  unfold uOf; linarith [hS.hrhi]

/-- `b ≥ x + 1/2`: the larger part of a HIGH split. -/
theorem high_b_ge {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) : x + 1 / 2 ≤ b := by
  have hH := H_le_gap x hS.hn
  have := hS.hsum
  linarith [hS.hab, hS.hrlo]

/-- The residual at the first limit frame `L`, reached from `x = s^i0(L)` by successor steps, has
deficit at most `m(L)` (the input deficit is at most `H ≤ m(x) = m(L)/2^i0`). -/
theorem first_deficit {x r L t : ℚ} {n i0 : ℕ} (hL : IsFusible L) (hx : x = sj L i0)
    (hn : 1 ≤ n) (hd0 : 0 < x + 1 - r) (hd : x + 1 - r ≤ 1 / 2 ^ (hmax x + n))
    (ht : 0 < L + 1 - t)
    (hc : ∀ i : ℤ, cnt (L + 1 - t) i = cnt (x + 1 - r) (i - i0) - i0) :
    L + 1 - t ≤ gapOf L := by
  by_contra hcon
  push Not at hcon
  have hxh : hmax x = hmax L + i0 := by rw [hx]; exact (sj_fus hL i0).2
  have e1 : gapOf L = (2 : ℚ) ^ (-((hmax L + 1 : ℕ) : ℤ)) := by
    unfold gapOf; rw [zpow_neg, zpow_natCast]; ring
  have h1 : 1 ≤ cnt (L + 1 - t) (-((hmax L + 1 : ℕ) : ℤ)) :=
    (UpperDigits.one_le_cnt_iff ht _).2 (by rw [← e1]; exact hcon)
  rw [hc] at h1
  have h2 : 1 ≤ cnt (x + 1 - r) (-((hmax L + 1 : ℕ) : ℤ) - i0) := by omega
  have h3 := (UpperDigits.one_le_cnt_iff hd0 _).1 h2
  have e2 : (2 : ℚ) ^ (-((hmax L + 1 : ℕ) : ℤ) - (i0 : ℤ)) = 1 / 2 ^ (hmax x + 1) := by
    rw [show -((hmax L + 1 : ℕ) : ℤ) - (i0 : ℤ) = -((hmax x + 1 : ℕ) : ℤ) by rw [hxh]; push_cast; ring,
      zpow_neg, zpow_natCast]; ring
  rw [e2] at h3
  have h4 : (1 : ℚ) / 2 ^ (hmax x + n) ≤ 1 / 2 ^ (hmax x + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

/-- A positive limit within `m(L)` of `1` from above is `1` (limits lie on the `4m` grid). -/
theorem limit_eq_one {L : ℚ} (hL : IsFusible L) (hL0 : 0 < L) (hns : ¬ IsSucc L)
    (h : L - gapOf L < 1) : L = 1 := by
  have h1 := R2.limit_ge_one hL hL0 hns
  rcases h1.eq_or_lt with h1 | h1
  · exact h1.symm
  exfalso
  obtain ⟨k, p, hk, hp⟩ := UpperN1.limit_grid4 hL hL0 hns
  have hg : gapOf L = 1 / 2 ^ (k + 2) := by unfold gapOf; rw [hk]
  have hpos : (0 : ℚ) < 2 ^ k := by positivity
  have hq : (2 : ℚ) ^ k < p := by
    rw [hp, lt_div_iff₀ hpos, one_mul] at h1; exact h1
  have hz : (2 : ℤ) ^ k < p := by exact_mod_cast hq
  have hz1 : (2 : ℤ) ^ k + 1 ≤ p := hz
  have hq1 : (2 : ℚ) ^ k + 1 ≤ p := by exact_mod_cast hz1
  have hL1 : 1 + 1 / 2 ^ k ≤ L := by
    rw [hp, le_div_iff₀ hpos]; field_simp; linarith
  have hgk : gapOf L ≤ 1 / 2 ^ k := by
    rw [hg]; exact one_div_le_one_div_of_le hpos (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

theorem sj_zero_eq (u : ℕ) : sj 0 u = 1 - 1 / 2 ^ u := by
  rw [sj_eq, hmax_zero]; norm_num

/-- THE ONE-LIMIT CASE, from the canonical chain. The
chain departs `x = s^i0(L)` by successor steps, then the limit `L`, then `v` successor frames,
and `b` enters at the next frame `F`. Then `h(b) + j ≤ h(r)`, `j = i0 + 1 + v`. -/
theorem one_limit_upper {x r a b F ρ L t Z σ : ℚ} {n i0 v : ℕ}
    (hS : High x n r a b) (hIH : IH (uOf x n r)) (hxcut : x < 13 / 8)
    (hp : EntryPrefix b x r (i0 + 1 + v) F ρ) (hb : InW F b)
    (h1 : Chain x r i0 L t) (hs1 : ∀ i G σ, i < i0 → Chain x r i G σ → IsSucc G)
    (hLns : ¬ IsSucc L) (hst : Step L t Z σ)
    (h2 : Chain Z σ v F ρ) (hs2 : ∀ i G σ', i < v → Chain Z σ i G σ' → IsSucc G) :
    hmax b + (i0 + 1 + v) ≤ hmax r := by
  obtain ⟨hW, hru⟩ := high_inW hS
  have hxF := hS.hx
  have hrF := hS.hr
  have hcfull : Chain x r (i0 + 1 + v) F ρ := by
    have := Chain.append h1 (Chain.cons hst h2)
    rwa [show i0 + (v + 1) = i0 + 1 + v by omega] at this
  obtain ⟨hFF, hρF, hWρ, hρu, hh⟩ := hcfull.exact hIH hxF hrF hW hru
  obtain ⟨hLF, htF, hWt, htu, -⟩ := h1.exact hIH hxF hrF hW hru
  obtain ⟨hZF, hσF, -, -, -, -, hZL⟩ := hst.out hIH hLF htF htu
  have hx : x = sj L i0 := h1.succ_run hxF hs1
  have c1 := chain_cnt_succ h1 hxF hs1
  obtain ⟨N, hN, c2⟩ := step_cnt hst hLF
  have c3 := chain_cnt_succ h2 hZF hs2
  have hZsj : Z = sj F v := h2.succ_run hZF hs2
  obtain ⟨R, u, hR, hRns, hFR⟩ := run_start hFF
  have hZR : Z = sj R (u + v) := by rw [hZsj, hFR, sj_add hR]
  have hzL : R + 2 * gapOf R ≤ L := above_run hR hLF hLns (hZR ▸ hZL)
  have hLx : L ≤ x := hx ▸ (sj_bounds i0).1
  have hdef : L + 1 - t ≤ gapOf L := by
    have hH := H_le_gap x hS.hn
    refine first_deficit hLF hx hS.hn (by linarith [hS.hrhi]) (by linarith [hS.hrlo])
      (by linarith [hWt.2]) c1
  have hbase := base_lt_succ hst.2.1
  have hsZ : Z + gapOf Z < R + 2 * gapOf R := by
    rw [hZR, ← sj_succ hR]; exact (sj_bounds _).2
  have hlo : L - gapOf L < R + 2 * gapOf R := by linarith
  have hmiss : b ≤ L + 1 - 2 * gapOf L := EntryPrefix.missed hp i0 L t (by omega) h1
  have hnot : ¬ InW L b := fun h => by linarith [h.1]
  have hWbR : InW (sj R u) b := hFR ▸ hb
  have hWρR : InW (sj R u) ρ := hFR ▸ hWρ
  have hj : 1 ≤ i0 + 1 + v := by omega
  have hrj : hmax r = (i0 + 1 + v) + hmax ρ := by omega
  -- the count at the entry frame, once the head is one bit
  have hcnt : N = 1 → ∀ i : ℤ, cnt (F + 1 - ρ) i =
      cnt (x + 1 - r) (i - ((i0 + 1 + v : ℕ) : ℤ)) - ((i0 + 1 + v) + 1) := by
    intro hN1 i
    subst hN1
    rw [c3 i, c2 (i - v), c1 (i - v - 1), pc_one,
      show i - (v : ℤ) - 1 - (i0 : ℤ) = i - ((i0 + 1 + v : ℕ) : ℤ) by push_cast; ring]
    omega
  rcases (IsFusible.nonneg hR).eq_or_lt with hR0 | hR0
  · -- X1: the run of `0`, so `L = 1` and the entry frame is `3/4`
    subst hR0
    have hg0 := MonP.gapOf_zero
    have hL0 : 0 < L := by linarith [IsFusible.nonneg hZF]
    have hL1 : L = 1 := limit_eq_one hLF hL0 hLns (by linarith)
    subst hL1
    have hN1 : N = 1 := head_one hR hZR (by rw [hg0]; norm_num) hN
    have hb32 : 3 / 2 ≤ b := by
      have := high_b_ge hS
      have : (1 : ℚ) ≤ x := hLx
      linarith
    have hb74 : b ≤ 7 / 4 := by rw [R2.gapOf_one] at hmiss; linarith
    have hFu : sj 0 u = 1 - 1 / 2 ^ u := sj_zero_eq u
    have hgu : gapOf (sj 0 u) = 1 / 2 ^ (u + 1) := by
      unfold gapOf; rw [(sj_fus hR u).2, hmax_zero, zero_add]
    have hW1 := hWbR.1
    have hW2 := hWbR.2
    rw [hgu, hFu] at hW1
    rw [hFu] at hW2
    have hu2 : u = 2 := by
      rcases u with _ | _ | _ | u
      · norm_num at hW2; linarith
      · norm_num at hW2; linarith
      · rfl
      · exfalso
        have hp8 : (8 : ℚ) ≤ 2 ^ (u + 3) := by
          calc (8 : ℚ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (u + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        have e : (2 : ℚ) * (1 / 2 ^ (u + 3 + 1)) = 1 / 2 ^ (u + 3) := by rw [pow_succ]; field_simp
        have : (1 : ℚ) / 2 ^ (u + 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp8
        linarith
    subst hu2
    have hF34 : sj 0 2 = 3 / 4 := by rw [hFu]; norm_num
    rw [hF34] at hWbR hWρR
    have hc' := hcnt hN1
    rw [hFR, hF34] at hc'
    exact UpperN1.x1_upper hS hIH hx hρF hWρR hρu hWbR hj hrj hc'
  · -- N1: `L = z(R)`, entry at `R` or `s(R)`
    obtain ⟨hu, hLz, -⟩ := UpperN1.n1_entry_frame hLF hR hR0 hRns hlo hzL hWbR hnot
    have hN1 : N = 1 := head_one hR hZR hLz hN
    have hc' := hcnt hN1
    rw [hFR] at hc'
    have hR13 : R < 13 / 8 := by linarith [gapOf_pos R]
    exact UpperN1.n1_upper hS hIH hR hR0 hRns hR13 (hLz ▸ hx) hu hρF hWρR hρu hWbR hj hrj hc'

/-! ### The 9/8 theorem: formula (3) and the comparison -/

open FusibleNumber.UpperDigits in
/-- The count relation along a chain with `A` head bits besides the obligatory ones. -/
def CS (F ρ Y t : ℚ) (m A : ℕ) : Prop :=
  ∀ i : ℤ, cnt (Y + 1 - t) i = cnt (F + 1 - ρ) (i - m) - (m + A)

theorem CS.comp {F ρ G σ Y t : ℚ} {m m' A A' : ℕ} (h : CS F ρ G σ m A) (h' : CS G σ Y t m' A') :
    CS F ρ Y t (m + m') (A + A') := by
  intro i
  rw [h', h, show i - (m' : ℤ) - m = i - ((m + m' : ℕ) : ℤ) by push_cast; ring]
  omega

theorem CS.nil (F ρ : ℚ) : CS F ρ F ρ 0 0 := by intro i; simp

theorem chain_CS {F ρ Y t : ℚ} {m : ℕ} (hc : Chain F ρ m Y t) (hF : IsFusible F) :
    ∃ A, CS F ρ Y t m A := by
  induction hc with
  | nil => exact ⟨0, CS.nil _ _⟩
  | @cons F ρ G σ Y t j hst _ ih =>
    obtain ⟨N, -, hc⟩ := step_cnt hst hF
    obtain ⟨A, hA⟩ := ih (step_next hst).1
    refine ⟨pc N + A, ?_⟩
    have h1 : CS F ρ G σ 1 (pc N) := by intro i; rw [hc i]; push_cast; omega
    have := h1.comp hA
    rwa [add_comm 1 j] at this

/-- A departure from a non-successor deletes at least one head bit. -/
theorem step_CS_limit {F ρ G σ : ℚ} (hst : Step F ρ G σ) (hF : IsFusible F) (hns : ¬ IsSucc F) :
    ∃ A, 1 ≤ A ∧ CS F ρ G σ 1 A := by
  obtain ⟨N, hN, hc⟩ := step_cnt hst hF
  refine ⟨pc N, ?_, fun i => by rw [hc i]; push_cast; omega⟩
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact (hns ⟨G, (step_next hst).1, by simpa using hN⟩).elim
  · exact pc_pos' N h0

theorem lv_shift {X d : ℚ} {m A : ℕ} (hX : UpperDigits.IsDy X) (hd : UpperDigits.IsDy d)
    (hc : ∀ i : ℤ, cnt X i = cnt d (i - m) - (m + A)) {i : ℕ} (hi : 1 ≤ i) :
    UpperDigits.lv X i = UpperDigits.lv d (i + (m + A)) - m := by
  have key : ∀ p : ℤ, UpperDigits.lv X i ≤ p ↔ UpperDigits.lv d (i + (m + A)) - m ≤ p := by
    intro p
    rw [← UpperDigits.lv_spec hX hi, show UpperDigits.lv d (i + (m + A)) - m ≤ p ↔
      UpperDigits.lv d (i + (m + A)) ≤ p + m by constructor <;> intro h <;> omega,
      ← UpperDigits.lv_spec hd (by omega)]
    unfold UpperDigits.LLe
    rw [hc, show -p - (m : ℤ) = -(p + m) by ring]
    omega
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

theorem gv_shift {X d : ℚ} {m A : ℕ} (hd : UpperDigits.IsDy d)
    (hc : ∀ i : ℤ, cnt X i = cnt d (i - m) - (m + A)) :
    UpperDigits.gv X = UpperDigits.gv d + A := by
  obtain ⟨p0, hp0⟩ := UpperDigits.gv_eventually hd
  apply UpperDigits.gv_spec_of (p0 := max (p0 - m) (A + UpperDigits.gv d))
  intro p hp
  have h1 := hp0 (p + m) (by omega)
  rw [hc, show -p - (m : ℤ) = -(p + m) by ring]
  omega

theorem isDy_pos_dyadic {X : ℚ} (h0 : 0 < X) (h1 : X ≤ 1) {M : ℕ} (hg : EnxLimit.Grid X M) :
    UpperDigits.IsDy X := by
  obtain ⟨z, hz⟩ := hg
  exact UpperDigits.isDy_of_int h0 h1 M z hz

theorem nine_eighths_facts : IsFusible (9 / 8 : ℚ) ∧ gapOf (9 / 8 : ℚ) = 1 / 16 := by
  have e : (1 : ℚ) + 1 / 2 ^ (hmax (1 : ℚ) + 1) = 9 / 8 := by rw [R2.hmax_one_eq]; norm_num
  have hF := (FusibleNumber.succ_eq R2.one_fus).1
  have hh := FusibleNumber.hmax_succ R2.one_fus
  rw [e] at hF hh
  rw [R2.hmax_one_eq] at hh
  refine ⟨hF, ?_⟩
  unfold gapOf; rw [hh]; norm_num

/-- Formula (3): the exact height of `r` from its chain image in `W(9/8)`. -/
theorem height98 {u ρ d : ℚ} {m A : ℕ} (hIH : IH u) (hρ : IsFusible ρ) (hρu : ρ < u)
    (hW : InW (9 / 8) ρ) (hd : UpperDigits.IsDy d)
    (hc : ∀ i : ℤ, cnt (9 / 8 + 1 - ρ) i = cnt d (i - m) - (m + A)) :
    (hmax ρ : ℤ) + m = 1 + UpperDigits.lv d (m + A + 2) + UpperDigits.gv d + A := by
  have hg := nine_eighths_facts.2
  have hW1 := hW.1
  have hW2 := hW.2
  rw [hg] at hW1
  obtain ⟨p, hB1, hB2, hv, -, hh⟩ :=
    UpperDigits.height_below_17_8 hIH hρ hρu (by linarith) (by linarith)
  have hD : UpperDigits.IsDy (17 / 8 - ρ) := by
    refine isDy_pos_dyadic (M := hmax ρ + 3) (by linarith) (by linarith) ?_
    have g1 := Splits.gridF hρ (m := hmax ρ + 3) (by omega)
    have g2 : EnxLimit.Grid (17 / 8 : ℚ) (hmax ρ + 3) :=
      EnxLimit.gUp (n := 3) ⟨17, by norm_num⟩ (by omega)
    exact EnxLimit.gSub g2 g1
  have hc' : ∀ i : ℤ, cnt (17 / 8 - ρ) i = cnt d (i - m) - (m + A) := by
    intro i; rw [← hc i]; norm_num
  obtain ⟨hl, hgv⟩ := UpperDigits.strip_digits (p := p + 3) hD hv hB1 hB2
  rw [hl, hgv] at hh
  have h1 := lv_shift hD hd hc' (i := 2) (by omega)
  have h2 := gv_shift hd hc'
  rw [h1, h2, show 2 + (m + A) = m + A + 2 by ring] at hh
  omega

/-- The final comparison of the 9/8 theorem, given the itinerary bounds (4):
`h(b) + (k - 2) ≤ h(r)` where `H = 2^-k`. -/
theorem upper98_core {x r a b ρ : ℚ} {n i j A : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hx : x = sj (3 / 2) i) (hc : Chain x r j (9 / 8) ρ) (hb : InW (9 / 8) b)
    (hcs : CS x r (9 / 8) ρ j A)
    (hj : 3 * (hmax x + n - 2) ≤ j) (hA : 3 ≤ A) :
    hmax b + (hmax x + n - 2) ≤ hmax r := by
  obtain ⟨hW, hru⟩ := high_inW hS
  obtain ⟨-, hρF, hWρ, hρu, hh⟩ := hc.exact hIH hS.hx hS.hr hW hru
  have h32 := LimFacts.X_facts 0
  have e32 : LimFacts.X 0 = 3 / 2 := by norm_num [LimFacts.X]
  rw [e32] at h32
  obtain ⟨h32F, -, -, h32h⟩ := h32
  have hxh : hmax x = 4 + i := by rw [hx, (sj_fus h32F i).2, h32h]
  have hxe : x = 25 / 16 - 2 / 2 ^ (5 + i) := by
    rw [hx, sj_eq, h32h, add_zero, pow_add (2 : ℚ) 5 i]
    field_simp; ring
  set k := hmax x + n with hk
  have hd0 : 0 < x + 1 - r := by linarith [hS.hrhi]
  have hdH : x + 1 - r ≤ 1 / 2 ^ k := by linarith [hS.hrlo]
  have hd : UpperDigits.IsDy (x + 1 - r) := by
    refine isDy_pos_dyadic (M := max (hmax x) (hmax r)) hd0
      (by have : (1 : ℚ) / 2 ^ k ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
          linarith) ?_
    exact EnxLimit.gSub (EnxLimit.gAdd (Splits.gridF hS.hx (le_max_left _ _)) (EnxLimit.gOne _))
      (Splits.gridF hS.hr (le_max_right _ _))
  have h3 := height98 hIH hρF hρu hWρ hd (m := j) (A := A) (by intro i; exact hcs i)
  have hg98 := nine_eighths_facts.2
  have hb1 := hb.1
  have hb2 := hb.2
  rw [hg98] at hb1
  have hn := hS.hn
  have hsk : 5 + i ≤ k := by rw [hk, hxh]; omega
  have h5 := UpperDigits.b_bound_98 (u := uOf x n r) (s := 5 + i) (k := k) hIH hS.ha hS.hb
    (UpperN1.high_b_lt_u hS) hS.hab (by linarith) (by linarith) (by omega) hsk hd0 hdH hd
    (by
      have hs := hS.hsum
      have hg : 2 * gapOf x = 2 / 2 ^ (5 + i) := by
        unfold gapOf; rw [hxh, show 4 + i + 1 = 5 + i by ring]; ring
      rw [hg] at hs
      linarith)
  have hadd := UpperDigits.lv_add hd (i := k + 3) (by omega) (j + A + 2 - (k + 3))
  rw [show k + 3 + (j + A + 2 - (k + 3)) = j + A + 2 by omega] at hadd
  rw [Nat.cast_sub (by omega)] at hadd
  push_cast at hadd
  have hk5 : 5 ≤ k := by omega
  have hh' : (hmax r : ℤ) = hmax ρ + j := by exact_mod_cast hh
  zify [show 2 ≤ k by omega] at hj ⊢
  omega

/-! ### The 9/8 theorem: the itinerary bound (4) -/

/-- Every deficit along the chain is at most `2^-k`. -/
def DefOK (F ρ : ℚ) (k : ℕ) : Prop :=
  ∀ m G σ, Chain F ρ m G σ → G + 1 - σ ≤ 1 / 2 ^ k

theorem cnt_big {X : ℚ} (t : ℤ) (c : ℕ) (h : c + 1 ≤ cnt X t) :
    (2 : ℚ) ^ (t + c) < X := by
  unfold cnt at h
  set M := (⌈X / (2 : ℚ) ^ t⌉ - 1).toNat with hM
  have hM2 : 2 ^ c ≤ M := by
    by_contra hc
    push Not at hc
    have := UpperRange.pc_lt_pow c M hc
    omega
  have hpt : (0 : ℚ) < 2 ^ t := zpow_pos (by norm_num) t
  have h1c := Nat.one_le_two_pow (n := c)
  have hc1 : ((2 ^ c : ℕ) : ℤ) < ⌈X / (2 : ℚ) ^ t⌉ := by
    have := Int.self_le_toNat (⌈X / (2 : ℚ) ^ t⌉ - 1)
    rw [← hM] at this
    omega
  have hc2 : ((2 ^ c : ℕ) : ℚ) < X / 2 ^ t := by exact_mod_cast Int.lt_ceil.mp hc1
  rw [lt_div_iff₀ hpt] at hc2
  rw [zpow_add₀ (by norm_num), zpow_natCast]
  push_cast at hc2
  linarith

/-- The deficit bound along the chain (`2 strip(y) ≤ y`), from the count relation. -/
theorem defOK_of {x r : ℚ} {k : ℕ} (hx : IsFusible x) (hd0 : 0 < x + 1 - r)
    (hdk : x + 1 - r ≤ 1 / 2 ^ k) (hW : InW x r) : DefOK x r k := by
  intro m G σ hc
  obtain ⟨A, hA⟩ := chain_CS hc hx
  have hWG : InW G σ := by
    rcases m with _ | m
    · cases hc; exact hW
    · obtain ⟨G', σ', -, h1⟩ := Chain.split hc m (by omega)
      rw [show m + 1 - m = 1 by omega] at h1
      cases h1 with
      | cons hst h0 => cases h0; exact (step_next hst).2
  by_contra hcon
  push Not at hcon
  have ek : (1 : ℚ) / 2 ^ k = 2 ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast]; ring
  have h1 : 1 ≤ cnt (G + 1 - σ) (-(k : ℤ)) :=
    (UpperDigits.one_le_cnt_iff (by linarith [hWG.2]) _).2 (by rw [← ek]; exact hcon)
  rw [hA] at h1
  have h2 := cnt_big (X := x + 1 - r) (-(k : ℤ) - m) m (by omega)
  rw [show -(k : ℤ) - m + m = -(k : ℤ) by ring, ← ek] at h2
  linarith

theorem defOK_tail {F ρ G σ : ℚ} {k i : ℕ} (h : DefOK F ρ k) (hc : Chain F ρ i G σ) :
    DefOK G σ k :=
  fun m Y t hc' => h (i + m) Y t (Chain.append hc hc')

theorem step_ge {F ρ G σ W : ℚ} {k : ℕ} (hst : Step F ρ G σ) (hdef : F + 1 - ρ ≤ 1 / 2 ^ k)
    (hW : IsFusible W) (hWF : W ≤ F - 1 / 2 ^ k) : W ≤ G :=
  hst.2.1.2.2 W hW (by linarith)

theorem no_skip {F ρ G σ Y : ℚ} {k : ℕ} (hst : Step F ρ G σ) (hF : IsFusible F)
    (hdef : F + 1 - ρ ≤ 1 / 2 ^ k) (hY : IsFusible Y) (hYF : Y < F) (hk : 1 / 2 ^ k ≤ gapOf Y) :
    Y ≤ G := by
  have : Y + gapOf Y ≤ F := by
    by_contra hc
    push Not at hc
    exact MonP.no_between hY hF hYF hc
  exact step_ge hst hdef hY (by linarith)

/-- The chain cannot skip a fusible `Y` whose gap is at least the deficit bound. -/
theorem visit {F ρ G σ Y : ℚ} {m k : ℕ} (hc : Chain F ρ m G σ) (hF : IsFusible F)
    (hdef : DefOK F ρ k) (hY : IsFusible Y) (hk : 1 / 2 ^ k ≤ gapOf Y) (hYF : Y ≤ F)
    (hGY : G < Y) :
    ∃ m1 τ, m1 < m ∧ Chain F ρ m1 Y τ ∧ Chain Y τ (m - m1) G σ := by
  induction hc with
  | nil => linarith
  | @cons F ρ G1 σ1 G σ m hst htail ih =>
    rcases hYF.eq_or_lt with he | hlt
    · subst he
      exact ⟨0, ρ, by omega, .nil _ _, by simpa using Chain.cons hst htail⟩
    · have hd0 := hdef 0 F ρ (.nil F ρ)
      have hYG1 := no_skip hst hF hd0 hY hlt hk
      obtain ⟨m1, τ, hm1, h1, h2⟩ := ih (step_next hst).1
        (fun m' Y' t' hc' => hdef (m' + 1) Y' t' (.cons hst hc')) hYG1 hGY
      exact ⟨m1 + 1, τ, by omega, .cons hst h1,
        by rwa [show m + 1 - (m1 + 1) = m - m1 by omega]⟩

/-- After `m + 1` steps from `Y` the frame is at least `Y - 2^m · 2^-k`, as long as
`Y - 2^-q` is fusible for every `q ≥ 3`. -/
theorem seg_drop {Y τ : ℚ} {k : ℕ} (hdef : DefOK Y τ k)
    (hfus : ∀ q : ℕ, 3 ≤ q → IsFusible (Y - 1 / 2 ^ q)) :
    ∀ m G σ, Chain Y τ (m + 1) G σ → m + 3 ≤ k → Y - 1 / 2 ^ (k - m) ≤ G := by
  intro m
  induction m with
  | zero =>
    intro G σ hc hk
    cases hc with
    | cons hst h0 =>
      cases h0
      exact step_ge hst (hdef 0 Y τ (.nil _ _)) (hfus k (by omega)) (by simp)
  | succ m ih =>
    intro G σ hc hk
    obtain ⟨G', σ', h1, h2⟩ := Chain.split hc (m + 1) (by omega)
    rw [show m + 1 + 1 - (m + 1) = 1 by omega] at h2
    have hG' := ih G' σ' h1 (by omega)
    cases h2 with
    | cons hst h0 =>
      cases h0
      refine step_ge hst (hdef _ _ _ h1) (hfus (k - (m + 1)) (by omega)) ?_
      have e : (1 : ℚ) / 2 ^ (k - (m + 1)) = 2 * (1 / 2 ^ (k - m)) := by
        rw [show k - m = (k - (m + 1)) + 1 by omega, pow_succ]; field_simp
      have : (1 : ℚ) / 2 ^ k ≤ 1 / 2 ^ (k - m) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith

/-- A segment from a limit `Y` to `Y - 1/8` takes at least `k - 2` steps and deletes a head bit. -/
theorem segment {Y τ Y' τ' : ℚ} {m k : ℕ} (hc : Chain Y τ m Y' τ') (hY' : Y' = Y - 1 / 8)
    (hY : IsFusible Y) (hns : ¬ IsSucc Y) (hdef : DefOK Y τ k) (hk : 3 ≤ k)
    (hfus : ∀ q : ℕ, 3 ≤ q → IsFusible (Y - 1 / 2 ^ q)) :
    k - 2 ≤ m ∧ ∃ A, 1 ≤ A ∧ CS Y τ Y' τ' m A := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m'
    · cases hc; linarith
    · exact ⟨m', rfl⟩
  subst hY'
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have h := seg_drop hdef hfus m' _ _ hc (by omega)
    have : (1 : ℚ) / 2 ^ (k - m') ≤ 1 / 16 :=
      calc (1 : ℚ) / 2 ^ (k - m') ≤ 1 / 2 ^ 4 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        _ = 1 / 16 := by norm_num
    linarith
  · cases hc with
    | cons hst htail =>
      obtain ⟨A1, hA1, h1⟩ := step_CS_limit hst hY hns
      obtain ⟨A2, h2⟩ := chain_CS htail (step_next hst).1
      refine ⟨A1 + A2, by omega, ?_⟩
      have := h1.comp h2
      rwa [add_comm 1 m'] at this

theorem fus_sub {Y : ℚ} {q0 : ℕ} (hY : IsFusible Y) (h0 : 0 < Y) (hns : ¬ IsSucc Y)
    (hg : EnxLimit.Grid Y q0) (hq0 : q0 ≤ 3) : ∀ q : ℕ, 3 ≤ q → IsFusible (Y - 1 / 2 ^ q) :=
  fun q hq => EnxLimit.limit_sub_grid hY h0 hns (EnxLimit.gUp hg (by omega))

/-- Itinerary (4) : from the run of `3/2` to the frame `9/8` the chain visits `3/2`,
`11/8`, `5/4`; each of the three segments takes at least `k - 2` steps and deletes a head bit. -/
theorem itinerary98 {x r ρ : ℚ} {n i j : ℕ} (hx : x = sj (3 / 2) i) (hxF : IsFusible x)
    (hn : 1 ≤ n) (hW : InW x r) (hd0 : 0 < x + 1 - r) (hdk : x + 1 - r ≤ 1 / 2 ^ (hmax x + n))
    (hc : Chain x r j (9 / 8) ρ) :
    ∃ A, CS x r (9 / 8) ρ j A ∧ 3 ≤ A ∧ 3 * (hmax x + n - 2) ≤ j := by
  obtain ⟨h32F, h320, h32ns, h32h⟩ := LimFacts.X_facts 0
  obtain ⟨h118F, h1180, h118ns, h118h⟩ := LimFacts.Y_facts 2
  obtain ⟨h54F, h540, h54ns, h54h⟩ := LimFacts.Y_facts 1
  have e32 : LimFacts.X 0 = 3 / 2 := by norm_num [LimFacts.X]
  have e118 : LimFacts.Y 2 = 11 / 8 := by norm_num [LimFacts.Y]
  have e54 : LimFacts.Y 1 = 5 / 4 := by norm_num [LimFacts.Y]
  rw [e32] at h32F h320 h32ns h32h
  rw [e118] at h118F h1180 h118ns h118h
  rw [e54] at h54F h540 h54ns h54h
  have hxh : hmax x = 4 + i := by rw [hx, (sj_fus h32F i).2, h32h]
  set k := hmax x + n with hkdef
  have hk5 : 5 ≤ k := by omega
  have hH : (1 : ℚ) / 2 ^ k ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℚ) ^ 5 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk5
    linarith
  have g32 : gapOf (3 / 2 : ℚ) = 1 / 32 := by unfold gapOf; rw [h32h]; norm_num
  have g118 : gapOf (11 / 8 : ℚ) = 1 / 32 := by unfold gapOf; rw [h118h]; norm_num
  have g54 : gapOf (5 / 4 : ℚ) = 1 / 16 := by unfold gapOf; rw [h54h]; norm_num
  have hdef := defOK_of hxF hd0 hdk hW
  have hx32 : (3 / 2 : ℚ) ≤ x := hx ▸ (sj_bounds i).1
  obtain ⟨m1, τ1, hm1, c1, c1'⟩ :=
    visit hc hxF hdef h32F (by rw [g32]; exact hH) hx32 (by norm_num)
  have hdef1 := defOK_tail hdef c1
  obtain ⟨m2, τ2, hm2, c2, c2'⟩ :=
    visit c1' h32F hdef1 h118F (by rw [g118]; exact hH) (by norm_num) (by norm_num)
  have hdef2 := defOK_tail hdef1 c2
  obtain ⟨m3, τ3, hm3, c3, c3'⟩ :=
    visit c2' h118F hdef2 h54F (by rw [g54]; linarith) (by norm_num) (by norm_num)
  have hdef3 := defOK_tail hdef2 c3
  obtain ⟨A0, s0⟩ := chain_CS c1 hxF
  obtain ⟨l2, A2, hA2, s2⟩ := segment c2 (by norm_num) h32F h32ns hdef1 (by omega)
    (fus_sub h32F h320 h32ns (q0 := 1) ⟨3, by norm_num⟩ (by omega))
  obtain ⟨l3, A3, hA3, s3⟩ := segment c3 (by norm_num) h118F h118ns hdef2 (by omega)
    (fus_sub h118F h1180 h118ns (q0 := 3) ⟨11, by norm_num⟩ le_rfl)
  obtain ⟨l4, A4, hA4, s4⟩ := segment c3' (by norm_num) h54F h54ns hdef3 (by omega)
    (fus_sub h54F h540 h54ns (q0 := 2) ⟨5, by norm_num⟩ (by omega))
  have hall := ((s0.comp s2).comp s3).comp s4
  rw [show m1 + m2 + m3 + (j - m1 - m2 - m3) = j by omega] at hall
  exact ⟨_, hall, by omega, by omega⟩

/-- THE 9/8 THEOREM: base in the successor run of `3/2`, the chain of `r` reaches the
frame `9/8` and `b ∈ W(9/8)`: `h(b) ≤ h(r) - (k - 2)`, `H = 2^-k`. -/
theorem upper98 {x r a b ρ : ℚ} {n i j : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r))
    (hx : x = sj (3 / 2) i) (hc : Chain x r j (9 / 8) ρ) (hb : InW (9 / 8) b) :
    hmax b + (hmax x + n - 2) ≤ hmax r := by
  obtain ⟨hW, -⟩ := high_inW hS
  obtain ⟨A, hcs, hA, hj⟩ := itinerary98 hx hS.hx hS.hn hW (by linarith [hS.hrhi])
    (by linarith [hS.hrlo]) hc
  exact upper98_core hS hIH hx hc hb hcs hj hA

/-! ### The final case split -/

/-- UPPER after at least two limit departures before ordinary entry, for bases in `[lo, hi)`
(for `x < 25/16`, for `25/16 ≤ x < 13/8`). -/
def UpperMulti (lo hi : ℚ) : Prop :=
  ∀ {x r a b F ρ G₁ σ₁ G₂ σ₂ : ℚ} {n j i₁ i₂ : ℕ}, High x n r a b → IH (uOf x n r) →
    lo ≤ x → x < hi → EntryPrefix b x r j F ρ → InW F b →
    i₁ < i₂ → i₂ < j → Chain x r i₁ G₁ σ₁ → ¬ IsSucc G₁ → Chain x r i₂ G₂ σ₂ → ¬ IsSucc G₂ →
    hmax b ≤ hmax r

/-- UPPER for every HIGH split at a base below `13/8`, given only the two multi-limit ranges:
open bottoms, frame zero and successor-only chains (`upper_or_limit_entry`), exactly one limit
departure (`one_limit_upper`), and at least two (the hypotheses). -/
theorem upper_entry (hLow : UpperMulti 0 (25 / 16)) (hBand : UpperMulti (25 / 16) (13 / 8))
    {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) (hIH : IH (uOf x n r)) (hxcut : x < 13 / 8) :
    hmax b ≤ hmax r := by
  classical
  rcases upper_or_limit_entry hS hIH hxcut with h | ⟨j, F, ρ, hp, hb, i, G, σ, hij, hci, hG⟩
  · exact h
  have hex : ∃ i, i < j ∧ ∃ G σ, Chain x r i G σ ∧ ¬ IsSucc G := ⟨i, hij, G, σ, hci, hG⟩
  obtain ⟨hi0j, L, t, h1, hLns⟩ := Nat.find_spec hex
  have hs1 : ∀ i G σ, i < Nat.find hex → Chain x r i G σ → IsSucc G := by
    intro i G σ hi hc
    by_contra hns
    exact Nat.find_min hex hi ⟨by omega, G, σ, hc, hns⟩
  by_cases hmulti : ∃ i₂, Nat.find hex < i₂ ∧ i₂ < j ∧ ∃ G σ, Chain x r i₂ G σ ∧ ¬ IsSucc G
  · obtain ⟨i₂, h02, h2j, G₂, σ₂, hc2, hns2⟩ := hmulti
    rcases lt_or_ge x (25 / 16) with hx | hx
    · exact hLow hS hIH hS.hx.nonneg hx hp hb h02 h2j h1 hLns hc2 hns2
    · exact hBand hS hIH hx hxcut hp hb h02 h2j h1 hLns hc2 hns2
  push Not at hmulti
  set i0 := Nat.find hex with hi0
  obtain ⟨L', t', hpre, hrest⟩ := Chain.split hp.chain i0 hi0j.le
  obtain ⟨hL', ht'⟩ := Chain.unique hpre h1
  subst hL' ht'
  obtain ⟨v, hv⟩ : ∃ v, j = i0 + 1 + v := ⟨j - i0 - 1, by omega⟩
  rw [hv] at hp hrest
  rw [show i0 + 1 + v - i0 = v + 1 by omega] at hrest
  cases hrest with
  | @cons _ _ Z σ' _ _ _ hst h2 =>
    have hs2 : ∀ i G σ'', i < v → Chain Z σ' i G σ'' → IsSucc G := by
      intro i G σ'' hi hc
      have hcc : Chain x r (i0 + 1 + i) G σ'' := by
        have := Chain.append h1 (Chain.cons hst hc)
        rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this
      exact hmulti (i0 + 1 + i) (by omega) (by omega) G σ'' hcc
    have := one_limit_upper hS hIH hxcut hp hb h1 hs1 hLns hst h2 hs2
    omega

/-- `HighUpper21` from the two multi-limit range theorems only. -/
theorem highUpper21 (hLow : UpperMulti 0 (25 / 16)) (hBand : UpperMulti (25 / 16) (13 / 8)) :
    Assembly21.HighUpper21 := by
  intro x r a b n hS hIH _ hx _ _
  exact upper_entry hLow hBand hS hIH hx

/-- Below `21/8`, the exact-window partner is fusible and has height one less, given only UPPER
after at least two limit departures on the two base ranges `x < 25/16` and `25/16 ≤ x < 13/8`. -/
theorem conj_below_21_8' (hLow : UpperMulti 0 (25 / 16)) (hBand : UpperMulti (25 / 16) (13 / 8))
    {x y q : ℚ} {n : ℕ} (hiv : InIv x y q n) (hq : IsFusible q) (hlt : q < 21 / 8) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  Assembly21.conj_below_21_8 (highUpper21 hLow hBand) hiv hq hlt

end FusibleNumber.UpperWire
