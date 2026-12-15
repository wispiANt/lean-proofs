module
public import Fusible.FusBase
public import Fusible.GapA2Words

@[expose] public section

namespace FusibleNumber

open FusibleNumber.GapA2  -- pc, pc_zero, pc_rec, pc_one, pc_split: one owner, GapA2Words

/-! Step 1: for fusible `x < 2` with `2 - x = N / 2^K`,
`pc N ≤ K - log₂ N + 2`. We work with `fv n = pc n + log₂ n`; the claim is `fv N ≤ K + 2`. -/

/-- `pc n + log₂ n`. -/
def fv (n : ℕ) : ℕ := pc n + Nat.log 2 n

theorem pc_pow (j : ℕ) : pc (2 ^ j) = 1 := by
  have := pc_split j 1 0 (by positivity)
  simpa [pc_one, pc_zero] using this

theorem pc_pos : ∀ n : ℕ, 0 < n → 0 < pc n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [pc_rec]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := ih (n / 2) (by omega) (by omega); omega
    · omega

theorem pc_le_one : ∀ r : ℕ, pc r ≤ 1 → r = 0 ∨ ∃ i, r = 2 ^ i := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · exact Or.inl h0
    right
    rw [pc_rec] at hr
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rcases ih (r / 2) (by omega) (by omega) with h' | ⟨i, hi⟩
      · omega
      · exact ⟨i + 1, by rw [pow_succ]; omega⟩
    · have : pc (r / 2) = 0 := by omega
      have : r / 2 = 0 := by
        by_contra hne
        have := pc_pos (r / 2) (by omega); omega
      exact ⟨0, by omega⟩

theorem pc_add_le : ∀ s a b : ℕ, a + b = s → pc (a + b) ≤ pc a + pc b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [pc_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [pc_zero]
    rw [pc_rec (a + b), pc_rec a, pc_rec b]
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with h2 | h2
    · have e : (a + b) / 2 = a / 2 + b / 2 := by omega
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      rw [e]; omega
    · have e : (a + b) / 2 = a / 2 + b / 2 := by omega
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      rw [e]; omega
    · have e : (a + b) / 2 = a / 2 + b / 2 := by omega
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      rw [e]; omega
    · have e : (a + b) / 2 = (a / 2 + b / 2) + 1 := by omega
      have h3 := ih (a / 2 + b / 2 + 1) (by omega) (a / 2 + b / 2) 1 rfl
      have h4 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      rw [e, pc_one] at *
      omega

theorem pc_add (a b : ℕ) : pc (a + b) ≤ pc a + pc b := pc_add_le _ a b rfl

theorem fv_rec (m : ℕ) (hm : 2 ≤ m) : fv m = fv (m / 2) + 1 + m % 2 := by
  unfold fv
  rw [pc_rec m, Nat.log_of_one_lt_of_le (by norm_num) hm]
  omega

theorem fv_one : fv 1 = 1 := by simp [fv, pc_one]

theorem fv_two_mul (n : ℕ) (hn : 0 < n) : fv (2 * n) = fv n + 1 := by
  rw [fv_rec (2 * n) (by omega)]
  have h1 : 2 * n / 2 = n := by omega
  have h2 : 2 * n % 2 = 0 := by omega
  rw [h1, h2]

theorem fv_pow_mul (N : ℕ) (hN : 0 < N) (j : ℕ) : fv (2 ^ j * N) = fv N + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 ^ (j + 1) * N = 2 * (2 ^ j * N) by ring, fv_two_mul _ (by positivity), ih]
    ring

theorem fv_add_one : ∀ A : ℕ, 1 ≤ A → fv (A + 1) ≤ fv A + 1 := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    intro hA
    rcases Nat.lt_or_ge A 2 with h | h
    · have : A = 1 := by omega
      subst this
      rw [fv_rec 2 (by norm_num)]
    rw [fv_rec (A + 1) (by omega), fv_rec A h]
    rcases Nat.mod_two_eq_zero_or_one A with h1 | h1
    · have e1 : (A + 1) / 2 = A / 2 := by omega
      have e2 : (A + 1) % 2 = 1 := by omega
      rw [e1, e2, h1]
    · have e1 : (A + 1) / 2 = A / 2 + 1 := by omega
      have e2 : (A + 1) % 2 = 0 := by omega
      have := ih (A / 2) (by omega) (by omega)
      rw [e1, e2, h1]; omega

/-- Carry lemma: adding `2^i` to `A ≥ 2^i` raises `pc + log₂` by at most one. -/
theorem fv_add_pow (i : ℕ) : ∀ A : ℕ, 2 ^ i ≤ A → fv (A + 2 ^ i) ≤ fv A + 1 := by
  induction i with
  | zero => intro A hA; simpa using fv_add_one A (by simpa using hA)
  | succ i ih =>
    intro A hA
    have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [hp] at hA ⊢
    rw [fv_rec (A + 2 * 2 ^ i) (by omega), fv_rec A (by omega)]
    have e1 : (A + 2 * 2 ^ i) / 2 = A / 2 + 2 ^ i := by omega
    have e2 : (A + 2 * 2 ^ i) % 2 = A % 2 := by omega
    have := ih (A / 2) (by omega)
    rw [e1, e2]; omega

theorem log_eq (m n : ℕ) (h1 : 2 ^ m ≤ n) (h2 : n < 2 * 2 ^ m) : Nat.log 2 n = m :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 (by rw [pow_succ]; omega)

/-- The combinatorial core (Step 1, with A ≤ B, all scaled by `2^M`). -/
theorem fv_core (M A B : ℕ) (hA0 : 0 < A) (hAB : A ≤ B) (hB2 : B ≤ 2 * 2 ^ M)
    (hdiff : B < A + 2 ^ M) (hsum : 2 ^ M < A + B) (fA : fv A ≤ M + 2) (fB : fv B ≤ M + 2) :
    fv (A + B - 2 ^ M) ≤ M + 3 := by
  rcases Nat.lt_or_ge B (2 ^ M) with h3 | h3
  · -- case B < 1
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp at h3; omega
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hp] at h3 hsum hdiff ⊢
    set t := 2 ^ m with ht
    have hlB : Nat.log 2 B = m := log_eq m B (by omega) (by omega)
    have pB : pc B ≤ 3 := by unfold fv at fB; omega
    have sB : pc B = pc 1 + pc (B - t) := by
      have := pc_split m 1 (B - t) (by omega)
      rw [← ht, show t * 1 + (B - t) = B by omega] at this; exact this
    rw [pc_one] at sB
    rcases Nat.lt_or_ge A t with hA | hA
    · -- A < 1/2
      have sX : pc (A + (B - t)) = pc 1 + pc (A + B - 2 * t) := by
        have := pc_split m 1 (A + B - 2 * t) (by omega)
        rw [← ht, show t * 1 + (A + B - 2 * t) = A + (B - t) by omega] at this; exact this
      rw [pc_one] at sX
      have := pc_add A (B - t)
      have hl := Nat.log_mono_right (b := 2) (show A + B - 2 * t ≤ A by omega)
      unfold fv at fA ⊢; omega
    · -- A ≥ 1/2
      have sA : pc A = pc 1 + pc (A - t) := by
        have := pc_split m 1 (A - t) (by omega)
        rw [← ht, show t * 1 + (A - t) = A by omega] at this; exact this
      rw [pc_one] at sA
      have e : A + B - 2 * t = (A - t) + (B - t) := by omega
      have := pc_add (A - t) (B - t)
      have hl := Nat.log_mono_right (b := 2) (show A + B - 2 * t ≤ A by omega)
      rw [e] at hl ⊢
      unfold fv at fA ⊢; omega
  rcases Nat.lt_or_ge B (2 * 2 ^ M) with h2 | h2
  · -- case B ∈ [1, 2)
    have hlB : Nat.log 2 B = M := log_eq M B h3 h2
    have sB : pc B = pc 1 + pc (B - 2 ^ M) := by
      have := pc_split M 1 (B - 2 ^ M) (by omega)
      rw [show 2 ^ M * 1 + (B - 2 ^ M) = B by omega] at this; exact this
    rw [pc_one] at sB
    have : pc (B - 2 ^ M) ≤ 1 := by unfold fv at fB; omega
    rcases pc_le_one _ this with h0 | ⟨i, hi⟩
    · rw [show A + B - 2 ^ M = A by omega]; omega
    · rw [show A + B - 2 ^ M = A + 2 ^ i by omega]
      have := fv_add_pow i A (by omega)
      omega
  · -- case B = 2
    rw [show A + B - 2 ^ M = A + 2 ^ M by omega]
    have := fv_add_pow M A (by omega)
    omega

/-- `2 - a` has a natural-number numerator at every large enough scale. -/
theorem rep_two_sub {a : ℚ} (ha : IsFusible a) (h2 : a < 2) :
    ∃ k : ℕ, ∀ M, k ≤ M → ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (2 - a) * 2 ^ M := by
  obtain ⟨k, p, rfl⟩ := dyadic ha
  refine ⟨k, fun M hM => ?_⟩
  set z : ℤ := (2 * 2 ^ k - p) * 2 ^ (M - k) with hzdef
  have hz : ((z : ℤ) : ℚ) = (2 - p / 2 ^ k) * 2 ^ M := by
    have e : (2 : ℚ) ^ M = 2 ^ k * 2 ^ (M - k) := by rw [← pow_add]; congr 1; omega
    rw [e, hzdef]; push_cast; field_simp
  have hpos : (0 : ℚ) < (z : ℚ) := by
    rw [hz]; apply mul_pos <;> [linarith; positivity]
  have hz0 : 0 < z := by exact_mod_cast hpos
  refine ⟨z.toNat, by omega, ?_⟩
  have : ((z.toNat : ℤ) : ℚ) = (z : ℚ) := by rw [Int.toNat_of_nonneg hz0.le]
  rw [← hz, ← this, Int.cast_natCast]

theorem fa_good {x : ℚ} (hx : IsFusible x) :
    x < 2 → ∀ K N : ℕ, 0 < N → 2 - x = (N : ℚ) / 2 ^ K → fv N ≤ K + 2 := by
  induction hx with
  | zero =>
    intro _ K N _ hrep
    have hq : (N : ℚ) = 2 ^ (K + 1) := by
      rw [pow_succ]; field_simp at hrep; linarith
    have hN : N = 2 ^ (K + 1) := by exact_mod_cast hq
    subst hN
    simp only [fv, pc_pow, Nat.log_pow (by norm_num : 1 < 2)]
    omega
  | fuse a b ha hb hab iha ihb =>
    intro hx2 K N hN hrep
    have hla := fuse_gt_left hab
    have hlb := fuse_gt_right hab
    have ha2 : a < 2 := by linarith
    have hb2 : b < 2 := by linarith
    have ha0 := nonneg ha
    have hb0 := nonneg hb
    obtain ⟨ka, hka⟩ := rep_two_sub ha ha2
    obtain ⟨kb, hkb⟩ := rep_two_sub hb hb2
    set M := ka + kb + K with hMdef
    obtain ⟨NA, hNA0, hNA⟩ := hka M (by omega)
    obtain ⟨NB, hNB0, hNB⟩ := hkb M (by omega)
    have hP : (0 : ℚ) < 2 ^ M := by positivity
    have fA := iha ha2 M NA hNA0 (by rw [hNA]; field_simp)
    have fB := ihb hb2 M NB hNB0 (by rw [hNB]; field_simp)
    -- the numerator of 2 - x at scale M + 1
    have hN' : ((2 ^ (M + 1 - K) * N : ℕ) : ℚ) + 2 ^ M = NA + NB := by
      have e : (2 : ℚ) ^ (M + 1) = 2 ^ K * 2 ^ (M + 1 - K) := by
        rw [← pow_add]; congr 1; omega
      have h1 : ((2 ^ (M + 1 - K) * N : ℕ) : ℚ) = (2 - (a + b + 1) / 2) * 2 ^ (M + 1) := by
        rw [hrep, e]; push_cast; field_simp
      rw [h1, hNA, hNB, pow_succ]; ring
    have hS : 2 ^ (M + 1 - K) * N + 2 ^ M = NA + NB := by exact_mod_cast hN'
    have hd := abs_lt.mp hab
    have bA : NA ≤ 2 * 2 ^ M := by
      have : (NA : ℚ) ≤ 2 * 2 ^ M := by rw [hNA]; nlinarith
      exact_mod_cast this
    have bB : NB ≤ 2 * 2 ^ M := by
      have : (NB : ℚ) ≤ 2 * 2 ^ M := by rw [hNB]; nlinarith
      exact_mod_cast this
    have dAB : NB < NA + 2 ^ M := by
      have : (NB : ℚ) < NA + 2 ^ M := by rw [hNA, hNB]; nlinarith
      exact_mod_cast this
    have dBA : NA < NB + 2 ^ M := by
      have : (NA : ℚ) < NB + 2 ^ M := by rw [hNA, hNB]; nlinarith
      exact_mod_cast this
    have hpos : 0 < 2 ^ (M + 1 - K) * N := by positivity
    have key : fv (NA + NB - 2 ^ M) ≤ M + 3 := by
      rcases le_total NA NB with h | h
      · exact fv_core M NA NB hNA0 h bB dAB (by omega) fA fB
      · rw [add_comm NA NB]
        exact fv_core M NB NA hNB0 h bA dBA (by omega) fB fA
    rw [show NA + NB - 2 ^ M = 2 ^ (M + 1 - K) * N by omega, fv_pow_mul N hN] at key
    omega

theorem fa_superset {x : ℚ} (hx : IsFusible x) (h2 : x < 2) (K N : ℕ) (hN : 0 < N)
    (hrep : 2 - x = (N : ℚ) / 2 ^ K) :
    (((Nat.digits 2 N).count 1 : ℕ) : ℤ) ≤ (K : ℤ) - (Nat.log 2 N : ℤ) + 2 := by
  have h := fa_good hx h2 K N hN hrep
  have h' : pc N + Nat.log 2 N ≤ K + 2 := h
  show ((pc N : ℕ) : ℤ) ≤ (K : ℤ) - (Nat.log 2 N : ℤ) + 2
  omega

end FusibleNumber
