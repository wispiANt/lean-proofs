module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.MulAntidiagonal
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FusibleNumber

inductive IsFusible : ℚ → Prop
  | zero : IsFusible 0
  | fuse (a b : ℚ) : IsFusible a → IsFusible b → |a - b| < 1 → IsFusible ((a + b + 1) / 2)

theorem fuse_gt_left {a b : ℚ} (h : |a - b| < 1) : a < (a + b + 1) / 2 := by
  have := (abs_lt.mp h).2
  linarith

theorem fuse_gt_right {a b : ℚ} (h : |a - b| < 1) : b < (a + b + 1) / 2 := by
  have := (abs_lt.mp h).1
  linarith

theorem nonneg {z : ℚ} (h : IsFusible z) : 0 ≤ z := by
  induction h with
  | zero => exact le_refl _
  | fuse a b _ _ hab iha ihb =>
    have := fuse_gt_left hab
    linarith

theorem add_one {z : ℚ} (h : IsFusible z) : IsFusible (z + 1) := by
  induction h with
  | zero =>
    have h1 : IsFusible (1 / 2) := by
      have := IsFusible.fuse 0 0 IsFusible.zero IsFusible.zero (by norm_num)
      norm_num at this ⊢
      exact this
    have := IsFusible.fuse (1 / 2) (1 / 2) h1 h1 (by norm_num)
    norm_num at this ⊢
    exact this
  | fuse a b _ _ hab iha ihb =>
    have h2 : |(a + 1) - (b + 1)| < 1 := by
      rw [show (a + 1) - (b + 1) = a - b by ring]
      exact hab
    have := IsFusible.fuse (a + 1) (b + 1) iha ihb h2
    rw [show ((a + 1) + (b + 1) + 1) / 2 = (a + b + 1) / 2 + 1 by ring] at this
    exact this

theorem window {z : ℚ} (h : IsFusible z) (n : ℕ) : IsFusible (z + 1 - 1 / 2 ^ n) := by
  induction n with
  | zero =>
    norm_num
    exact h
  | succ n ih =>
    have hp : (0 : ℚ) < 1 / 2 ^ n := by positivity
    have hle : (1 : ℚ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hab : |z - (z + 1 - 1 / 2 ^ n)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have := IsFusible.fuse z _ h ih hab
    have e : (z + (z + 1 - 1 / 2 ^ n) + 1) / 2 = z + 1 - 1 / 2 ^ (n + 1) := by
      rw [pow_succ]
      field_simp
      ring
    rw [e] at this
    exact this

theorem dyadic {z : ℚ} (h : IsFusible z) : ∃ k : ℕ, ∃ p : ℤ, z = p / 2 ^ k := by
  induction h with
  | zero => exact ⟨0, 0, by simp⟩
  | fuse a b _ _ _ iha ihb =>
    obtain ⟨k, p, rfl⟩ := iha
    obtain ⟨l, q, rfl⟩ := ihb
    refine ⟨k + l + 1, p * 2 ^ l + q * 2 ^ k + 2 ^ (k + l), ?_⟩
    push_cast
    rw [pow_succ, pow_add]
    field_simp

theorem one_sub {n : ℕ} : IsFusible (1 - 1 / 2 ^ n) := by
  have := window IsFusible.zero n
  rw [zero_add] at this
  exact this

theorem lt_one_iff {z : ℚ} (h : IsFusible z) (hz : z < 1) : ∃ n : ℕ, z = 1 - 1 / 2 ^ n := by
  induction h with
  | zero => exact ⟨0, by norm_num⟩
  | fuse a b ha hb hab iha ihb =>
    have a0 := nonneg ha
    have b0 := nonneg hb
    obtain ⟨m, rfl⟩ := iha (by linarith)
    obtain ⟨n, rfl⟩ := ihb (by linarith)
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine ⟨n + 1, ?_⟩
      rw [pow_succ]
      field_simp
      ring
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨m + 1, ?_⟩
      rw [pow_succ]
      field_simp
      ring
    exfalso
    have k1 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℚ) ^ 1 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
      linarith
    have k2 : (1 : ℚ) / 2 ^ n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℚ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith
    linarith

theorem fuse_bounds {a b : ℚ} (h : |a - b| < 1) (hab : a ≤ b) :
    (a + b + 1) / 2 - 1 < a ∧ a ≤ (a + b + 1) / 2 - 1 / 2 := by
  have := (abs_lt.mp h).1
  constructor <;> linarith


/-- `FusH z n`: z has a fusion representation tree of height exactly n. -/
inductive FusH : ℚ → ℕ → Prop
  | zero : FusH 0 0
  | fuse (a b : ℚ) (i j : ℕ) : FusH a i → FusH b j → |a - b| < 1 → FusH ((a + b + 1) / 2) (max i j + 1)

theorem FusH.isFusible {z : ℚ} {n : ℕ} (h : FusH z n) : IsFusible z := by
  induction h with
  | zero => exact IsFusible.zero
  | fuse a b i j _ _ hab iha ihb => exact IsFusible.fuse a b iha ihb hab

theorem IsFusible.exists_fusH {z : ℚ} (h : IsFusible z) : ∃ n, FusH z n := by
  induction h with
  | zero => exact ⟨0, FusH.zero⟩
  | fuse a b _ _ hab iha ihb =>
    obtain ⟨i, hi⟩ := iha
    obtain ⟨j, hj⟩ := ihb
    exact ⟨_, FusH.fuse a b i j hi hj hab⟩

theorem FusH.dyadic {z : ℚ} {n : ℕ} (h : FusH z n) : ∀ m, n ≤ m → ∃ p : ℤ, z = p / 2 ^ m := by
  induction h with
  | zero => intro m _; exact ⟨0, by simp⟩
  | fuse a b i j _ _ _ iha ihb =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨p, hp⟩ := iha m' (by omega)
    obtain ⟨q, hq⟩ := ihb m' (by omega)
    refine ⟨p + q + 2 ^ m', ?_⟩
    rw [hp, hq]
    push_cast
    field_simp
    ring

theorem FusH.dyadic_self {z : ℚ} {n : ℕ} (h : FusH z n) : ∃ p : ℤ, z = p / 2 ^ n :=
  h.dyadic n le_rfl

theorem FusH.eq_zero {z : ℚ} (h : FusH z 0) : z = 0 := by
  cases h with
  | zero => rfl

theorem gran (p q : ℤ) (m : ℕ) (h : |(p : ℚ) / 2 ^ m - q / 2 ^ m| < 1) :
    |(p : ℚ) / 2 ^ m - q / 2 ^ m| ≤ 1 - 1 / 2 ^ m := by
  have h2 : (0 : ℚ) < 2 ^ m := by positivity
  rw [← sub_div, abs_div, abs_of_pos h2] at h ⊢
  rw [div_lt_one h2] at h
  have h3 : |p - q| < (2 : ℤ) ^ m := by
    have : ((|p - q| : ℤ) : ℚ) < ((2 : ℤ) ^ m : ℤ) := by push_cast; exact h
    exact_mod_cast this
  have h4 : |p - q| + 1 ≤ (2 : ℤ) ^ m := h3
  have h5 : ((|p - q| : ℤ) : ℚ) + 1 ≤ ((2 : ℤ) ^ m : ℤ) := by exact_mod_cast h4
  push_cast at h5
  rw [div_le_iff₀ h2]
  have : (1 - 1 / (2 : ℚ) ^ m) * 2 ^ m = 2 ^ m - 1 := by field_simp
  linarith

theorem gran_fus {a b : ℚ} {i j : ℕ} (ha : FusH a i) (hb : FusH b j) (hji : j ≤ i)
    (hab : |a - b| < 1) : |a - b| ≤ 1 - 1 / 2 ^ i := by
  obtain ⟨p, rfl⟩ := ha.dyadic i le_rfl
  obtain ⟨q, rfl⟩ := hb.dyadic i hji
  exact gran p q i hab

theorem add_step {a b : ℚ} {i j : ℕ} (ha : FusH a i) (hb : FusH b j) (hji : j ≤ i)
    (hab : |a - b| < 1) (ih : FusH (a + 1 / 2 ^ (i + 1)) (i + 1)) :
    FusH ((a + b + 1) / 2 + 1 / 2 ^ (max i j + 1 + 1)) (max i j + 1 + 1) := by
  have hg := gran_fus ha hb hji hab
  have hm : max i j = i := max_eq_left hji
  rw [hm]
  have hp : (1 : ℚ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 := by rw [pow_succ]; field_simp
  have hpos : (0 : ℚ) < 1 / 2 ^ i := by positivity
  have hab' : |a + 1 / 2 ^ (i + 1) - b| < 1 := by
    rw [abs_lt] at hab ⊢
    rw [abs_le] at hg
    constructor <;> nlinarith
  have := FusH.fuse _ _ _ _ ih hb hab'
  have hm2 : max (i + 1) j = i + 1 := max_eq_left (by omega)
  rw [hm2] at this
  convert this using 1
  rw [pow_succ, pow_succ]
  field_simp
  ring

/-- ENX Lemma 2.8. -/
theorem FusH.add {z : ℚ} {n : ℕ} (h : FusH z n) : FusH (z + 1 / 2 ^ (n + 1)) (n + 1) := by
  induction h with
  | zero =>
    have := FusH.fuse 0 0 0 0 FusH.zero FusH.zero (by simp)
    convert this using 1 <;> norm_num
  | fuse a b i j ha hb hab iha ihb =>
    rcases le_total j i with hji | hij
    · exact add_step ha hb hji hab iha
    · have := add_step hb ha hij (by rwa [abs_sub_comm]) ihb
      rw [max_comm, show (b + a + 1) / 2 = (a + b + 1) / 2 by ring] at this
      exact this

theorem sub_step {a b : ℚ} {i j : ℕ} (ha : FusH a i) (hb : FusH b j) (hji : j ≤ i)
    (hab : |a - b| < 1) (ih : 0 < i → IsFusible (a - 1 / 2 ^ i)) :
    IsFusible ((a + b + 1) / 2 - 1 / 2 ^ (max i j + 1)) := by
  have hm : max i j = i := max_eq_left hji
  rw [hm]
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have hj : j = 0 := by omega
    subst hj
    rw [ha.eq_zero, hb.eq_zero]
    norm_num
    exact IsFusible.zero
  · have hfa := ih hi
    have hg := gran_fus ha hb hji hab
    have hp : (1 : ℚ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 := by rw [pow_succ]; field_simp
    by_cases hc : |a - 1 / 2 ^ i - b| < 1
    · have := IsFusible.fuse _ _ hfa hb.isFusible hc
      convert this using 1
      rw [hp]; ring
    · have hpos : (0 : ℚ) < 1 / 2 ^ i := by positivity
      rw [abs_lt] at hab
      rw [abs_le] at hg
      rw [abs_lt, not_and_or, not_lt, not_lt] at hc
      have hba : b - a = 1 - 1 / 2 ^ i := by
        rcases hc with hc | hc <;> linarith
      convert hb.isFusible using 1
      rw [hp]; linarith

/-- ENX Lemma 2.9. -/
theorem FusH.sub {z : ℚ} {n : ℕ} (h : FusH z n) (hn : 0 < n) : IsFusible (z - 1 / 2 ^ n) := by
  induction h with
  | zero => omega
  | fuse a b i j ha hb hab iha ihb =>
    rcases le_total j i with hji | hij
    · exact sub_step ha hb hji hab iha
    · have := sub_step hb ha hij (by rwa [abs_sub_comm]) ihb
      rw [max_comm, show (b + a + 1) / 2 = (a + b + 1) / 2 by ring] at this
      exact this


open scoped Pointwise

theorem IsFusible.nonneg {q : ℚ} (h : IsFusible q) : 0 ≤ q := by
  induction h with
  | zero => exact le_refl 0
  | fuse a b _ _ _ iha ihb => linarith

/-- the fusible numbers below a real bound -/
def below (t : ℝ) : Set ℚ := {q | IsFusible q ∧ (q : ℝ) < t}

theorem below_mono {s t : ℝ} (h : s ≤ t) : below s ⊆ below t :=
  fun _ hq => ⟨hq.1, lt_of_lt_of_le hq.2 h⟩

theorem isWF_fusible : Set.IsWF {z : ℚ | IsFusible z} := by
  by_cases hall : ∀ t : ℝ, (below t).IsWF
  · rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have h := hall ((f 0 : ℝ) + 1)
    rw [Set.isWF_iff_no_descending_seq] at h
    refine h f hf fun n => ⟨hmem n, ?_⟩
    have : f n ≤ f 0 := hf.antitone (Nat.zero_le n)
    have : (f n : ℝ) ≤ f 0 := by exact_mod_cast this
    linarith
  exfalso
  push_neg at hall
  obtain ⟨t0, ht0⟩ := hall
  set T : Set ℝ := {t | (below t).IsWF} with hT
  have hbdd : BddAbove T := by
    refine ⟨t0, fun t ht => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact ht0 (Set.IsWF.mono ht (below_mono hlt.le))
  have hne : T.Nonempty := by
    refine ⟨0, ?_⟩
    have : below 0 = ∅ := by
      ext q
      simp only [below, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hq
      exact_mod_cast hq.nonneg
    show (below 0).IsWF
    rw [this]
    exact Set.isWF_empty
  set m := sSup T with hm
  -- the fusible numbers below m are well-founded
  have hA : (below m).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    obtain ⟨t, htT, ht⟩ := exists_lt_of_lt_csSup hne (hmem 0).2
    have h : (below t).IsWF := htT
    rw [Set.isWF_iff_no_descending_seq] at h
    refine h f hf fun n => ⟨(hmem n).1, ?_⟩
    have : f n ≤ f 0 := hf.antitone (Nat.zero_le n)
    have : (f n : ℝ) ≤ f 0 := by exact_mod_cast this
    linarith
  -- gap above m - 1
  have hgap : ∃ η : ℝ, 0 < η ∧ ∀ q ∈ below m, m - 1 < q → m - 1 + η ≤ q := by
    set G : Set ℚ := {q | q ∈ below m ∧ m - 1 < (q : ℝ)} with hG
    have hGwf : G.IsWF := Set.IsWF.mono hA (fun q hq => hq.1)
    by_cases hGne : G.Nonempty
    · refine ⟨(hGwf.min hGne : ℝ) - (m - 1), ?_, ?_⟩
      · have := (hGwf.min_mem hGne).2
        linarith
      · intro q hq hq'
        have := hGwf.not_lt_min hGne ⟨hq, hq'⟩
        push_neg at this
        have : ((hGwf.min hGne : ℚ) : ℝ) ≤ q := by exact_mod_cast this
        linarith
    · refine ⟨1, one_pos, fun q hq hq' => ?_⟩
      exact absurd ⟨q, hq, hq'⟩ hGne
  obtain ⟨η, hη, hgapη⟩ := hgap
  set δ : ℝ := min (η / 3) (1 / 4) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ η / 3 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
  -- the fusible numbers below m + δ are well-founded
  have hC : (below (m + δ)).IsWF := by
    have hS : ((fun z : ℚ => (z + 1) / 2) '' (below m + below m)).IsWF := by
      apply Set.IsPWO.isWF
      apply Set.IsPWO.image_of_monotone (hA.isPWO.add hA.isPWO)
      intro x y hxy
      simp only
      linarith
    refine Set.IsWF.mono ((Set.isWF_singleton (a := (0 : ℚ))).union hS) ?_
    intro y hy
    obtain ⟨hyF, hylt⟩ := hy
    cases hyF with
    | zero => exact Or.inl rfl
    | fuse a b ha hb hab =>
      right
      have hab' := abs_lt.mp hab
      have hab1 : ((a : ℝ) - b) < 1 := by exact_mod_cast hab'.2
      have hab2 : -1 < ((a : ℝ) - b) := by exact_mod_cast hab'.1
      have hyr : (((a + b + 1) / 2 : ℚ) : ℝ) = ((a : ℝ) + b + 1) / 2 := by push_cast; ring
      rw [hyr] at hylt
      have hbm : (b : ℝ) < m := by
        by_contra hcon
        push_neg at hcon
        have h1 := hgapη a ⟨ha, by linarith⟩ (by linarith)
        linarith
      have ham : (a : ℝ) < m := by
        by_contra hcon
        push_neg at hcon
        have h1 := hgapη b ⟨hb, by linarith⟩ (by linarith)
        linarith
      refine ⟨a + b, Set.add_mem_add ⟨ha, ham⟩ ⟨hb, hbm⟩, rfl⟩
  have hle : m + δ ≤ m := le_csSup hbdd hC
  linarith

theorem wellFounded_lt : WellFounded (fun a b : {z : ℚ // IsFusible z} => a.1 < b.1) :=
  isWF_fusible


theorem sub_high_step {a b : ℚ} {i j : ℕ} (ha : FusH a i) (hb : FusH b j) (hji : j ≤ i)
    (hab : |a - b| < 1) (ih : 0 < i → ∃ k, i - 1 ≤ k ∧ FusH (a - 1 / 2 ^ i) k) :
    ∃ k, max i j + 1 - 1 ≤ k ∧ FusH ((a + b + 1) / 2 - 1 / 2 ^ (max i j + 1)) k := by
  have hm : max i j = i := max_eq_left hji
  rw [hm]
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have hj : j = 0 := by omega
    subst hj
    rw [ha.eq_zero, hb.eq_zero]
    refine ⟨0, le_rfl, ?_⟩
    norm_num
    exact FusH.zero
  · obtain ⟨k, hk, hfa⟩ := ih hi
    have hg := gran_fus ha hb hji hab
    have hp : (1 : ℚ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 := by rw [pow_succ]; field_simp
    by_cases hc : |a - 1 / 2 ^ i - b| < 1
    · refine ⟨max k j + 1, by have := le_max_left k j; omega, ?_⟩
      have := FusH.fuse _ _ _ _ hfa hb hc
      convert this using 1
      rw [hp]; ring
    · have hpos : (0 : ℚ) < 1 / 2 ^ i := by positivity
      rw [abs_lt] at hab
      rw [abs_le] at hg
      rw [abs_lt, not_and_or, not_lt, not_lt] at hc
      have hba : b - a = 1 - 1 / 2 ^ i := by
        rcases hc with hc | hc <;> linarith
      have h1 := FusH.fuse _ _ _ _ hfa hfa (by simp)
      have h2 := FusH.fuse _ _ _ _ h1 h1 (by simp)
      refine ⟨max (max k k + 1) (max k k + 1) + 1, by simp only [max_self]; omega, ?_⟩
      convert h2 using 1
      rw [hp]; linarith

/-- ENX Lemma 2.9 (height half): for a tree of height `n > 0`, z - 1/2^n has a presentation of height at least n - 1. -/
theorem FusH.sub_high {z : ℚ} {n : ℕ} (h : FusH z n) (hn : 0 < n) :
    ∃ k, n - 1 ≤ k ∧ FusH (z - 1 / 2 ^ n) k := by
  induction h with
  | zero => omega
  | fuse a b i j ha hb hab iha ihb =>
    rcases le_total j i with hji | hij
    · exact sub_high_step ha hb hji hab iha
    · have := sub_high_step hb ha hij (by rwa [abs_sub_comm]) ihb
      rw [max_comm, show (b + a + 1) / 2 = (a + b + 1) / 2 by ring] at this
      exact this

theorem heights_bdd {z : ℚ} (h : IsFusible z) : BddAbove {n | FusH z n} := by
  by_contra hb
  rw [not_bddAbove_iff] at hb
  set S : Set ℚ := {w | ∃ n, FusH z n ∧ w = z + 1 / 2 ^ (n + 1)} with hS
  have hSwf : S.IsWF := isWF_fusible.mono (by
    rintro w ⟨n, hn, rfl⟩
    exact hn.add.isFusible)
  obtain ⟨n0, hn0⟩ := h.exists_fusH
  have hne : S.Nonempty := ⟨_, n0, hn0, rfl⟩
  obtain ⟨n1, hn1, he⟩ := hSwf.min_mem hne
  obtain ⟨n2, hn2, hlt⟩ := hb n1
  have := hSwf.not_lt_min hne ⟨n2, hn2, rfl⟩
  rw [he] at this
  apply this
  have h2 : (2 : ℚ) ^ (n1 + 1) < 2 ^ (n2 + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have := one_div_lt_one_div_of_lt (by positivity) h2
  linarith

noncomputable def hmax (z : ℚ) : ℕ := sSup {n | FusH z n}

theorem fusH_hmax {z : ℚ} (h : IsFusible z) : FusH z (hmax z) :=
  Nat.sSup_mem h.exists_fusH (heights_bdd h)

theorem le_hmax {z : ℚ} {n : ℕ} (h : FusH z n) : n ≤ hmax z :=
  le_csSup (heights_bdd h.isFusible) h

theorem hmax_le {z : ℚ} {N : ℕ} (h : IsFusible z) (H : ∀ n, FusH z n → n ≤ N) : hmax z ≤ N :=
  csSup_le h.exists_fusH H

theorem dy_step {p q : ℤ} {m : ℕ} (h : (p : ℚ) / 2 ^ m < q / 2 ^ m) :
    (p : ℚ) / 2 ^ m + 1 / 2 ^ m ≤ q / 2 ^ m := by
  have h2 : (0 : ℚ) < 2 ^ m := by positivity
  rw [div_lt_div_iff_of_pos_right h2] at h
  have hpq : p < q := by exact_mod_cast h
  have : p + 1 ≤ q := Int.add_one_le_iff.mpr hpq
  rw [← add_div, div_le_div_iff_of_pos_right h2]
  exact_mod_cast this

theorem gap {z : ℚ} (h : IsFusible z) :
    ∀ w, IsFusible w → ¬ (z < w ∧ w < z + 1 / 2 ^ (hmax z + 1)) := by
  have hz := fusH_hmax h
  intro w₀ hw0 hlt0
  set G : Set ℚ := {w | IsFusible w ∧ z < w ∧ w < z + 1 / 2 ^ (hmax z + 1)} with hG
  have hGwf : G.IsWF := isWF_fusible.mono (fun w hw => hw.1)
  have hne : G.Nonempty := ⟨w₀, hw0, hlt0⟩
  have hmin := hGwf.min_mem hne
  have hlow : ∀ v, v ∈ G → ¬ v < hGwf.min hne := fun v hv => hGwf.not_lt_min hne hv
  generalize hGwf.min hne = w at hmin hlow
  obtain ⟨hwF, hzw, hwz⟩ := hmin
  obtain ⟨m, hm⟩ := hwF.exists_fusH
  have hmn : hmax z + 2 ≤ m := by
    by_contra hc
    push Not at hc
    obtain ⟨p, hp⟩ := hm.dyadic (hmax z + 1) (by omega)
    obtain ⟨q, hq⟩ := hz.dyadic (hmax z + 1) (by omega)
    have h1 : (q : ℚ) / 2 ^ (hmax z + 1) < p / 2 ^ (hmax z + 1) := by
      rw [← hp, ← hq]; exact hzw
    have h2 : (p : ℚ) / 2 ^ (hmax z + 1) < q / 2 ^ (hmax z + 1) + 1 / 2 ^ (hmax z + 1) := by
      rw [← hp, ← hq]; exact hwz
    have := dy_step h1
    linarith
  have hm0 : 0 < m := by omega
  obtain ⟨k, hk, hwk⟩ := hm.sub_high hm0
  obtain ⟨p, hp⟩ := hm.dyadic m le_rfl
  obtain ⟨q, hq⟩ := hz.dyadic m (by omega)
  have hpos : (0 : ℚ) < 1 / 2 ^ m := by positivity
  have hge : z ≤ w - 1 / 2 ^ m := by
    have h1 : (q : ℚ) / 2 ^ m < p / 2 ^ m := by rw [← hp, ← hq]; exact hzw
    have := dy_step h1
    rw [← hp, ← hq] at this
    linarith
  rcases hge.lt_or_eq with hgt | heq
  · exact hlow (w - 1 / 2 ^ m) ⟨hwk.isFusible, hgt, by linarith⟩ (by linarith)
  · rw [← heq] at hwk
    have := le_hmax hwk
    omega

/-- ENX Lemma 2.12: the successor of z is z + 2^-(hmax z + 1). -/
theorem succ_eq {z : ℚ} (h : IsFusible z) : IsFusible (z + 1 / 2 ^ (hmax z + 1)) ∧
    ∀ w, IsFusible w → ¬ (z < w ∧ w < z + 1 / 2 ^ (hmax z + 1)) :=
  ⟨(fusH_hmax h).add.isFusible, gap h⟩

/-- ENX Lemma 2.12, second half: hmax (s z) = hmax z + 1. -/
theorem hmax_succ {z : ℚ} (h : IsFusible z) : hmax (z + 1 / 2 ^ (hmax z + 1)) = hmax z + 1 := by
  have h1 := (fusH_hmax h).add
  apply le_antisymm _ (le_hmax h1)
  apply hmax_le h1.isFusible
  intro m hm
  by_contra hc
  push Not at hc
  have hw := FusH.sub hm (by omega)
  apply gap h _ hw
  have h2 : (2 : ℚ) ^ (hmax z + 1) < 2 ^ m := pow_lt_pow_right₀ (by norm_num) hc
  have := one_div_lt_one_div_of_lt (by positivity) h2
  have hpos : (0 : ℚ) < 1 / 2 ^ m := by positivity
  constructor <;> linarith

theorem succ_unique {x y : ℚ} (hx : IsFusible x) (hy : IsFusible y) (hxy : x < y)
    (hgap : ∀ w, IsFusible w → ¬ (x < w ∧ w < y)) : y = x + 1 / 2 ^ (hmax x + 1) := by
  obtain ⟨h1, h2⟩ := succ_eq hx
  have hpos : (0 : ℚ) < 1 / 2 ^ (hmax x + 1) := by positivity
  rcases lt_trichotomy y (x + 1 / 2 ^ (hmax x + 1)) with hlt | heq | hgt
  · exact absurd ⟨hxy, hlt⟩ (h2 y hy)
  · exact heq
  · exact absurd ⟨by linarith, hgt⟩ (hgap _ h1)

theorem cor13_aux {x : ℚ} (hx : IsFusible x) (j : ℕ) (hj : 1 ≤ j) :
    IsFusible (x + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax x + 1))) ∧
    hmax (x + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax x + 1))) = hmax x + j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have e : x + (2 - 2 / 2 ^ 1) * (1 / 2 ^ (hmax x + 1)) = x + 1 / 2 ^ (hmax x + 1) := by ring
    rw [e]
    exact ⟨(succ_eq hx).1, hmax_succ hx⟩
  | succ j hj ih =>
    obtain ⟨ihF, ihH⟩ := ih
    have e : x + (2 - 2 / 2 ^ (j + 1)) * (1 / 2 ^ (hmax x + 1)) =
        (x + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax x + 1))) +
          1 / 2 ^ (hmax (x + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax x + 1))) + 1) := by
      rw [ihH]
      have e1 : (2 : ℚ) ^ (hmax x + j + 1) = 2 ^ hmax x * 2 ^ j * 2 := by ring
      have e2 : (2 : ℚ) ^ (hmax x + 1) = 2 ^ hmax x * 2 := by ring
      have e3 : (2 : ℚ) ^ (j + 1) = 2 ^ j * 2 := by ring
      rw [e1, e2, e3]
      field_simp
      ring
    rw [e]
    refine ⟨(succ_eq ihF).1, ?_⟩
    rw [hmax_succ ihF, ihH]
    omega

/-- ENX Corollary 2.13, in gap form. -/
theorem cor13 {x y : ℚ} (hx : IsFusible x) (hy : IsFusible y) (hxy : x < y)
    (hgap : ∀ w, IsFusible w → ¬ (x < w ∧ w < y)) (j : ℕ) (hj : 1 ≤ j) :
    IsFusible (x + (2 - 2 / 2 ^ j) * (y - x)) ∧
    ∀ w, IsFusible w →
      ¬ (x + (2 - 2 / 2 ^ j) * (y - x) < w ∧ w < x + (2 - 1 / 2 ^ j) * (y - x)) := by
  have hy' := succ_unique hx hy hxy hgap
  have hm : y - x = 1 / 2 ^ (hmax x + 1) := by rw [hy']; ring
  rw [hm]
  obtain ⟨hF, hH⟩ := cor13_aux hx j hj
  refine ⟨hF, ?_⟩
  have e : x + (2 - 1 / 2 ^ j) * (1 / 2 ^ (hmax x + 1)) =
      (x + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax x + 1))) +
        1 / 2 ^ (hmax (x + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax x + 1))) + 1) := by
    rw [hH]
    have e1 : (2 : ℚ) ^ (hmax x + j + 1) = 2 ^ hmax x * 2 ^ j * 2 := by ring
    have e2 : (2 : ℚ) ^ (hmax x + 1) = 2 ^ hmax x * 2 := by ring
    rw [e1, e2]
    field_simp
    ring
  rw [e]
  exact (succ_eq hF).2


theorem lim_step {a b : ℚ} {i j : ℕ} (ha : FusH a i) (hb : FusH b j) (hji : j ≤ i)
    (hab : |a - b| < 1) (ih : IsFusible (a + 1 / 2 ^ i)) :
    IsFusible ((a + b + 1) / 2 + 1 / 2 ^ (max i j + 1)) := by
  have hm : max i j = i := max_eq_left hji
  rw [hm]
  have hg := gran_fus ha hb hji hab
  have hp : (1 : ℚ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 := by rw [pow_succ]; field_simp
  have hpos : (0 : ℚ) < 1 / 2 ^ i := by positivity
  by_cases hc : |a + 1 / 2 ^ i - b| < 1
  · have := IsFusible.fuse _ _ ih hb.isFusible hc
    convert this using 1
    rw [hp]; ring
  · rw [abs_lt] at hab
    rw [abs_le] at hg
    rw [abs_lt, not_and_or, not_lt, not_lt] at hc
    have hba : a - b = 1 - 1 / 2 ^ i := by
      rcases hc with hc | hc <;> linarith
    convert ih using 1
    rw [hp]; linarith

/-- Run limit along a presentation: z + 2^-n is fusible when z has height n. -/
theorem FusH.lim {z : ℚ} {n : ℕ} (h : FusH z n) : IsFusible (z + 1 / 2 ^ n) := by
  induction h with
  | zero =>
    have := add_one IsFusible.zero
    convert this using 1; norm_num
  | fuse a b i j ha hb hab iha ihb =>
    rcases le_total j i with hji | hij
    · exact lim_step ha hb hji hab iha
    · have := lim_step hb ha hij (by rwa [abs_sub_comm]) ihb
      rw [max_comm, show (b + a + 1) / 2 = (a + b + 1) / 2 by ring] at this
      exact this

/-- The run limit x + 2 m(x), with m(x) = 2^-(hmax x + 1). -/
theorem runlim {x : ℚ} (hx : IsFusible x) : IsFusible (x + 1 / 2 ^ hmax x) :=
  (fusH_hmax hx).lim

/-- The run elements s_k(x) = x + (2 - 2^(1-k)) m(x). -/
theorem run_elem {x : ℚ} (hx : IsFusible x) (k : ℕ) :
    IsFusible (x + (2 - 2 / 2 ^ k) / 2 ^ (hmax x + 1)) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    norm_num
    exact hx
  · have := (cor13_aux hx k hk).1
    convert this using 2
    ring

theorem zero_height' : ∀ {z : ℚ} {k : ℕ}, FusH z k → z = 0 → k = 0 := by
  intro z k h
  cases h with
  | zero => intro _; rfl
  | fuse a b i j ha hb _ =>
    intro hz
    have := ha.isFusible.nonneg
    have := hb.isFusible.nonneg
    linarith

/-- `h(0) = 0` (one owner; used by LimUpper, LemmaEH, GapA2, MonP, R2w). -/
theorem hmax_zero : hmax (0 : ℚ) = 0 :=
  Nat.le_zero.mp (hmax_le IsFusible.zero (fun _ hk => (zero_height' hk rfl).le))

end FusibleNumber
