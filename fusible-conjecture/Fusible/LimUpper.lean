module
public import Fusible.FusBase
public import Fusible.EnxRun

@[expose] public section

namespace FusibleNumber

/-! LIM-upper:
for a limit y (fusible, positive, not a successor), h(y + 2^-h(y)) ≤ h(y) + 1. -/

theorem pw_two (a : ℕ) : (1 : ℚ) / 2 ^ a = 2 * (1 / 2 ^ (a + 1)) := by
  rw [pow_succ]; field_simp

theorem pw_le {a b : ℕ} (h : a ≤ b) : (1 : ℚ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem pw_pos (a : ℕ) : (0 : ℚ) < 1 / 2 ^ a := by positivity

theorem pw_half {n : ℕ} (h : 1 ≤ n) : (1 : ℚ) / 2 ^ n ≤ 1 / 2 := by
  have := pw_le h; rwa [pow_one] at this

theorem run_alg (y : ℚ) (H j : ℕ) :
    y + (2 - 2 / 2 ^ j) / 2 ^ (H + 1) = y + 1 / 2 ^ H - 1 / 2 ^ (H + j) := by
  rw [pow_add, pow_succ]; field_simp; ring

/-- Run points in the form z - 2^-e (z = y + 2^-n, e ≥ n): fusible with hmax = e. -/
theorem rp {y : ℚ} (hy : IsFusible y) {n e : ℕ} (hn : hmax y = n) (he : n ≤ e) :
    IsFusible (y + 1 / 2 ^ n - 1 / 2 ^ e) ∧ hmax (y + 1 / 2 ^ n - 1 / 2 ^ e) = e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  subst hn
  have h := run_pt hy j
  rw [run_alg] at h
  exact h

/-- No fusible strictly between consecutive run points z - 2^-e and z - 2^-(e+1). -/
theorem rgap {y : ℚ} (hy : IsFusible y) {n e : ℕ} (hn : hmax y = n) (he : n ≤ e)
    {w : ℚ} (hw : IsFusible w) (h1 : y + 1 / 2 ^ n - 1 / 2 ^ e < w)
    (h2 : w < y + 1 / 2 ^ n - 1 / 2 ^ (e + 1)) : False := by
  obtain ⟨hf, hh⟩ := rp hy hn he
  apply gap hf w hw
  rw [hh]
  have := pw_two e
  constructor <;> linarith

/-- run_char in the form z - 2^-e. -/
theorem rchar {y : ℚ} (hy : IsFusible y) {n : ℕ} (hn : hmax y = n) {w : ℚ} (hw : IsFusible w)
    (h1 : y ≤ w) (h2 : w < y + 1 / 2 ^ n) :
    ∃ e, n ≤ e ∧ w = y + 1 / 2 ^ n - 1 / 2 ^ e ∧ hmax w = e := by
  subst hn
  obtain ⟨j, hj, hh⟩ := run_char hy hw h1 h2
  refine ⟨hmax y + j, by omega, ?_, hh⟩
  rw [hj, run_alg]

theorem fuse_bound {a b : ℚ} {k : ℕ} (ha : FusH a k) (hb : IsFusible b) (hab : |a - b| < 1) :
    k + 1 ≤ hmax ((a + b + 1) / 2) := by
  have h1 := le_hmax (FusH.fuse a b k (hmax b) ha (fusH_hmax hb) hab)
  have h2 : k ≤ max k (hmax b) := le_max_left _ _
  omega

/-- Inversion: a tree of positive height is a fuse of two trees. -/
theorem FusH.inv {z : ℚ} {k : ℕ} (h : FusH z k) (hk : 0 < k) :
    ∃ a b : ℚ, ∃ i j : ℕ, FusH a i ∧ FusH b j ∧ |a - b| < 1 ∧ z = (a + b + 1) / 2 ∧
      k = max i j + 1 := by
  cases h with
  | zero => omega
  | fuse a b i j ha hb hab => exact ⟨a, b, i, j, ha, hb, hab, rfl, rfl⟩

theorem zero_height {k : ℕ} (h : FusH (0 : ℚ) k) : k = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact hk
  · obtain ⟨a, b, i, j, ha, hb, -, he, -⟩ := h.inv hk
    have := ha.isFusible.nonneg
    have := hb.isFusible.nonneg
    linarith

theorem half_fus : IsFusible (1 / 2 : ℚ) := by
  have := IsFusible.fuse 0 0 IsFusible.zero IsFusible.zero (by norm_num)
  norm_num at this ⊢
  exact this

theorem hmax_half : hmax (1 / 2 : ℚ) ≤ 1 := by
  apply hmax_le half_fus
  intro k hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  · obtain ⟨a, b, i, j, ha, hb, -, he, rfl⟩ := hk.inv h0
    have := ha.isFusible.nonneg
    have := hb.isFusible.nonneg
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0
    subst hb0
    have := zero_height ha
    have := zero_height hb
    subst i; subst j
    simp

theorem half_le {a : ℚ} (ha : IsFusible a) (h0 : 0 < a) (h1 : a < 1) : 1 / 2 ≤ a := by
  obtain ⟨s, rfl⟩ := lt_one_iff ha h1
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; norm_num at h0
  · have := pw_half hs
    linarith

theorem hmax_one : hmax (1 : ℚ) ≤ 2 := by
  apply hmax_le (by have := add_one IsFusible.zero; simpa using this)
  intro k hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  · obtain ⟨a, b, i, j, ha, hb, hab, he, rfl⟩ := hk.inv h0
    have a0 := ha.isFusible.nonneg
    have b0 := hb.isFusible.nonneg
    have hab' := abs_lt.mp hab
    have h1 := half_le ha.isFusible (by linarith) (by linarith)
    have h2 := half_le hb.isFusible (by linarith) (by linarith)
    have ea : a = 1 / 2 := by linarith
    have eb : b = 1 / 2 := by linarith
    subst ea
    subst eb
    have := le_hmax ha
    have := le_hmax hb
    have := hmax_half
    have : max i j ≤ 1 := max_le (by omega) (by omega)
    omega

theorem low_height {y : ℚ} {k : ℕ} (h : FusH y k) (hk : k ≤ 1) : y ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [h.eq_zero]; norm_num
  · obtain ⟨a, b, i, j, ha, hb, -, rfl, rfl⟩ := h.inv h0
    have := le_max_left i j
    have := le_max_right i j
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    rw [ha.eq_zero, hb.eq_zero]; norm_num

/-- A limit has y ≥ 1, hence hmax y ≥ 2. -/
theorem two_le_hmax {y : ℚ} (hy : IsFusible y) (hpos : 0 < y)
    (hns : ∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ y) : 2 ≤ hmax y := by
  have h1 : 1 ≤ y := by
    rcases lt_or_ge y 1 with hlt | hge
    · exfalso
      obtain ⟨k, hk⟩ := lt_one_iff hy hlt
      rcases k with _ | m
      · rw [hk] at hpos; norm_num at hpos
      · have hp : IsFusible (1 - 1 / 2 ^ m : ℚ) := one_sub
        apply hns _ hp
        symm
        have e2 := pw_two m
        have p1 := pw_pos (m + 1)
        apply succ_unique hp hy
        · rw [hk]; linarith
        · intro w hw ⟨hw1, hw2⟩
          rw [hk] at hw2
          obtain ⟨s, rfl⟩ := lt_one_iff hw (by linarith)
          rcases le_or_gt s m with hs | hs
          · have := pw_le hs; linarith
          · have := pw_le (show m + 1 ≤ s by omega); linarith
    · exact hge
  rcases le_or_gt 2 (hmax y) with h | h
  · exact h
  · have := low_height (fusH_hmax hy) (by omega)
    linarith

/-- If y - 1 + 2^-n had a tree of height n = hmax y ≥ 1, then y - 1 ∈ F with height ≥ n-1 and
y = ((y-1)~(y-1))~((y-1)~(y-1)) would have height ≥ n+1. -/
theorem no_low {y : ℚ} {n : ℕ} (hn : hmax y = n) (hn1 : 1 ≤ n)
    (h : FusH (y - 1 + 1 / 2 ^ n) n) : False := by
  obtain ⟨k, hk, hf⟩ := h.sub_high (by omega)
  have e : y - 1 + 1 / 2 ^ n - 1 / 2 ^ n = y - 1 := by ring
  rw [e] at hf
  have h1 := FusH.fuse _ _ k k hf hf (by simp)
  have h2 := FusH.fuse _ _ _ _ h1 h1 (by simp)
  have e2 : ((y - 1 + (y - 1) + 1) / 2 + (y - 1 + (y - 1) + 1) / 2 + 1) / 2 = y := by ring
  rw [e2] at h2
  have := le_hmax h2
  simp only [max_self] at this
  omega

/-- Steps (A0)-(A1): with H = height of a tree of p, H ≥ n+1, and q - p ≤ 1 - 2·2^-n,
the trees descend to p - 2^-n with height n. -/
theorem descent {y p q : ℚ} {n H : ℕ} (hy : IsFusible y) (hn : hmax y = n) (hn1 : 1 ≤ n)
    (hp : FusH p H) (hH : n + 1 ≤ H) (hq : IsFusible q)
    (hz : (p + q + 1) / 2 = y + 1 / 2 ^ n) (hpq : p - q < 1)
    (hqp : q - p ≤ 1 - 2 * (1 / 2 ^ n)) :
    FusH (p - 1 / 2 ^ n) n := by
  have bound : ∀ e k, n ≤ e → FusH (p - 1 / 2 ^ e) k → k ≤ e := by
    intro e k he hk
    have hv : |p - 1 / 2 ^ e - q| < 1 := by
      rw [abs_lt]
      have := pw_le he
      have := pw_pos e
      have := pw_pos n
      constructor <;> linarith
    have hb := fuse_bound hk hq hv
    have e2 : (p - 1 / 2 ^ e + q + 1) / 2 = y + 1 / 2 ^ n - 1 / 2 ^ (e + 1) := by
      have := pw_two e; linarith
    rw [e2, (rp hy hn (by omega : n ≤ e + 1)).2] at hb
    omega
  have hA0 : FusH (p - 1 / 2 ^ H) H := by
    obtain ⟨k, hk, hf⟩ := hp.sub_high (by omega)
    have hkH := bound H k (by omega) hf
    rcases (show k = H ∨ k + 1 = H by omega) with h | h
    · rw [h] at hf; exact hf
    · exfalso
      subst h
      obtain ⟨k', -, hf'⟩ := hf.sub_high (by omega)
      have e1 := pw_two k
      have l1 := pw_le (show n ≤ k by omega)
      have p1 := pw_pos (k + 1)
      have p2 := pw_pos n
      have hv : |p - 1 / 2 ^ (k + 1) - 1 / 2 ^ k - q| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hfus := IsFusible.fuse _ _ hf'.isFusible hq hv
      apply rgap hy hn (by omega : n ≤ k) hfus <;> linarith
  have hdesc : ∀ m e, e + m = H → n ≤ e → FusH (p - 1 / 2 ^ e) e := by
    intro m
    induction m with
    | zero =>
      intro e he _
      rw [show e = H by omega]
      exact hA0
    | succ m ih =>
      intro e he hne
      have h1 := ih (e + 1) (by omega) (by omega)
      obtain ⟨k, hk, hf⟩ := h1.sub_high (by omega)
      have e2 : p - 1 / 2 ^ (e + 1) - 1 / 2 ^ (e + 1) = p - 1 / 2 ^ e := by
        have := pw_two e; linarith
      rw [e2] at hf
      have := bound e k hne hf
      have hke : k = e := by omega
      rw [hke] at hf
      exact hf
  exact hdesc (H - n) n (by omega) le_rfl

/-- Run start: every fusible w is a run point of a non-successor (0 or a limit). -/
theorem run_start (w : ℚ) (hw : IsFusible w) : ∃ w₀ : ℚ, ∃ i : ℕ, IsFusible w₀ ∧
    (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ w₀) ∧
    w = w₀ + (2 - 2 / 2 ^ i) / 2 ^ (hmax w₀ + 1) := by
  have key : ∀ x : {z : ℚ // IsFusible z}, ∃ w₀ : ℚ, ∃ i : ℕ, IsFusible w₀ ∧
      (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ w₀) ∧
      x.1 = w₀ + (2 - 2 / 2 ^ i) / 2 ^ (hmax w₀ + 1) := by
    intro x
    refine WellFounded.induction (C := fun x : {z : ℚ // IsFusible z} => ∃ w₀ : ℚ, ∃ i : ℕ,
      IsFusible w₀ ∧ (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ w₀) ∧
      x.1 = w₀ + (2 - 2 / 2 ^ i) / 2 ^ (hmax w₀ + 1)) wellFounded_lt x ?_
    rintro ⟨w, hw⟩ ih
    dsimp only
    by_cases hs : ∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ w
    · exact ⟨w, 0, hw, hs, by norm_num⟩
    · push Not at hs
      obtain ⟨p, hp, hpw⟩ := hs
      have hlt : p < w := by rw [← hpw]; have := pw_pos (hmax p + 1); linarith
      obtain ⟨w₀, i, hw0, hns0, hpeq⟩ := ih ⟨p, hp⟩ hlt
      dsimp only at hpeq
      refine ⟨w₀, i + 1, hw0, hns0, ?_⟩
      rw [← hpw]
      have hh := (run_pt hw0 i).2
      rw [← hpeq] at hh
      rw [hh, hpeq, run_step]
  exact key ⟨w, hw⟩

/-- Core of LIM-upper: for any split z = p ~ q of z = y + 2^-n, hmax p ≤ n. -/
theorem core {y : ℚ} (hy : IsFusible y) {n : ℕ} (hn : hmax y = n) (hn2 : 2 ≤ n)
    (IH : ∀ w, IsFusible w → w < y → 0 < w →
      (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ w) →
      hmax (w + 1 / 2 ^ hmax w) ≤ hmax w + 1)
    {p q : ℚ} (hp : IsFusible p) (hq : IsFusible q) (hpq : |p - q| < 1)
    (hz : (p + q + 1) / 2 = y + 1 / 2 ^ n) : hmax p ≤ n := by
  by_contra hc
  have hH : n + 1 ≤ hmax p := by omega
  have hP := fusH_hmax hp
  have hpq' := abs_lt.mp hpq
  have c0 := pw_pos n
  have c1 := pw_two n
  have c2 : (1 : ℚ) / 2 ^ (n + 1) = 2 * (1 / 2 ^ (n + 2)) := pw_two (n + 1)
  have c3 := pw_pos (n + 2)
  have chalf := pw_half (show 1 ≤ n by omega)
  rcases lt_or_ge (q - p) (1 - 2 * (1 / 2 ^ n)) with hA | hB
  · -- Case A
    have hd := descent hy hn (by omega) hP hH hq hz hpq'.2 hA.le
    obtain ⟨k, hk, hf⟩ := hd.sub_high (by omega)
    obtain ⟨w, hw⟩ : ∃ w, p - 1 / 2 ^ n - 1 / 2 ^ n = w := ⟨_, rfl⟩
    rw [hw] at hf
    have hv : |w - q| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hwy : (w + q + 1) / 2 = y := by linarith
    have hwf := hf.isFusible
    have hhw : hmax w = n - 1 := by
      apply le_antisymm
      · apply hmax_le hwf
        intro k' hk'
        have := fuse_bound hk' hq hv
        rw [hwy, hn] at this
        omega
      · have := le_hmax hf
        omega
    have hwlt : w < y := by
      have := fuse_gt_left hv
      rw [hwy] at this
      exact this
    have hpw : p = w + 1 / 2 ^ hmax w := by
      rw [hhw]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := pw_two m
      simp only [Nat.add_sub_cancel]
      linarith
    obtain ⟨w₀, i, hw0, hns0, hweq⟩ := run_start w hwf
    have hrun := (run_pt hw0 i).2
    rw [← hweq] at hrun
    have hp0 : p = w₀ + 1 / 2 ^ hmax w₀ := by
      rw [hpw, hrun, hweq, run_alg]; ring
    rcases eq_or_lt_of_le hw0.nonneg with h0 | h0
    · rw [← h0, hmax_zero] at hp0
      norm_num at hp0
      have := hmax_one
      rw [← hp0] at this
      omega
    · have hw0w : w₀ ≤ w := by
        rw [hweq]
        have : (0 : ℚ) ≤ (2 - 2 / 2 ^ i) / 2 ^ (hmax w₀ + 1) := by
          apply div_nonneg _ (by positivity)
          have : (2 : ℚ) / 2 ^ i ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          linarith
        linarith
      have := IH w₀ hw0 (by linarith) h0 hns0
      rw [← hp0] at this
      omega
  · -- Case B: q is a run point r_e of y
    have hqy : y ≤ q := by linarith
    have hqz : q < y + 1 / 2 ^ n := by have := fuse_gt_right hpq; linarith
    obtain ⟨e, hne, hqe, -⟩ := rchar hy hn hq hqy hqz
    have hpe : p = y + 1 / 2 ^ n - 1 + 1 / 2 ^ e := by linarith
    rcases (show e = n ∨ e = n + 1 ∨ n + 2 ≤ e by omega) with h | h | h
    · -- e = n: q = y
      rw [h] at hpe hqe
      have hd := descent hy hn (by omega) hP hH hq hz hpq'.2 (by linarith)
      rw [show p - 1 / 2 ^ n = y - 1 + 1 / 2 ^ n by linarith] at hd
      exact no_low hn (by omega) hd
    · -- e = n + 1
      rw [h] at hpe
      have hv : |p - y| < 1 := by rw [abs_lt]; constructor <;> linarith
      have hb := fuse_bound hP hy hv
      rw [show (p + y + 1) / 2 = y + 1 / 2 ^ n - 1 / 2 ^ (n + 2) by linarith,
        (rp hy hn (by omega : n ≤ n + 2)).2] at hb
      have hP' : FusH p (n + 1) := by
        rw [← (show hmax p = n + 1 by omega)]; exact hP
      obtain ⟨k, hk, hf⟩ := hP'.sub_high (by omega)
      rw [show p - 1 / 2 ^ (n + 1) = y - 1 + 1 / 2 ^ n by linarith] at hf
      have hv2 : |y - 1 + 1 / 2 ^ n - y| < 1 := by rw [abs_lt]; constructor <;> linarith
      have hb2 := fuse_bound hf hy hv2
      rw [show (y - 1 + 1 / 2 ^ n + y + 1) / 2 = y + 1 / 2 ^ n - 1 / 2 ^ (n + 1) by linarith,
        (rp hy hn (by omega : n ≤ n + 1)).2] at hb2
      rw [show k = n by omega] at hf
      exact no_low hn (by omega) hf
    · -- e ≥ n + 2: p ~ y lands strictly between r_1 and r_2
      have l1 := pw_le h
      have pe := pw_pos e
      have hv : |p - y| < 1 := by rw [abs_lt]; constructor <;> linarith
      have hfus := IsFusible.fuse p y hp hy hv
      apply rgap hy hn (by omega : n ≤ n + 1) hfus <;> linarith

/-- LIM-upper: the run limit of a limit has height at most one more. -/
theorem lim_upper {y : ℚ} (hy : IsFusible y) (hpos : 0 < y)
    (hns : ∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ y) :
    hmax (y + 1 / 2 ^ hmax y) ≤ hmax y + 1 := by
  have main : ∀ x : {z : ℚ // IsFusible z}, 0 < x.1 →
      (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ x.1) →
      hmax (x.1 + 1 / 2 ^ hmax x.1) ≤ hmax x.1 + 1 := by
    intro x
    refine WellFounded.induction (C := fun x : {z : ℚ // IsFusible z} => 0 < x.1 →
      (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ x.1) →
      hmax (x.1 + 1 / 2 ^ hmax x.1) ≤ hmax x.1 + 1) wellFounded_lt x ?_
    rintro ⟨y, hy⟩ ih hpos hns
    dsimp only at hpos hns ⊢
    have hn2 := two_le_hmax hy hpos hns
    have IH : ∀ w, IsFusible w → w < y → 0 < w →
        (∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ w) →
        hmax (w + 1 / 2 ^ hmax w) ≤ hmax w + 1 :=
      fun w hw hwy => ih ⟨w, hw⟩ hwy
    apply hmax_le (runlim hy)
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · omega
    · obtain ⟨a, b, i, j, ha, hb, hab, he, rfl⟩ := hk.inv h0
      have h1 := core hy rfl hn2 IH ha.isFusible hb.isFusible hab he.symm
      have h2 := core hy rfl hn2 IH hb.isFusible ha.isFusible (by rwa [abs_sub_comm])
        (by rw [he]; ring)
      have := le_hmax ha
      have := le_hmax hb
      have : max i j ≤ hmax y := max_le (by omega) (by omega)
      omega
  exact main ⟨y, hy⟩ hpos hns

end FusibleNumber
