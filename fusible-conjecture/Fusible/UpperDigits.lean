module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Log
public import Fusible.SE1Main
public import Fusible.LemmaEH

@[expose] public section

/-!
# Digit statistics `l_i`, `g`

For a positive dyadic `X`, `cnt X (-p)` (GapA2Words) is the number of NON-terminating bits of `X` at
positions `≤ p` (bit `2^-p` has position `p`). So

* `l_i(X) ≤ p` iff `i ≤ cnt X (-p)` — `LLe X i p`;
* `l_1(X) = 1 - ⌈log₂ X⌉` — `l1v X`, with `LLe X 1 p ↔ l1v X ≤ p` (`LLe_one_iff`);
* `g(X) = lim (l_i - i)` is the eventual value of `p - cnt X (-p)` — `gv X`, with
  `gv (N / 2^K) = K + 1 - pc N` for odd `N` (`gv_rep`; LemmaEH's `gco`).

Main results:
* `count_core` — the counting rule behind (1): `X + C = P + d`, `C = Cn/2^L`, `P = M·2^-k` (`M ≥ 1`),
  `0 < d ≤ 2^-k`: at every threshold inside the word of `d`, `cnt d + 1 ≤ cnt X + w(C)`.
* `l_ineq`, `g_ineq` — inequality (1): `l_i(X) ≤ l_{m+i-1}(d)` and `g(X) ≤ g(d) + m - 1`, `m = w(C)`.
* `lemmaH_digits` — Lemma H in coordinates: `0 < y < 2` fusible ⇒ `h(y) = l_1(2-y) + g(2-y) + 1`.
-/

namespace FusibleNumber.UpperDigits

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.SE1

/-! ### Definitions -/

/-- `X` is a positive dyadic in lowest terms `N / 2^K`, `N` odd. -/
def IsDy (X : ℚ) : Prop := ∃ K N : ℕ, N % 2 = 1 ∧ X = (N : ℚ) / 2 ^ K

/-- `l_i(X) ≤ p`: at least `i` non-terminating bits of `X` at positions `≤ p`. -/
def LLe (X : ℚ) (i : ℕ) (p : ℤ) : Prop := i ≤ cnt X (-p)

/-- Position of the first non-terminating bit: `2^-l₁ < X ≤ 2^(1-l₁)`. -/
noncomputable def l1v (X : ℚ) : ℤ := 1 - Int.clog 2 X

/-- `g(X) = lim (l_i(X) - i)`: the eventual value of `p - cnt X (-p)` (0 if there is none). -/
noncomputable def gv (X : ℚ) : ℤ :=
  open Classical in if h : ∃ g : ℤ, ∃ p0 : ℤ, ∀ p : ℤ, p0 ≤ p → (cnt X (-p) : ℤ) + g = p then Classical.choose h else 0

/-! ### Basic facts -/

theorem one_le_cnt_iff {X : ℚ} (hX : 0 < X) (t : ℤ) : 1 ≤ cnt X t ↔ 2 ^ t < X := by
  have ht : (0 : ℚ) < 2 ^ t := zpow_pos (by norm_num) t
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    rw [cnt_small hX hc] at h; omega
  · intro h
    unfold cnt
    have h1 : 1 < X / 2 ^ t := by rw [lt_div_iff₀ ht]; linarith
    have h2 : (1 : ℤ) < ⌈X / 2 ^ t⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1)
    exact pc_pos' _ (by omega)

theorem LLe_one_iff {X : ℚ} (hX : 0 < X) (p : ℤ) : LLe X 1 p ↔ l1v X ≤ p := by
  unfold LLe l1v
  rw [one_le_cnt_iff hX]
  have := Int.zpow_lt_iff_lt_clog (R := ℚ) (b := 2) (by norm_num) (x := -p) hX
  push_cast at this
  rw [this]; omega

/-- The tail of the count of `N / 2^K`, `N` odd: `cnt (N/2^K) (-p) + (K + 1 - pc N) = p` for `p ≥ K`. -/
theorem cnt_rep_tail (K N : ℕ) (hodd : N % 2 = 1) (p : ℤ) (hp : (K : ℤ) ≤ p) :
    (cnt ((N : ℚ) / 2 ^ K) (-p) : ℤ) + gco K N = p := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, p = K + s := ⟨(p - K).toNat, by omega⟩
  rw [cnt_scale, show -((K : ℤ) + s) + K = -(s : ℤ) by ring, cnt_nat_neg N (by omega) s]
  have := pc_odd_pred hodd
  unfold gco; push_cast; omega

theorem gv_spec_of {X : ℚ} {g p0 : ℤ} (h : ∀ p : ℤ, p0 ≤ p → (cnt X (-p) : ℤ) + g = p) : gv X = g := by
  have hex : ∃ g : ℤ, ∃ p0 : ℤ, ∀ p : ℤ, p0 ≤ p → (cnt X (-p) : ℤ) + g = p := ⟨g, p0, h⟩
  unfold gv
  rw [dif_pos hex]
  obtain ⟨p1, hp1⟩ := Classical.choose_spec hex
  have a := hp1 (max p0 p1) (le_max_right _ _)
  have b := h (max p0 p1) (le_max_left _ _)
  omega

theorem gv_rep (K N : ℕ) (hodd : N % 2 = 1) : gv ((N : ℚ) / 2 ^ K) = gco K N :=
  gv_spec_of (p0 := K) (cnt_rep_tail K N hodd)

theorem gv_eventually {X : ℚ} (hX : IsDy X) : ∃ p0 : ℤ, ∀ p : ℤ, p0 ≤ p → (cnt X (-p) : ℤ) + gv X = p := by
  obtain ⟨K, N, hodd, rfl⟩ := hX
  exact ⟨K, fun p hp => by rw [gv_rep K N hodd]; exact cnt_rep_tail K N hodd p hp⟩

theorem IsDy.pos {X : ℚ} (hX : IsDy X) : 0 < X := by
  obtain ⟨K, N, hodd, rfl⟩ := hX
  have : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  positivity

/-- `l₁` of `N / 2^K`, `N` odd, is LemmaEH's closed form `l1 K N`. -/
theorem l1v_rep (K N : ℕ) (hodd : N % 2 = 1) : l1v ((N : ℚ) / 2 ^ K) = l1 K N := by
  have hpos : (0 : ℚ) < (N : ℚ) / 2 ^ K := IsDy.pos ⟨K, N, hodd, rfl⟩
  unfold l1v l1
  have hK : (2 : ℚ) ^ K = 2 ^ (K : ℤ) := (zpow_natCast 2 K).symm
  split_ifs with h1
  · subst h1
    rw [Nat.cast_one, hK, one_div, ← zpow_neg]
    have := Int.clog_zpow (R := ℚ) (b := 2) (by norm_num) (-(K : ℤ))
    push_cast at this
    rw [this]; ring
  · -- 2^log N < N < 2^(log N + 1)
    set c := Nat.log 2 N with hc
    have hN0 : N ≠ 0 := by omega
    have hlo : 2 ^ c < N := by
      have := Nat.pow_log_le_self 2 hN0
      rcases this.lt_or_eq with h | h
      · exact h
      · exfalso
        have hcpos : 0 < c := Nat.log_pos (by norm_num) (by omega)
        obtain ⟨j, hj⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
        rw [← hc, hj, pow_succ] at h; omega
    have hhi : N < 2 ^ (c + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have e : Int.clog 2 ((N : ℚ) / 2 ^ K) = (c : ℤ) + 1 - K := by
      apply le_antisymm
      · rw [← Int.le_zpow_iff_clog_le (by norm_num) hpos]
        push_cast
        rw [show (c : ℤ) + 1 - K = ((c + 1 : ℕ) : ℤ) - (K : ℤ) by push_cast; ring,
          zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
          div_le_div_iff_of_pos_right (by positivity)]
        exact_mod_cast hhi.le
      · have : (c : ℤ) - K < Int.clog 2 ((N : ℚ) / 2 ^ K) := by
          rw [← Int.zpow_lt_iff_lt_clog (by norm_num) hpos]
          push_cast
          rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
            div_lt_div_iff_of_pos_right (by positivity)]
          exact_mod_cast hlo
        omega
    rw [e]; ring

/-- Every positive dyadic below `2^M`-denominators has an odd representation. -/
theorem isDy_of_nat {X : ℚ} {M n : ℕ} (hn : 0 < n) (hX : (n : ℚ) = X * 2 ^ M) (hlt : n < 2 ^ (M + 1)) :
    ∃ K N : ℕ, N % 2 = 1 ∧ X = (N : ℚ) / 2 ^ K ∧ K ≤ M + 1 := by
  obtain ⟨a, N, hNodd, hnN⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have haM : a ≤ M := by
    by_contra hc
    push_neg at hc
    have : 2 ^ (M + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hc
    have hN1 : 1 ≤ N := by have := hNodd.pos; omega
    have : 2 ^ a ≤ n := by rw [hnN]; exact Nat.le_mul_of_pos_right _ hN1
    omega
  refine ⟨M - a, N, Nat.odd_iff.mp hNodd, ?_, by omega⟩
  have e : (2 : ℚ) ^ M = 2 ^ a * 2 ^ (M - a) := by rw [← pow_add]; congr 1; omega
  have hn' : (n : ℚ) = 2 ^ a * N := by rw [hnN]; push_cast; ring
  have hp : (0 : ℚ) < 2 ^ a := by positivity
  rw [eq_div_iff (by positivity)]
  have : X * 2 ^ M = 2 ^ a * N := by rw [← hX, hn']
  rw [e] at this
  have := mul_left_cancel₀ hp.ne' (by linarith [this] : 2 ^ a * (X * 2 ^ (M - a)) = 2 ^ a * N)
  linarith

/-! ### Inequality (1) -/

/-- **Counting rule**: `X + Cn/2^L = M/2^k + d` with `M ≥ 1`, `0 < d ≤ 2^-k`.
At every threshold `t` where `d` has an entry, `cnt d t + 1 ≤ cnt X t + w(C)`. -/
theorem count_core {X d : ℚ} (hX : 0 < X) (hd0 : 0 < d) (Cn L M k : ℕ) (hM : 1 ≤ M)
    (hdk : d ≤ 1 / 2 ^ k) (hsum : X + (Cn : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d)
    (t : ℤ) (ht : 1 ≤ cnt d t) : cnt d t + 1 ≤ cnt X t + pc Cn := by
  have hadd := cnt_add_dyadic X hX Cn L t
  rw [hsum] at hadd
  have h2t : (2 : ℚ) ^ t < d := (one_le_cnt_iff hd0 t).mp ht
  have htk : t < -(k : ℤ) := by
    by_contra hc
    push_neg at hc
    have : (1 : ℚ) / 2 ^ k ≤ 2 ^ t := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) hc
    linarith
  set e := (-(k : ℤ) - t).toNat with he
  have hE : (2 : ℚ) ^ e * 2 ^ t = 1 / 2 ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  have hsplit := cnt_split M e t d hd0 (by rw [hE]; exact hdk)
  rw [hE, show (M : ℚ) * (1 / 2 ^ k) = M / 2 ^ k by ring] at hsplit
  have := pc_pos' M (by omega)
  omega

/-- **Inequality (1), first half**: `l_i(X) ≤ l_{m+i-1}(d)`, `m = w(C) ≥ 1`. -/
theorem l_ineq {X d : ℚ} (hX : 0 < X) (hd0 : 0 < d) (Cn L M k : ℕ) (hC : 0 < Cn) (hM : 1 ≤ M)
    (hdk : d ≤ 1 / 2 ^ k) (hsum : X + (Cn : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d)
    (i : ℕ) (hi : 1 ≤ i) (p : ℤ) (h : LLe d (pc Cn + i - 1) p) : LLe X i p := by
  unfold LLe at *
  have hm := pc_pos' Cn hC
  have := count_core hX hd0 Cn L M k hM hdk hsum (-p) (by omega)
  omega

/-- **Inequality (1), second half**: `g(X) ≤ g(d) + m - 1`, `m = w(C)`. -/
theorem g_ineq {X d : ℚ} (hX : IsDy X) (hd : IsDy d) (Cn L M k : ℕ) (hM : 1 ≤ M)
    (hdk : d ≤ 1 / 2 ^ k) (hsum : X + (Cn : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d) :
    gv X ≤ gv d + pc Cn - 1 := by
  obtain ⟨p1, h1⟩ := gv_eventually hX
  obtain ⟨p2, h2⟩ := gv_eventually hd
  set p := max (max p1 p2) (gv d + 1) with hp
  have a := h1 p (by omega)
  have b := h2 p (by omega)
  have hc := count_core hX.pos hd.pos Cn L M k hM hdk hsum (-p) (by omega)
  omega

/-! ### Lemma H in coordinates -/

/-- **Lemma H, coordinate form**: `0 < y`, `y` fusible, `y < 2`:
`h(y) = l₁(2-y) + g(2-y) + 1`. -/
theorem lemmaH_digits {y : ℚ} (hy : IsFusible y) (hy0 : 0 < y) (hy2 : y < 2) :
    (hmax y : ℤ) = l1v (2 - y) + gv (2 - y) + 1 := by
  obtain ⟨k, hk⟩ := rep_two_sub hy hy2
  obtain ⟨n, hn0, hn⟩ := hk k le_rfl
  obtain ⟨K, N, hodd, hrep, -⟩ := isDy_of_nat (X := 2 - y) hn0 hn (by
    have : (n : ℚ) < 2 ^ (k + 1) := by
      rw [hn, pow_succ]; have : (0 : ℚ) < 2 ^ k := by positivity
      nlinarith
    exact_mod_cast this)
  rw [hrep, l1v_rep K N hodd, gv_rep K N hodd]
  exact lemmaH_coord hy K N hodd hrep

theorem isDy_two_sub {y : ℚ} (hy : IsFusible y) (hy0 : 0 < y) (hy2 : y < 2) : IsDy (2 - y) := by
  obtain ⟨k, hk⟩ := rep_two_sub hy hy2
  obtain ⟨n, hn0, hn⟩ := hk k le_rfl
  obtain ⟨K, N, hodd, hrep, -⟩ := isDy_of_nat (X := 2 - y) hn0 hn (by
    have : (n : ℚ) < 2 ^ (k + 1) := by
      rw [hn, pow_succ]; have : (0 : ℚ) < 2 ^ k := by positivity
      nlinarith
    exact_mod_cast this)
  exact ⟨K, N, hodd, hrep⟩

/-! ### Scaling and general `l_i` -/

theorem cnt_two_mul (X : ℚ) (p : ℤ) : cnt (2 * X) (-(p - 1)) = cnt X (-p) := by
  have := cnt_mul_zpow X 1 (-(p - 1))
  rw [zpow_one, mul_comm] at this
  rw [this]; congr 1; ring

theorem gv_two_mul {X : ℚ} (hX : IsDy (2 * X)) : gv X = gv (2 * X) + 1 := by
  obtain ⟨p0, h⟩ := gv_eventually hX
  apply gv_spec_of (p0 := p0 + 1)
  intro p hp
  have := h (p - 1) (by omega)
  rw [cnt_two_mul] at this
  omega

theorem l1v_two_mul {X : ℚ} (hX : 0 < X) : l1v X = l1v (2 * X) + 1 := by
  have h2X : (0 : ℚ) < 2 * X := by positivity
  have key : ∀ p : ℤ, l1v (2 * X) ≤ p - 1 ↔ l1v X ≤ p := by
    intro p
    rw [← LLe_one_iff h2X, ← LLe_one_iff hX]
    unfold LLe; rw [cnt_two_mul]
  have a := (key (l1v X)).mpr le_rfl
  have b := (key (l1v (2 * X) + 1)).mp (by omega)
  omega

/-- More non-terminating bits at a lower threshold: `cnt X (-p) ≤ cnt X (-(p+1))`. -/
theorem cnt_mono_pos (X : ℚ) (p : ℤ) : cnt X (-p) ≤ cnt X (-(p + 1)) := by
  have := cnt_succ X (-(p + 1))
  rw [show -(p + 1) + 1 = -p by ring] at this
  omega

theorem cnt_mono_le (X : ℚ) {p q : ℤ} (h : p ≤ q) : cnt X (-p) ≤ cnt X (-q) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = p + n := ⟨(q - p).toNat, by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have := cnt_mono_pos X (p + n)
    push_cast at this ⊢
    rw [show p + (n + 1) = p + n + 1 by ring]
    exact ih.trans this

theorem cnt_unbounded {X : ℚ} (hX : IsDy X) (i : ℕ) : ∃ n : ℕ, i ≤ cnt X (-(l1v X + n)) := by
  obtain ⟨p0, h⟩ := gv_eventually hX
  set n : ℕ := (max p0 (i + gv X) - l1v X).toNat + (max p0 (i + gv X) - l1v X).toNat with hn
  refine ⟨n, ?_⟩
  have := h (l1v X + n) (by rw [hn]; push_cast; omega)
  rw [hn] at this ⊢
  push_cast at this ⊢
  omega

open Classical in
/-- `l_i(X)`: the position of the `i`-th non-terminating bit (`i ≥ 1`). -/
noncomputable def lv (X : ℚ) (i : ℕ) : ℤ :=
  if h : ∃ n : ℕ, i ≤ cnt X (-(l1v X + n)) then l1v X + Nat.find h else 0

theorem lv_spec {X : ℚ} (hX : IsDy X) {i : ℕ} (hi : 1 ≤ i) (p : ℤ) : LLe X i p ↔ lv X i ≤ p := by
  classical
  have hex := cnt_unbounded hX i
  unfold lv; rw [dif_pos hex]
  unfold LLe
  constructor
  · intro h
    have hl : l1v X ≤ p := (LLe_one_iff hX.pos p).mp (by unfold LLe; omega)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = l1v X + n := ⟨(p - l1v X).toNat, by omega⟩
    have := Nat.find_min' hex h
    omega
  · intro h
    have := Nat.find_spec hex
    exact this.trans (cnt_mono_le X h)

theorem lv_one {X : ℚ} (hX : IsDy X) : lv X 1 = l1v X := by
  apply le_antisymm
  · exact (lv_spec hX le_rfl _).mp ((LLe_one_iff hX.pos _).mpr le_rfl)
  · exact (LLe_one_iff hX.pos _).mp ((lv_spec hX le_rfl _).mpr le_rfl)

/-- Inequality (1), first half, as numbers: `l_i(X) ≤ l_{m+i-1}(d)`. -/
theorem lv_ineq {X d : ℚ} (hX : IsDy X) (hd : IsDy d) (Cn L M k : ℕ) (hC : 0 < Cn) (hM : 1 ≤ M)
    (hdk : d ≤ 1 / 2 ^ k) (hsum : X + (Cn : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d)
    (i : ℕ) (hi : 1 ≤ i) : lv X i ≤ lv d (pc Cn + i - 1) := by
  have hm := pc_pos' Cn hC
  rw [← lv_spec hX hi]
  exact l_ineq hX.pos hd.pos Cn L M k hC hM hdk hsum i hi _
    ((lv_spec hd (by omega) _).mpr le_rfl)

/-- Positions strictly increase: `l_i + t ≤ l_(i+t)`. -/
theorem lv_add {X : ℚ} (hX : IsDy X) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) : lv X i + t ≤ lv X (i + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : ¬ LLe X (i + (t + 1)) (lv X (i + (t + 1)) - 1) := by
      rw [lv_spec hX (by omega)]; omega
    have : lv X (i + t) ≤ lv X (i + (t + 1)) - 1 := by
      rw [← lv_spec hX (by omega)]
      unfold LLe at hlt ⊢
      have h1 := cnt_le_add X (-(lv X (i + (t + 1)))) 1
      have h2 : -(lv X (i + (t + 1))) + ((1 : ℕ) : ℤ) = -(lv X (i + (t + 1)) - 1) := by
        push_cast; ring
      rw [h2] at h1
      have h3 := (lv_spec hX (i := i + (t + 1)) (by omega) _).mpr le_rfl
      unfold LLe at h3
      omega
    push_cast; omega

/-- `l_i(X) = g(X) + i` for all large `i` (the definition `g = lim (l_i - i)`). -/
theorem gv_lim {X : ℚ} (hX : IsDy X) : ∃ i0 : ℕ, ∀ i, i0 ≤ i → lv X i = gv X + i := by
  obtain ⟨p0, h⟩ := gv_eventually hX
  refine ⟨(p0 - gv X).toNat + 1, fun i hi => ?_⟩
  apply le_antisymm
  · rw [← lv_spec hX (by omega)]
    unfold LLe; have := h (gv X + i) (by omega); omega
  · by_contra hc
    push_neg at hc
    have := (lv_spec hX (i := i) (by omega) (gv X + i - 1)).mpr (by omega)
    unfold LLe at this
    have := h (gv X + i - 1) (by omega)
    omega

/-! ### Exact heights in `[2, 17/8)` ((2)) -/

theorem gapOf_one' : gapOf (1 : ℚ) = 1 / 8 := by
  have := lemmaH_pow 0
  norm_num at this
  unfold gapOf; rw [this]; norm_num

theorem isBase_one {q : ℚ} (h2 : 2 ≤ q) (h98 : q < 17 / 8) : IsBase q 1 := by
  refine ⟨isFusible_one, by linarith, fun w hw hwq => ?_⟩
  by_contra hc
  push_neg at hc
  apply gap isFusible_one w hw
  have : (1 : ℚ) + 1 / 2 ^ (hmax (1 : ℚ) + 1) = 1 + gapOf 1 := rfl
  rw [this, gapOf_one']
  constructor <;> linarith

/-- **Formula (2)**: `q ∈ F ∩ [2, 17/8)` below the induction point, `B = 17/8 - q`,
`2^-(p+4) < B ≤ 2^-(p+3)`, `v = strip(B) = B - 2^-(p+4)`: `h(q) = l₁(v) + g(v)`. -/
theorem height_below_17_8 {u q : ℚ} (hIH : IH u) (hq : IsFusible q) (hqu : q < u) (h2 : 2 ≤ q)
    (h98 : q < 17 / 8) : ∃ p : ℕ, 1 / 2 ^ (p + 4) < 17 / 8 - q ∧ 17 / 8 - q ≤ 1 / 2 ^ (p + 3) ∧
      IsDy (17 / 8 - q - 1 / 2 ^ (p + 4)) ∧ IsFusible (2 - 2 * (17 / 8 - q - 1 / 2 ^ (p + 4))) ∧
      (hmax q : ℤ) = l1v (17 / 8 - q - 1 / 2 ^ (p + 4)) + gv (17 / 8 - q - 1 / 2 ^ (p + 4)) := by
  obtain ⟨p, hp⟩ := cell_iv (isBase_one h2 h98)
  obtain ⟨hc, hh⟩ := cell_exact hIH hq hqu hp
  obtain ⟨-, -, -, -, hlo, hhi⟩ := hp
  rw [gapOf_one'] at hlo hhi
  have e3 : (2 : ℚ) ^ (p + 3) = 2 ^ p * 8 := by rw [pow_add]; norm_num
  have e4 : (2 : ℚ) ^ (p + 4) = 2 ^ p * 16 := by rw [pow_add]; norm_num
  have e1 : (2 : ℚ) ^ (p + 1) = 2 ^ p * 2 := by rw [pow_succ]
  have hpp : (0 : ℚ) < 2 ^ p := by positivity
  have hB1 : 1 / 2 ^ (p + 4) < 17 / 8 - q := by
    rw [e4]; rw [e1] at hhi
    have : ((1 : ℚ) + 1 / 8 - 1) / (2 ^ p * 2) = 1 / (2 ^ p * 16) := by ring
    linarith
  have hB2 : 17 / 8 - q ≤ 1 / 2 ^ (p + 3) := by
    rw [e3]
    have : ((1 : ℚ) + 1 / 8 - 1) / 2 ^ p = 1 / (2 ^ p * 8) := by ring
    linarith
  set v := 17 / 8 - q - 1 / 2 ^ (p + 4) with hv
  have hpart : partner 1 (1 + gapOf 1) q p = 2 - 2 * v := by
    unfold partner; rw [gapOf_one', hv, e4]; field_simp; ring
  rw [hpart] at hc hh
  have hv0 : 0 < v := by rw [hv]; linarith
  have hv1 : v ≤ 1 / 2 ^ (p + 4) := by
    rw [hv]; rw [e3] at hB2; rw [e4]
    have : (1 : ℚ) / (2 ^ p * 8) = 2 * (1 / (2 ^ p * 16)) := by field_simp; ring
    linarith
  have hp4 : (1 : ℚ) / 2 ^ (p + 4) ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (16 : ℚ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (p + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hc0 : 0 < 2 - 2 * v := by linarith
  have hH := lemmaH_digits hc hc0 (by linarith)
  have hD : IsDy (2 * v) := by
    have := isDy_two_sub hc hc0 (by linarith); rwa [sub_sub_cancel] at this
  rw [sub_sub_cancel] at hH
  have g2 := gv_two_mul hD
  have l2 := l1v_two_mul hv0
  have hDv : IsDy v := by
    obtain ⟨K, N, hodd, he⟩ := hD
    rcases K with _ | K
    · exfalso
      have : (1 : ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      rw [pow_zero, div_one] at he
      linarith
    · refine ⟨K + 1 + 1, N, hodd, ?_⟩
      have : v = (2 * v) / 2 := by ring
      rw [this, he, pow_succ 2 (K + 1)]; field_simp
  refine ⟨p, hB1, hB2, hDv, hc, ?_⟩
  show (hmax q : ℤ) = l1v v + gv v
  rw [hh]; push_cast; omega

/-! ### Digit helpers for the `b` side -/

theorem isDy_of_int {X : ℚ} (h0 : 0 < X) (h1 : X ≤ 1) (M : ℕ) (z : ℤ) (h : X = z / 2 ^ M) : IsDy X := by
  have hp : (0 : ℚ) < 2 ^ M := by positivity
  have hz : (0 : ℚ) < z := by
    have : (z : ℚ) = X * 2 ^ M := by rw [h]; field_simp
    rw [this]; positivity
  have hz' : 0 < z := by exact_mod_cast hz
  have hn : ((z.toNat : ℕ) : ℚ) = X * 2 ^ M := by
    rw [show ((z.toNat : ℕ) : ℚ) = ((z.toNat : ℤ) : ℚ) by push_cast; rfl, Int.toNat_of_nonneg hz'.le, h]
    field_simp
  obtain ⟨K, N, hodd, hrep, -⟩ := isDy_of_nat (X := X) (M := M) (n := z.toNat) (by omega) hn
    (by
      have : ((z.toNat : ℕ) : ℚ) < 2 ^ (M + 1) := by
        rw [hn, pow_succ]; nlinarith
      exact_mod_cast this)
  exact ⟨K, N, hodd, hrep⟩

/-- Same dyadic window `(2^-(i+1), 2^-i]` ⇒ same exponent. -/
theorem window_unique {B : ℚ} {i j : ℕ} (h1 : 1 / 2 ^ (i + 1) < B) (h2 : B ≤ 1 / 2 ^ i)
    (h3 : 1 / 2 ^ (j + 1) < B) (h4 : B ≤ 1 / 2 ^ j) : i = j := by
  have key : ∀ i j : ℕ, i < j → 1 / 2 ^ (i + 1) < B → B ≤ 1 / 2 ^ j → False := by
    intro i j hij ha hb
    have : (1 : ℚ) / 2 ^ j ≤ 1 / 2 ^ (i + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h h1 h4).elim
  · exact h
  · exact (key j i h h3 h2).elim

/-- Deleting the first non-terminating bit: `l₁(strip B) = l₂(B)`, `g(strip B) = g(B) + 1`. -/
theorem strip_digits {B : ℚ} {p : ℕ} (hB : IsDy B) (hv : IsDy (B - 1 / 2 ^ (p + 1)))
    (h1 : 1 / 2 ^ (p + 1) < B) (h2 : B ≤ 1 / 2 ^ p) :
    l1v (B - 1 / 2 ^ (p + 1)) = lv B 2 ∧ gv (B - 1 / 2 ^ (p + 1)) = gv B + 1 := by
  have hc := cnt_strip h1 h2
  constructor
  · have key : ∀ q : ℤ, l1v (B - 1 / 2 ^ (p + 1)) ≤ q ↔ lv B 2 ≤ q := by
      intro q
      rw [← LLe_one_iff hv.pos, ← lv_spec hB (by norm_num)]
      unfold LLe; rw [hc]; omega
    have a := (key _).mp le_rfl
    have b := (key _).mpr le_rfl
    omega
  · obtain ⟨p0, h⟩ := gv_eventually hB
    apply gv_spec_of (p0 := max p0 (gv B + 1))
    intro q hq
    have := h q (by omega)
    rw [hc]; omega

/-- Top terminating position: `2^-k ≤ N/2^K` ⇒ `K - log₂ N ≤ k`. -/
theorem top_pos_le {N K k : ℕ} (hN : 0 < N) (h : (1 : ℚ) / 2 ^ k ≤ N / 2 ^ K) : K ≤ Nat.log 2 N + k := by
  have h' : (2 : ℚ) ^ K ≤ N * 2 ^ k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h; linarith
  have h'' : 2 ^ K ≤ N * 2 ^ k := by exact_mod_cast h'
  have hl := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have : 2 ^ K < 2 ^ (Nat.log 2 N + 1 + k) := by
    rw [pow_add]; exact lt_of_le_of_lt h'' (Nat.mul_lt_mul_of_pos_right hl (by positivity))
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
  omega

/-- `ℓ ≤ l₁`: the first terminating position is at most the first non-terminating one. -/
theorem ell_le_l1v {N K : ℕ} (hN : 0 < N) : (K : ℤ) - Nat.log 2 N ≤ l1v ((N : ℚ) / 2 ^ K) := by
  by_contra hc
  push_neg at hc
  have hpos : (0 : ℚ) < (N : ℚ) / 2 ^ K := by
    have : (0 : ℚ) < N := by exact_mod_cast hN
    positivity
  have h1 := (LLe_one_iff hpos (K - Nat.log 2 N - 1)).mpr (by omega)
  have h2 := (one_le_cnt_iff hpos _).mp h1
  have hl := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hl' : (N : ℚ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast hl
  rw [show -((K : ℤ) - Nat.log 2 N - 1) = ((Nat.log 2 N + 1 : ℕ) : ℤ) - K by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast] at h2
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h2
  linarith

theorem lv_mono {X : ℚ} (hX : IsDy X) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : lv X i ≤ lv X j := by
  have := lv_add hX hi (j - i)
  rw [show i + (j - i) = j by omega] at this
  omega

/-- `l₁(X) ≥ q + 1` gives `X ≤ 2^-q`. -/
theorem le_of_l1v {X : ℚ} (hX : 0 < X) {q : ℤ} (h : q + 1 ≤ l1v X) : X ≤ 2 ^ (-q) := by
  by_contra hc
  push_neg at hc
  have := (one_le_cnt_iff hX (-q)).mpr hc
  have := (LLe_one_iff hX q).mp this
  omega

/-- Lemma E as a weight bound: `a ∈ F`, `0 ≤ a < 2` ⇒ `2 - a = N/2^K` with `w ≤ ℓ + 2`. -/
theorem weightE {a : ℚ} (ha : IsFusible a) (ha2 : a < 2) :
    ∃ K N : ℕ, 0 < N ∧ 2 - a = (N : ℚ) / 2 ^ K ∧ (pc N : ℤ) ≤ (K : ℤ) - Nat.log 2 N + 2 := by
  obtain ⟨-, K, N, hN, hrep, hpc⟩ := (lemmaE ha2).mp ha
  exact ⟨K, N, hN, hrep, hpc⟩

/-- The positive dyadic `17/8 - q` of a fusible `q ∈ [2, 17/8)`. -/
theorem isDy_below_17_8 {q : ℚ} (hq : IsFusible q) (h2 : 2 ≤ q) (h98 : q < 17 / 8) : IsDy (17 / 8 - q) := by
  obtain ⟨m, z, rfl⟩ := dyadic hq
  apply isDy_of_int (by linarith) (by linarith) (m + 3) (17 * 2 ^ m - 8 * z)
  push_cast; rw [pow_add]; field_simp; ring

/-- `h(b)` through (2), `l₁`/`g` coordinates of `v = strip(17/8 - b)`, and Lemma E's weight bound for `v`. -/
theorem b_data {u b : ℚ} (hIH : IH u) (hb : IsFusible b) (hbu : b < u) (h2 : 2 ≤ b) (h98 : b < 17 / 8) :
    ∃ p : ℕ, 1 / 2 ^ (p + 4) < 17 / 8 - b ∧ 17 / 8 - b ≤ 1 / 2 ^ (p + 3) ∧
      IsDy (17 / 8 - b - 1 / 2 ^ (p + 4)) ∧
      (hmax b : ℤ) = l1v (17 / 8 - b - 1 / 2 ^ (p + 4)) + gv (17 / 8 - b - 1 / 2 ^ (p + 4)) ∧
      ∃ K N : ℕ, 0 < N ∧ 17 / 8 - b - 1 / 2 ^ (p + 4) = (N : ℚ) / 2 ^ (K + 1) ∧
        (pc N : ℤ) ≤ (K + 1 : ℕ) - Nat.log 2 N + 1 := by
  obtain ⟨p, hB1, hB2, hv, hc, hh⟩ := height_below_17_8 hIH hb hbu h2 h98
  have hv0 := hv.pos
  obtain ⟨K, N, hN, hrep, hpc⟩ := weightE hc (by linarith)
  refine ⟨p, hB1, hB2, hv, hh, K, N, hN, ?_, by push_cast; omega⟩
  have : (2 : ℚ) * (17 / 8 - b - 1 / 2 ^ (p + 4)) = N / 2 ^ K := by rw [← hrep]; ring
  rw [show (2 : ℚ) ^ (K + 1) = 2 ^ K * 2 by rw [pow_succ], ← div_div, ← this]; ring

/-- **The `b` side at entry frame 9/8** (inequality (5)). `e = 2^-s ≤ 1/32`, `H = 2^-k ≤ e`,
`0 < d ≤ H`, `a ≤ b`, `b ∈ [2, 17/8)`, `a + b = 33/8 - 2e - H - d` (that is `a + b = c + r` with
`x = 25/16 - 2e`, `c = x + 2e - H`, `r = x + 1 - d`), IH below `u > b`:
`h(b) ≤ g(d) + l_{k+3}(d) + k + 2`. -/
theorem b_bound_98 {u a b d : ℚ} {k s : ℕ} (hIH : IH u) (ha : IsFusible a) (hb : IsFusible b)
    (hbu : b < u) (hab : a ≤ b) (h2 : 2 ≤ b) (h98 : b < 17 / 8)
    (hs5 : 5 ≤ s) (hsk : s ≤ k) (hd0 : 0 < d) (hdH : d ≤ 1 / 2 ^ k) (hdD : IsDy d)
    (hsum : a + b = 33 / 8 - 2 / 2 ^ s - 1 / 2 ^ k - d) :
    (hmax b : ℤ) ≤ gv d + lv d (k + 3) + k + 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, s = w + 5 := ⟨s - 5, by omega⟩
  have he0 : (0 : ℚ) < 2 / 2 ^ (w + 5) := by positivity
  have hs32 : (2 : ℚ) / 2 ^ (w + 5) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (32 : ℚ) ≤ 2 ^ (w + 5) := by
      calc (32 : ℚ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (w + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hHe : (1 : ℚ) / 2 ^ (w + 5 + t) ≤ 1 / 2 ^ (w + 5) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hH0 : (0 : ℚ) < 1 / 2 ^ (w + 5 + t) := by positivity
  have hH32 : (1 : ℚ) / 2 ^ (w + 5 + t) ≤ 1 / 32 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (32 : ℚ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (w + 5 + t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hHe' : (1 : ℚ) / 2 ^ (w + 5 + t) ≤ (2 / 2 ^ (w + 5)) / 2 := by
    rw [show (2 : ℚ) / 2 ^ (w + 5) / 2 = 1 / 2 ^ (w + 5) by ring]; exact hHe
  have eP : (2 : ℚ) / 2 ^ (w + 5) + 1 / 2 ^ (w + 5 + t) = ((2 * 2 ^ t + 1 : ℕ) : ℚ) / 2 ^ (w + 5 + t) := by
    push_cast; simp only [pow_add]; field_simp
  obtain ⟨p, hB1, hB2, hv, hh, Kv, Nv, hNv, hvrep, hpcv⟩ := b_data hIH hb hbu h2 h98
  set B := 17 / 8 - b with hBdef
  set v := B - 1 / 2 ^ (p + 4) with hvdef
  have hBD : IsDy B := isDy_below_17_8 hb h2 h98
  have hstrip := strip_digits (p := p + 3) hBD hv (by simpa using hB1) (by simpa using hB2)
  have hlvadd := lv_add hdD (i := w + 5 + t + 2) (by omega) 1
  rw [show w + 5 + t + 2 + 1 = w + 5 + t + 3 by ring] at hlvadd
  rcases lt_or_ge a 2 with ha2 | ha2
  · -- a < 2: C = 2 - a, C + B = 2e + H + d
    have ha0 : 0 < a := by linarith
    obtain ⟨K, N, hN, hCrep, hpc⟩ := weightE ha ha2
    have hC0 : (0 : ℚ) < (N : ℚ) / 2 ^ K := by rw [← hCrep]; linarith
    have hCB : B + (N : ℚ) / 2 ^ K = 2 / 2 ^ (w + 5) + 1 / 2 ^ (w + 5 + t) + d := by
      rw [← hCrep, hBdef]; linarith
    rcases le_or_gt (1 / 2 ^ (w + 5 + t) : ℚ) ((N : ℚ) / 2 ^ K) with hCH | hCH
    · -- C ≥ H: w(C) ≤ k + 2, the immediate case
      have htop := top_pos_le hN hCH
      have hw : (pc N : ℤ) ≤ (w + 5 + t : ℕ) + 2 := by push_cast at htop hpc ⊢; omega
      rw [eP] at hCB
      have l := lv_ineq hBD hdD N K _ _ hN (by omega) hdH hCB 2 (by norm_num)
      have g := g_ineq hBD hdD N K _ _ (by omega) hdH hCB
      have m := lv_mono hdD (i := pc N + 2 - 1) (j := w + 5 + t + 3) (by omega) (by omega)
      rw [hh, hstrip.1, hstrip.2]
      push_cast at hw ⊢; omega
    · -- C < H: the first bit of B is 2e, so v = B - 2e and C + v = H + d
      have e2w : (2 : ℚ) / 2 ^ (w + 5) = 1 / 2 ^ (w + 4) := by
        rw [show w + 5 = w + 4 + 1 by ring, pow_succ]; ring
      have e4w : (2 : ℚ) / 2 ^ (w + 5) + 2 / 2 ^ (w + 5) = 1 / 2 ^ (w + 3) := by
        rw [show w + 5 = w + 3 + 2 by ring, pow_add]; ring
      have hpw : p = w := by
        have := window_unique (i := p + 3) (j := w + 3) (B := B) (by simpa using hB1)
          (by simpa using hB2) (by rw [show w + 3 + 1 = w + 4 by ring]; linarith)
          (by linarith)
        omega
      subst w
      have hCv : v + (N : ℚ) / 2 ^ K = ((1 : ℕ) : ℚ) / 2 ^ (p + 5 + t) + d := by
        rw [hvdef]; push_cast; linarith
      have hCD : IsDy ((N : ℚ) / 2 ^ K) := by
        rw [← hCrep]; exact isDy_two_sub ha ha0 ha2
      by_cases hα : l1v ((N : ℚ) / 2 ^ K) ≤ (p + 5 + t : ℕ) + 1
      · have hw : (pc N : ℤ) ≤ (p + 5 + t : ℕ) + 3 := by
          have := ell_le_l1v (K := K) hN; omega
        have l := lv_ineq hv hdD N K 1 _ hN le_rfl hdH hCv 1 le_rfl
        have g := g_ineq hv hdD N K 1 _ le_rfl hdH hCv
        have m := lv_mono hdD (i := pc N + 1 - 1) (j := p + 5 + t + 3) (by
          have := pc_pos' N hN; omega) (by omega)
        rw [hh, ← lv_one hv]
        push_cast at hw ⊢; omega
      · have hβ : l1v v ≤ (p + 5 + t : ℕ) + 1 := by
          by_contra hβ
          have c1 := le_of_l1v hC0 (q := (p + 5 + t : ℕ) + 1) (by omega)
          have c2 := le_of_l1v hv.pos (q := (p + 5 + t : ℕ) + 1) (by omega)
          have e : (2 : ℚ) ^ (-(((p + 5 + t : ℕ) : ℤ) + 1)) = 1 / 2 ^ (p + 5 + t) / 2 := by
            rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast]; field_simp
          rw [e] at c1 c2
          push_cast at hCv
          linarith
        have hvrep' : v = (Nv : ℚ) / 2 ^ (Kv + 1) := hvrep
        have hwv : (pc Nv : ℤ) ≤ (p + 5 + t : ℕ) + 2 := by
          have := ell_le_l1v (K := Kv + 1) hNv
          rw [← hvrep'] at this; omega
        have hCv' : (N : ℚ) / 2 ^ K + (Nv : ℚ) / 2 ^ (Kv + 1) = ((1 : ℕ) : ℚ) / 2 ^ (p + 5 + t) + d := by
          rw [← hvrep']; linarith
        have l := lv_ineq hCD hdD Nv (Kv + 1) 1 _ hNv le_rfl hdH hCv' 1 le_rfl
        rw [lv_one hCD] at l
        have g := g_ineq hv hdD N K 1 _ le_rfl hdH hCv
        have hw : (pc N : ℤ) ≤ l1v ((N : ℚ) / 2 ^ K) + 2 := by
          have := ell_le_l1v (K := K) hN; omega
        have m := lv_mono hdD (i := pc Nv + 1 - 1) (j := p + 5 + t + 2) (by
          have := pc_pos' Nv hNv; omega) (by omega)
        rw [hh]
        push_cast at hwv hβ hlvadd ⊢
        omega
  · -- a ≥ 2: both in [2, 17/8); B_a = 17/8 - a ∈ (1/16, 1/8], C = B_a - 1/16
    have ha98 : a < 17 / 8 := lt_of_le_of_lt hab h98
    obtain ⟨pa, hBa1, hBa2, hva, -, Ka, Na, hNa, hvarep, hpca⟩ :=
      b_data hIH ha (lt_of_le_of_lt hab hbu) ha2 ha98
    have hpa : pa = 0 := by
      have := window_unique (i := pa + 3) (j := 3) (B := 17 / 8 - a) (by simpa using hBa1)
        (by simpa using hBa2) (by norm_num; linarith) (by norm_num; linarith)
      omega
    subst hpa
    have hCa : (17 / 8 - a - 1 / 16 : ℚ) = Na / 2 ^ (Ka + 1) := by rw [← hvarep]; norm_num
    rcases le_or_gt B (1 / 16) with hB16 | hB16
    · -- B ≤ 1/16: C > H, immediate case with P = 1/16 + 2e + H
      have hCH : (1 : ℚ) / 2 ^ (w + 5 + t) ≤ Na / 2 ^ (Ka + 1) := by rw [← hCa]; linarith
      have htop := top_pos_le hNa hCH
      have hw : (pc Na : ℤ) ≤ (w + 5 + t : ℕ) + 1 := by push_cast at htop hpca ⊢; omega
      have eP' : (1 : ℚ) / 16 + 2 / 2 ^ (w + 5) + 1 / 2 ^ (w + 5 + t) =
          ((2 ^ (w + 1 + t) + 2 * 2 ^ t + 1 : ℕ) : ℚ) / 2 ^ (w + 5 + t) := by
        push_cast; simp only [pow_add]; field_simp; ring
      have hsum' : B + (Na : ℚ) / 2 ^ (Ka + 1) =
          ((2 ^ (w + 1 + t) + 2 * 2 ^ t + 1 : ℕ) : ℚ) / 2 ^ (w + 5 + t) + d := by
        rw [← eP', ← hCa, hBdef]; linarith
      have hM1 : 1 ≤ 2 ^ (w + 1 + t) + 2 * 2 ^ t + 1 := Nat.le_add_left _ _
      have l := lv_ineq hBD hdD Na (Ka + 1) _ _ hNa hM1 hdH hsum' 2 (by norm_num)
      have g := g_ineq hBD hdD Na (Ka + 1) _ _ hM1 hdH hsum'
      have m := lv_mono hdD (i := pc Na + 2 - 1) (j := w + 5 + t + 3) (by omega) (by omega)
      rw [hh, hstrip.1, hstrip.2]
      push_cast at hw ⊢; omega
    · -- B > 1/16: v = B - 1/16, C + v = 2e + H + d, C ≥ v so C > H/2
      have hp0 : p = 0 := by
        have := window_unique (i := p + 3) (j := 3) (B := B) (by simpa using hB1) (by simpa using hB2)
          (by norm_num; linarith) (by norm_num; linarith)
        omega
      subst hp0
      have hv' : v = B - 1 / 16 := by rw [hvdef]; norm_num
      have hCv : v + (Na : ℚ) / 2 ^ (Ka + 1) = ((2 * 2 ^ t + 1 : ℕ) : ℚ) / 2 ^ (w + 5 + t) + d := by
        rw [← eP, ← hCa, hv', hBdef]; linarith
      have hCH : (1 : ℚ) / 2 ^ (w + 5 + t + 1) ≤ Na / 2 ^ (Ka + 1) := by
        rw [← hCa, pow_succ]
        have : (1 : ℚ) / (2 ^ (w + 5 + t) * 2) = (1 / 2 ^ (w + 5 + t)) / 2 := by field_simp
        rw [this]
        linarith
      have htop := top_pos_le hNa hCH
      have hw : (pc Na : ℤ) ≤ (w + 5 + t : ℕ) + 2 := by push_cast at htop hpca ⊢; omega
      have l := lv_ineq hv hdD Na (Ka + 1) _ _ hNa (by omega) hdH hCv 1 le_rfl
      have g := g_ineq hv hdD Na (Ka + 1) _ _ (by omega) hdH hCv
      have m := lv_mono hdD (i := pc Na + 1 - 1) (j := w + 5 + t + 3) (by
        have := pc_pos' Na hNa; omega) (by omega)
      rw [hh, ← lv_one hv]
      push_cast at hw ⊢; omega

end FusibleNumber.UpperDigits
