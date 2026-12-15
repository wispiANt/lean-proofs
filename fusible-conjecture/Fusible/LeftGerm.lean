module
public import Fusible.COrbit
public import Fusible.EnxLimit

@[expose] public section

/-!
# left-germ (well-order) barrier on a Case-D row

Setting (Case D): `P = F ~ g` is a legal fusion with `g < 3 ≤ F`, `P` lies in strip `n` of base `v`
(`InIv v w P n`), smaller Good holds (`IH P`), and `r = T P = partner v w P n`.
The canonical walk of a point is `orbit i` (iterates of `T`); a *cell* is the bottom edge of a strip
(`IsCell q B`, literally `CStrict.Bottom` with its base named). Suppose the operand's walk, staying
`≥ 3`, reaches a cell `≥ 3` with base `y`. Then the reference's walk, stopped at its first cell or at its
first point below `3`, stops at a cell `≥ 3` whose base `Y` satisfies `y ≤ Y`.

Proof: left germ charts. `Germ t e λ` says fusibles just left of `t` go to fusibles just left
of `e` by `x ↦ e - λ (t - x)`.
* reference: interior walk steps are forward charts (smaller Good), a cell `[B,I]` charts onto `B+1`;
* operand: backward charts (fuse with the same mate), from `y+1` back to `F`;
* parent: for fusible `F' < F` near `F`, `P' = F' ~ g` is legal, in the same strip, below `P`, so
  `T P' = r - (F - F')` is fusible (smaller Good). Only fusibles are transported; the legal interval
  need not be filled by fusible splits.
Composing gives an increasing affine germ map from `y+1` to `b` (`b` = landing below 3, or `Y+1`).
If `b < y+1`, fusing with `y` (`x ↦ (y+x+1)/2`, `k` times) and the germ map give a strictly increasing
map of the fusibles of `[lo,b]` into themselves with `L b < b`: an infinite descending sequence of
fusibles, contradicting well-order (`isWF_fusible`).
At the strip bottom (`P = edge`), with the HIGH field `Z(v) ≤ g`, `r` is itself a cell: `[V, n+2]`
when `v = S V`, `[v - w, 1]` when `v` is a limit (`limit_sub_grid`), and `F < r` gives `y ≤ Y`.
-/

namespace FusibleNumber.TheoremC.LeftGerm
open GapA2 Cell EnxLimit
noncomputable section

/-- `q` is the bottom edge of strip `n` of base `B` (a cell `[B, n+1]`). `∃ B, IsCell q B` is
`CStrict.Bottom q` verbatim. -/
def IsCell (q B : ℚ) : Prop := ∃ y n, InIv B y q n ∧ q = edge B y n

/-- Left germ map: fusibles in `(t - ε, t)` go to fusibles under `x ↦ e - lam * (t - x)`. -/
def Germ (t e lam : ℚ) : Prop :=
  ∃ ε > 0, ∀ x, IsFusible x → t - ε < x → x < t → IsFusible (e - lam * (t - x))

theorem fus_two : IsFusible 2 := by
  have := add_one (add_one IsFusible.zero)
  norm_num at this
  exact this

/-! ### The well-order core -/

/-- **Core well-order step.** A strictly increasing self-map of the fusibles of `[lo, b]` that moves the
fusible `b` strictly down produces an infinite descending sequence of fusibles: impossible. -/
theorem no_descent {L : ℚ → ℚ} {lo b : ℚ} (hb : IsFusible b) (hlo : lo ≤ b)
    (hmap : ∀ x, IsFusible x → lo ≤ x → x ≤ b → IsFusible (L x) ∧ lo ≤ L x)
    (hmono : ∀ x x', lo ≤ x → x < x' → x' ≤ b → L x < L x')
    (hdrop : L b < b) : False := by
  let s : ℕ → ℚ := fun n => L^[n] b
  have hs : ∀ n, s (n + 1) = L (s n) := fun n => Function.iterate_succ_apply' L n b
  have key : ∀ n, IsFusible (s n) ∧ lo ≤ s n ∧ s n ≤ b ∧ s (n + 1) < s n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hb, hlo, le_rfl, ?_⟩
      rw [hs 0]
      exact hdrop
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      obtain ⟨f1, f2⟩ := hmap _ h1 h2 h3
      rw [← hs n] at f1 f2
      refine ⟨f1, f2, by linarith, ?_⟩
      calc s (n + 1 + 1) = L (s (n + 1)) := hs (n + 1)
        _ < L (s n) := hmono _ _ f2 h4 h3
        _ = s (n + 1) := (hs n).symm
  have hanti : StrictAnti s := strictAnti_nat_of_succ_lt (fun n => (key n).2.2.2)
  exact (Set.isWF_iff_no_descending_seq.mp isWF_fusible) s hanti (fun n => (key n).1)

/-- Iterated fusion with `y`: `x ↦ y ~ x` keeps `(y - 1, y + 1)` and contracts towards `y + 1`. -/
theorem iter_half {y x : ℚ} (hy : IsFusible y) (hx : IsFusible x) (h1 : y - 1 < x) (h2 : x < y + 1) :
    ∀ k : ℕ, IsFusible (y + 1 - (y + 1 - x) / 2 ^ k) := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hp : (0 : ℚ) < 2 ^ k := by positivity
    have hq : (y + 1 - x) / 2 ^ k ≤ y + 1 - x :=
      div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    have hq0 : 0 < (y + 1 - x) / 2 ^ k := div_pos (by linarith) hp
    have hab : |y - (y + 1 - (y + 1 - x) / 2 ^ k)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have := IsFusible.fuse y _ hy ih hab
    have e : (y + (y + 1 - (y + 1 - x) / 2 ^ k) + 1) / 2 = y + 1 - (y + 1 - x) / 2 ^ (k + 1) := by
      rw [pow_succ (2 : ℚ) k]; field_simp; ring
    rwa [e] at this

/-- **Germ barrier.** A left germ map from `y + 1` (`y` fusible) to a fusible `b` with
`y - 1 < b < y + 1` is impossible. -/
theorem germ_absurd {y b lam : ℚ} (hy : IsFusible y) (hb : IsFusible b) (hlam : 0 < lam)
    (hba : b < y + 1) (hb1 : y - 1 < b) (hg : Germ (y + 1) b lam) : False := by
  obtain ⟨ε, hε, H⟩ := hg
  have hlob : (y - 1 + b) / 2 < b := by linarith
  have hloy : y - 1 < (y - 1 + b) / 2 := by linarith
  have hgap : 0 < b - (y - 1 + b) / 2 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / ε + 2 * lam / (b - (y - 1 + b) / 2))
    (by norm_num : (1 : ℚ) < 2)
  have hpk : (0 : ℚ) < 2 ^ k := by positivity
  have t1 : 0 < 2 / ε := div_pos two_pos hε
  have t2 : 0 < 2 * lam / (b - (y - 1 + b) / 2) := div_pos (by linarith) hgap
  have hA : 2 < ε * 2 ^ k := by
    have : 2 / ε < 2 ^ k := by linarith
    rw [div_lt_iff₀ hε] at this; linarith
  have hB : 2 * (lam / 2 ^ k) < b - (y - 1 + b) / 2 := by
    have : 2 * lam / (b - (y - 1 + b) / 2) < 2 ^ k := by linarith
    rw [div_lt_iff₀ hgap] at this
    rw [show 2 * (lam / 2 ^ k) = 2 * lam / 2 ^ k by ring, div_lt_iff₀ hpk]; linarith
  have hmu : 0 < lam / 2 ^ k := div_pos hlam hpk
  apply no_descent (L := fun x => b - lam / 2 ^ k * (y + 1 - x)) (lo := (y - 1 + b) / 2) hb hlob.le
  · intro x hx h1 h2
    have hJ := iter_half hy hx (by linarith) (by linarith) k
    have hd0 : 0 < (y + 1 - x) / 2 ^ k := div_pos (by linarith) hpk
    have hd1 : (y + 1 - x) / 2 ^ k < ε := by
      rw [div_lt_iff₀ hpk]; linarith
    have := H _ hJ (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · have e : b - lam * (y + 1 - (y + 1 - (y + 1 - x) / 2 ^ k)) = b - lam / 2 ^ k * (y + 1 - x) := by
        ring
      rwa [e] at this
    · have : lam / 2 ^ k * (y + 1 - x) ≤ lam / 2 ^ k * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hmu.le
      show (y - 1 + b) / 2 ≤ b - lam / 2 ^ k * (y + 1 - x)
      linarith
  · intro x x' h1 h2 h3
    have := mul_lt_mul_of_pos_left (show y + 1 - x' < y + 1 - x by linarith) hmu
    show b - lam / 2 ^ k * (y + 1 - x) < b - lam / 2 ^ k * (y + 1 - x')
    linarith
  · have := mul_pos hmu (show (0 : ℚ) < y + 1 - b by linarith)
    show b - lam / 2 ^ k * (y + 1 - b) < b
    linarith

/-! ### Germ charts -/

theorem germ_refl (t : ℚ) : Germ t t 1 :=
  ⟨1, one_pos, fun x hx _ _ => by rw [show t - 1 * (t - x) = x by ring]; exact hx⟩

theorem germ_comp {t e e' lam mu : ℚ} (hlam : 0 < lam) (h1 : Germ t e lam) (h2 : Germ e e' mu) :
    Germ t e' (mu * lam) := by
  obtain ⟨ε1, hε1, H1⟩ := h1
  obtain ⟨ε2, hε2, H2⟩ := h2
  refine ⟨min ε1 (ε2 / lam), lt_min hε1 (div_pos hε2 hlam), fun x hx hlo hhi => ?_⟩
  have hm1 : min ε1 (ε2 / lam) ≤ ε1 := min_le_left _ _
  have hm2 : min ε1 (ε2 / lam) ≤ ε2 / lam := min_le_right _ _
  have hy := H1 x hx (by linarith) hhi
  have hd : t - x < ε2 / lam := by linarith
  rw [lt_div_iff₀ hlam] at hd
  have hp : 0 < lam * (t - x) := mul_pos hlam (by linarith)
  have := H2 _ hy (by linarith) (by linarith)
  rw [show e' - mu * lam * (t - x) = e' - mu * (e - (e - lam * (t - x))) by ring]
  exact this

/-- Backward chart: fuse with a fixed fusible mate `c`. -/
theorem germ_back {s c : ℚ} (hc : IsFusible c) (hsc : |s - c| < 1) :
    Germ s ((c + s + 1) / 2) (1 / 2) := by
  have h := abs_lt.mp hsc
  refine ⟨1 + (s - c), by linarith, fun x hx h1 h2 => ?_⟩
  have hxc : |c - x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have := IsFusible.fuse c x hc hx hxc
  rw [show (c + s + 1) / 2 - 1 / 2 * (s - x) = (c + x + 1) / 2 by ring]
  exact this

/-- Backward chart of one canonical walk step. -/
theorem germ_back_T {t : ℚ} (ht : 1 ≤ t) : Germ (T t) t (1 / 2) := by
  have hiv := strip_spec ht
  obtain ⟨c, d, hcd, hdd, hc, hw, hd0, hdm, hm2, hx0, hc', e1, hq1, hq2⟩ := iv_facts hiv
  have hT : T t = 2 * t - 1 - c := by
    rw [hcd]; simp only [T, partner]; ring
  have hsc : |T t - c| < 1 := by
    rw [hT, abs_lt]; constructor <;> linarith
  have := germ_back hc hsc
  rwa [show (c + T t + 1) / 2 = t by rw [hT]; ring] at this

/-- Forward chart at a point strictly inside its strip, below the parent. -/
theorem germ_fwd {P t x y : ℚ} {p : ℕ} (ih : IH P) (htP : t ≤ P) (hiv : InIv x y t p)
    (hint : edge x y p < t) : Germ t (partner x y t p) 2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hiv
  have hup := (Set.mem_Ico.mp a5).2
  refine ⟨t - edge x y p, by linarith, fun x' hx' h1 h2 => ?_⟩
  have hiv' : InIv x y x' p := by
    refine ⟨a1, a2, a3, a4, Set.mem_Ico.mpr ⟨?_, by linarith⟩⟩
    unfold edge at h1; linarith
  have := (ih x' hx' (by linarith) x y p hiv').1
  rw [show partner x y t p - 2 * (t - x') = partner x y x' p by unfold partner; ring]
  exact this

theorem edge_succ {x y : ℚ} (m : ℕ) : edge x y (m + 1) = y + 1 - (y - x) / 2 ^ m / 2 := by
  unfold edge; rw [pow_succ (2 : ℚ) m, div_div]

/-- Forward chart at a cell `[x, n+1]` onto `x + 1` (identity for `n = 0`, previous strip otherwise). -/
theorem germ_cell_fwd {P t x y : ℚ} {n : ℕ} (ih : IH P) (htP : t ≤ P) (hiv : InIv x y t n)
    (he : t = edge x y n) : ∃ lam > 0, Germ t (x + 1) lam := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hiv
  cases n with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    have : t = x + 1 := by rw [he]; unfold edge; rw [pow_zero, div_one]; ring
    rw [this]; exact germ_refl _
  | succ m =>
    refine ⟨2, two_pos, ?_⟩
    have hpos : 0 < (y - x) / 2 ^ m := div_pos (by linarith) (by positivity)
    have hte : t = y + 1 - (y - x) / 2 ^ m / 2 := by rw [he, edge_succ]
    have hlt : edge x y m < t := by unfold edge; rw [hte]; linarith
    refine ⟨t - edge x y m, by linarith, fun x' hx' h1 h2 => ?_⟩
    have hiv' : InIv x y x' m := by
      refine ⟨a1, a2, a3, a4, Set.mem_Ico.mpr ⟨?_, ?_⟩⟩
      · unfold edge at h1; linarith
      · rw [pow_succ (2 : ℚ) m, ← div_div]; linarith
    have := (ih x' hx' (by linarith) x y m hiv').1
    rw [show x + 1 - 2 * (t - x') = partner x y x' m by
      rw [hte]; unfold partner; ring]
    exact this

/-- Backward chart from `x + 1` to the cell `[x, n+1]`. -/
theorem germ_cell_back {t x y : ℚ} {n : ℕ} (hiv : InIv x y t n) (he : t = edge x y n) :
    ∃ mu > 0, Germ (x + 1) t mu := by
  obtain ⟨hx, hy, hxy, hgap, -⟩ := hiv
  cases n with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    have : t = x + 1 := by rw [he]; unfold edge; rw [pow_zero, div_one]; ring
    rw [this]; exact germ_refl _
  | succ m =>
    have hm := succ_unique hx hy hxy (fun w hw h => hgap w hw h)
    have hyx : y - x = 1 / 2 ^ (hmax x + 1) := by rw [hm]; ring
    have hyx2 : y - x ≤ 1 / 2 := by
      rw [hyx, pow_succ]
      have : (1 : ℚ) ≤ 2 ^ (hmax x) := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hyx0 : 0 < y - x := by linarith
    have h1 : (0 : ℚ) < 1 / 2 ^ m := by positivity
    have h2 : (1 : ℚ) / 2 ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hc : IsFusible (x + (2 - 1 / 2 ^ m) * (y - x)) := by
      have := (run_pt hx (m + 1)).1
      convert this using 1
      rw [hyx, pow_succ (2 : ℚ) m]; ring
    have p1 : 0 < 1 / 2 ^ m * (y - x) := mul_pos h1 hyx0
    have p2 : 1 / 2 ^ m * (y - x) ≤ y - x := mul_le_of_le_one_left hyx0.le h2
    have hsc : |(x + 1) - (x + (2 - 1 / 2 ^ m) * (y - x))| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    refine ⟨1 / 2, by norm_num, ?_⟩
    have := germ_back hc hsc
    rwa [show (x + (2 - 1 / 2 ^ m) * (y - x) + (x + 1) + 1) / 2 = t by
      rw [he, edge_succ]; ring] at this

/-- Parent transport (interior parent): `F' ↦ T (F' ~ g) = r - (F - F')`. -/
theorem germ_parent {P F g v w : ℚ} {n : ℕ} (ih : IH P) (hg : IsFusible g) (hFg : |F - g| < 1)
    (hP : P = (F + g + 1) / 2) (hiv : InIv v w P n) (hint : edge v w n < P) :
    Germ F (partner v w P n) 1 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hiv
  have hup := (Set.mem_Ico.mp a5).2
  have h := abs_lt.mp hFg
  refine ⟨min (1 + (F - g)) (2 * (P - edge v w n)), lt_min (by linarith) (by linarith),
    fun x hx h1 h2 => ?_⟩
  have m1 : min (1 + (F - g)) (2 * (P - edge v w n)) ≤ 1 + (F - g) := min_le_left _ _
  have m2 : min (1 + (F - g)) (2 * (P - edge v w n)) ≤ 2 * (P - edge v w n) := min_le_right _ _
  have hxg : |x - g| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hP' := IsFusible.fuse x g hx hg hxg
  have hiv' : InIv v w ((x + g + 1) / 2) n := by
    have he : edge v w n = w + 1 - (w - v) / 2 ^ n := rfl
    refine ⟨a1, a2, a3, a4, Set.mem_Ico.mpr ⟨by linarith, by linarith⟩⟩
  have := (ih _ hP' (by linarith) v w n hiv').1
  rw [show partner v w P n - 1 * (F - x) = partner v w ((x + g + 1) / 2) n by
    rw [hP]; unfold partner; ring]
  exact this

/-! ### Walk facts -/

theorem orbit_succ' (i : ℕ) (v : ℚ) : orbit (i + 1) v = T (orbit i v) := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih => exact ih (T v)

theorem walk_le {v : ℚ} {d : ℕ} (hw : ∀ i < d, 1 ≤ orbit i v) : ∀ i ≤ d, orbit i v ≤ v := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    rw [orbit_succ']
    have := T_lt (hw i (by omega))
    linarith [ih (by omega)]

theorem walk_fus {P v : ℚ} {d : ℕ} (ih : IH P) (hv : IsFusible v) (hvP : v < P)
    (hw : ∀ i < d, 1 ≤ orbit i v) : ∀ i ≤ d, IsFusible (orbit i v) := by
  intro i
  induction i with
  | zero => intro _; exact hv
  | succ i rec =>
    intro hi
    have h1 := hw i (by omega)
    have hf := rec (by omega)
    have hlt : orbit i v < P := lt_of_le_of_lt (walk_le hw i (by omega)) hvP
    rw [orbit_succ']
    exact (ih _ hf hlt _ _ _ (strip_spec h1)).1

theorem T_gt_two {t : ℚ} (ht : 3 ≤ t) : 2 < T t := by
  have h1 : (1 : ℚ) ≤ t := by linarith
  have hb := base_spec h1
  have h2 : 2 ≤ base t := hb.2.2 2 fus_two (by linarith)
  have hw := (descent_value (strip_spec h1)).2.2.2.1
  have hg := two_gapOf (base t)
  have : (1 : ℚ) / 2 ^ hmax (base t) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have := hw.1
  change 2 < partner (base t) (base t + gapOf (base t)) t (idx t)
  linarith

theorem cell_facts {q B : ℚ} (h : IsCell q B) (hq : 3 ≤ q) : IsFusible B ∧ 2 ≤ B ∧ B + 1 ≤ q := by
  obtain ⟨y, n, ⟨hB, hy, hBy, hgap, hm⟩, he⟩ := h
  have hlo := (Set.mem_Ico.mp hm).1
  have hup := (Set.mem_Ico.mp hm).2
  have d1 : (y - B) / 2 ^ n ≤ y - B := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have d2 : 0 < (y - B) / 2 ^ (n + 1) := div_pos (by linarith) (by positivity)
  refine ⟨hB, ?_, by linarith⟩
  by_contra hlt
  push Not at hlt
  exact hgap 2 fus_two (Set.mem_Ioo.mpr ⟨hlt, by linarith⟩)

/-- Forward chart along the reference walk while it is interior. -/
theorem germ_walk_fwd {P r : ℚ} (ih : IH P) (hrP : r ≤ P) :
    ∀ d : ℕ, (∀ i < d, 1 ≤ orbit i r ∧ ∀ Y, ¬ IsCell (orbit i r) Y) → Germ r (orbit d r) (2 ^ d) := by
  intro d
  induction d with
  | zero => intro _; rw [pow_zero]; exact germ_refl r
  | succ d rec =>
    intro hw
    have g1 := rec (fun i hi => hw i (by omega))
    obtain ⟨h1, hnc⟩ := hw d (by omega)
    have hiv := strip_spec h1
    have hle : orbit d r ≤ P :=
      (walk_le (d := d) (fun i hi => (hw i (by omega)).1) d le_rfl).trans hrP
    have hint : edge (base (orbit d r)) (base (orbit d r) + gapOf (base (orbit d r))) (idx (orbit d r))
        < orbit d r := by
      refine lt_of_le_of_ne (show _ ≤ _ from hiv.2.2.2.2.1) ?_
      intro heq
      exact hnc _ ⟨_, _, hiv, heq.symm⟩
    have g2 := germ_fwd ih hle hiv hint
    have := germ_comp (by positivity) g1 g2
    rw [orbit_succ', pow_succ, mul_comm]
    exact this

/-- Backward chart along the operand walk. -/
theorem germ_walk_back {F : ℚ} :
    ∀ f : ℕ, (∀ i < f, 1 ≤ orbit i F) → Germ (orbit f F) F (1 / 2 ^ f) := by
  intro f
  induction f with
  | zero => intro _; rw [pow_zero, div_one]; exact germ_refl F
  | succ f rec =>
    intro hw
    have g1 := rec (fun i hi => hw i (by omega))
    have g2 := germ_back_T (hw f (by omega))
    rw [← orbit_succ'] at g2
    have := germ_comp (by norm_num) g2 g1
    rw [show (1 : ℚ) / 2 ^ (f + 1) = 1 / 2 ^ f * (1 / 2) by rw [pow_succ]; ring]
    exact this

/-! ### The theorem -/

/-- Operand chart: from `y + 1` back to `F`. -/
theorem operand_chart {F y : ℚ} {f : ℕ} (hop : ∀ i < f, 3 ≤ orbit i F) (hcell : IsCell (orbit f F) y) :
    ∃ mu > 0, Germ (y + 1) F mu := by
  obtain ⟨y', m, hiv, he⟩ := hcell
  obtain ⟨mu, hmu, hc⟩ := germ_cell_back hiv he
  have hb := germ_walk_back f (fun i hi => by linarith [hop i hi])
  exact ⟨_, mul_pos (by positivity) hmu, germ_comp hmu hc hb⟩

/-- **Left-germ barrier, interior parent.** -/
theorem first_base_interior {P F g v w y : ℚ} {n f : ℕ}
    (ih : IH P) (hF : IsFusible F) (hg : IsFusible g) (hFg : |F - g| < 1)
    (hP : P = (F + g + 1) / 2) (hg3 : g < 3) (hF3 : 3 ≤ F)
    (hiv : InIv v w P n) (hint : edge v w n < P)
    (hop : ∀ i < f, 3 ≤ orbit i F) (hcell : IsCell (orbit f F) y) (hc3 : 3 ≤ orbit f F) :
    ∃ d Y, (∀ i < d, 3 ≤ orbit i (partner v w P n) ∧ ∀ Y', ¬ IsCell (orbit i (partner v w P n)) Y') ∧
      3 ≤ orbit d (partner v w P n) ∧ IsCell (orbit d (partner v w P n)) Y ∧ y ≤ Y := by
  classical
  have hFg' := abs_lt.mp hFg
  have hP3 : 3 ≤ P := by rw [hP]; linarith
  have hPf : IsFusible P := by rw [hP]; exact IsFusible.fuse F g hF hg hFg
  have hr : IsFusible (partner v w P n) := membership hPf hiv ih
  have hTP : T P = partner v w P n := T_eq hiv
  have hrP : partner v w P n < P := by rw [← hTP]; exact T_lt (by linarith)
  -- operand side: y fusible, 2 ≤ y, y < 3, chart y+1 → F
  obtain ⟨hyF, hy2, hy1⟩ := cell_facts hcell hc3
  have hfF : orbit f F ≤ F := walk_le (fun i hi => by linarith [hop i hi]) f le_rfl
  have hy3 : y < 3 := by linarith
  obtain ⟨mu, hmu, hA⟩ := operand_chart hop hcell
  have hAr : Germ (y + 1) (partner v w P n) (1 * mu) := germ_comp hmu hA (germ_parent ih hg hFg hP hiv hint)
  -- reference walk: first stop at a cell or below 3
  set r := partner v w P n with hrdef
  obtain ⟨k, hk⟩ := (smaller_orbit ih r hr hrP).1
  have hex : ∃ i, orbit i r < 3 ∨ ∃ Y, IsCell (orbit i r) Y := ⟨k, Or.inl (by linarith)⟩
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  have hwalk : ∀ i < Nat.find hex, 3 ≤ orbit i r ∧ ∀ Y', ¬ IsCell (orbit i r) Y' := by
    intro i hi
    have := hmin i hi
    push Not at this
    exact ⟨this.1, fun Y' hY' => this.2 Y' hY'⟩
  have hw1 : ∀ i < Nat.find hex, 1 ≤ orbit i r := fun i hi => by linarith [(hwalk i hi).1]
  have hfwd := germ_walk_fwd ih hrP.le (Nat.find hex) (fun i hi => ⟨hw1 i hi, (hwalk i hi).2⟩)
  have hdr : orbit (Nat.find hex) r ≤ r := walk_le hw1 _ le_rfl
  have hbF : IsFusible (orbit (Nat.find hex) r) := walk_fus ih hr hrP hw1 _ le_rfl
  have hmu1 : 0 < 1 * mu := by linarith
  have h2d : (0 : ℚ) < 2 ^ Nat.find hex := by positivity
  by_cases hd3 : orbit (Nat.find hex) r < 3
  · exfalso
    have hb2 : 2 < orbit (Nat.find hex) r := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]; show 2 < r; rw [← hTP]; exact T_gt_two hP3
      · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
        rw [hj, orbit_succ']
        exact T_gt_two (hwalk j (by omega)).1
    exact germ_absurd hyF hbF (mul_pos h2d hmu1) (by linarith) (by linarith)
      (germ_comp hmu1 hAr hfwd)
  · have hs := Nat.find_spec hex
    have hcellr : ∃ Y, IsCell (orbit (Nat.find hex) r) Y := by
      rcases hs with h | h
      · exact absurd h hd3
      · exact h
    obtain ⟨Y, hY⟩ := hcellr
    push Not at hd3
    refine ⟨Nat.find hex, Y, hwalk, hd3, hY, ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨hYF, hY2, -⟩ := cell_facts hY hd3
    obtain ⟨y'', m, hivY, heY⟩ := hY
    obtain ⟨lam, hlam, hC⟩ := germ_cell_fwd ih (hdr.trans hrP.le) hivY heY
    exact germ_absurd hyF (add_one hYF) (mul_pos hlam (mul_pos h2d hmu1)) (by linarith) (by linarith)
      (germ_comp (mul_pos h2d hmu1) (germ_comp hmu1 hAr hfwd) hC)

/-- **Left-germ barrier, strip bottom** (`P = edge v w n`), using the HIGH field `Z(v) ≤ g`
(`Z v = v + 2 m(v) = v + 2 (w - v)`). Here `r` is itself a cell. -/
theorem first_base_bottom {P F g v w y : ℚ} {n f : ℕ}
    (ih : IH P) (hF : IsFusible F) (hg : IsFusible g) (hFg : |F - g| < 1)
    (hP : P = (F + g + 1) / 2) (hg3 : g < 3) (hF3 : 3 ≤ F)
    (hiv : InIv v w P n) (hbot : P = edge v w n) (hhigh : v + 2 * (w - v) ≤ g)
    (hop : ∀ i < f, 3 ≤ orbit i F) (hcell : IsCell (orbit f F) y) (hc3 : 3 ≤ orbit f F) :
    ∃ Y, 3 ≤ partner v w P n ∧ IsCell (partner v w P n) Y ∧ y ≤ Y := by
  classical
  obtain ⟨c, d, hcd, hdd, hc, hwin, hd0, hdm, hm2, hv0, hc', e1, hq1, hq2⟩ := iv_facts hiv
  obtain ⟨hv, hw, hvw, hgapv, -⟩ := hiv
  have hFg' := abs_lt.mp hFg
  have hPe : P = w + 1 - d := by rw [hdd]; exact hbot
  have hP3 : 3 ≤ P := by rw [hP]; linarith
  have hpc : partner v w P n = 2 * P - 1 - c := by rw [hcd]; unfold partner; ring
  have hr : partner v w P n = v + 1 - d := by rw [hpc, hPe, hc']; ring
  have hrF : F + d ≤ partner v w P n := by rw [hpc, hP, hc']; linarith
  obtain ⟨hyF, hy2, hy1⟩ := cell_facts hcell hc3
  have hfF : orbit f F ≤ F := walk_le (fun i hi => by linarith [hop i hi]) f le_rfl
  have hyv : y < v - d := by linarith
  have hm := succ_unique hv hw hvw (fun z hz h => hgapv z hz h)
  have hwv : w - v = 1 / 2 ^ (hmax v + 1) := by rw [hm]; ring
  rw [hr]
  refine Or.elim (em (IsSucc v)) (fun hs => ?_) (fun hs => ?_)
  · -- v = S V: r = [V, n+2]
    obtain ⟨V, hV, hvV⟩ := hs
    have hhv : hmax v = hmax V + 1 := by rw [hvV]; exact hmax_succ hV
    have hvV2 : v = V + 1 / 2 ^ (hmax V + 1) := by rw [hvV]; rfl
    have hvV' : v - V = 1 / 2 ^ (hmax V + 1) := by rw [hvV2]; ring
    have hdV : d = (v - V) / 2 ^ (n + 1) := by
      rw [hdd, hwv, hvV', hhv]; ring
    have hVp : (0 : ℚ) < 1 / 2 ^ (hmax V + 1) := by positivity
    have hVv : V < v := by linarith
    have hgapV : ∀ z, IsFusible z → z ∉ Set.Ioo V v := by
      intro z hz hzm
      have hz2 := Set.mem_Ioo.mp hzm
      exact (succ_eq hV).2 z hz ⟨hz2.1, by linarith [hz2.2]⟩
    have hq0 : 0 < (v - V) / 2 ^ (n + 1) := div_pos (by linarith) (by positivity)
    have e2 : (v - V) / 2 ^ (n + 1 + 1) = (v - V) / 2 ^ (n + 1) / 2 := by
      rw [pow_succ (2 : ℚ) (n + 1), div_div]
    refine ⟨V, by linarith, ⟨v, n + 1, ⟨hV, hv, hVv, hgapV, Set.mem_Ico.mpr ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
    · rw [hdV]
    · rw [e2, hdV]; linarith
    · show v + 1 - d = v + 1 - (v - V) / 2 ^ (n + 1)
      rw [hdV]
    · by_contra hlt
      push Not at hlt
      exact hgapV y hyF (Set.mem_Ioo.mpr ⟨hlt, by linarith⟩)
  · -- v a limit: r = [v - d, 1]
    have hvpos : 0 < v := by linarith
    have hgrid : Grid v (hmax v + 1 + n) := by
      obtain ⟨p, hp⟩ := (fusH_hmax hv).dyadic_self
      exact gUp ⟨p, hp⟩ (by omega)
    have hB := limit_sub_grid hv hvpos hs hgrid
    have hdB : d = 1 / 2 ^ (hmax v + 1 + n) := by
      rw [hdd, hwv]; ring
    rw [← hdB] at hB
    have hS := succ_eq hB
    have hgp : 0 < gapOf (v - d) := gapOf_pos _
    refine ⟨v - d, by linarith, ⟨v - d + gapOf (v - d), 0, ⟨hB, ?_, by linarith, ?_,
      Set.mem_Ico.mpr ⟨?_, ?_⟩⟩, ?_⟩, by linarith⟩
    · exact hS.1
    · intro z hz hzm; exact hS.2 z hz hzm
    · simp only [pow_zero, div_one]; linarith
    · simp only [zero_add, pow_one]; linarith
    · show v + 1 - d = v - d + gapOf (v - d) + 1 - (v - d + gapOf (v - d) - (v - d)) / 2 ^ 0
      rw [pow_zero, div_one]; ring

/-- **Left-germ barrier, every Case-D parent.** On a legal split
`P = F ~ g` with `g < 3 ≤ F`, `P` in strip `n` of base `v` with the HIGH field `Z(v) ≤ g`, and smaller
Good: if the operand's walk (staying `≥ 3`) reaches a cell `≥ 3` with base `y`, then the reference
`r = T P`, stopped at its first cell or first point below `3`, stops at a cell `≥ 3` with base `Y ≥ y`.
So no reference drop below 3 before a cell (R1) and no first base below `y` (R2-low). -/
theorem first_base {P F g v w y : ℚ} {n f : ℕ}
    (ih : IH P) (hF : IsFusible F) (hg : IsFusible g) (hFg : |F - g| < 1)
    (hP : P = (F + g + 1) / 2) (hg3 : g < 3) (hF3 : 3 ≤ F)
    (hiv : InIv v w P n) (hhigh : v + 2 * (w - v) ≤ g)
    (hop : ∀ i < f, 3 ≤ orbit i F) (hcell : IsCell (orbit f F) y) (hc3 : 3 ≤ orbit f F) :
    ∃ d Y, (∀ i < d, 3 ≤ orbit i (partner v w P n) ∧ ∀ Y', ¬ IsCell (orbit i (partner v w P n)) Y') ∧
      3 ≤ orbit d (partner v w P n) ∧ IsCell (orbit d (partner v w P n)) Y ∧ y ≤ Y := by
  rcases lt_or_eq_of_le (show edge v w n ≤ P from hiv.2.2.2.2.1) with hint | hbot
  · exact first_base_interior ih hF hg hFg hP hg3 hF3 hiv hint hop hcell hc3
  · obtain ⟨Y, h3, hY, hyY⟩ :=
      first_base_bottom ih hF hg hFg hP hg3 hF3 hiv hbot.symm hhigh hop hcell hc3
    exact ⟨0, Y, fun i hi => absurd hi (Nat.not_lt_zero i), h3, hY, hyY⟩

end
end FusibleNumber.TheoremC.LeftGerm

#print axioms FusibleNumber.TheoremC.LeftGerm.no_descent
#print axioms FusibleNumber.TheoremC.LeftGerm.germ_absurd
#print axioms FusibleNumber.TheoremC.LeftGerm.first_base_interior
#print axioms FusibleNumber.TheoremC.LeftGerm.first_base_bottom
#print axioms FusibleNumber.TheoremC.LeftGerm.first_base
