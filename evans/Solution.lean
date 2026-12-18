module
public import Evans

@[expose] public section
noncomputable section
namespace Evans
open Finset

def clip (K t : ℝ) := max 1 (min t K)
def curve (K : ℝ) : Path := fun t =>
  ((1+K)*t, K * (clip K t)^2 + K*(1+K)*(t - clip K t))

lemma proper {K : ℝ} (hk : 1 < K) : SimpleProper (curve K) := by
  have hp : 0 < K := by linarith
  refine ⟨?_, ?_, fun B => ⟨B, fun t ht => Or.inl ?_⟩⟩
  · unfold curve clip
    fun_prop
  · intro s t h
    exact mul_left_cancel₀ (by positivity : (1:ℝ)+K ≠ 0) (congrArg Prod.fst h)
  · change B < |(1+K)*t|
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1+K)]
    nlinarith [abs_nonneg t]

lemma residual (K a t : ℝ) :
    height (curve K t) a = (a - clip K t)*(a-K*clip K t) +
      (K-a)*(1+K)*(t-clip K t) := by
  unfold height curve
  dsimp
  ring

lemma middle {K t : ℝ} (l : 1 ≤ t) (h : t ≤ K) (a : ℝ) :
    height (curve K t) a = (a-t)*(a-K*t) := by
  rw [residual]
  simp [clip, min_eq_left h, max_eq_right l]

lemma clipBounds {K : ℝ} (h : 1 < K) (t : ℝ) :
    1 ≤ clip K t ∧ clip K t ≤ K :=
  ⟨le_max_left .., max_le h.le (min_le_right ..)⟩

lemma signs {K u d : ℝ} (l : 1 < u) (h : u < K) (hd : 0 < d)
    (f g : ℝ → ℝ) (hg : ∀ t, 0 < g t)
    (hf : ∀ t, f t = (clip K t-u)*g t + d*(t-clip K t)) :
    (∀ t, u < t → 0 < f t) ∧ (∀ t, t < u → f t < 0) := by
  constructor
  · intro t ht
    rw [hf]
    have a : u < clip K t := lt_max_of_lt_right (lt_min ht h)
    have b : clip K t ≤ t := max_le (l.trans ht).le (min_le_left ..)
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr a) (hg t))
      (mul_nonneg hd.le (sub_nonneg.mpr b))
  · intro t ht
    rw [hf]
    have a : clip K t < u := max_lt l ((min_le_left t K).trans_lt ht)
    have b : t ≤ clip K t := le_max_of_le_right (le_min le_rfl (ht.trans h).le)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (sub_neg.mpr a) (hg t))
      (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr b))

lemma redCross {K a : ℝ} (l : 1 < a) (h : a < K) :
    height (curve K a) a = 0 ∧
    (∀ t, a < t → 0 < height (curve K t) a) ∧
    (∀ t, t < a → height (curve K t) a < 0) := by
  have hk := l.trans h
  refine ⟨by rw [middle l.le h.le]; ring, signs l h
    (mul_pos (sub_pos.mpr h) (by linarith : 0 < 1+K)) _
    (fun t => K*clip K t-a) ?_ ?_⟩
  · intro t
    nlinarith [(clipBounds hk t).1]
  · intro t
    rw [residual]
    ring

lemma blueCross {K u : ℝ} (l : 1 < u) (h : u < K) :
    height (curve K u) (K*u) = 0 ∧
    (∀ t, u < t → height (curve K t) (K*u) < 0) ∧
    (∀ t, t < u → 0 < height (curve K t) (K*u)) := by
  have hk := l.trans h
  have ha : K < K*u := by nlinarith
  have aux := signs l h (mul_pos (sub_pos.mpr ha) (by linarith : 0 < 1+K))
    (fun t => -height (curve K t) (K*u)) (fun t => K*(K*u-clip K t))
    (fun t => mul_pos (by linarith) (sub_pos.mpr ((clipBounds hk t).2.trans_lt ha)))
    (by intro t; rw [residual]; ring)
  exact ⟨by rw [middle l.le h.le]; ring,
    fun t ht => neg_pos.mp (aux.1 t ht), fun t ht => neg_neg_iff_pos.mp (aux.2 t ht)⟩

lemma interval {q : Plane} {a b c : ℝ} (ab : a < b) (bc : b < c)
    (ha : height q a ≤ 0) (hc : height q c ≤ 0) : height q b < 0 := by
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr (ab.trans bc).le)
  have eq : (c-a)*height q b =
      (c-b)*height q a + (b-a)*height q c - (b-a)*(c-b)*(c-a) := by
    unfold height
    ring
  rw [eq]
  exact sub_neg.mpr (lt_of_le_of_lt (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bc.le) ha)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab.le) hc))
    (mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)) (sub_pos.mpr (ab.trans bc))))


lemma increasing : StrictMono pow2 := pow_right_strictMono₀ (by norm_num)
lemma positive (i : ℕ) : 0 < pow2 i := by unfold pow2; positivity
lemma step (i : ℕ) : pow2 (i+1) = 2*pow2 i := by unfold pow2; rw [pow_succ, mul_comm]
def scale (n : ℕ) := 3 * pow2 n / 2

lemma leftBound {n : ℕ} {a : ℝ} (h : red n a) : a < scale n := by
  obtain ⟨i, _, hi, rfl⟩ := h
  unfold scale
  linarith [positive n, increasing.monotone hi]

lemma rightBound {n : ℕ} {a : ℝ} (h : blue n a) : scale n < a := by
  obtain ⟨i, hi, _, rfl⟩ := h
  unfold scale
  linarith [positive n, step n, increasing.monotone (show n+1 ≤ n+i by omega)]

lemma geometry (n : ℕ) : Geometry n := by
  have fac (u v a : ℝ) : chord u v a = (a-u)*(a-v) := by unfold chord; ring
  refine ⟨increasing, ?_, ⟨scale n, fun _ => leftBound, fun _ => rightBound⟩, ?_, ?_⟩
  · intro u v a _ hu hv
    rw [fac]
    exact mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
  · intro u v a hu hv ha
    rw [fac]
    exact mul_pos (sub_pos.mpr ((leftBound hu).trans (rightBound ha)))
      (sub_pos.mpr ((leftBound hv).trans (rightBound ha)))
  · intro u v a hu hv ha
    rw [fac]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ((leftBound ha).trans (rightBound hu)))
      (sub_neg.mpr ((leftBound ha).trans (rightBound hv)))

variable {m n : ℕ}
def rootR (i : Fin m) := pow2 (m-i.val)
def rootB (i : Fin m) := 2 * rootR i / 3
def sample (m k : ℕ) := 7 * pow2 (m-k) / 6

lemma order (i : Fin m) :
    sample m (i.val+1) < rootB i ∧ rootB i < rootR i ∧ rootR i < sample m i.val := by
  unfold sample rootB rootR
  have h : pow2 (m-i.val) = 2 * pow2 (m-(i.val+1)) := by
    rw [← step, show m-(i.val+1)+1 = m-i.val by omega]
  have := positive (m-(i.val+1))
  constructor
  · linarith
  constructor <;> linarith

lemma roots (hm : m ≤ n) (i : Fin m) :
    red n (rootR i) ∧ blue n (scale n * rootB i) ∧
    1 < rootB i ∧ rootR i < scale n := by
  have hi : 1 ≤ m-i.val := by omega
  have hr : red n (rootR i) := ⟨_, hi, by omega, rfl⟩
  refine ⟨hr, ⟨m-i.val, hi, by omega, ?_⟩, ?_, leftBound hr⟩
  · unfold scale rootB rootR pow2
    rw [pow_add]
    ring
  · unfold rootB rootR
    have h := increasing.monotone hi
    rw [show pow2 1 = 2 by norm_num [pow2]] at h
    linarith

lemma antitoneSample {i j : ℕ} (h : i ≤ j) : sample m j ≤ sample m i := by
  unfold sample
  linarith [increasing.monotone (Nat.sub_le_sub_left h m)]


lemma member {a : Fin m → ℝ} {q : Plane} {i : Fin m} :
    i ∈ below q a ↔ 0 < height q (a i) := by simp [below]

lemma median (hm : m ≤ n) (hn : 1 ≤ n) : Walk n m m (curve (scale n)) := by
  have hk : 1 < scale n := by
    have h := increasing.monotone hn
    norm_num [pow2] at h
    unfold scale pow2
    linarith
  have inj : Function.Injective (@rootR m) := by
    intro i j h
    have := increasing.injective h
    change m-i.val = m-j.val at this
    exact Fin.ext (by omega)
  refine ⟨proper hk, hm, rootR, fun i => scale n * rootB i, rootR, rootB, sample m,
    inj, ?_, ?_, ?_⟩
  · intro i j h
    have he := mul_left_cancel₀ (by linarith : scale n ≠ 0) h
    unfold rootB at he
    exact inj (by linarith)
  · intro i
    obtain ⟨hr, hb, hl, hh⟩ := roots hm i
    obtain ⟨lo, mid, hi⟩ := order i
    obtain ⟨er, sr⟩ := redCross (hl.trans mid) hh
    obtain ⟨eb, sb⟩ := blueCross hl (mid.trans hh)
    exact ⟨hr, hb, ⟨er, Or.inl sr⟩, ⟨eb, Or.inr sb⟩, mid.ne', lo.trans mid, hi,
      lo, mid.trans hi⟩
  · have level (k : ℕ) :
        (below (curve (scale n) (sample m k)) (@rootR m)).card +
        (below (curve (scale n) (sample m k)) (fun i : Fin m => scale n * rootB i)).card = m := by
      have eq : below (curve (scale n) (sample m k)) (fun i : Fin m => scale n * rootB i) =
          (below (curve (scale n) (sample m k)) (@rootR m))ᶜ := by
        ext i
        rw [mem_compl, member, member]
        obtain ⟨_, _, hl, hh⟩ := roots hm i
        obtain ⟨lo, mid, hi⟩ := order i
        obtain ⟨_, ra, rb⟩ := redCross (hl.trans mid) hh
        obtain ⟨_, ba, bb⟩ := blueCross hl (mid.trans hh)
        rcases le_or_gt k i.val with h | h
        · have ht := hi.trans_le (antitoneSample h)
          exact iff_of_false (ba _ (mid.trans ht)).not_gt (not_not.mpr (ra _ ht))
        · have ht := (antitoneSample (m := m) (show i.val+1 ≤ k by omega)).trans_lt lo
          exact iff_of_true (bb _ ht) (rb _ (ht.trans mid)).not_gt
      rw [eq, card_add_card_compl, Fintype.card_fin]
    exact ⟨level 0, fun k _ => (level k).le.trans (level (k+1)).ge⟩

/-- A change of side between the end samples, for every selected event. -/
lemma flip {p : Path} {a u s t : ℝ} (c : Cross p a u) (hs : u < s) (ht : t < u) :
    0 < height (p t) a ↔ ¬ 0 < height (p s) a := by
  rcases c.2 with h | h
  · exact iff_of_false (h.2 t ht).not_gt (not_not.mpr (h.1 s hs))
  · exact iff_of_true (h.2 t ht) (h.1 s hs).not_gt

lemma same {p : Path} {a u s t : ℝ} (c : Cross p a u) (hs : u < s) (ht : u < t) :
    0 < height (p t) a ↔ 0 < height (p s) a := by
  rcases c.2 with h | h
  · exact iff_of_true (h.1 t ht) (h.1 s hs)
  · exact iff_of_false (h.1 t ht).not_gt (h.1 s hs).not_gt

/-- With both endpoint signs available, below and missing cannot alternate
even once along three increasing slopes. -/
lemma forbidden {q w : Plane} {a b c : ℝ}
    (sep : a < c ∧ b < c ∨ c < a ∧ c < b)
    (a₀ : 0 < height q a) (b₀ : ¬ 0 < height q b) (c₀ : ¬ 0 < height q c)
    (a₁ : ¬ 0 < height w a) (b₁ : 0 < height w b) (c₁ : ¬ 0 < height w c) : False := by
  rcases lt_trichotomy a b with h | h | h
  · rcases sep with s | s
    · exact (interval h s.2 (le_of_not_gt a₁) (le_of_not_gt c₁)).not_gt b₁
    · exact (interval s.1 h (le_of_not_gt c₀) (le_of_not_gt b₀)).not_gt a₀
  · exact b₀ (h ▸ a₀)
  · rcases sep with s | s
    · exact (interval h s.1 (le_of_not_gt b₀) (le_of_not_gt c₀)).not_gt a₀
    · exact (interval s.2 h (le_of_not_gt c₁) (le_of_not_gt a₁)).not_gt b₁

lemma missing {s : Finset (Fin m)} (h : s.card < m) : ∃ i, i ∉ s := by
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin m)).card by simpa using h)
  exact ⟨i, hi⟩

lemma monochrome {q w : Plane} {r b : Fin m → ℝ}
    (sep : ∀ i j, r i < b j)
    (fr : ∀ i, i ∈ below w r ↔ i ∉ below q r)
    (fb : ∀ i, i ∈ below w b ↔ i ∉ below q b)
    (hr : (below q r).card < m) (hb : (below q b).card < m) :
    (below q r).card = 0 ∨ (below q b).card = 0 := by
  by_contra! h
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
  obtain ⟨k, hk⟩ := missing hr
  obtain ⟨l, hl⟩ := missing hb
  simp only [member] at *
  rcases lt_trichotomy (r i) (r k) with e | e | e
  · exact (interval e (sep k j) (le_of_not_gt (mt (fr i).mp (not_not.mpr hi)))
      (le_of_not_gt (mt (fb j).mp (not_not.mpr hj)))).not_gt ((fr k).mpr hk)
  · exact hk (e ▸ hi)
  · exact (interval e (sep i l) (le_of_not_gt hk) (le_of_not_gt hl)).not_gt hi

/-- Immediately before the final pair, all but one event of each colour
have happened. Both a removal and an insertion must have happened in
the colour with two initially below, if m ≥ 4. -/
lemma prefixBound {q w : Plane} {r b : Fin m → ℝ} (last : Fin m) (hm : 4 ≤ m)
    (sep : ∀ i j k, r i < b k ∧ r j < b k ∨ b k < r i ∧ b k < r j)
    (hr : (below q r).card = 2) (hb : (below q b).card = 0)
    (flipR : ∀ i, i ≠ last → (i ∈ below w r ↔ i ∉ below q r))
    (keep : last ∈ below w b ↔ last ∈ below q b) : False := by
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({last} : Finset (Fin m)).card < (below q r).card by simp [hr])
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show (below q r).card < (univ.erase last).card by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hr]; omega)
  have hx : last ∉ below q b := by simp [card_eq_zero.mp hb]
  have hy := mt keep.mp hx
  have hw := (flipR j (mem_erase.mp hj).1).mpr hj'
  have hz := mt (flipR i (by simpa using hi')).mp (not_not.mpr hi)
  simp only [member] at hi hj' hx hy hw hz
  exact forbidden (sep i j last) hi hj' hx hz hw hy

lemma upper {p : Path} (h : Walk n 2 m p) : m ≤ 3 := by
  by_contra! big
  obtain ⟨_, _, r, b, u, v, t, _, _, events, hlev⟩ := h
  have count : (below (p (t 0)) r).card + (below (p (t 0)) b).card = 2 := hlev.1
  have dec (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : t j ≤ t i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      obtain ⟨_, _, _, _, _, l, h, _⟩ := events ⟨j, by omega⟩
      exact (l.trans h).le.trans (ih (by omega))
  let z : Fin m := ⟨m-1, by omega⟩
  have sep (i j : Fin m) := (leftBound (events i).1).trans (rightBound (events j).2.1)
  have flips (i : Fin m) (k : ℕ) (lo : i.val < k) (hi : k ≤ m) :
      (i ∈ below (p (t k)) r ↔ i ∉ below (p (t 0)) r) ∧
      (i ∈ below (p (t k)) b ↔ i ∉ below (p (t 0)) b) := by
    obtain ⟨_, _, cr, cb, _, l, h, l', h'⟩ := events i
    have a := dec 0 i.val (by omega) (by omega)
    have d := dec (i.val+1) k lo hi
    simp only [member]
    exact ⟨flip cr (h.trans_le a) (d.trans_lt l), flip cb (h'.trans_le a) (d.trans_lt l')⟩
  have early (i : Fin m) (hi : i ≠ z) := flips i z.val
    (by have : i.val ≠ z.val := fun e => hi (Fin.ext e); dsimp [z] at *; omega) z.isLt.le
  have mono := monochrome sep (fun i => (flips i m i.isLt le_rfl).1)
    (fun i => (flips i m i.isLt le_rfl).2) (by omega) (by omega)
  obtain ⟨_, _, cr, cb, _, _, a, _, d⟩ := events z
  have e := dec 0 z.val (by omega) z.isLt.le
  rcases mono with hr | hb
  · refine prefixBound (r := b) (b := r) z big (fun i j k => Or.inr ⟨sep k i, sep k j⟩)
      (by omega) hr (fun i hi => (early i hi).2) ?_
    simp only [member]
    exact same cr (a.trans_le e) a
  · refine prefixBound (r := r) (b := b) z big (fun i j k => Or.inl ⟨sep i k, sep j k⟩)
      (by omega) hb (fun i hi => (early i hi).1) ?_
    simp only [member]
    exact same cb (d.trans_le e) d

lemma gap {C : ℕ} (hC : 1 ≤ C) (hn : 3*C < n)
    (allowed : Path → Prop) (ok : allowed (curve (scale n))) : Gap C n allowed := by
  refine ⟨⟨⟨n, _, ok, median le_rfl (by omega), rfl⟩,
    fun m _ _ h => Nat.mul_le_mul_left 2 h.2.1⟩, ?_⟩
  by_cases h : ∃ p, allowed p ∧ Walk n 2 3 p
  · obtain ⟨p, hp, hw⟩ := h
    exact ⟨6, ⟨⟨3, p, hp, hw, rfl⟩, fun _ _ _ w => by have := upper w; omega⟩,
      by omega, le_rfl, by omega⟩
  · refine ⟨4, ⟨⟨2, _, ok, median (by omega) (by omega), rfl⟩, ?_⟩,
      by omega, by omega, by omega⟩
    intro m p hp w
    have ne : m ≠ 3 := by
      rintro rfl
      exact h ⟨p, hp, w⟩
    have := upper w
    omega

theorem fixed (C n : ℕ) (hC : 1 ≤ C) (hn : 3*C < n) :
    Geometry n ∧ ∃ p, Walk n n n p ∧ Gap C n (fun q => q = p) := by
  exact ⟨geometry n, _, median le_rfl (by omega), gap hC hn _ rfl⟩

theorem reoptimized (C n : ℕ) (hC : 1 ≤ C) (hn : 3*C < n) :
    Geometry n ∧ Gap C n (fun _ => True) := by
  exact ⟨geometry n, gap hC hn _ trivial⟩

end Evans
