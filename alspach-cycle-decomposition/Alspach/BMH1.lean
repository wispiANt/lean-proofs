module

public import Alspach.BMH2

@[expose] public section

/-!
# Bryant-Maenhaut 2004, the one-Hamilton-cycle base case (`h = 1`)

`BMThm.OneHamBase`: `3a + n = n ⌊(n-1)/2⌋` gives `a` triangles and one Hamilton cycle decomposing
`K_n` (odd `n`) / `K_n - F` (even `n`). The edge count forces `n ≡ 3 (mod 6)` or `n ≡ 0, 4 (mod 6)`.

All constructions are cyclic on `ℤ_n`: a partition of a difference set into difference triples
`{a, b, c}` with `a + b = c` **or `a + b + c = n`** (`tgoodw`, the wrapped case is `dtw_wrap`),
one Hamilton cycle, and BM Lemma 3.1 (`BM4.from_head`) on the differences above.

* `n = 6t + 3` (Colbourn-Rosa 1986, Lemma 0): Langford defect 2, order `t` (`BMSimp.lh2`) partitions
  `{2, ..., 3t+1}` (perfect), or `{2, ..., 3t, 3t+2}` with `3t + 2 ≡ -(3t+1)` (hooked); difference 1
  is the Hamilton cycle.
* `n = 6t + 4`, `t ≡ 0, 3 (mod 4)`: the same with a perfect defect-2 sequence; difference `n/2` is
  the leave `F`.
* `n = 6t + 4`, `t ≡ 1 (mod 4)`: `{1, 3t-1, 3t}` plus perfect defect 2, order `t - 1`, partition
  `{1, ..., 3t}`; Lemma 3.1 puts one Hamilton cycle and `F` on `{3t+1, 3t+2}` (the prism).
* `n = 6t`, `t ≡ 1, 2 (mod 4)`: BM Lemma 3.2 on `{1, 2}` (`n/3` triangles, one Hamilton cycle) plus
  perfect defect 3, order `t - 1`, on `{3, ..., 3t-1}` (bases `n = 6, 12, 30`).

Not covered: `n ≡ 0, 16, 18 (mod 24)`. For `n ≡ 0, 16 (mod 24)` no cyclic construction of this kind
exists (parity: every difference triple has even sum, and the Hamilton difference must be odd);
these are the named hypothesis `OneHamRest`.
-/

namespace Alspach
namespace BMH1

open Finset BMT BMF BMDT BM4

/-! ## Difference triples with wrap-around -/

/-- The difference of `{x, x + s}` in `ℤ_n`, folded into `[0, n/2]`. -/
def wsum (n s : ℕ) : ℕ := if 2 * s < n then s else n - s

/-- The differences of the triangle `(0, a, a + b)` in `ℤ_n`. -/
def tsetw (n : ℕ) (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2, wsum n (p.1 + p.2)}

def dsetw (n : ℕ) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | p :: T => tsetw n p ∪ dsetw n T

/-- A usable (possibly wrapped) triple for `ℤ_n`: three distinct differences in `[1, n/2)`. -/
def tgoodw (n : ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ 2 * p.1 < n ∧ 2 * p.2 < n ∧ p.1 + p.2 < n ∧
    2 * (p.1 + p.2) ≠ n ∧ wsum n (p.1 + p.2) ≠ p.1 ∧ wsum n (p.1 + p.2) ≠ p.2

/-- A partition of `D` into `x` (possibly wrapped) difference triples. -/
def DTPW (n x : ℕ) (D : Finset ℕ) : Prop :=
  ∃ T : List (ℕ × ℕ), T.length = x ∧ (∀ p ∈ T, tgoodw n p) ∧
    T.Pairwise (fun p q => Disjoint (tsetw n p) (tsetw n q)) ∧ dsetw n T = D

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000 in
/-- **Wrapped difference triple.** `a + b + c = n`: `⟨{a, b, c}⟩_n` decomposes into the `n`
triangles `(x, x + a, x + a + b)`. -/
theorem dtw_wrap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ha2 : 2 * a < n)
    (hb2 : 2 * b < n) (hlt : a + b < n) (hw : n < 2 * (a + b)) (hca : n - (a + b) ≠ a)
    (hcb : n - (a + b) ≠ b) :
    IsDecomp (circulant n {a, b, n - (a + b)}) (tris n (dtL n a b)) := by
  have hok : ∀ t ∈ dtL n a b, tok n t := by
    intro t ht
    simp only [dtL, List.mem_map, List.mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    dsimp only [tok, cg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  apply decomp_of_nodup (tris_cycles hok)
  · refine tris_sub (fun t ht => ?_)
    simp only [dtL, List.mem_map, List.mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    dsimp only
    refine ⟨edge_mod (s := a) (by simp) ha (by omega) (by omega),
      edge_mod (s := b) (by simp) hb (by omega) (by omega),
      edge_mod (s := n - (a + b)) (by simp) (by omega) (by omega) (by omega)⟩
  · refine tris_nodup hok (pw_range (fun x y hxy hy => ?_))
    dsimp only [tdisj, nd, cg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [tris_sum, card_circulant,
      Finset.card_eq_three.2 ⟨a, b, n - (a + b), hab, hca.symm, hcb.symm, rfl⟩]
    · simp only [dtL, List.length_map, List.length_range]; omega
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> omega

theorem tsetw_eq {p : ℕ × ℕ} (h : 2 * (p.1 + p.2) < n) : tsetw n p = tset p := by
  unfold tsetw tset wsum
  rw [if_pos h]

theorem dtw_decomp {p : ℕ × ℕ} (hp : tgoodw n p) :
    IsDecomp (circulant n (tsetw n p)) (tris n (dtL n p.1 p.2)) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  dsimp only at *
  by_cases hc : 2 * (a + b) < n
  · rw [tsetw_eq (p := (a, b)) hc]
    exact dt_decomp h1 h2 h3 hc
  · have hw : wsum n (a + b) = n - (a + b) := if_neg hc
    rw [hw] at h8 h9
    unfold tsetw
    dsimp only
    rw [hw]
    exact dtw_wrap h1 h2 h3 h4 h5 h6 (by omega) h8 h9

theorem mem_tsetw {p : ℕ × ℕ} {s : ℕ} (hs : s ∈ tsetw n p) :
    s = p.1 ∨ s = p.2 ∨ s = wsum n (p.1 + p.2) := by
  simpa [tsetw] using hs

theorem tsetw_bound {p : ℕ × ℕ} (hp : tgoodw n p) : ∀ s ∈ tsetw n p, 1 ≤ s ∧ 2 * s ≤ n := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, -, -⟩ := hp
  intro s hs
  rcases mem_tsetw hs with rfl | rfl | rfl
  · omega
  · omega
  · unfold wsum; split_ifs <;> omega

theorem mem_dsetw {T : List (ℕ × ℕ)} {s : ℕ} (hs : s ∈ dsetw n T) : ∃ p ∈ T, s ∈ tsetw n p := by
  induction T with
  | nil => simp [dsetw] at hs
  | cons p T ih =>
    simp only [dsetw, Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact ⟨p, List.mem_cons_self, hs⟩
    · obtain ⟨q, hq, hs⟩ := ih hs
      exact ⟨q, List.mem_cons_of_mem _ hq, hs⟩

theorem tsetw_sub {T : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ T) : tsetw n q ⊆ dsetw n T := by
  induction T with
  | nil => simp at hq
  | cons p T ih =>
    intro s hs
    simp only [dsetw, Finset.mem_union]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl hs
    · exact Or.inr (ih hq hs)

theorem dsetw_bound {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, tgoodw n p) :
    ∀ s ∈ dsetw n T, 1 ≤ s ∧ 2 * s ≤ n := by
  intro s hs
  obtain ⟨p, hp, hs⟩ := mem_dsetw hs
  exact tsetw_bound (hT p hp) s hs

/-- Wrapped triples with pairwise disjoint difference sets decompose the circulant on their union. -/
theorem dtsw_decomp {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, tgoodw n p)
    (hd : T.Pairwise (fun p q => Disjoint (tsetw n p) (tsetw n q))) :
    IsDecomp (circulant n (dsetw n T)) (tris n (dtsL n T)) := by
  induction T with
  | nil => simpa [dsetw, dtsL, tris] using (isDecomp_nil : IsDecomp (∅ : Finset (Sym2 (ZMod n))) [])
  | cons p T ih =>
    rw [List.pairwise_cons] at hd
    have hp := hT p List.mem_cons_self
    have hT' : ∀ q ∈ T, tgoodw n q := fun q hq => hT q (List.mem_cons_of_mem _ hq)
    simp only [dsetw, dtsL]
    rw [tris_append, circulant_union]
    refine (dtw_decomp hp).append (ih hT' hd.2)
      (disjoint_circulant ?_ (tsetw_bound hp) (dsetw_bound hT'))
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨q, hq, hs'⟩ := mem_dsetw hs'
    exact Finset.disjoint_left.1 (hd.1 q hq) hs hs'

/-! ## Building partitions -/

theorem dtpw_congr {x : ℕ} {D D' : Finset ℕ} (h : DTPW n x D) (e : D = D') : DTPW n x D' :=
  e ▸ h

theorem dtpw_nil : DTPW n 0 ∅ := ⟨[], rfl, by simp, List.Pairwise.nil, rfl⟩

theorem dtpw_cons {x : ℕ} {D : Finset ℕ} {p : ℕ × ℕ} (hP : DTPW n x D) (hp : tgoodw n p)
    (hd : Disjoint (tsetw n p) D) : DTPW n (x + 1) (tsetw n p ∪ D) := by
  obtain ⟨T, hl, hT, hdj, rfl⟩ := hP
  refine ⟨p :: T, by simp [hl], ?_,
    List.pairwise_cons.2 ⟨fun q hq => hd.mono_right (tsetw_sub hq), hdj⟩, rfl⟩
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hp
  · exact hT q hq

theorem tgoodw_nowrap {a b : ℕ} (h1 : 1 ≤ a) (h2 : 1 ≤ b) (h3 : a ≠ b) (h4 : 2 * (a + b) < n) :
    tgoodw n (a, b) := by
  have e : wsum n (a + b) = a + b := if_pos h4
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> (try rw [e]) <;> omega

theorem dsetw_eq {T : List (ℕ × ℕ)} (h : ∀ p ∈ T, 2 * (p.1 + p.2) < n) : dsetw n T = dset T := by
  induction T with
  | nil => rfl
  | cons p T ih =>
    simp only [dsetw, dset]
    rw [tsetw_eq (h p List.mem_cons_self), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- An unwrapped triple partition (BM's `DTP`) with all sums below `n/2`. -/
theorem dtpw_of_dtp {x top : ℕ} {D : Finset ℕ} (hP : DTP x top D) (htop : 2 * top < n) :
    DTPW n x D := by
  obtain ⟨T, hl, hT, hd, hD⟩ := hP
  have hlt : ∀ p ∈ T, 2 * (p.1 + p.2) < n := fun p hp => by have := hT p hp; omega
  refine ⟨T, hl, fun p hp => ?_, ?_, by rw [dsetw_eq hlt, hD]⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hT p hp
    have e : wsum n (p.1 + p.2) = p.1 + p.2 := if_pos (by omega)
    exact ⟨a1, a2, a3, by omega, by omega, by omega, by omega, by rw [e]; omega,
      by rw [e]; omega⟩
  · refine hd.imp_of_mem (fun {p q} hp hq h => ?_)
    rw [tsetw_eq (hlt p hp), tsetw_eq (hlt q hq)]
    exact Finset.disjoint_left.2 h

/-! ## Hooked sequences: the top sum `top` wraps to `e = top - 1` when `n = 2 top - 1` -/

theorem hook_mem {top e s : ℕ} {p : ℕ × ℕ} (hn : n + 1 = 2 * top) (he : e + 1 = top)
    (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (hs : p.1 + p.2 ≤ top) :
    s ∈ tsetw n p ↔ (s ∈ tset p ∧ s ≠ top) ∨ (s = e ∧ top ∈ tset p) := by
  obtain ⟨a, b⟩ := p
  dsimp only at h1 h2 hs
  simp only [tsetw, tset, wsum, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h <;> omega

theorem hook_dset {top e s : ℕ} {T : List (ℕ × ℕ)} (hn : n + 1 = 2 * top) (he : e + 1 = top)
    (hT : ∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ top) :
    s ∈ dsetw n T ↔ (s ∈ dset T ∧ s ≠ top) ∨ (s = e ∧ top ∈ dset T) := by
  induction T with
  | nil => simp [dsetw, dset]
  | cons p T ih =>
    have hp := hT p List.mem_cons_self
    have ih' := ih (fun q hq => hT q (List.mem_cons_of_mem _ hq))
    simp only [dsetw, dset, Finset.mem_union]
    rw [hook_mem hn he hp.1 hp.2.1 hp.2.2, ih']
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩
    · rintro (⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩)
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- A hooked partition of `{d, ..., top} \ {e}` (`e = top - 1`) is a wrapped partition of
`{d, ..., e}` in `ℤ_n`, `n = 2 top - 1` (Colbourn-Rosa: `3t + 2 ≡ -(3t + 1) (mod 6t + 3)`). -/
theorem dtpw_hook {x top e d : ℕ} (hP : DTP x top (Finset.Icc d top \ {e}))
    (hn : n + 1 = 2 * top) (he : e + 1 = top) (hd : d ≤ e) : DTPW n x (Finset.Icc d e) := by
  obtain ⟨T, hl, hT, hdj, hD⟩ := hP
  have hT' : ∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ top := fun p hp => by
    obtain ⟨a1, a2, -, a4⟩ := hT p hp
    exact ⟨a1, a2, a4⟩
  have hnot : e ∉ dset T := by rw [hD]; simp
  have hin : ∀ p ∈ T, ∀ s ∈ tset p, s ∈ dset T := fun p hp s hs => dset_of_mem hp hs
  refine ⟨T, hl, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hT p hp
    have n1 : p.1 ≠ e := fun h => hnot (h ▸ hin p hp p.1 (by simp [tset]))
    have n2 : p.2 ≠ e := fun h => hnot (h ▸ hin p hp p.2 (by simp [tset]))
    refine ⟨a1, a2, a3, by omega, by omega, by omega, by omega, ?_, ?_⟩ <;>
      (unfold wsum; split_ifs <;> omega)
  · refine hdj.imp_of_mem (fun {p q} hp hq h => ?_)
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨p1, p2, p3⟩ := hT' p hp
    obtain ⟨q1, q2, q3⟩ := hT' q hq
    rw [hook_mem hn he p1 p2 p3] at hs
    rw [hook_mem hn he q1 q2 q3] at hs'
    rcases hs with ⟨hs, -⟩ | ⟨rfl, hs⟩ <;> rcases hs' with ⟨hs', -⟩ | ⟨e', hs'⟩
    · exact h s hs hs'
    · rw [e'] at hs; exact hnot (hin p hp _ hs)
    · exact hnot (hin q hq _ hs')
    · exact h top hs hs'
  · ext s
    rw [hook_dset hn he hT', hD]
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega

/-! ## The Langford partitions used -/

/-- Defect 2, order `t`, `n = 6t + 3`: `{2, ..., 3t + 1}` (perfect or hooked, Colbourn-Rosa). -/
theorem dtpw_lh2 {t : ℕ} (ht : 1 ≤ t) (hn : n = 6 * t + 3) :
    DTPW n t (Finset.Icc 2 (3 * t + 1)) := by
  rcases BMSimp.lh2 ht with ⟨pos, hp⟩ | ⟨pos, hp⟩
  · have h := dtp_langford (by norm_num) ht hp
    rw [show 2 + 3 * t - 1 = 3 * t + 1 by omega] at h
    exact dtpw_of_dtp h (by omega)
  · have h := dtpw_hook (n := n) (dtp_hooked (by norm_num) ht hp) (by omega)
      (show 2 + 3 * t - 1 + 1 = 2 + 3 * t by omega) (by omega)
    rwa [show 2 + 3 * t - 1 = 3 * t + 1 by omega] at h

/-- Perfect defect 2, order `m ≡ 0, 3 (mod 4)`: `{2, ..., 3m + 1}`. -/
theorem dtpw_p2 {m : ℕ} (hm : 1 ≤ m) (hr : m % 4 = 0 ∨ m % 4 = 3) (hn : 2 * (3 * m + 1) < n) :
    DTPW n m (Finset.Icc 2 (3 * m + 1)) := by
  have hp : ∃ pos, IsLangford m 2 pos := by
    rcases hr with h | h
    · exact BMSimp.lh_of_perfect (Langford.fam2_P_2_0 m (by omega) h)
    · exact BMSimp.lh_of_perfect (Langford.fam2_P_2_3 m (by omega) h)
  obtain ⟨pos, hp⟩ := hp
  have h := dtp_langford (by norm_num) hm hp
  rw [show 2 + 3 * m - 1 = 3 * m + 1 by omega] at h
  exact dtpw_of_dtp h (by omega)

/-- Perfect defect 3, order `m ≥ 5`, `m ≡ 0, 1 (mod 4)`: `{3, ..., 3m + 2}`. -/
theorem dtpw_p3 {m : ℕ} (hm : 5 ≤ m) (hr : m % 4 = 0 ∨ m % 4 = 1) (hn : 2 * (3 * m + 2) < n) :
    DTPW n m (Finset.Icc 3 (3 * m + 2)) := by
  have hp : ∃ pos, IsLangford m 3 pos := by
    rcases hr with h | h
    · exact BMSimp.lh_of_perfect (Langford.fam2_P_3_0 m hm h)
    · exact BMSimp.lh_of_perfect (Langford.fam2_P_3_1 m hm h)
  obtain ⟨pos, hp⟩ := hp
  have h := dtp_langford (by norm_num) (by omega) hp
  rw [show 3 + 3 * m - 1 = 3 * m + 2 by omega] at h
  exact dtpw_of_dtp h (by omega)

/-- `n = 6t + 4`, `t ≡ 1 (mod 4)`: `{1, 3t-1, 3t}` and perfect defect 2 of order `t - 1`. -/
theorem dtpw_10 {t : ℕ} (ht : t % 4 = 1) (hn : n = 6 * t + 4) :
    DTPW n t (Finset.Icc 1 (3 * t)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hP : DTPW n m (Finset.Icc 2 (3 * m + 1)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact dtpw_congr dtpw_nil (Finset.Icc_eq_empty (by norm_num)).symm
    · exact dtpw_p2 hm (Or.inl (by omega)) (by omega)
  have hg : tgoodw n (1, 3 * m + 2) := tgoodw_nowrap (by norm_num) (by omega) (by omega) (by omega)
  have e : tsetw n (1, 3 * m + 2) = tset (1, 3 * m + 2) :=
    tsetw_eq (p := (1, 3 * m + 2)) (by dsimp only; omega)
  have hd : Disjoint (tsetw n (1, 3 * m + 2)) (Finset.Icc 2 (3 * m + 1)) := by
    rw [e, Finset.disjoint_left]
    intro y hy hy'
    simp only [tset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'
    omega
  refine dtpw_congr (dtpw_cons hP hg hd) ?_
  rw [e]
  ext y
  simp only [tset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  omega

/-- `n = 12`: `{3, 4, 5}` with `3 + 4 + 5 = 12`. -/
theorem base12 : DTPW 12 1 (Finset.Icc 3 5) := by
  refine ⟨[(3, 4)], rfl, ?_, List.pairwise_singleton _ _, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    unfold tgoodw wsum
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega

/-- `n = 30`: `{3, ..., 14}` as `3 + 4 = 7`, `5 + 9 = 14`, `6 + 11 + 13 = 30`, `8 + 10 + 12 = 30`. -/
theorem base30 : DTPW 30 4 (Finset.Icc 3 14) := by
  refine ⟨[(3, 4), (5, 9), (6, 11), (8, 10)], rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (unfold tgoodw wsum; decide)
  · simp only [tsetw, wsum]
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega

/-! ## One Hamilton cycle of difference 1 -/

theorem single_one (hn : 3 ≤ n) :
    ∃ l : List (ZMod n), IsDecomp (circulant n {1}) [l] ∧ l.length = n := by
  have hlt : ∀ i < n, id i < n := fun i hi => hi
  have hinj : ∀ i < n, ∀ j < n, id i = id j → i = j := fun i _ j _ h => h
  have hcyc := BM31.hl_cycle (n := n) hn hlt hinj
  have hsub : ∀ e ∈ cycleEdges (BM31.hl n id), e ∈ circulant n {1} := by
    apply BM31.hl_sub
    intro i hi
    rw [succ_mod_eq hi]
    split_ifs with h
    · simp only [id_eq]
      exact BM31.edge_nat hi (by omega) (by omega) (Finset.mem_singleton_self 1) (by omega)
    · simp only [id_eq]
      exact BM31.edge_nat hi (by omega) (by omega) (Finset.mem_singleton_self 1) (by omega)
  exact ⟨_, BM31.decomp_of_card hcyc (BM31.hl_length _) hsub
    (card_circulant_singleton le_rfl (by omega)), BM31.hl_length _⟩

/-! ## Assembly -/

theorem head_join {S1 S2 : Finset ℕ} {x : ℕ} (hP : DTPW n x S1) (hd : Disjoint S1 S2)
    (hb2 : ∀ s ∈ S2, 1 ≤ s ∧ 2 * s ≤ n) {ts hs : List (List (ZMod n))}
    (h2 : IsDecomp (circulant n S2) (ts ++ hs)) (h3 : ∀ c ∈ ts, c.length = 3) :
    ∃ ts' : List (List (ZMod n)), IsDecomp (circulant n (S1 ∪ S2)) (ts' ++ hs) ∧
      ts'.length = n * x + ts.length ∧ ∀ c ∈ ts', c.length = 3 := by
  obtain ⟨T, hl, hT, hdj, rfl⟩ := hP
  refine ⟨tris n (dtsL n T) ++ ts, ?_, by rw [List.length_append, tris_length, len_dtsL, hl], ?_⟩
  · rw [circulant_union, List.append_assoc]
    exact (dtsw_decomp hT hdj).append h2 (disjoint_circulant hd (dsetw_bound hT) hb2)
  · exact len3_append (tris_len3 _) h3

theorem finish1 {D h0 a : ℕ} (hn3 : 3 ≤ n) (hD : 1 ≤ D) (hDn : D ≤ (n - 1) / 2)
    (h1 : h0 + ((n - 1) / 2 - D) = 1) {ts hs : List (List (ZMod n))}
    (h : IsDecomp (circulant n (Finset.Icc 1 D)) (ts ++ hs)) (ha : ts.length = a)
    (h3 : ∀ c ∈ ts, c.length = 3) (hh : hs.length = h0) (hl : ∀ c ∈ hs, c.length = n) :
    BMDec n a 1 := by
  have := from_head hn3 hD hDn h ha h3 hh hl
  rwa [h1] at this

/-- Triangles on `S1`, the Hamilton cycle of difference 1, Lemma 3.1 above `D = ⌊(n-1)/2⌋`. -/
theorem case_one {x D a : ℕ} {S1 : Finset ℕ} (hn3 : 3 ≤ n) (hD : D = (n - 1) / 2) (hD1 : 1 ≤ D)
    (hP : DTPW n x S1) (hS : S1 ∪ {1} = Finset.Icc 1 D) (h1 : 1 ∉ S1) (ha : a = n * x) :
    BMDec n a 1 := by
  obtain ⟨l, hl, hlen⟩ := single_one hn3
  obtain ⟨ts, h, hts, h3⟩ := head_join (ts := []) (hs := [l]) hP
    (Finset.disjoint_singleton_right.2 h1)
    (by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; omega) (by simpa using hl)
    (by simp)
  rw [hS] at h
  exact finish1 (h0 := 1) hn3 hD1 (by omega) (by omega) h (by simp [hts, ha]) h3 rfl
    (by intro c hc; rw [List.mem_singleton] at hc; rw [hc, hlen])

theorem case_one' {t a : ℕ} (hn : n = 6 * t + 3 ∨ n = 6 * t + 4)
    (hP : DTPW n t (Finset.Icc 2 (3 * t + 1))) (ha : a = n * t) : BMDec n a 1 :=
  case_one (D := 3 * t + 1) (by omega) (by omega) (by omega) hP
    (by ext s; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega)
    (by simp) ha

/-- Triangles on `S1`, BM Lemma 3.2 on `{1, 2}`, Lemma 3.1 above `⌊(n-1)/2⌋`. -/
theorem case_32 {x a : ℕ} {S1 : Finset ℕ} (h3 : n % 3 = 0) (h6 : 6 ≤ n) (hP : DTPW n x S1)
    (hS : S1 ∪ {1, 2} = Finset.Icc 1 ((n - 1) / 2)) (h12 : Disjoint S1 {1, 2})
    (ha : a = n * x + n / 3) : BMDec n a 1 := by
  obtain ⟨ts0, H, hdec, hl0, h30, hH⟩ := bm_lemma_3_2 h3 h6
  obtain ⟨ts, h, hts, h3'⟩ := head_join hP h12
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega) hdec h30
  rw [hS] at h
  exact finish1 (h0 := 1) (by omega) (by omega) le_rfl (by omega) h (by rw [hts, hl0, ha]) h3'
    rfl (by intro c hc; rw [List.mem_singleton] at hc; rw [hc, hH])

theorem case_32' {s a : ℕ} (hn : n = 6 * s + 6) (hP : DTPW n s (Finset.Icc 3 (3 * s + 2)))
    (ha : a = n * s + n / 3) : BMDec n a 1 :=
  case_32 (by omega) (by omega) hP
    (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy hy'; omega)
    ha

/-- Triangles on `{1, ..., D}`, `D = ⌊(n-1)/2⌋ - 1`; Lemma 3.1 gives the Hamilton cycle. -/
theorem case_pure {x D a : ℕ} (hn3 : 3 ≤ n) (hD : D + 1 = (n - 1) / 2) (hD1 : 1 ≤ D)
    (hP : DTPW n x (Finset.Icc 1 D)) (ha : a = n * x) : BMDec n a 1 := by
  obtain ⟨T, hl, hT, hdj, hS⟩ := hP
  have h := dtsw_decomp hT hdj
  rw [hS] at h
  exact finish1 (h0 := 0) (ts := tris n (dtsL n T)) (hs := []) hn3 hD1 (by omega) (by omega)
    (by simpa using h) (by rw [tris_length, len_dtsL, hl, ha]) (tris_len3 _) rfl (by simp)

/-! ## The theorem -/

/-- **BM `h = 1` base case** for every `n` except `n ≡ 0, 16, 18 (mod 24)`. -/
theorem one_ham {n a : ℕ} [NeZero n] (hr : ¬ (n % 24 = 0 ∨ n % 24 = 16 ∨ n % 24 = 18))
    (ha : 3 * a + n = n * ((n - 1) / 2)) : BMDec n a 1 := by
  have hn3 : 3 ≤ n := by
    have h0 := NeZero.pos n
    by_contra h
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> omega
  obtain ⟨t, r, hr6, hn⟩ : ∃ t r, r < 6 ∧ n = 6 * t + r :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
  interval_cases r
  · -- `n = 6 (s + 1)`, `s ≡ 0, 1 (mod 4)`
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have e : (n - 1) / 2 = 3 * s + 2 := by omega
    rw [e, show n * (3 * s + 2) = 3 * (n * s) + 2 * n by ring] at ha
    have ea : a = n * s + n / 3 := by omega
    have hs4 : s % 4 = 0 ∨ s % 4 = 1 := by omega
    refine case_32' (s := s) (by omega) ?_ ea
    by_cases hs0 : s = 0
    · subst hs0
      exact dtpw_congr dtpw_nil (Finset.Icc_eq_empty (by norm_num)).symm
    by_cases hs1 : s = 1
    · subst hs1
      obtain rfl : n = 12 := by omega
      exact base12
    by_cases hs4' : s = 4
    · subst hs4'
      obtain rfl : n = 30 := by omega
      exact base30
    exact dtpw_p3 (by omega) hs4 (by omega)
  · have e : (n - 1) / 2 = 3 * t := by omega
    rw [e, show n * (3 * t) = 3 * (n * t) by ring] at ha
    omega
  · have e : (n - 1) / 2 = 3 * t := by omega
    rw [e, show n * (3 * t) = 3 * (n * t) by ring] at ha
    omega
  · -- `n = 6t + 3`: Colbourn-Rosa Lemma 0
    have e : (n - 1) / 2 = 3 * t + 1 := by omega
    rw [e, show n * (3 * t + 1) = 3 * (n * t) + n by ring] at ha
    refine case_one' (t := t) (by omega) ?_ (by omega)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact dtpw_congr dtpw_nil (Finset.Icc_eq_empty (by norm_num)).symm
    · exact dtpw_lh2 ht (by omega)
  · -- `n = 6t + 4`, `t ≢ 2 (mod 4)`
    have e : (n - 1) / 2 = 3 * t + 1 := by omega
    rw [e, show n * (3 * t + 1) = 3 * (n * t) + n by ring] at ha
    have ea : a = n * t := by omega
    have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases ht4 with h | h | h
    · refine case_one' (by omega) ?_ ea
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact dtpw_congr dtpw_nil (Finset.Icc_eq_empty (by norm_num)).symm
      · exact dtpw_p2 ht (Or.inl h) (by omega)
    · exact case_pure (D := 3 * t) hn3 (by omega) (by omega) (dtpw_10 h (by omega)) ea
    · exact case_one' (by omega) (dtpw_p2 (by omega) (Or.inr h) (by omega)) ea
  · have e : (n - 1) / 2 = 3 * t + 2 := by omega
    rw [e, show n * (3 * t + 2) = 3 * (n * t) + 2 * n by ring] at ha
    omega

/-- The even orders not covered by `one_ham`. -/
def OneHamRest : Prop :=
  ∀ (n a : ℕ) [NeZero n], (n % 24 = 0 ∨ n % 24 = 16 ∨ n % 24 = 18) →
    3 * a + n = n * ((n - 1) / 2) → BMDec n a 1

/-- `BMThm.OneHamBase` from the uncovered residues only. -/
theorem oneHamBase (hR : OneHamRest) : BMThm.OneHamBase := by
  intro n a _ ha
  by_cases h : n % 24 = 0 ∨ n % 24 = 16 ∨ n % 24 = 18
  · exact hR n a h ha
  · exact one_ham h ha

/-- **BM Theorems 4.1 and 4.2 for `h ≥ 1`**, every `n`, assuming only `OneHamRest`. -/
theorem bm_thm_pos (hR : OneHamRest) {n a h : ℕ} [NeZero n] (h1 : 1 ≤ h)
    (ha : 3 * a + h * n = n * ((n - 1) / 2)) : BMDec n a h := by
  rcases Nat.lt_or_ge h 2 with hh | hh
  · obtain rfl : h = 1 := by omega
    exact oneHamBase hR n a (by simpa using ha)
  · exact BMH2.bm_thm_h2 hh ha

end BMH1
end Alspach
