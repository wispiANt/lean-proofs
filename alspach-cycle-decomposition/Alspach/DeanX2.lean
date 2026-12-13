module

public import Mathlib.Data.List.GetD
public import Alspach.BFMOdd
public import Alspach.Switch

@[expose] public section

/-!
# Dean's case `x = 2` without W-paths (part 3)

`x2`: `⟨{1, 2p, 2q}⟩_{2m}` is three Hamilton cycles whenever `⟨{p, q}⟩_m` is connected
(`0 < p < q`, `2q < m`, `gcd(p, q, m) = 1`), including Dean's exception `⟨{1, 2, 4}⟩_12`.

Vertex `2c + r` of `ZMod (2m)` is column `c`, row `r` (`pt2`). Take any Hamilton decomposition
`{g₁, g₂}` of `⟨{p, q}⟩_m` (V Theorem 87, `Alspach.bfm`). The two rows carry a copy of each `gᵢ`,
and `⟨{1}⟩_{2m}` is one Hamilton cycle. Two switches:
* the edge `{0, A}` (`A = p`) of `g₁` (`g₁` = the cycle containing it) trades places with the
  verticals `{0, 1}` and `{2A, 2A + 1}`;
* an edge `{B, C}` of `g₂` with `A < B < C < m` (it exists by pigeonhole: `far_edge`) trades places
  with the verticals at `B` and `C`.
Each `gᵢ` becomes one `2m`-cycle: its row-0 copy forward, its row-1 copy backward (`ladder`). The
`1`-cycle stays one cycle because the chords `{0, A}` and `{B, C}` do not cross; it is written out
as `N3`. Edge-disjointness comes from counting (`nodup_of_cover`): every edge is covered and the
three cycles have `6m = |E|` edges.
-/

namespace Alspach
namespace DeanX2

open Finset

/-! ## Path edges -/

section PE
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem pe_map' (f : V → W) (l : List V) : pe (l.map f) = (pe l).map (Sym2.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [List.map_cons, pe_cons_cons] at ih ⊢
      rw [ih]
      rfl

theorem mem_pe_cat {l₁ l₂ : List V} {a b : V} (h1 : ∃ L, l₁ = L ++ [a]) (h2 : ∃ T, l₂ = b :: T)
    {e : Sym2 V} : e ∈ pe (l₁ ++ l₂) ↔ e ∈ pe l₁ ∨ e = s(a, b) ∨ e ∈ pe l₂ := by
  obtain ⟨L, rfl⟩ := h1
  obtain ⟨T, rfl⟩ := h2
  rw [show L ++ [a] ++ b :: T = L ++ a :: b :: T by simp, pe_append L a (b :: T),
    List.mem_append, pe_cons_cons a b T, List.mem_cons]

theorem mem_pe_reverse {l : List V} {e : Sym2 V} : e ∈ pe l.reverse ↔ e ∈ pe l := by
  rw [pe_reverse, List.mem_reverse]

theorem cat_last {l₁ l₂ : List V} {z : V} (h : ∃ L, l₂ = L ++ [z]) :
    ∃ L, l₁ ++ l₂ = L ++ [z] := by
  obtain ⟨L, rfl⟩ := h
  exact ⟨l₁ ++ L, by simp⟩

theorem cat_head {l₁ l₂ : List V} {a : V} (h : ∃ T, l₁ = a :: T) : ∃ T, l₁ ++ l₂ = a :: T := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨T ++ l₂, rfl⟩

/-- The edges of `x, u, y` closed up: the path edges and the closing edge `yx`. -/
theorem mem_cycleEdges_split (x y : V) (u : List V) {e : Sym2 V} :
    e ∈ cycleEdges (x :: (u ++ [y])) ↔ e ∈ pe (x :: (u ++ [y])) ∨ e = s(y, x) := by
  rw [cycleEdges_cons, show x :: (u ++ [y] ++ [x]) = (x :: (u ++ [y])) ++ [x] by simp,
    mem_pe_cat (a := y) (b := x) ⟨x :: u, by simp⟩ ⟨[], rfl⟩]
  simp only [pe_single, List.mem_nil_iff, or_false]

/-- The ladder: the `f0`-copy of `x, u, y` forward, then the `f1`-copy backward. -/
theorem mem_cycleEdges_ladder (f0 f1 : V → W) (x y : V) (u : List V) {e : Sym2 W} :
    e ∈ cycleEdges ((x :: (u ++ [y])).map f0 ++ ((x :: (u ++ [y])).map f1).reverse) ↔
      (∃ a ∈ pe (x :: (u ++ [y])), Sym2.map f0 a = e) ∨ e = s(f0 y, f1 y) ∨
      (∃ a ∈ pe (x :: (u ++ [y])), Sym2.map f1 a = e) ∨ e = s(f1 x, f0 x) := by
  obtain ⟨T, hT⟩ : ∃ T, (x :: (u ++ [y])).map f0 ++ ((x :: (u ++ [y])).map f1).reverse =
      f0 x :: T := ⟨_, rfl⟩
  rw [hT, cycleEdges_cons, show f0 x :: (T ++ [f0 x]) = (f0 x :: T) ++ [f0 x] from rfl, ← hT,
    List.append_assoc,
    mem_pe_cat (a := f0 y) (b := f1 y) ⟨(x :: u).map f0, by simp⟩
      ⟨(u.map f1).reverse ++ [f1 x, f0 x], by simp⟩,
    mem_pe_cat (a := f1 x) (b := f0 x) ⟨f1 y :: (u.map f1).reverse, by simp⟩ ⟨[], rfl⟩]
  simp only [pe_reverse, List.mem_reverse, pe_map', List.mem_map, pe_single, List.mem_nil_iff,
    or_false]

/-- Rotate a cycle so that a given edge is its closing edge. -/
theorem rotate_chord {g : List V} (hg : g.Nodup) (h3 : 3 ≤ g.length) {c : Sym2 V}
    (hc : c ∈ cycleEdges g) :
    ∃ (x y : V) (u : List V), (x :: (u ++ [y])).Nodup ∧ (x :: (u ++ [y])).length = g.length ∧
      (∀ e, e ∈ cycleEdges (x :: (u ++ [y])) ↔ e ∈ cycleEdges g) ∧ c = s(y, x) := by
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 hc
  have hlen : (g.rotate (i + 1)).length = g.length := List.length_rotate _ _
  obtain ⟨x, t, ht⟩ : ∃ x t, g.rotate (i + 1) = x :: t := by
    cases h : g.rotate (i + 1) with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons x t => exact ⟨x, t, rfl⟩
  obtain ⟨u, y, hu⟩ : ∃ u y, t = u ++ [y] := by
    rcases List.eq_nil_or_concat t with h | ⟨u, y, h⟩
    · subst h; rw [ht] at hlen; simp at hlen; omega
    · exact ⟨u, y, by rw [h, List.concat_eq_append]⟩
  subst hu
  refine ⟨x, y, u, ?_, ?_, ?_, ?_⟩
  · rw [← ht]; exact List.nodup_rotate.2 hg
  · rw [← ht, hlen]
  · intro e; rw [← ht]; exact (cycleEdges_rotate g (i + 1)).mem_iff
  · have e1 : (g.rotate (i + 1))[0]? = g[(0 + (i + 1)) % g.length]? :=
      List.getElem?_rotate (by omega)
    have e2 : (g.rotate (i + 1))[g.length - 1]? = g[(g.length - 1 + (i + 1)) % g.length]? :=
      List.getElem?_rotate (by omega)
    have hidx : (g.length - 1 + (i + 1)) % g.length = i := by
      rw [show g.length - 1 + (i + 1) = i + g.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    have hl2 : g.length - 1 = u.length + 1 := by
      rw [← hlen, ht]; simp
    rw [hidx, ht, List.getElem?_eq_getElem hi, hl2] at e2
    rw [Nat.zero_add, ht, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at e1
    simp at e1 e2
    rw [← e1, ← e2]

/-- A list covering `E` with `|E|` entries, all in `E`, has no repeats. -/
theorem nodup_of_cover {E : Finset V} {l : List V} (hsub : ∀ e ∈ l, e ∈ E)
    (hcov : ∀ e ∈ E, e ∈ l) (hlen : l.length ≤ E.card) : l.Nodup := by
  have h1 : l.toFinset = E := by
    ext e; rw [List.mem_toFinset]; exact ⟨hsub e, hcov e⟩
  have h2 : l.toFinset.card = l.length :=
    le_antisymm (List.toFinset_card_le l) (by rw [h1]; exact hlen)
  rw [List.card_toFinset] at h2
  exact List.dedup_eq_self.1 ((List.dedup_sublist l).eq_of_length h2)

end PE

/-! ## Ranges -/

theorem range'_snoc (a k : ℕ) : List.range' a (k + 1) = List.range' a k ++ [a + k] := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, ih (a + 1), List.range'_succ, List.cons_append,
      show a + 1 + k = a + (k + 1) by omega]

theorem range'_ends {a k z : ℕ} (hk : 0 < k) (hz : a + k = z + 1) :
    (∃ L, List.range' a k = L ++ [z]) ∧ ∃ T, List.range' a k = a :: T := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact ⟨⟨List.range' a k, by rw [range'_snoc, show a + k = z by omega]⟩,
    ⟨List.range' (a + 1) k, List.range'_succ⟩⟩

theorem rev_ends {a k z : ℕ} (hk : 0 < k) (hz : a + k = z + 1) :
    (∃ L, (List.range' a k).reverse = L ++ [a]) ∧ ∃ T, (List.range' a k).reverse = z :: T := by
  obtain ⟨⟨L, hL⟩, ⟨T, hT⟩⟩ := range'_ends hk hz
  exact ⟨⟨T.reverse, by rw [hT]; simp⟩, ⟨L.reverse, by rw [hL]; simp⟩⟩

theorem mem_pe_range' {a k : ℕ} {e : Sym2 ℕ} :
    e ∈ pe (List.range' a k) ↔ ∃ t, t + 1 < k ∧ e = s(a + t, a + t + 1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h : List.range' a (k + 1 + 1) = a :: List.range' (a + 1) (k + 1) := List.range'_succ
      have h' : List.range' (a + 1) (k + 1) = (a + 1) :: List.range' (a + 1 + 1) k :=
        List.range'_succ
      rw [h, h', pe_cons_cons, ← h', List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨t + 1, by omega, by rw [show a + 1 + t = a + (t + 1) by omega]⟩
      · rintro ⟨t, ht, rfl⟩
        rcases t with _ | t
        · left; rfl
        · right; exact ⟨t, by omega, by rw [show a + 1 + t = a + (t + 1) by omega]⟩

/-! ## The `1`-cycle after both switches -/

/-- `1, …, 2A`, then `2m, …, 2C+1`, then `2B+1, …, 2C`, then `2B, …, 2A+1` (`2m` is `0`). -/
def N3 (m A B C : ℕ) : List ℕ :=
  List.range' 1 (2 * A) ++ (List.range' (2 * C + 1) (m * 2 - 2 * C)).reverse ++
    List.range' (2 * B + 1) (2 * C - 2 * B) ++ (List.range' (2 * A + 1) (2 * B - 2 * A)).reverse

section N3
variable {m A B C : ℕ} (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hCm : C < m)
include hA hAB hBC hCm

theorem mem_N3 {e : Sym2 ℕ} :
    e ∈ cycleEdges (N3 m A B C) ↔
      (∃ v, 1 ≤ v ∧ v < m * 2 ∧ v ≠ 2 * A ∧ v ≠ 2 * B ∧ v ≠ 2 * C ∧ e = s(v, v + 1)) ∨
        e = s(2 * A, m * 2) ∨ e = s(2 * C + 1, 2 * B + 1) ∨ e = s(2 * C, 2 * B) ∨
        e = s(2 * A + 1, 1) := by
  obtain ⟨X1L, X1H⟩ := range'_ends (a := 1) (k := 2 * A) (z := 2 * A) (by omega) (by omega)
  obtain ⟨X2L, X2H⟩ := rev_ends (a := 2 * C + 1) (k := m * 2 - 2 * C) (z := m * 2)
    (by omega) (by omega)
  obtain ⟨X3L, X3H⟩ := range'_ends (a := 2 * B + 1) (k := 2 * C - 2 * B) (z := 2 * C)
    (by omega) (by omega)
  obtain ⟨X4L, X4H⟩ := rev_ends (a := 2 * A + 1) (k := 2 * B - 2 * A) (z := 2 * B)
    (by omega) (by omega)
  obtain ⟨T, hT⟩ := cat_head (l₂ := (List.range' (2 * A + 1) (2 * B - 2 * A)).reverse)
    (cat_head (l₂ := List.range' (2 * B + 1) (2 * C - 2 * B))
      (cat_head (l₂ := (List.range' (2 * C + 1) (m * 2 - 2 * C)).reverse) X1H))
  unfold N3
  rw [hT, cycleEdges_cons, show 1 :: (T ++ [1]) = (1 :: T) ++ [1] from rfl, ← hT,
    mem_pe_cat (cat_last X4L) ⟨[], rfl⟩, mem_pe_cat (cat_last X3L) X4H,
    mem_pe_cat (cat_last X2L) X3H, mem_pe_cat X1L X2H]
  simp only [mem_pe_reverse, mem_pe_range', pe_single, List.mem_nil_iff, or_false]
  constructor
  · rintro ((((⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩) | rfl | ⟨t, ht, rfl⟩) | rfl | ⟨t, ht, rfl⟩) | rfl)
    · exact Or.inl ⟨1 + t, by omega, by omega, by omega, by omega, by omega, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨2 * C + 1 + t, by omega, by omega, by omega, by omega, by omega, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl ⟨2 * B + 1 + t, by omega, by omega, by omega, by omega, by omega, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl ⟨2 * A + 1 + t, by omega, by omega, by omega, by omega, by omega, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (⟨v, h1, h2, h3, h4, h5, rfl⟩ | rfl | rfl | rfl | rfl)
    · rcases Nat.lt_or_ge v (2 * A) with hv | hv
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨v - 1, by omega, by rw [show 1 + (v - 1) = v by omega]⟩)))
      rcases Nat.lt_or_ge v (2 * B) with hv' | hv'
      · exact Or.inl (Or.inr (Or.inr
          ⟨v - (2 * A + 1), by omega, by rw [show 2 * A + 1 + (v - (2 * A + 1)) = v by omega]⟩))
      rcases Nat.lt_or_ge v (2 * C) with hv'' | hv''
      · exact Or.inl (Or.inl (Or.inr (Or.inr
          ⟨v - (2 * B + 1), by omega, by rw [show 2 * B + 1 + (v - (2 * B + 1)) = v by omega]⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
          ⟨v - (2 * C + 1), by omega, by rw [show 2 * C + 1 + (v - (2 * C + 1)) = v by omega]⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr rfl

theorem N3_bounds {v : ℕ} (hv : v ∈ N3 m A B C) : 1 ≤ v ∧ v ≤ m * 2 := by
  unfold N3 at hv
  simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at hv
  omega

theorem N3_nodup : (N3 m A B C).Nodup := by
  unfold N3
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append List.nodup_range'
    (List.nodup_reverse.2 List.nodup_range') ?_) List.nodup_range' ?_)
    (List.nodup_reverse.2 List.nodup_range') ?_ <;>
  · intro a h1 h2
    simp only [List.mem_append, List.mem_reverse, List.mem_range'_1] at h1 h2
    omega

theorem N3_length : (N3 m A B C).length = m * 2 := by
  unfold N3
  simp only [List.length_append, List.length_reverse, List.length_range']
  omega

end N3

/-! ## Rows of `ZMod (2m)` -/

section Lift
variable {m : ℕ} [NeZero m]

/-- Column `c`, row `r`: the vertex `2c + r`. -/
def pt2 (m r : ℕ) [NeZero m] (c : ZMod m) : ZMod (m * 2) := ((2 * c.val + r : ℕ) : ZMod (m * 2))

theorem pt2_natCast (r : ℕ) {a : ℕ} (ha : a < m) :
    pt2 m r (a : ZMod m) = ((2 * a + r : ℕ) : ZMod (m * 2)) := by
  rw [pt2, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

theorem pt2_inj {r : ℕ} (hr : r < 2) : Function.Injective (pt2 m r) := by
  intro c d h
  unfold pt2 at h
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  have := eq_of_natCast_eq (n := m * 2) (by omega) (by omega) h
  exact ZMod.val_injective m (by omega)

theorem pt2_ne (c d : ZMod m) : pt2 m 0 c ≠ pt2 m 1 d := by
  intro h
  unfold pt2 at h
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  have := eq_of_natCast_eq (n := m * 2) (by omega) (by omega) h
  omega

theorem two_mod (x : ℕ) : ((2 * (x % m) : ℕ) : ZMod (m * 2)) = ((2 * x : ℕ) : ZMod (m * 2)) := by
  have h := Nat.mod_add_div x m
  generalize x % m = a at h ⊢
  generalize x / m = b at h
  subst h
  have h0 : ((m * 2 : ℕ) : ZMod (m * 2)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢
  linear_combination (-(b : ZMod (m * 2))) * h0

theorem pt2_add (r : ℕ) (c : ZMod m) (s : ℕ) :
    pt2 m r (c + (s : ZMod m)) = pt2 m r c + ((s * 2 : ℕ) : ZMod (m * 2)) := by
  unfold pt2
  rw [ZMod.val_add, ZMod.val_natCast]
  have h1 := two_mod (m := m) (c.val + s % m)
  have h2 := two_mod (m := m) s
  push_cast at h1 h2 ⊢
  linear_combination h1 + h2

theorem lift_cast (r : ℕ) {a b : ℕ} (ha : a < m) (hb : b < m) :
    Sym2.map (pt2 m r) s((a : ZMod m), (b : ZMod m)) =
      s(((2 * a + r : ℕ) : ZMod (m * 2)), ((2 * b + r : ℕ) : ZMod (m * 2))) := by
  rw [Sym2.map_mk, pt2_natCast r ha, pt2_natCast r hb]

theorem lift_mem {p q r : ℕ} (hr : r < 2) {e : Sym2 (ZMod m)} (he : e ∈ circulant m {p, q}) :
    Sym2.map (pt2 m r) e ∈ circulant (m * 2) {1, p * 2, q * 2} := by
  obtain ⟨hd, y, s, hs, rfl⟩ := mem_circulant.1 he
  have hd' : ¬ (Sym2.map (pt2 m r) s(y, y + (s : ZMod m))).IsDiag :=
    (Sym2.isDiag_map (pt2_inj hr)).not.2 hd
  rw [Sym2.map_mk, pt2_add] at hd' ⊢
  rw [mem_circulant]
  refine ⟨hd', pt2 m r y, s * 2, ?_, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl <;> simp

theorem vert_mem {p q : ℕ} (c : ZMod m) :
    s(pt2 m 0 c, pt2 m 1 c) ∈ circulant (m * 2) {1, p * 2, q * 2} := by
  rw [mk_mem_circulant]
  refine ⟨pt2_ne c c, 1, by simp, Or.inl ?_⟩
  unfold pt2; push_cast; ring

theorem step_mem {p q : ℕ} {v : ℕ} (hv1 : 1 ≤ v) (hv : v < m * 2) :
    s((v : ZMod (m * 2)), ((v + 1 : ℕ) : ZMod (m * 2))) ∈ circulant (m * 2) {1, p * 2, q * 2} := by
  rw [mk_mem_circulant]
  refine ⟨?_, 1, by simp, Or.inl (by push_cast; ring)⟩
  intro h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge (v + 1) (m * 2) with h2 | h2
  · rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt hv, show v + 1 = m * 2 by omega, Nat.mod_self] at h; omega

theorem cast_inj2 {v w : ℕ} (hv : 1 ≤ v ∧ v ≤ m * 2) (hw : 1 ≤ w ∧ w ≤ m * 2)
    (h : (v : ZMod (m * 2)) = w) : v = w := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge v (m * 2) with h1 | h1 <;> rcases Nat.lt_or_ge w (m * 2) with h2 | h2
  · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  · rw [Nat.mod_eq_of_lt h1, show w = m * 2 by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show v = m * 2 by omega, Nat.mod_self] at h; omega
  · omega

/-- An even difference `2t`, `t < m`, joins two copies of a base edge in one row. -/
theorem even_case {t : ℕ} (ht : 0 < t) (htm : t < m) (y : ZMod (m * 2)) {S : Finset ℕ}
    (hS : t ∈ S) :
    ∃ r < 2, ∃ e' ∈ circulant m S,
      s(y, y + ((t * 2 : ℕ) : ZMod (m * 2))) = Sym2.map (pt2 m r) e' := by
  have hy := ZMod.val_lt y
  refine ⟨y.val % 2, Nat.mod_lt _ (by omega),
    s(((y.val / 2 : ℕ) : ZMod m), ((y.val / 2 : ℕ) : ZMod m) + (t : ZMod m)), ?_, ?_⟩
  · rw [mk_mem_circulant]
    refine ⟨?_, t, hS, Or.inl rfl⟩
    intro h
    have h' : ((t : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
      rw [Nat.cast_zero]; linear_combination -h
    have := eq_of_natCast_eq (n := m) htm (by omega) h'
    omega
  · rw [Sym2.map_mk, pt2_add, pt2_natCast _ (by omega : y.val / 2 < m),
      Nat.div_add_mod y.val 2, ZMod.natCast_zmod_val]

/-- The edges of `⟨{1, 2p, 2q}⟩_{2m}`: a `±1` step, or a row copy of a base edge. -/
theorem cases_E {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hqm : 2 * q < m)
    {e : Sym2 (ZMod (m * 2))} (he : e ∈ circulant (m * 2) {1, p * 2, q * 2}) :
    (∃ v : ℕ, v < m * 2 ∧ e = s((v : ZMod (m * 2)), ((v + 1 : ℕ) : ZMod (m * 2)))) ∨
      ∃ r < 2, ∃ e' ∈ circulant m {p, q}, e = Sym2.map (pt2 m r) e' := by
  obtain ⟨-, y, s, hs, rfl⟩ := mem_circulant.1 he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · left
    refine ⟨y.val, ZMod.val_lt y, ?_⟩
    rw [Nat.cast_one, Nat.cast_succ, ZMod.natCast_zmod_val]
  · exact Or.inr (even_case hp (by omega) y (by simp))
  · exact Or.inr (even_case (by omega) (by omega) y (by simp))

/-- The ladder of a base cycle lies in `⟨{1, 2p, 2q}⟩_{2m}`. -/
theorem ladder_sub {p q : ℕ} {x y : ZMod m} {u : List (ZMod m)}
    (hs : ∀ a ∈ pe (x :: (u ++ [y])), a ∈ circulant m {p, q}) {e : Sym2 (ZMod (m * 2))}
    (he : e ∈ cycleEdges
      ((x :: (u ++ [y])).map (pt2 m 0) ++ ((x :: (u ++ [y])).map (pt2 m 1)).reverse)) :
    e ∈ circulant (m * 2) {1, p * 2, q * 2} := by
  rcases (mem_cycleEdges_ladder _ _ x y u).1 he with ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | rfl
  · exact lift_mem (by omega) (hs a ha)
  · exact vert_mem y
  · exact lift_mem (by omega) (hs a ha)
  · rw [Sym2.eq_swap]; exact vert_mem x

theorem ladder_nodup {h : List (ZMod m)} (hh : h.Nodup) :
    (h.map (pt2 m 0) ++ (h.map (pt2 m 1)).reverse).Nodup := by
  refine (hh.map (pt2_inj (by omega))).append
    (List.nodup_reverse.2 (hh.map (pt2_inj (by omega)))) ?_
  intro a h1 h2
  rw [List.mem_reverse, List.mem_map] at h2
  rw [List.mem_map] at h1
  obtain ⟨c, -, rfl⟩ := h1
  obtain ⟨d, -, hd⟩ := h2
  exact pt2_ne c d hd.symm

end Lift

/-! ## Pigeonhole: an edge of a Hamilton cycle far from `[0, P]` -/

theorem succ_mod_inj {L i j : ℕ} (hi : i < L) (hj : j < L) (h : (i + 1) % L = (j + 1) % L) :
    i = j := by
  rcases Nat.lt_or_ge (i + 1) L with h1 | h1 <;> rcases Nat.lt_or_ge (j + 1) L with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show j + 1 = L by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show i + 1 = L by omega, Nat.mod_self] at h; omega
  · omega

theorem far_edge {m : ℕ} [NeZero m] {g : List (ZMod m)} (hg : g.Nodup) (hl : g.length = m)
    {P : ℕ} (hP : 2 * P + 2 < m) :
    ∃ B C : ℕ, P < B ∧ B < C ∧ C < m ∧ s((B : ZMod m), (C : ZMod m)) ∈ cycleEdges g := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ i (hi : i < g.length), f i = (g[i]).val :=
    ⟨fun i => (g.getD i 0).val, fun i hi => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩
  have finj : ∀ i j, i < g.length → j < g.length → f i = f j → i = j := by
    intro i j hi hj h
    rw [hf i hi, hf j hj] at h
    exact (hg.getElem_inj_iff).1 (ZMod.val_injective m h)
  have key : ∀ i, i < g.length → P < f i → ¬ P < f ((i + 1) % g.length) := by
    intro i hi h1 h2
    have hi' : (i + 1) % g.length < g.length := Nat.mod_lt _ (by omega)
    rw [hf i hi] at h1
    rw [hf _ hi'] at h2
    have hmem : s(g[i], g[(i + 1) % g.length]) ∈ cycleEdges g := mem_cycleEdges.2 ⟨i, hi, rfl⟩
    have hne : (g[i]).val ≠ (g[(i + 1) % g.length]).val := by
      intro h
      have := finj i ((i + 1) % g.length) hi hi' (by rw [hf i hi, hf _ hi', h])
      rcases Nat.lt_or_ge (i + 1) g.length with h3 | h3
      · rw [Nat.mod_eq_of_lt h3] at this; omega
      · rw [show i + 1 = g.length by omega, Nat.mod_self] at this; omega
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3
    · apply hcon _ _ h1 h3 (ZMod.val_lt _)
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · apply hcon _ _ h2 h3 (ZMod.val_lt _)
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Sym2.eq_swap]
  have hS : ((Finset.range g.length).filter (fun i => P < f i)).card ≤
      ((Finset.range g.length).filter (fun i => ¬ P < f i)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (i + 1) % g.length) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨Nat.mod_lt _ (by omega), key i hi.1 hi.2⟩
    · intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      exact succ_mod_inj hi.1 hj.1 h
  have hT : ((Finset.range g.length).filter (fun i => ¬ P < f i)).card ≤ P + 1 := by
    have := Finset.card_le_card_of_injOn f
      (s := (Finset.range g.length).filter (fun i => ¬ P < f i)) (t := Finset.range (P + 1))
      ?_ ?_
    · rwa [Finset.card_range] at this
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    · intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      exact finj i j hi.1 hj.1 h
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range g.length)
    (fun i => P < f i)
  rw [Finset.card_range] at hsum
  omega

/-! ## The construction -/

section Core
variable {m : ℕ} [NeZero m]

theorem core {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hqm : 2 * q < m)
    {g1 g2 : List (ZMod m)} (hn1 : g1.Nodup) (hn2 : g2.Nodup) (hl1 : g1.length = m)
    (hl2 : g2.length = m)
    (hsub : ∀ e, e ∈ cycleEdges g1 ∨ e ∈ cycleEdges g2 → e ∈ circulant m {p, q})
    (hcov : ∀ e ∈ circulant m {p, q}, e ∈ cycleEdges g1 ∨ e ∈ cycleEdges g2)
    {A B C : ℕ} (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hCm : C < m)
    (hc1 : s(((0 : ℕ) : ZMod m), (A : ZMod m)) ∈ cycleEdges g1)
    (hc2 : s((B : ZMod m), (C : ZMod m)) ∈ cycleEdges g2) :
    ∃ cs : List (List (ZMod (m * 2))), IsDecomp (circulant (m * 2) {1, p * 2, q * 2}) cs ∧
      cs.map List.length = [m * 2, m * 2, m * 2] := by
  obtain ⟨x1, y1, u1, nd1, len1, iff1, ch1⟩ := rotate_chord hn1 (by omega) hc1
  obtain ⟨x2, y2, u2, nd2, len2, iff2, ch2⟩ := rotate_chord hn2 (by omega) hc2
  -- the three cycles
  obtain ⟨La, hLa⟩ : ∃ L : List (ZMod (m * 2)), L = (x1 :: (u1 ++ [y1])).map (pt2 m 0) ++
      ((x1 :: (u1 ++ [y1])).map (pt2 m 1)).reverse := ⟨_, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ L : List (ZMod (m * 2)), L = (x2 :: (u2 ++ [y2])).map (pt2 m 0) ++
      ((x2 :: (u2 ++ [y2])).map (pt2 m 1)).reverse := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L : List (ZMod (m * 2)),
      L = (N3 m A B C).map (Nat.cast : ℕ → ZMod (m * 2)) := ⟨_, rfl⟩
  set E := circulant (m * 2) {1, p * 2, q * 2} with hE
  -- path edges of the rotated base cycles
  have pe1 : ∀ a ∈ pe (x1 :: (u1 ++ [y1])), a ∈ circulant m {p, q} := fun a ha =>
    hsub a (Or.inl ((iff1 a).1 ((mem_cycleEdges_split x1 y1 u1).2 (Or.inl ha))))
  have pe2 : ∀ a ∈ pe (x2 :: (u2 ++ [y2])), a ∈ circulant m {p, q} := fun a ha =>
    hsub a (Or.inr ((iff2 a).1 ((mem_cycleEdges_split x2 y2 u2).2 (Or.inl ha))))
  have c1mem : s(((0 : ℕ) : ZMod m), (A : ZMod m)) ∈ circulant m {p, q} := hsub _ (Or.inl hc1)
  have c2mem : s((B : ZMod m), (C : ZMod m)) ∈ circulant m {p, q} := hsub _ (Or.inr hc2)
  -- the four chords of the 1-cycle
  have chA0 : Sym2.map (Nat.cast : ℕ → ZMod (m * 2)) s(2 * A, m * 2) =
      Sym2.map (pt2 m 0) s(((0 : ℕ) : ZMod m), (A : ZMod m)) := by
    rw [lift_cast 0 (by omega) (by omega), Sym2.map_mk, ZMod.natCast_self, Sym2.eq_swap]
    all_goals simp
  have chA1 : Sym2.map (Nat.cast : ℕ → ZMod (m * 2)) s(2 * A + 1, 1) =
      Sym2.map (pt2 m 1) s(((0 : ℕ) : ZMod m), (A : ZMod m)) := by
    rw [lift_cast 1 (by omega) (by omega), Sym2.map_mk, Sym2.eq_swap]
    all_goals simp
  have chB0 : Sym2.map (Nat.cast : ℕ → ZMod (m * 2)) s(2 * C, 2 * B) =
      Sym2.map (pt2 m 0) s((B : ZMod m), (C : ZMod m)) := by
    rw [lift_cast 0 (by omega) (by omega), Sym2.map_mk, Sym2.eq_swap]
    all_goals simp
  have chB1 : Sym2.map (Nat.cast : ℕ → ZMod (m * 2)) s(2 * C + 1, 2 * B + 1) =
      Sym2.map (pt2 m 1) s((B : ZMod m), (C : ZMod m)) := by
    rw [lift_cast 1 (by omega) (by omega), Sym2.map_mk, Sym2.eq_swap]
  have memL3 : ∀ e, e ∈ cycleEdges L3 ↔
      ∃ e0 ∈ cycleEdges (N3 m A B C), Sym2.map (Nat.cast : ℕ → ZMod (m * 2)) e0 = e := by
    intro e; rw [hL3, cycleEdges_map, List.mem_map]
  -- every listed edge lies in E
  have hsubE : ∀ e ∈ edgesOf [La, Lb, L3], e ∈ E := by
    intro e he
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [hLa] at hec; exact ladder_sub pe1 hec
    · rw [hLb] at hec; exact ladder_sub pe2 hec
    · obtain ⟨e0, he0, rfl⟩ := (memL3 e).1 hec
      rcases (mem_N3 hA hAB hBC hCm).1 he0 with ⟨v, h1, h2, -, -, -, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [Sym2.map_mk]; exact step_mem h1 h2
      · rw [chA0]; exact lift_mem (by omega) c1mem
      · rw [chB1]; exact lift_mem (by omega) c2mem
      · rw [chB0]; exact lift_mem (by omega) c2mem
      · rw [chA1]; exact lift_mem (by omega) c1mem
  -- every edge of E is listed
  have inLa : ∀ e, e ∈ cycleEdges La → e ∈ edgesOf [La, Lb, L3] := fun e h =>
    mem_edgesOf.2 ⟨La, by simp, h⟩
  have inLb : ∀ e, e ∈ cycleEdges Lb → e ∈ edgesOf [La, Lb, L3] := fun e h =>
    mem_edgesOf.2 ⟨Lb, by simp, h⟩
  have inL3 : ∀ e0 ∈ cycleEdges (N3 m A B C),
      Sym2.map (Nat.cast : ℕ → ZMod (m * 2)) e0 ∈ edgesOf [La, Lb, L3] := fun e0 h =>
    mem_edgesOf.2 ⟨L3, by simp, (memL3 _).2 ⟨e0, h, rfl⟩⟩
  have mLa := fun e => (hLa ▸ mem_cycleEdges_ladder (pt2 m 0) (pt2 m 1) x1 y1 u1 (e := e) :
    e ∈ cycleEdges La ↔ _)
  have mLb := fun e => (hLb ▸ mem_cycleEdges_ladder (pt2 m 0) (pt2 m 1) x2 y2 u2 (e := e) :
    e ∈ cycleEdges Lb ↔ _)
  have vertA : ∀ c : ℕ, (c = 0 ∨ c = A) →
      s(pt2 m 0 (c : ZMod m), pt2 m 1 (c : ZMod m)) ∈ cycleEdges La := by
    intro c hc
    rcases Sym2.eq_iff.1 ch1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hc with rfl | rfl
    · rw [h0]; exact (mLa _).2 (Or.inr (Or.inl rfl))
    · rw [h1]; exact (mLa _).2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · rw [h0]; exact (mLa _).2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · rw [h1]; exact (mLa _).2 (Or.inr (Or.inl rfl))
  have vertB : ∀ c : ℕ, (c = B ∨ c = C) →
      s(pt2 m 0 (c : ZMod m), pt2 m 1 (c : ZMod m)) ∈ cycleEdges Lb := by
    intro c hc
    rcases Sym2.eq_iff.1 ch2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hc with rfl | rfl
    · rw [h0]; exact (mLb _).2 (Or.inr (Or.inl rfl))
    · rw [h1]; exact (mLb _).2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · rw [h0]; exact (mLb _).2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · rw [h1]; exact (mLb _).2 (Or.inr (Or.inl rfl))
  have vstep : ∀ c : ℕ, c < m → s(pt2 m 0 (c : ZMod m), pt2 m 1 (c : ZMod m)) =
      s(((2 * c : ℕ) : ZMod (m * 2)), ((2 * c + 1 : ℕ) : ZMod (m * 2))) := by
    intro c hc
    rw [pt2_natCast 0 hc, pt2_natCast 1 hc, Nat.add_zero]
  have hcovE : ∀ e ∈ E, e ∈ edgesOf [La, Lb, L3] := by
    intro e he
    rcases cases_E hp hpq hqm he with ⟨v, hv, rfl⟩ | ⟨r, hr, e', he', rfl⟩
    · by_cases h0 : v = 0
      · subst h0
        apply inLa
        have := vertA 0 (Or.inl rfl)
        rwa [vstep 0 (by omega)] at this
      by_cases h1 : v = 2 * A
      · subst h1
        apply inLa
        have := vertA A (Or.inr rfl)
        rwa [vstep A (by omega)] at this
      by_cases h2 : v = 2 * B
      · subst h2
        apply inLb
        have := vertB B (Or.inl rfl)
        rwa [vstep B (by omega)] at this
      by_cases h3 : v = 2 * C
      · subst h3
        apply inLb
        have := vertB C (Or.inr rfl)
        rwa [vstep C (by omega)] at this
      have := inL3 _ ((mem_N3 hA hAB hBC hCm).2 (Or.inl ⟨v, by omega, hv, h1, h2, h3, rfl⟩))
      rwa [Sym2.map_mk] at this
    · have hr' : r = 0 ∨ r = 1 := by omega
      rcases hcov e' he' with h | h
      · by_cases hch : e' = s(((0 : ℕ) : ZMod m), (A : ZMod m))
        · subst hch
          rcases hr' with rfl | rfl
          · rw [← chA0]; exact inL3 _ ((mem_N3 hA hAB hBC hCm).2 (Or.inr (Or.inl rfl)))
          · rw [← chA1]
            exact inL3 _ ((mem_N3 hA hAB hBC hCm).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · have hpe : e' ∈ pe (x1 :: (u1 ++ [y1])) := by
            rcases (mem_cycleEdges_split x1 y1 u1).1 ((iff1 e').2 h) with h' | h'
            · exact h'
            · exact absurd (h'.trans ch1.symm) hch
          apply inLa
          rcases hr' with rfl | rfl
          · exact (mLa _).2 (Or.inl ⟨e', hpe, rfl⟩)
          · exact (mLa _).2 (Or.inr (Or.inr (Or.inl ⟨e', hpe, rfl⟩)))
      · by_cases hch : e' = s((B : ZMod m), (C : ZMod m))
        · subst hch
          rcases hr' with rfl | rfl
          · rw [← chB0]
            exact inL3 _ ((mem_N3 hA hAB hBC hCm).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · rw [← chB1]
            exact inL3 _ ((mem_N3 hA hAB hBC hCm).2 (Or.inr (Or.inr (Or.inl rfl))))
        · have hpe : e' ∈ pe (x2 :: (u2 ++ [y2])) := by
            rcases (mem_cycleEdges_split x2 y2 u2).1 ((iff2 e').2 h) with h' | h'
            · exact h'
            · exact absurd (h'.trans ch2.symm) hch
          apply inLb
          rcases hr' with rfl | rfl
          · exact (mLb _).2 (Or.inl ⟨e', hpe, rfl⟩)
          · exact (mLb _).2 (Or.inr (Or.inr (Or.inl ⟨e', hpe, rfl⟩)))
  -- lengths and the count
  have lenA : La.length = m * 2 := by
    rw [hLa]; simp only [List.length_append, List.length_map, List.length_reverse]; omega
  have lenB : Lb.length = m * 2 := by
    rw [hLb]; simp only [List.length_append, List.length_map, List.length_reverse]; omega
  have len3 : L3.length = m * 2 := by
    rw [hL3, List.length_map, N3_length hA hAB hBC hCm]
  have hcard : E.card = m * 2 * 3 := by
    rw [hE, card_circulant, Finset.card_eq_three.2 ⟨1, p * 2, q * 2, by omega, by omega,
      by omega, rfl⟩]
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have hlenE : (edgesOf [La, Lb, L3]).length ≤ E.card := by
    rw [length_edgesOf, hcard]
    simp [lenA, lenB, len3]
    omega
  refine ⟨[La, Lb, L3], ⟨⟨?_, nodup_of_cover hsubE hcovE hlenE, hsubE⟩, hcovE⟩, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨hLa ▸ ladder_nodup nd1, by omega⟩
    · exact ⟨hLb ▸ ladder_nodup nd2, by omega⟩
    · refine ⟨?_, by omega⟩
      rw [hL3]
      refine List.Nodup.map_on ?_ (N3_nodup hA hAB hBC hCm)
      intro v hv w hw h
      exact cast_inj2 (N3_bounds hA hAB hBC hCm hv) (N3_bounds hA hAB hBC hCm hw) h
  · simp [lenA, lenB, len3]

end Core

/-- **Dean's normal form at `x = 2`, unconditional**: for `⟨{p, q}⟩_m` connected
(`0 < p < q`, `2q < m`, `gcd(p, q, m) = 1`), `⟨{1, 2p, 2q}⟩_{2m}` is three Hamilton cycles. -/
theorem x2 {m p q : ℕ} [NeZero m] (hp : 0 < p) (hpq : p < q) (hqm : 2 * q < m)
    (hg : Nat.gcd (Nat.gcd p q) m = 1) :
    ∃ cs : List (List (ZMod (m * 2))), IsDecomp (circulant (m * 2) {1, p * 2, q * 2}) cs ∧
      cs.map List.length = [m * 2, m * 2, m * 2] := by
  obtain ⟨H1, H2, hH, l1, l2⟩ :=
    bfm (n := m) (a := p) (b := q) (by omega) (by omega) (by omega) (by omega) hqm hg
  have n1 : H1.Nodup := (hH.isCycle H1 (by simp)).1
  have n2 : H2.Nodup := (hH.isCycle H2 (by simp)).1
  have hsub : ∀ e, e ∈ cycleEdges H1 ∨ e ∈ cycleEdges H2 → e ∈ circulant m {p, q} := by
    intro e he
    apply hH.subset e
    rw [mem_edgesOf]
    rcases he with he | he
    · exact ⟨H1, by simp, he⟩
    · exact ⟨H2, by simp, he⟩
  have hcov : ∀ e ∈ circulant m {p, q}, e ∈ cycleEdges H1 ∨ e ∈ cycleEdges H2 := by
    intro e he
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 (hH.cover e he)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inl hec
    · exact Or.inr hec
  have hch : s(((0 : ℕ) : ZMod m), (p : ZMod m)) ∈ circulant m {p, q} := by
    rw [mk_mem_circulant]
    refine ⟨?_, p, by simp, Or.inl (by rw [Nat.cast_zero, zero_add])⟩
    intro h
    have := eq_of_natCast_eq (n := m) (by omega) (by omega) h
    omega
  rcases hcov _ hch with h1 | h1
  · obtain ⟨B, C, hB, hBC, hC, h2⟩ := far_edge n2 l2 (P := p) (by omega)
    exact core hp hpq hqm n1 n2 l1 l2 hsub hcov hp hB hBC hC h1 h2
  · obtain ⟨B, C, hB, hBC, hC, h2⟩ := far_edge n1 l1 (P := p) (by omega)
    exact core hp hpq hqm n2 n1 l2 l1 (fun e he => hsub e he.symm)
      (fun e he => (hcov e he).symm) hp hB hBC hC h1 h2

end DeanX2
end Alspach
