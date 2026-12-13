module

public import Alspach.H4
public import Alspach.Langford.Main

@[expose] public section

/-!
# KS34: core API for V Lemma 11 (arXiv:1204.3709, §7.2, `3s4sandHamsforKn-S`)

V Lemma 11: for `S ∈ {{1,2,3,4}, {1,2,3,4,6}, {1,2,3,4,5,7}, {1,…,7}}`, `n ≥ 2 max S + 1`, `h ≥ 2`
and `3t + 4q + h = ⌊(n-1)/2⌋ - |S|`, `K_n - ⟨S⟩_n` has a `(3^{tn}, 4^{qn}, n^h)`-decomposition
(for even `n`: of `K_n - ⟨S⟩_n - F`, `F` a perfect matching), except possibly for `h = 2`,
`S = {1,…,7}` and `(n, t) ∈ {(25,1), (26,1), (31,2)}`.

This file fixes the shapes every later KS34 module uses and proves the pieces all cases share:

* `Plain n T L`: `⟨T⟩_n` decomposes into cycles whose length list is a permutation of `L`.
* `Dec n T L`: the same after removing `F` (empty for odd `n`, a perfect matching for even `n`).
* `shape n t q h = 3^{tn} 4^{qn} n^h`; `comp n S = {1, …, ⌊n/2⌋} \ S`, so that
  `⟨comp n S⟩_n = K_n - ⟨S⟩_n` (edge sets).
* Glue: `Plain.union`, `Dec.union_plain`, `Dec.of_plain_odd`, `Dec.of_mixed` (H4's output).
* One difference triple, `n` translates of a base triangle: `tri_sum` (`a + b = c`) and `tri_wrap`
  (`a + b + c = n`); pairs, units and Dean triples as Hamilton parts (`plain_pair`, `plain_unit`,
  `plain_dean`); the matching parts `dec_half`, `dec_c5r`, `dec_prism` for even `n`.
* `plain_of_triples`: a Langford-type partition (`Langford.Triples`) into difference
  triples gives a `(3^{mn})`-decomposition.
* `t = 0` of Lemma 11 for all four `S` (`case0_A` … `case0_D`, by H4 `lemma93` / `lemma94`).
* `Lemma11`: the statement the later KS34 modules prove.
-/

namespace Alspach
namespace KS34

open Finset

variable {n : ℕ} [NeZero n]

/-! ## Shapes -/

/-- `3^{tn} 4^{qn} n^h`. -/
def shape (n t q h : ℕ) : List ℕ :=
  List.replicate (t * n) 3 ++ List.replicate (q * n) 4 ++ List.replicate h n

/-- `⟨T⟩_n` decomposes into cycles with length list a permutation of `L`. -/
def Plain (n : ℕ) [NeZero n] (T : Finset ℕ) (L : List ℕ) : Prop :=
  ∃ cs : List (List (ZMod n)), IsDecomp (circulant n T) cs ∧ (cs.map List.length).Perm L

/-- V's decomposition with leave: `F ⊆ ⟨T⟩_n` is empty for odd `n` and a perfect matching for even
`n`, and `⟨T⟩_n - F` decomposes into cycles with length list a permutation of `L`. -/
def Dec (n : ℕ) [NeZero n] (T : Finset ℕ) (L : List ℕ) : Prop :=
  ∃ F : Finset (Sym2 (ZMod n)), ∃ cs : List (List (ZMod n)),
    F ⊆ circulant n T ∧ (n % 2 = 1 → F = ∅) ∧ (n % 2 = 0 → C5R.IsPM F) ∧
    IsDecomp (circulant n T \ F) cs ∧ (cs.map List.length).Perm L

/-- Differences usable in `ℤ_n`: `1 ≤ s ≤ n/2`. -/
def Good (n : ℕ) (T : Finset ℕ) : Prop := ∀ s ∈ T, 1 ≤ s ∧ 2 * s ≤ n

/-- `{1, …, ⌊n/2⌋} \ S`. -/
def comp (n : ℕ) (S : Finset ℕ) : Finset ℕ := Icc 1 (n / 2) \ S

theorem good_comp (S : Finset ℕ) : Good n (comp n S) := by
  intro s hs
  simp only [comp, mem_sdiff, mem_Icc] at hs
  omega

/-! ## Glue -/

theorem Plain.perm {T : Finset ℕ} {L L' : List ℕ} (h : Plain n T L) (hp : L.Perm L') :
    Plain n T L' := by
  obtain ⟨cs, hc, hl⟩ := h
  exact ⟨cs, hc, hl.trans hp⟩

theorem Dec.perm {T : Finset ℕ} {L L' : List ℕ} (h : Dec n T L) (hp : L.Perm L') : Dec n T L' := by
  obtain ⟨F, cs, a, b, c, d, hl⟩ := h
  exact ⟨F, cs, a, b, c, d, hl.trans hp⟩

theorem Plain.congr {T T' : Finset ℕ} {L : List ℕ} (h : Plain n T L) (hT : T = T') :
    Plain n T' L := hT ▸ h

theorem Dec.congr {T T' : Finset ℕ} {L : List ℕ} (h : Dec n T L) (hT : T = T') : Dec n T' L :=
  hT ▸ h

theorem plain_empty : Plain n ∅ [] :=
  ⟨[], by rw [circulant_empty]; exact isDecomp_nil, List.Perm.refl _⟩

theorem Plain.union {A B : Finset ℕ} {L M : List ℕ} (h1 : Plain n A L) (h2 : Plain n B M)
    (hAB : Disjoint A B) (hA : Good n A) (hB : Good n B) : Plain n (A ∪ B) (L ++ M) := by
  obtain ⟨cs, hc, hl⟩ := h1
  obtain ⟨ds, hd, hm⟩ := h2
  exact ⟨cs ++ ds, Gap.glue hc hd hAB hA hB, by rw [List.map_append]; exact hl.append hm⟩

theorem Dec.union_plain {A B : Finset ℕ} {L M : List ℕ} (h1 : Plain n A L) (h2 : Dec n B M)
    (hAB : Disjoint A B) (hA : Good n A) (hB : Good n B) : Dec n (A ∪ B) (L ++ M) := by
  obtain ⟨ds, hd, hl⟩ := h1
  obtain ⟨F, cs, hF, ho, he, hc, hm⟩ := h2
  obtain ⟨hF', hdec⟩ := H4.combine hA hB hAB hF hd hc
  exact ⟨F, ds ++ cs, hF', ho, he, hdec, by rw [List.map_append]; exact hl.append hm⟩

theorem Dec.of_plain_odd {T : Finset ℕ} {L : List ℕ} (hn : n % 2 = 1) (h : Plain n T L) :
    Dec n T L := by
  obtain ⟨cs, hc, hl⟩ := h
  exact ⟨∅, cs, Finset.empty_subset _, fun _ => rfl, fun h => absurd h (by omega),
    by rw [Finset.sdiff_empty]; exact hc, hl⟩

/-- H4's `(4^{qn}, n^h)` output is a `Dec`. -/
theorem Dec.of_mixed {T : Finset ℕ} {q h : ℕ} (hm : H4.Mixed n T q h) :
    Dec n T (List.replicate (q * n) 4 ++ List.replicate h n) := by
  obtain ⟨F, cs, a, b, c, d, hl⟩ := hm
  exact ⟨F, cs, a, b, c, d, by rw [hl]⟩

theorem Plain.of_quads {T : Finset ℕ} {q : ℕ} (hq : H4.Quads n T q) :
    Plain n T (List.replicate (q * n) 4) := by
  obtain ⟨cs, hc, hl⟩ := hq
  exact ⟨cs, hc, by rw [hl]⟩

/-! ## One difference triple: the `n` translates of a base triangle -/

theorem nodup3 {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) (h1 : x ≠ y) (h2 : x ≠ z)
    (h3 : y ≠ z) : [((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n), ((z : ℕ) : ZMod n)].Nodup := by
  have c1 := H4.ne_cast hx hy h1
  have c2 := H4.ne_cast hx hz h2
  have c3 := H4.ne_cast hy hz h3
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
  · intro hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    exacts [c1 hm, c2 hm]
  · intro hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    exact c3 hm

/-- A base triangle `(a, b, c)` whose three edges have the three differences of `S`. -/
theorem tri_core {S : Finset ℕ} (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s < n) (hcard : S.card = 3)
    {a b c : ZMod n} (hnd : [a, b, c].Nodup) {d1 d2 d3 : ℕ}
    (hmem : ∀ s ∈ S, s = d1 ∨ s = d2 ∨ s = d3) (m1 : d1 ∈ S) (m2 : d2 ∈ S) (m3 : d3 ∈ S)
    (e1 : b = a + (d1 : ZMod n) ∨ a = b + (d1 : ZMod n))
    (e2 : c = b + (d2 : ZMod n) ∨ b = c + (d2 : ZMod n))
    (e3 : a = c + (d3 : ZMod n) ∨ c = a + (d3 : ZMod n)) :
    Plain n S (List.replicate n 3) := by
  have hce : cycleEdges [a, b, c] = [s(a, b), s(b, c), s(c, a)] := rfl
  have nab : a ≠ b := by rintro rfl; simp at hnd
  have nbc : b ≠ c := by rintro rfl; simp at hnd
  have nca : c ≠ a := by rintro rfl; simp at hnd
  have edge : ∀ {u v : ZMod n} {k : ℕ}, u ≠ v → k ∈ S →
      (v = u + (k : ZMod n) ∨ u = v + (k : ZMod n)) → s(u, v) ∈ circulant n S :=
    fun hne hk he => mk_mem_circulant.2 ⟨hne, _, hk, he⟩
  have hin : ∀ e ∈ cycleEdges [a, b, c], e ∈ circulant n S := by
    rw [hce]
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact edge nab m1 e1
    · exact edge nbc m2 e2
    · exact edge nca m3 e3
  have hcov : ∀ s ∈ S, ∃ y : ZMod n, s(y, y + (s : ZMod n)) ∈ cycleEdges [a, b, c] := by
    intro s hs
    rw [hce]
    rcases hmem s hs with rfl | rfl | rfl
    · exact H4.cov_of (by simp) e1
    · exact H4.cov_of (by simp) e2
    · exact H4.cov_of (by simp) e3
  refine ⟨orbit [a, b, c], isDecomp_orbit ⟨hnd, by simp⟩ hS (by simp [hcard]) hin hcov, ?_⟩
  rw [map_length_orbit] <;> exact List.Perm.refl _

theorem card3 {a b c : ℕ} (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset ℕ).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
    Finset.card_singleton]

/-- A difference triple `a + b = c`: base triangle `(0, a, a + b)`. -/
theorem tri_sum {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hc : a + b = c) (hn : 2 * c < n) :
    Plain n {a, b, c} (List.replicate n 3) := by
  refine tri_core (d1 := a) (d2 := b) (d3 := c) ?_ (card3 hab (by omega))
    (nodup3 (x := 0) (y := a) (z := a + b) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    ?_ (by simp) (by simp) (by simp) (Or.inl (by simp)) (Or.inl (Nat.cast_add a b))
    (Or.inr (by rw [← hc]; simp))
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega

/-- A modulo `n` difference triple `a + b + c = n`: base triangle `(0, a, a + b)`. -/
theorem tri_wrap {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hsum : a + b + c = n)
    (hn : 2 * c < n) : Plain n {a, b, c} (List.replicate n 3) := by
  have h3 : ((0 : ℕ) : ZMod n) = ((a + b : ℕ) : ZMod n) + ((c : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, hsum, ZMod.natCast_self, Nat.cast_zero]
  refine tri_core (d1 := a) (d2 := b) (d3 := c) ?_ (card3 hab hbc)
    (nodup3 (x := 0) (y := a) (z := a + b) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    ?_ (by simp) (by simp) (by simp) (Or.inl (by simp)) (Or.inl (Nat.cast_add a b)) (Or.inl h3)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega

/-! ## Hamilton parts -/

/-- A unit `a`: `⟨{a}⟩_n` is one Hamilton cycle. -/
theorem plain_unit {a : ℕ} (hn : 3 ≤ n) (ha : a < n) (hu : Nat.Coprime a n) :
    Plain n {a} [n] := by
  obtain ⟨l, hl, hlen⟩ := DeanV.ham_unit (n := n) hn ha hu
  exact ⟨[l], hl, by simp [hlen]⟩

/-- A connected pair (Theorem 87, `Alspach.bfm`): two Hamilton cycles. -/
theorem plain_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ha2 : 2 * a < n)
    (hb2 : 2 * b < n) (hg : Nat.gcd (Nat.gcd a b) n = 1) : Plain n {a, b} [n, n] := by
  obtain ⟨H1, H2, hd, h1, h2⟩ := bfm (n := n) ha hb hab ha2 hb2 hg
  exact ⟨[H1, H2], hd, by simp [h1, h2]⟩

/-- A Dean triple (Theorem 89 in the unconditional form `DeanV.dean_le2`): three Hamilton cycles. -/
theorem plain_dean {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hc2 : 2 * c < n) (hu : Nat.Coprime a n)
    (hx : Nat.gcd (Nat.gcd b c) n ≤ 2) : Plain n {a, b, c} [n, n, n] := by
  obtain ⟨cs, hd, hl⟩ := DeanV.dean_le2 (n := n) ha hb hc hab hac hbc ha2 hb2 hc2 hu hx
  exact ⟨cs, hd, by rw [hl]⟩

/-- A difference quadruple `a + d = b + c` (H4 `quad_sum`): one `(4^n)`-decomposition. -/
theorem plain_quad {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : 2 * d < n) (hsum : a + d = b + c) : Plain n {a, b, c, d} (List.replicate n 4) :=
  (Plain.of_quads (H4.quad_sum ha hab hbc hcd hd hsum)).perm (by simp)

/-- `n` even: `⟨{n/2}⟩_n` is a perfect matching, so `Dec n {n/2} []`. -/
theorem dec_half (hn : n % 2 = 0) : Dec n {n / 2} [] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k * 2 := ⟨n / 2, by omega⟩
  have hk : k * 2 / 2 = k := by omega
  rw [hk]
  haveI : NeZero k := ⟨by have := NeZero.ne (k * 2); omega⟩
  refine ⟨circulant (k * 2) {k}, [], Finset.Subset.refl _, fun h => absurd h (by omega),
    fun _ => C5R.isPM_half, ?_, List.Perm.refl _⟩
  rw [Finset.sdiff_self]
  exact isDecomp_nil

/-- `n` even, Theorem 88 (`C5R.c5r`): `⟨{a, b, n/2}⟩_n` is a perfect matching and two Hamilton
cycles. -/
theorem dec_c5r {a b : ℕ} (hn : n % 2 = 0) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hg : Nat.gcd (Nat.gcd a b) (n / 2) = 1) :
    Dec n {a, b, n / 2} [n, n] := by
  obtain ⟨F, H1, H2, hF, hPM, hd, h1, h2⟩ := C5R.c5r (n := n) hn ha hb hab ha2 hb2 hg
  exact ⟨F, [H1, H2], hF, fun h => absurd h (by omega), fun _ => hPM, hd, by simp [h1, h2]⟩

/-- `n = 2c + 2` (`BM31.prism`): `⟨{c, c + 1}⟩_n` is a Hamilton cycle plus a perfect matching. -/
theorem dec_prism {c : ℕ} (hc : 1 ≤ c) (hn : n = 2 * c + 2) : Dec n {c, c + 1} [n] := by
  obtain ⟨l, hl, hP, hu⟩ := BM31.prism (n := n) c hc hn
  refine ⟨leave _ [l], [l], leave_subset, fun h => absurd h (by omega),
    fun _ => H4.pm_of_unique leave_subset (fun e he => (mem_circulant.1 he).1) hu,
    H4.decomp_sdiff_leave hP, by simp [hl]⟩

/-! ## Langford-type partitions into difference triples -/

/-- The `j`-th member (`j = 0, 1, 2`) of the `i`-th triple `{i, x i, y i}`. -/
def slot (x y : ℕ → ℕ) (p : ℕ × Fin 3) : ℕ :=
  if p.2.val = 0 then p.1 else if p.2.val = 1 then x p.1 else y p.1

/-- The union of the triples `{i, x i, y i}`, `d ≤ i < d + k`. -/
def tunion (d k : ℕ) (x y : ℕ → ℕ) : Finset ℕ :=
  ((Ico d (d + k)) ×ˢ (univ : Finset (Fin 3))).image (slot x y)

theorem mem_tunion {d k : ℕ} {x y : ℕ → ℕ} {v : ℕ} :
    v ∈ tunion d k x y ↔ ∃ i, d ≤ i ∧ i < d + k ∧ (v = i ∨ v = x i ∨ v = y i) := by
  simp only [tunion, mem_image, mem_product, mem_Ico, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨h1, h2⟩, rfl⟩
    refine ⟨i, h1, h2, ?_⟩
    fin_cases j <;> simp [slot]
  · rintro ⟨i, h1, h2, h | h | h⟩
    · exact ⟨i, 0, ⟨h1, h2⟩, by simp [slot, h]⟩
    · exact ⟨i, 1, ⟨h1, h2⟩, by simp [slot, h]⟩
    · exact ⟨i, 2, ⟨h1, h2⟩, by simp [slot, h]⟩

theorem tunion_succ (d k : ℕ) (x y : ℕ → ℕ) :
    tunion d (k + 1) x y = tunion d k x y ∪ {d + k, x (d + k), y (d + k)} := by
  ext v
  rw [mem_union, mem_tunion, mem_tunion]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, h1, h2, h⟩
    rcases Nat.lt_or_ge i (d + k) with hi | hi
    · exact Or.inl ⟨i, h1, hi, h⟩
    · have : i = d + k := by omega
      subst this
      exact Or.inr h
  · rintro (⟨i, h1, h2, h⟩ | h)
    · exact ⟨i, h1, by omega, h⟩
    · exact ⟨d + k, by omega, by omega, h⟩

/-- **LANG bridge.** A partition of `S` into the difference triples `{i, x i, y i}`
(`i + x i = y i`, `d ≤ i < d + m`, `d ≥ 1`) with `2 s < n` on `S` gives a `(3^{mn})`-decomposition
of `⟨S⟩_n`. -/
theorem plain_of_triples {d m : ℕ} {S : Finset ℕ} (hT : Langford.Triples d m S) (hd : 1 ≤ d)
    (hS : ∀ s ∈ S, 2 * s < n) : Plain n S (List.replicate (m * n) 3) := by
  obtain ⟨x, y, hcard, hsum, hmem⟩ := hT
  have hSe : S = tunion d m x y := by
    ext v; rw [hmem, mem_tunion]
  -- the `3m` slots are pairwise distinct: the image of a `3m`-set has `3m` elements
  have hinj : Set.InjOn (slot x y) ↑((Ico d (d + m)) ×ˢ (univ : Finset (Fin 3))) := by
    apply Finset.injOn_of_card_image_eq
    show (tunion d m x y).card = _
    rw [← hSe, hcard, card_product, Nat.card_Ico, card_univ, Fintype.card_fin]
    omega
  have dom : ∀ i, d ≤ i → i < d + m → ∀ j : Fin 3,
      (i, j) ∈ (Ico d (d + m)) ×ˢ (univ : Finset (Fin 3)) := fun i h1 h2 j => by
    simp only [mem_product, mem_Ico, mem_univ, and_true]; exact ⟨h1, h2⟩
  have ne : ∀ i, d ≤ i → i < d + m → ∀ j j' : Fin 3, j ≠ j' → slot x y (i, j) ≠ slot x y (i, j') :=
    fun i h1 h2 j j' hjj' heq => hjj' (Prod.ext_iff.1
      (hinj (Finset.mem_coe.2 (dom i h1 h2 j)) (Finset.mem_coe.2 (dom i h1 h2 j')) heq)).2
  have ne2 : ∀ i i', d ≤ i → i < d + m → d ≤ i' → i' < d + m → i ≠ i' → ∀ j j' : Fin 3,
      slot x y (i, j) ≠ slot x y (i', j') := fun i i' h1 h2 h1' h2' hii' j j' heq =>
    hii' (Prod.ext_iff.1
      (hinj (Finset.mem_coe.2 (dom i h1 h2 j)) (Finset.mem_coe.2 (dom i' h1' h2' j')) heq)).1
  have hgood : ∀ k, k ≤ m → ∀ s ∈ tunion d k x y, 1 ≤ s ∧ 2 * s < n := by
    intro k hk s hs
    obtain ⟨i, h1, h2, h⟩ := mem_tunion.1 hs
    have hsS : s ∈ S := by rw [hSe, mem_tunion]; exact ⟨i, h1, by omega, h⟩
    refine ⟨?_, hS s hsS⟩
    have h02 : i ≠ y i := ne i h1 (by omega) 0 2 (by decide)
    have hs' := hsum i h1 (by omega)
    rcases h with rfl | rfl | rfl <;> omega
  have key : ∀ k, k ≤ m → Plain n (tunion d k x y) (List.replicate (k * n) 3) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : tunion d 0 x y = ∅ := by
        ext v
        simp only [notMem_empty, iff_false]
        rw [mem_tunion]
        rintro ⟨i, h1, h2, -⟩
        omega
      rw [this, Nat.zero_mul, List.replicate_zero]
      exact plain_empty
    | succ k ih =>
      intro hk
      have i1 : d ≤ d + k := by omega
      have i2 : d + k < d + m := by omega
      have h01 : d + k ≠ x (d + k) := ne (d + k) i1 i2 0 1 (by decide)
      have h02 : d + k ≠ y (d + k) := ne (d + k) i1 i2 0 2 (by decide)
      have hs' := hsum (d + k) i1 i2
      have hy : 2 * y (d + k) < n := hS _ (by rw [hSe, mem_tunion]; exact ⟨d + k, i1, i2, by simp⟩)
      have htri : Plain n {d + k, x (d + k), y (d + k)} (List.replicate n 3) := by
        rcases Nat.lt_or_gt_of_ne h01 with hlt | hlt
        · exact tri_sum (by omega) hlt hs' hy
        · have := tri_sum (n := n) (a := x (d + k)) (b := d + k) (c := y (d + k)) (by omega) hlt
            (by omega) hy
          exact this.congr (Finset.insert_comm _ _ _)
      have hdisj : Disjoint (tunion d k x y) {d + k, x (d + k), y (d + k)} := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨i, g1, g2, h⟩ := mem_tunion.1 hv
        have hne : i ≠ d + k := by omega
        simp only [mem_insert, mem_singleton] at hv'
        have e : ∃ j : Fin 3, v = slot x y (i, j) := by
          rcases h with h | h | h
          exacts [⟨0, by simp [slot, h]⟩, ⟨1, by simp [slot, h]⟩, ⟨2, by simp [slot, h]⟩]
        have e' : ∃ j : Fin 3, v = slot x y (d + k, j) := by
          rcases hv' with h | h | h
          exacts [⟨0, by simp [slot, h]⟩, ⟨1, by simp [slot, h]⟩, ⟨2, by simp [slot, h]⟩]
        obtain ⟨j, hj⟩ := e
        obtain ⟨j', hj'⟩ := e'
        exact ne2 i (d + k) g1 (by omega) i1 i2 hne j j' (hj.symm.trans hj')
      have hu := (ih (by omega)).union htri hdisj
        (fun s hs => by have := hgood k (by omega) s hs; omega)
        (fun s hs => by
          have : s ∈ tunion d (k + 1) x y := by rw [tunion_succ]; exact mem_union_right _ hs
          have := hgood (k + 1) hk s this; omega)
      rw [← tunion_succ] at hu
      exact hu.perm (by rw [Nat.add_mul, Nat.one_mul, List.replicate_add] <;> exact List.Perm.refl _)
  rw [hSe]
  exact key m le_rfl

/-! ## The statement of V Lemma 11 -/

/-- The four connection sets of V Lemma 11. -/
def sets11 : List (Finset ℕ) :=
  [{1, 2, 3, 4}, {1, 2, 3, 4, 6}, {1, 2, 3, 4, 5, 7}, {1, 2, 3, 4, 5, 6, 7}]

/-- V's possible exceptions: `h = 2`, `S = {1,…,7}`, `(n, t) ∈ {(25,1), (26,1), (31,2)}`. -/
def Exception11 (S : Finset ℕ) (n t h : ℕ) : Prop :=
  h = 2 ∧ S = {1, 2, 3, 4, 5, 6, 7} ∧ (((n = 25 ∨ n = 26) ∧ t = 1) ∨ (n = 31 ∧ t = 2))

/-- **V Lemma 11** (`3s4sandHamsforKn-S`), on `⟨comp n S⟩_n = K_n - ⟨S⟩_n`. -/
def Lemma11 : Prop :=
  ∀ (n : ℕ) [NeZero n] (S : Finset ℕ) (t q h : ℕ), S ∈ sets11 → (∀ s ∈ S, 2 * s + 1 ≤ n) →
    2 ≤ h → 3 * t + 4 * q + h = (n - 1) / 2 - S.card → ¬ Exception11 S n t h →
    Dec n (comp n S) (shape n t q h)

/-! ## `t = 0` (all four `S`): H4 Lemmas 93 and 94 -/

theorem shape_zero (n q h : ℕ) :
    shape n 0 q h = List.replicate (q * n) 4 ++ List.replicate h n := by
  simp [shape]

/-- Case A, `t = 0`: `comp n {1,2,3,4} = {5, …, ⌊n/2⌋}` (Lemma 93). -/
theorem case0_A {q h : ℕ} (hn : 9 ≤ n) (h2 : 2 ≤ h) (hs : 4 * q + h = (n - 1) / 2 - 4) :
    Dec n (comp n {1, 2, 3, 4}) (shape n 0 q h) := by
  have hm := H4.lemma93 (n := n) (h := h) (q := q) (by omega) (by omega)
  rw [shape_zero]
  refine (Dec.of_mixed hm).congr ?_
  ext s
  simp only [comp, mem_Icc, mem_sdiff, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

/-- Case B, `t = 0`: `comp n {1,2,3,4,6} = {5} ∪ {7, …, ⌊n/2⌋}` (Lemma 94). -/
theorem case0_B {q h : ℕ} (hn : 13 ≤ n) (h2 : 2 ≤ h) (hs : 4 * q + h = (n - 1) / 2 - 5) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n 0 q h) := by
  have hm := H4.lemma94 (n := n) (h := h) (q := q) (by omega) (by omega)
    (fun h0 => by omega) (fun h1 => by omega)
  rw [shape_zero]
  refine (Dec.of_mixed hm).congr ?_
  ext s
  simp only [comp, mem_Icc, mem_sdiff, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

/-- Case C, `t = 0`: `comp n {1,2,3,4,5,7} = {6} ∪ {8, …, ⌊n/2⌋}` (Lemma 94). -/
theorem case0_C {q h : ℕ} (hn : 15 ≤ n) (h2 : 2 ≤ h) (hs : 4 * q + h = (n - 1) / 2 - 6) :
    Dec n (comp n {1, 2, 3, 4, 5, 7}) (shape n 0 q h) := by
  have hm := H4.lemma94 (n := n) (h := h) (q := q) (by omega) (by omega)
    (fun h0 => by omega) (fun h1 => by omega)
  rw [shape_zero]
  refine (Dec.of_mixed hm).congr ?_
  ext s
  simp only [comp, mem_Icc, mem_sdiff, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

/-- Case D, `t = 0`: `comp n {1,…,7} = {8, …, ⌊n/2⌋}` (Lemma 93). -/
theorem case0_D {q h : ℕ} (hn : 15 ≤ n) (h2 : 2 ≤ h) (hs : 4 * q + h = (n - 1) / 2 - 7) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n 0 q h) := by
  have hm := H4.lemma93 (n := n) (h := h) (q := q) (by omega) (by omega)
  rw [shape_zero]
  refine (Dec.of_mixed hm).congr ?_
  ext s
  simp only [comp, mem_Icc, mem_sdiff, mem_insert, mem_singleton]
  constructor <;> intro hx <;> omega

end KS34
end Alspach
