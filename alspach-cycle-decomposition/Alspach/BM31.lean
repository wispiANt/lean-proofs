module

public import Alspach.BFMOdd

@[expose] public section

/-!
# BM31: Bryant-Maenhaut 2004, Lemma 3.1, in the form V (arXiv:1204.3709) uses it

V, Lemma 10 ([26], Lemma 3.1): if `1 ≤ h ≤ ⌊(n-1)/2⌋`, there is an `(n^h)`-decomposition of
`K_n - ⟨{1, ..., ⌊(n-1)/2⌋ - h}⟩_n`. In V (§2) an `(M)`-decomposition of an odd graph also
contains a perfect matching; so for even `n` the statement is: `h` Hamilton cycles plus a
perfect matching (the leave of the packing).

`bm31_circ` builds exactly this, on the circulant `⟨{m+1-h, …, ⌊n/2⌋}⟩_n`: the `h` cycles have length
`n`, they pack `K_n - ⟨{1..⌊(n-1)/2⌋-h}⟩_n`; for odd `n` they decompose it, for even `n` every
vertex has degree 1 in the leave.

Proof (as in Bryant-Maenhaut, with `m = ⌊(n-1)/2⌋`): the remaining differences are
`{m+1-h, ..., n/2}`. Consecutive pairs `{s, s+1}` with `2(s+1) < n` give two Hamilton cycles each
by `Alspach.bfm`. What is left over:
* `n = 2m+1`, `h` odd: `⟨{m}⟩_n`, one Hamilton cycle (`single_odd`);
* `n = 2c+2`, `h` even: `⟨{c+1}⟩_n`, a perfect matching (`half_matching`);
* `n = 2c+2`, `h` odd: `⟨{c, c+1}⟩_n`, one Hamilton cycle and a perfect matching leave (`prism`).
-/

namespace Alspach
namespace BM31

open Finset

variable {n : ℕ} [NeZero n]

/-! ## Small helpers -/

theorem natCast_ne {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) :=
  fun h => hab (eq_of_natCast_eq ha hb h)

/-- An edge between two residues given as naturals below `n`. -/
theorem edge_nat {S : Finset ℕ} {x y s : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (hs : s ∈ S) (h : x = y + s ∨ y = x + s ∨ x + n = y + s ∨ y + n = x + s) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n S := by
  rw [mk_mem_circulant]
  refine ⟨natCast_ne hx hy hxy, s, hs, ?_⟩
  rcases h with h | h | h | h
  · right; rw [h]; push_cast; ring
  · left; rw [h]; push_cast; ring
  · right
    have h2 := congrArg (Nat.cast : ℕ → ZMod n) h
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at h2
    exact h2
  · left
    have h2 := congrArg (Nat.cast : ℕ → ZMod n) h
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at h2
    exact h2

theorem gidx {V : Type*} {l : List V} {i j : ℕ} (h : i = j) (hi : i < l.length)
    (hj : j < l.length) : l[i] = l[j] := by
  subst h; rfl

/-- `deg L v = 1` from a unique partner. -/
theorem deg_eq_one {V : Type*} [DecidableEq V] {L : Finset (Sym2 V)} {v : V}
    (h : ∃! w, s(v, w) ∈ L) : deg L v = 1 := by
  obtain ⟨w, hw, hu⟩ := h
  unfold deg
  rw [Finset.card_eq_one]
  refine ⟨s(v, w), ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hv⟩
    have hs := Sym2.other_spec hv
    rw [← hs] at he ⊢
    rw [hu _ he]
  · rintro rfl
    exact ⟨hw, Sym2.mem_mk_left v w⟩

/-! ## Hamilton cycles from a bijection of `[0, n)` -/

/-- The cycle `f 0, f 1, ..., f (n-1)` in `ZMod n`. -/
def hl (n : ℕ) (f : ℕ → ℕ) : List (ZMod n) :=
  (List.range n).map (fun i => ((f i : ℕ) : ZMod n))

theorem hl_length (f : ℕ → ℕ) : (hl n f).length = n := by simp [hl]

theorem hl_cycle {f : ℕ → ℕ} (hn : 3 ≤ n) (hlt : ∀ i < n, f i < n)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) : IsCycleList (hl n f) := by
  refine ⟨?_, by rw [hl_length]; exact hn⟩
  unfold hl
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  exact hinj i hi j hj (eq_of_natCast_eq (hlt i hi) (hlt j hj) h)

theorem hl_sub {f : ℕ → ℕ} {E : Finset (Sym2 (ZMod n))}
    (hE : ∀ i < n, s(((f i : ℕ) : ZMod n), ((f ((i + 1) % n) : ℕ) : ZMod n)) ∈ E) :
    ∀ e ∈ cycleEdges (hl n f), e ∈ E := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 he
  have hi' : i < n := by rwa [hl_length] at hi
  simpa [hl] using hE i hi'

theorem edgesOf_single {V : Type*} [DecidableEq V] (l : List V) :
    edgesOf [l] = cycleEdges l := by simp [edgesOf]

/-- A Hamilton cycle (length `n`) inside `E` with `|E| = n` decomposes `E`. -/
theorem decomp_of_card {l : List (ZMod n)} {E : Finset (Sym2 (ZMod n))} (hl : IsCycleList l)
    (hlen : l.length = n) (hsub : ∀ e ∈ cycleEdges l, e ∈ E) (hcard : E.card = n) :
    IsDecomp E [l] := by
  refine ⟨⟨by simpa using hl, by rw [edgesOf_single]; exact nodup_cycleEdges hl, ?_⟩, ?_⟩
  · intro e he; rw [edgesOf_single] at he; exact hsub e he
  · have hF : (cycleEdges l).toFinset ⊆ E := fun e he => hsub e (List.mem_toFinset.1 he)
    have hc : E.card ≤ (cycleEdges l).toFinset.card := by
      rw [List.toFinset_card_of_nodup (nodup_cycleEdges hl), length_cycleEdges, hlen, hcard]
    have heq := Finset.eq_of_subset_of_card_le hF hc
    intro e he
    rw [edgesOf_single]
    rw [← heq] at he
    exact List.mem_toFinset.1 he

/-! ## The two neighbours of a vertex on a cycle -/

theorem cyc_nbr {V : Type*} [DecidableEq V] {l : List V} (hl : IsCycleList l) {i p : ℕ}
    (hi : i < l.length) (hp : p < l.length) (hpi : (p + 1) % l.length = i) {x : V}
    (h : s(l[i], x) ∈ cycleEdges l) :
    x = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∨ x = l[p] := by
  obtain ⟨hnd, h3⟩ := hl
  obtain ⟨j, hj, he⟩ := mem_cycleEdges.1 h
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := nodup_getElem_inj hnd hi hj h1
    subst this
    exact Or.inl h2
  · right
    have e := nodup_getElem_inj hnd hi _ h1
    rw [h2]
    apply gidx
    rw [succ_mod_eq hj] at e
    rw [succ_mod_eq hp] at hpi
    split_ifs at e hpi <;> omega

/-- Pure logic: three distinct values, two of them taken, exactly one remains. -/
theorem pick3 {V : Type*} {a b c q r : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hq : q = a ∨ q = b ∨ q = c) (hr : r = a ∨ r = b ∨ r = c) (hqr : q ≠ r) :
    ∃! w, (w = a ∨ w = b ∨ w = c) ∧ w ≠ q ∧ w ≠ r := by
  have ex : ∃ w, (w = a ∨ w = b ∨ w = c) ∧ w ≠ q ∧ w ≠ r := by
    by_contra hne
    push_neg at hne
    have ha := hne a (Or.inl rfl)
    have hb := hne b (Or.inr (Or.inl rfl))
    have hc := hne c (Or.inr (Or.inr rfl))
    rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      first
      | (simp_all; done)
      | exact absurd (hc (fun h => hac h.symm)) (fun h => hbc h.symm)
      | exact absurd (hc (fun h => hbc h.symm)) (fun h => hac h.symm)
      | grind
  obtain ⟨w, hw⟩ := ex
  refine ⟨w, hw, ?_⟩
  obtain ⟨hw, hwq, hwr⟩ := hw
  rintro w' ⟨hw', hwq', hwr'⟩
  rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;> simp_all

/-- A Hamilton cycle in a 3-regular edge set leaves a perfect matching. -/
theorem leave_matching {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}
    {l : List V} (hl : IsCycleList l) (hlen : l.length = Fintype.card V)
    (hsub : ∀ e ∈ cycleEdges l, e ∈ E)
    (hE : ∀ v, ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, s(v, x) ∈ E ↔ (x = a ∨ x = b ∨ x = c))
    (v : V) : ∃! w, s(v, w) ∈ leave E [l] := by
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := hE v
  have huniv : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hl.1, hlen])
  have hv : v ∈ l := List.mem_toFinset.1 (huniv ▸ Finset.mem_univ v)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have h3 := hl.2
  obtain ⟨p, hp, hpi⟩ : ∃ p, p < l.length ∧ (p + 1) % l.length = i := by
    by_cases h0 : i = 0
    · refine ⟨l.length - 1, by omega, ?_⟩
      rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self, h0]
    · exact ⟨i - 1, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  have hq : s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges l :=
    mem_cycleEdges.2 ⟨i, hi, rfl⟩
  have hr : s(l[i], l[p]) ∈ cycleEdges l := by
    refine mem_cycleEdges.2 ⟨p, hp, ?_⟩
    rw [Sym2.eq_swap]
    congr 1
    exact gidx hpi.symm _ _
  have hqr : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) ≠ l[p] := by
    intro h
    have e := nodup_getElem_inj hl.1 _ _ h
    rw [succ_mod_eq hi] at e
    rw [succ_mod_eq hp] at hpi
    split_ifs at e hpi <;> omega
  have hleave : ∀ x, s(l[i], x) ∈ leave E [l] ↔ (x = a ∨ x = b ∨ x = c) ∧
      x ≠ l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∧ x ≠ l[p] := by
    intro x
    rw [mem_leave, edgesOf_single, hN]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_, ?_⟩
      · rintro rfl; exact hn hq
      · rintro rfl; exact hn hr
    · rintro ⟨hx, h1, h2⟩
      refine ⟨hx, fun h => ?_⟩
      rcases cyc_nbr hl hi hp hpi h with h | h
      · exact h1 h
      · exact h2 h
  obtain ⟨w, hw, hu⟩ := pick3 hab hac hbc ((hN _).1 (hsub _ hq)) ((hN _).1 (hsub _ hr)) hqr
  exact ⟨w, (hleave w).2 hw, fun y hy => hu y ((hleave y).1 hy)⟩

/-! ## Consecutive pairs via BFM -/

theorem gcd_succ (x : ℕ) : Nat.gcd x (x + 1) = 1 := by
  have h1 := Nat.gcd_dvd_left x (x + 1)
  have h2 := Nat.gcd_dvd_right x (x + 1)
  exact Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2)

/-- `⟨{a, ..., a + 2t - 1}⟩_n` splits into `2t` Hamilton cycles. -/
theorem pairs (a t : ℕ) (ha : 1 ≤ a) (hlt : 2 * (a + 2 * t) < n + 2) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n (Finset.Ico a (a + 2 * t))) cs ∧
      cs.length = 2 * t ∧ ∀ c ∈ cs, c.length = n := by
  induction t with
  | zero =>
    refine ⟨[], ?_, rfl, by simp⟩
    simpa using (isDecomp_nil : IsDecomp (∅ : Finset (Sym2 (ZMod n))) [])
  | succ t ih =>
    obtain ⟨cs, hcs, hl, hlen⟩ := ih (by omega)
    obtain ⟨H1, H2, hH, h1, h2⟩ := bfm (n := n) (a := a + 2 * t) (b := a + 2 * t + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [gcd_succ, Nat.gcd_one_left])
    have hset : Finset.Ico a (a + 2 * (t + 1)) =
        Finset.Ico a (a + 2 * t) ∪ {a + 2 * t, a + 2 * t + 1} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    refine ⟨cs ++ [H1, H2], ?_, by simp [hl]; ring, ?_⟩
    · rw [hset, circulant_union]
      refine hcs.append hH (disjoint_circulant ?_ ?_ ?_)
      · rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hx'
        omega
      · intro s hs; simp only [Finset.mem_Ico] at hs; omega
      · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hlen c hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact h1
        · exact h2

/-! ## `⟨{m}⟩_{2m+1}`: one Hamilton cycle `0, m+1, 1, m+2, 2, ..., m` -/

def fo (m i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else i / 2 + m + 1

theorem single_odd (m : ℕ) (hm : 1 ≤ m) (hn : n = 2 * m + 1) :
    ∃ l : List (ZMod n), IsDecomp (circulant n {m}) [l] ∧ l.length = n := by
  have hlt : ∀ i < n, fo m i < n := by
    intro i hi; unfold fo; split_ifs <;> omega
  have hinj : ∀ i < n, ∀ j < n, fo m i = fo m j → i = j := by
    intro i hi j hj h; unfold fo at h; split_ifs at h <;> omega
  have hcyc := hl_cycle (n := n) (by omega) hlt hinj
  have hsub : ∀ e ∈ cycleEdges (hl n (fo m)), e ∈ circulant n {m} := by
    apply hl_sub
    intro i hi
    rw [succ_mod_eq hi]
    split_ifs with h
    · refine edge_nat (hlt i hi) (hlt 0 (by omega)) ?_ (Finset.mem_singleton_self m) ?_ <;>
        unfold fo <;> split_ifs <;> omega
    · refine edge_nat (hlt i hi) (hlt (i + 1) (by omega)) ?_ (Finset.mem_singleton_self m)
        ?_ <;> unfold fo <;> split_ifs <;> omega
  exact ⟨_, decomp_of_card hcyc (hl_length _) hsub
    (card_circulant_singleton hm (by omega)), hl_length _⟩

/-! ## `⟨{c+1}⟩_{2c+2}` is a perfect matching -/

theorem half_matching (c : ℕ) (hn : n = 2 * c + 2) (v : ZMod n) :
    ∃! w, s(v, w) ∈ circulant n {c + 1} := by
  have hne : ((c + 1 : ℕ) : ZMod n) ≠ 0 := by
    have := natCast_ne (n := n) (a := c + 1) (b := 0) (by omega) (by omega) (by omega)
    simpa using this
  have h2 : ((c + 1 : ℕ) : ZMod n) + ((c + 1 : ℕ) : ZMod n) = 0 := by
    have : ((2 * c + 2 : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
    push_cast at this ⊢
    linear_combination this
  refine ⟨v + ((c + 1 : ℕ) : ZMod n), ?_, ?_⟩
  · show s(v, v + ((c + 1 : ℕ) : ZMod n)) ∈ circulant n {c + 1}
    rw [mk_mem_circulant]
    refine ⟨fun h => hne ?_, c + 1, Finset.mem_singleton_self _, Or.inl rfl⟩
    linear_combination -h
  · intro y hy
    rw [mk_mem_circulant] at hy
    obtain ⟨_, s, hs, h | h⟩ := hy
    · rw [Finset.mem_singleton] at hs; subst hs; exact h
    · rw [Finset.mem_singleton] at hs; subst hs
      linear_combination -h - h2

/-! ## `⟨{c, c+1}⟩_{2c+2}`: a Hamilton cycle whose leave is a perfect matching -/

/-- With `k = c + 1`: first `u_i = i + k [i even]` for `i < k`, then `d_j = j + k [j odd]` for
`j = k-1, ..., 0`. Every pair `{j, j + k}` is met once by `u_j` and once by `d_j`. -/
def fp (c i : ℕ) : ℕ :=
  if i < c + 1 then (if i % 2 = 0 then i + (c + 1) else i)
  else (if (2 * c + 1 - i) % 2 = 1 then (2 * c + 1 - i) + (c + 1) else 2 * c + 1 - i)

theorem prism (c : ℕ) (hc : 1 ≤ c) (hn : n = 2 * c + 2) :
    ∃ l : List (ZMod n), l.length = n ∧ IsPacking (circulant n {c, c + 1}) [l] ∧
      ∀ v, ∃! w, s(v, w) ∈ leave (circulant n {c, c + 1}) [l] := by
  have hlt : ∀ i < n, fp c i < n := by
    intro i hi; unfold fp; split_ifs <;> omega
  have hinj : ∀ i < n, ∀ j < n, fp c i = fp c j → i = j := by
    intro i hi j hj h; unfold fp at h; split_ifs at h <;> omega
  have hcyc := hl_cycle (n := n) (by omega) hlt hinj
  have hmem : c ∈ ({c, c + 1} : Finset ℕ) := by simp
  have hmem' : c + 1 ∈ ({c, c + 1} : Finset ℕ) := by simp
  have hsub : ∀ e ∈ cycleEdges (hl n (fp c)), e ∈ circulant n {c, c + 1} := by
    apply hl_sub
    intro i hi
    rw [succ_mod_eq hi]
    split_ifs with h
    · exact edge_nat (hlt i hi) (hlt 0 (by omega)) (by unfold fp; split_ifs <;> omega) hmem'
        (by unfold fp; split_ifs <;> omega)
    · by_cases hck : i = c
      · exact edge_nat (hlt i hi) (hlt (i + 1) (by omega)) (by unfold fp; split_ifs <;> omega)
          hmem' (by unfold fp; split_ifs <;> omega)
      · exact edge_nat (hlt i hi) (hlt (i + 1) (by omega)) (by unfold fp; split_ifs <;> omega)
          hmem (by unfold fp; split_ifs <;> omega)
  refine ⟨hl n (fp c), hl_length _, ⟨by simpa using hcyc,
    by rw [edgesOf_single]; exact nodup_cycleEdges hcyc,
    by intro e he; rw [edgesOf_single] at he; exact hsub e he⟩, ?_⟩
  refine leave_matching hcyc (by rw [hl_length, ZMod.card]) hsub ?_
  -- the three neighbours `v + c`, `v - c`, `v + c + 1`
  have hn0 : ((2 * c + 2 : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  push_cast at hn0
  have hc0 : ((c : ℕ) : ZMod n) ≠ 0 := by
    simpa using natCast_ne (n := n) (a := c) (b := 0) (by omega) (by omega) (by omega)
  have hc1 : ((c + 1 : ℕ) : ZMod n) ≠ 0 := by
    simpa using natCast_ne (n := n) (a := c + 1) (b := 0) (by omega) (by omega) (by omega)
  have h2c : ((2 * c : ℕ) : ZMod n) ≠ 0 := by
    simpa using natCast_ne (n := n) (a := 2 * c) (b := 0) (by omega) (by omega) (by omega)
  have h2c1 : ((2 * c + 1 : ℕ) : ZMod n) ≠ 0 := by
    simpa using natCast_ne (n := n) (a := 2 * c + 1) (b := 0) (by omega) (by omega) (by omega)
  have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := by
    simpa using natCast_ne (n := n) (a := 1) (b := 0) (by omega) (by omega) (by omega)
  push_cast at hc1 h2c h2c1 h1
  intro v
  refine ⟨v + c, v - c, v + c + 1, ?_, ?_, ?_, ?_⟩
  · intro h; exact h2c (by linear_combination h)
  · intro h; exact h1 (by linear_combination -h)
  · intro h; exact h2c1 (by linear_combination -h)
  · intro x
    rw [mk_mem_circulant]
    constructor
    · rintro ⟨_, s, hs, h | h⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Or.inl h
        · right; right; rw [h]; push_cast; ring
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · right; left; linear_combination -h
        · right; right; push_cast at h; linear_combination -h - hn0
    · rintro (h | h | h)
      · refine ⟨fun e => hc0 (by linear_combination -e - h), c, hmem, Or.inl h⟩
      · refine ⟨fun e => hc0 (by linear_combination e + h), c, hmem, Or.inr ?_⟩
        linear_combination -h
      · refine ⟨fun e => hc1 (by linear_combination -e - h), c + 1, hmem', Or.inl ?_⟩
        rw [h]; push_cast; ring

/-! ## The lemma on circulants -/

theorem leave_nil (E : Finset (Sym2 (ZMod n))) : leave E [] = E := by
  ext e; simp [mem_leave]

theorem bounds {a b : ℕ} (hb : 2 * b ≤ n) (ha : 1 ≤ a) :
    ∀ s ∈ Finset.Ico a b, 1 ≤ s ∧ 2 * s ≤ n := by
  intro s hs; simp only [Finset.mem_Ico] at hs; omega

/-- BM31 on the remaining differences `{m+1-h, ..., ⌊n/2⌋}` with `m = ⌊(n-1)/2⌋`. -/
theorem bm31_circ {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ (n - 1) / 2) :
    ∃ cs : List (List (ZMod n)),
      IsPacking (circulant n (Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2))) cs ∧
      cs.length = h ∧ (∀ c ∈ cs, c.length = n) ∧
      (n % 2 = 1 → leave (circulant n (Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2))) cs = ∅) ∧
      (n % 2 = 0 → ∀ v, ∃! w,
        s(v, w) ∈ leave (circulant n (Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2))) cs) := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' h
  · -- h = 2t
    obtain ⟨k, hk | hm⟩ := Nat.even_or_odd' n
    · -- n = 2c+2
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
      have hset : Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2) =
          Finset.Ico (c + 1 - 2 * t) (c + 1 - 2 * t + 2 * t) ∪ {c + 1} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
        omega
      obtain ⟨cs, hcs, hl, hlen⟩ := pairs (n := n) (c + 1 - 2 * t) t (by omega) (by omega)
      have hd : Disjoint (circulant n (Finset.Ico (c + 1 - 2 * t) (c + 1 - 2 * t + 2 * t)))
          (circulant n {c + 1}) := by
        refine disjoint_circulant ?_ (bounds (by omega) (by omega)) ?_
        · rw [Finset.disjoint_left]; intro x hx hx'
          simp only [Finset.mem_Ico, Finset.mem_singleton] at hx hx'; omega
        · intro s hs; rw [Finset.mem_singleton] at hs; omega
      have hP := hcs.toIsPacking.append (isPacking_nil (E := circulant n {c + 1})) hd
      rw [List.append_nil] at hP
      refine ⟨cs, ?_, by omega, hlen, fun h2 => by omega, fun _ v => ?_⟩
      · rw [hset, circulant_union]; exact hP
      · rw [hset, circulant_union]
        have := leave_append hcs.toIsPacking (isPacking_nil (E := circulant n {c + 1})) hd
        rw [List.append_nil] at this
        rw [this, (isDecomp_iff_leave_eq_empty.1 hcs).2, leave_nil, Finset.empty_union]
        exact half_matching c (by omega) v
    · -- n = 2m+1
      obtain ⟨m, hmk⟩ : ∃ m, m = k := ⟨k, rfl⟩
      subst hmk
      have hset : Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2) =
          Finset.Ico (m + 1 - 2 * t) (m + 1 - 2 * t + 2 * t) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      obtain ⟨cs, hcs, hl, hlen⟩ := pairs (n := n) (m + 1 - 2 * t) t (by omega) (by omega)
      refine ⟨cs, ?_, by omega, hlen, fun _ => ?_, fun h2 => by omega⟩
      · rw [hset]; exact hcs.toIsPacking
      · rw [hset]; exact (isDecomp_iff_leave_eq_empty.1 hcs).2
  · -- h = 2t+1
    obtain ⟨k, hk | hm⟩ := Nat.even_or_odd' n
    · -- n = 2c+2
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
      have hset : Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2) =
          Finset.Ico (c - 2 * t) (c - 2 * t + 2 * t) ∪ {c, c + 1} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
          Finset.mem_singleton]
        omega
      obtain ⟨cs, hcs, hl, hlen⟩ := pairs (n := n) (c - 2 * t) t (by omega) (by omega)
      obtain ⟨l, hll, hlP, hlM⟩ := prism (n := n) c (by omega) (by omega)
      have hd : Disjoint (circulant n (Finset.Ico (c - 2 * t) (c - 2 * t + 2 * t)))
          (circulant n {c, c + 1}) := by
        refine disjoint_circulant ?_ (bounds (by omega) (by omega)) ?_
        · rw [Finset.disjoint_left]; intro x hx hx'
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hx'; omega
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega
      refine ⟨cs ++ [l], ?_, by simp [hl]; omega, ?_, fun h2 => by omega, fun _ v => ?_⟩
      · rw [hset, circulant_union]; exact hcs.toIsPacking.append hlP hd
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hlen x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact hll
      · rw [hset, circulant_union, leave_append hcs.toIsPacking hlP hd,
          (isDecomp_iff_leave_eq_empty.1 hcs).2, Finset.empty_union]
        exact hlM v
    · -- n = 2m+1
      obtain ⟨m, hmk⟩ : ∃ m, m = k := ⟨k, rfl⟩
      subst hmk
      have hset : Finset.Icc ((n - 1) / 2 + 1 - h) (n / 2) =
          Finset.Ico (m - 2 * t) (m - 2 * t + 2 * t) ∪ {m} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
        omega
      obtain ⟨cs, hcs, hl, hlen⟩ := pairs (n := n) (m - 2 * t) t (by omega) (by omega)
      obtain ⟨l, hlD, hll⟩ := single_odd (n := n) m (by omega) hm
      have hd : Disjoint (circulant n (Finset.Ico (m - 2 * t) (m - 2 * t + 2 * t)))
          (circulant n {m}) := by
        refine disjoint_circulant ?_ (bounds (by omega) (by omega)) ?_
        · rw [Finset.disjoint_left]; intro x hx hx'
          simp only [Finset.mem_Ico, Finset.mem_singleton] at hx hx'; omega
        · intro s hs; rw [Finset.mem_singleton] at hs; omega
      have hD := hcs.append hlD hd
      refine ⟨cs ++ [l], ?_, by simp [hl]; omega, ?_, fun _ => ?_, fun h2 => by omega⟩
      · rw [hset, circulant_union]; exact hD.toIsPacking
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hlen x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact hll
      · rw [hset, circulant_union]; exact (isDecomp_iff_leave_eq_empty.1 hD).2

end BM31

end Alspach
