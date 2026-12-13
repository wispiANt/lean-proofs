module

public import Alspach.SofSpliceM

@[expose] public section

/-!
# SOF, every strip: the counting and glue lemmas of V §6.1 (arXiv:1204.3709), stated once

Sof3 proved V Lemmas 46-51 for `S = {1,2,3}` with the strip sum `3n` built in. Here the same steps
are stated for any `Shape` `P` and strip sum `σ n` (`σ` = edges per step: 3, 4, 5, 6, 7, 8), so the
per-strip files only choose the table entries and close the arithmetic by `omega` on numerals.
Every arithmetic side condition is a hypothesis in the form the proof needs (`… + σ * (n - y)`),
which the caller proves with its numeral `σ`.

* `stepBase`: the inductive step of the base lemma (V Lemmas 46, 52, 58, 64, 70, 76);
* `HasDecompKP`, `glueK`: `J_n → M, k`, `k`-cycle on `{0, …, k-1}` (Lemmas 47, 53, 59, …);
* `HasStarP`, `starM_shift`, `glueStar`: `J_n → M, k∗` (Lemmas 48, 54, 60, …);
* `HasStarP.splice_star`, `stepStar`: the step of `J_n → M, n∗` (Lemmas 49, 55, 61, …);
* `HasAvoidP`, `stepAvoidA` (concatenation), `stepAvoidB` (splice with `J⁺_y → M', l⁺`): the long
  cycle avoiding `{0, …, w-1}` (Lemmas 50, 56, 62, …);
* `HasLongP`, `edge_bound`, `short_span`, `sep_short`, `foldCirc`: the fold onto `⟨S⟩_n`
  (Lemmas 51, 57, 63, …).
-/

namespace Alspach.JFW

/-- The largest difference of the strip (an edge `{u, v}` of `J_n` has `|u - v| ≤ maxd`). -/
def Shape.maxd : Shape → ℕ
  | .s3 => 3 | .s4 => 4 | .s5 => 6 | .s6 => 7 | .s7 => 7 | .s8 => 8

theorem Shape.maxd_ge (P : Shape) : ∀ p ∈ P.pattern, p.2 ≤ P.maxd := by
  cases P <;> decide

theorem Shape.maxd_lt (P : Shape) : 2 * P.maxd < P.minOrder := by
  cases P <;> decide

namespace SofG

open Alspach.JFW.Sof3 Alspach.JFW.SofM

/-! ## The base lemma -/

/-- The inductive step of the base lemma: split off a base decomposition `J_y → rep a b c`. -/
theorem stepBase {P : Shape} {σ n y a b c : ℕ} {M : List ℕ}
    (ih : ∀ m < n, ∀ M : List ℕ, Small M → M.sum = σ * m → HasDecomp P m M)
    (hb : HasDecomp P y (rep a b c)) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - y))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasDecomp P n M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hrest := ih (n - y) (by omega) Y hYs (by omega)
  have h := hrest.concat hb
  rw [show n - y + y = n by omega] at h
  exact h.perm (List.perm_append_comm.trans hY.symm)

/-! ## The long cycle on `{0, …, k-1}` -/

/-- `J_n → M, k` with the `k`-cycle first and on the vertices `{0, …, k-1}`. -/
def HasDecompKP (P : Shape) (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges P n) (C :: rest) ∧ KPrefix k C ∧ (rest.map List.length).Perm M

/-- A table entry `J_x → X, k` followed by `J_{n-x} → Y` from the base lemma. -/
theorem glueK {P : Shape} {σ x k a b c n : ℕ} {cs : List (List ℕ)} {M : List ℕ}
    (base : ∀ Y : List ℕ, Small Y → Y.sum = σ * (n - x) → HasDecomp P (n - x) Y)
    (hdec : IsDecomp (edges P x) cs) (hside : KPrefix k (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ []) (hxn : x ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - x))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasDecompKP P n k M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨ds, hds, hdl⟩ := base Y hYs (by omega)
  obtain ⟨h, -⟩ := Alspach.JFW.concat hdec hds
  rw [show x + (n - x) = n by omega] at h
  refine ⟨C, rest ++ ds.map (List.map (fun v => x + v)), h, hside, ?_⟩
  rw [List.map_append, map_length_map]
  exact (hlen.append hdl).trans hY.symm

/-! ## `k∗` -/

/-- `J_n → M, k∗`: the `k∗`-cycle (`StarM`) first, the other lengths a reordering of `M`. -/
def HasStarP (P : Shape) (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges P n) (C :: rest) ∧ StarM P n k C ∧ (rest.map List.length).Perm M

/-- Shifting a `k∗`-cycle of `J_x` by `y` gives a `k∗`-cycle of `J_{y+x}`. -/
theorem starM_shift {P : Shape} {x y k : ℕ} {C : List ℕ} (h : StarM P x k C) :
    StarM P (y + x) k (C.map (fun v => y + v)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := h2 u hu; omega
  · intro ab hab
    rw [cycleEdges_map]
    have := List.mem_map_of_mem (f := Sym2.map (fun v => y + v)) (h3 ab hab)
    simpa [Sym2.map_mk, Nat.add_assoc] using this

/-- `J_{n-x} → Y` from the base lemma, then a table entry `J_x → X, k∗` shifted by `n - x`. -/
theorem glueStar {P : Shape} {σ x k a b c n : ℕ} {cs : List (List ℕ)} {M : List ℕ}
    (base : ∀ Y : List ℕ, Small Y → Y.sum = σ * (n - x) → HasDecomp P (n - x) Y)
    (hdec : IsDecomp (edges P x) cs) (hside : StarM P x k (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ []) (hxn : x ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - x))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasStarP P n k M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨ds, hds, hdl⟩ := base Y hYs (by omega)
  obtain ⟨h, -⟩ := Alspach.JFW.concat hds hdec
  have hsh := starM_shift (y := n - x) hside
  rw [show n - x + x = n by omega] at h hsh
  refine ⟨C.map (fun v => n - x + v), ds ++ rest.map (List.map (fun v => n - x + v)),
    isDecomp_perm h ?_, hsh, ?_⟩
  · rw [List.map_cons]; exact List.perm_middle
  · rw [List.map_append, map_length_map]
    exact (hdl.append hlen).trans (List.perm_append_comm.trans hY.symm)

/-! ## `J_n → M, n∗` by splicing -/

theorem HasStarP.splice_star {P : Shape} {x y : ℕ} {X Y : List ℕ} {ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)} (hX : HasStarP P x x X) (hP : IsPlusDecompM P y ds qs)
    (hs : PlusStarM P y qs) (hl : (ds.map List.length).Perm Y) :
    HasStarP P (x + y) (x + y) (X ++ Y) := by
  obtain ⟨C, rest, hC, hk, hr⟩ := hX
  obtain ⟨C', h1, h2⟩ := splice_starM hC hk hP hs
  exact ⟨C', _, h1, h2, by rw [List.map_append, map_length_map]; exact hr.append hl⟩

/-- The inductive step of `J_n → M, n∗`: `J_{n-y} → X, (n-y)∗` spliced with `J⁺_y → Y, y⁺∗`. -/
theorem stepStar {P : Shape} {σ t n y a b c : ℕ} {M : List ℕ} {ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)}
    (ih : ∀ m < n, t ≤ m → ∀ M : List ℕ, Small M → M.sum + m = σ * m → HasStarP P m m M)
    (hP : IsPlusDecompM P y ds qs) (hps : PlusStarM P y qs)
    (hl : (ds.map List.length).Perm (rep a b c)) (hny : t + y ≤ n) (hy1 : 1 ≤ y)
    (hM : Small M) (hs : M.sum + (n - y) = 3 * a + 4 * b + 5 * c + σ * (n - y))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasStarP P n n M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := ih (n - y) (by omega) (by omega) Y hYs (by omega)
  have h := hX.splice_star hP hps hl
  rw [show n - y + y = n by omega] at h
  obtain ⟨C, rest, e1, e2, e3⟩ := h
  exact ⟨C, rest, e1, e2, e3.trans (List.perm_append_comm.trans hY.symm)⟩

/-! ## The long cycle avoiding `{0, …, w-1}` -/

/-- `J_n → M, k` with the `k`-cycle first and avoiding the vertices `{0, …, width-1}`. -/
def HasAvoidP (P : Shape) (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges P n) (C :: rest) ∧ C.length = k ∧ (∀ v ∈ C, P.width ≤ v) ∧
    (rest.map List.length).Perm M

theorem HasStarP.avoid {P : Shape} {n k : ℕ} {M : List ℕ} (h : HasStarP P n k M) (hk : k ≤ n) :
    HasAvoidP P n k M := by
  obtain ⟨C, rest, h1, ⟨hl, hv, -⟩, h3⟩ := h
  exact ⟨C, rest, h1, hl, fun v hv' => by have := hv v hv'; omega, h3⟩

theorem HasAvoidP.concat {P : Shape} {x y k : ℕ} {X Y : List ℕ} (h : HasAvoidP P x k X)
    (hY : HasDecomp P y Y) : HasAvoidP P (x + y) k (X ++ Y) := by
  obtain ⟨C, rest, h1, h2, h3, h4⟩ := h
  obtain ⟨ds, hds, hdl⟩ := hY
  obtain ⟨h, -⟩ := Alspach.JFW.concat h1 hds
  exact ⟨C, rest ++ ds.map (List.map (fun v => x + v)), h, h2, h3,
    by rw [List.map_append, map_length_map]; exact h4.append hdl⟩

theorem HasStarP.splice_plus {P : Shape} {x y l : ℕ} {X Y : List ℕ} {ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)} (hX : HasStarP P x x X) (hP : IsPlusDecompM P y ds qs)
    (hl : PlusLenM l qs) (hlen : (ds.map List.length).Perm Y) :
    HasAvoidP P (x + y) (x + l) (X ++ Y) := by
  obtain ⟨C, rest, hC, hk, hr⟩ := hX
  have hE : ∀ q ∈ qs, Sym2.map (fun v => x + v) (qEdge q) ∈ cycleEdges C := by
    intro q hq
    have hq1 : q.1 ∈ P.plus := hP.ends ▸ List.mem_map_of_mem hq
    have := hk.2.2 q.1 hq1
    simpa [qEdge] using this
  obtain ⟨C', h1, h2, -⟩ := spliceM hC hE hP
  refine ⟨C', _, h1, ?_, ?_, by rw [List.map_append, map_length_map]; exact hr.append hlen⟩
  · have hs1 : (qs.map (fun q => q.2.length)).sum = l := hl
    rw [h2.length_eq, List.length_append, List.length_map, hk.1, List.length_flatMap, hs1]
  · intro v hv
    rcases List.mem_append.1 (h2.subset hv) with hv | hv
    · have := hk.2.1 v hv; omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨q, hq, hwq⟩ := List.mem_flatMap.1 hw
      have := hP.interior q hq w hwq
      omega

/-- Concatenate `J_{n-y} → X, k` (induction) with a base decomposition `J_y → Y`. -/
theorem stepAvoidA {P : Shape} {σ t n k y a b c : ℕ} {M : List ℕ}
    (ih : ∀ m < n, ∀ k, t ≤ k → k ≤ m → ∀ M : List ℕ, Small M → M.sum + k = σ * m →
      HasAvoidP P m k M)
    (hb : HasDecomp P y (rep a b c)) (hy1 : 1 ≤ y) (hk : t ≤ k) (hky : k + y ≤ n)
    (hM : Small M) (hs : M.sum + k = 3 * a + 4 * b + 5 * c + σ * (n - y))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasAvoidP P n k M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := ih (n - y) (by omega) k hk (by omega) Y hYs (by omega)
  have h := hX.concat hb
  rw [show n - y + y = n by omega] at h
  obtain ⟨C, rest, e1, e2, e3, e4⟩ := h
  exact ⟨C, rest, e1, e2, e3, e4.trans (List.perm_append_comm.trans hY.symm)⟩

/-- Splice `J_{n-y} → X, (n-y)∗` with `J⁺_y → Y, l⁺`: a `k = n - y + l` cycle avoiding `{0..w-1}`. -/
theorem stepAvoidB {P : Shape} {σ t n k y l a b c : ℕ} {M : List ℕ} {ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)}
    (lem : ∀ m, t ≤ m → ∀ M : List ℕ, Small M → M.sum + m = σ * m → HasStarP P m m M)
    (hP : IsPlusDecompM P y ds qs) (hpl : PlusLenM l qs)
    (hl : (ds.map List.length).Perm (rep a b c)) (hny : t + y ≤ n) (hk : k + y = n + l)
    (hM : Small M) (hs : M.sum + (n - y) = 3 * a + 4 * b + 5 * c + σ * (n - y))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasAvoidP P n k M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := lem (n - y) (by omega) Y hYs (by omega)
  have h := hX.splice_plus hP hpl hl
  rw [show n - y + y = n by omega, show n - y + l = k by omega] at h
  obtain ⟨C, rest, e1, e2, e3, e4⟩ := h
  exact ⟨C, rest, e1, e2, e3, e4.trans (List.perm_append_comm.trans hY.symm)⟩

/-! ## The fold onto the circulant -/

/-- `J_n → M, k` with the `k`-cycle first, never containing both `i` and `i + n` (`i < width`). -/
def HasLongP (P : Shape) (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges P n) (C :: rest) ∧ C.length = k ∧
    (∀ i < P.width, i ∈ C → i + n ∉ C) ∧ (rest.map List.length).Perm M

theorem HasDecompKP.long {P : Shape} {n k : ℕ} {M : List ℕ} (h : HasDecompKP P n k M)
    (hkn : k ≤ n) : HasLongP P n k M := by
  obtain ⟨C, rest, h1, ⟨hl, hv⟩, h3⟩ := h
  exact ⟨C, rest, h1, hl, fun i _ _ hin => by have := hv _ hin; omega, h3⟩

theorem HasAvoidP.long {P : Shape} {n k : ℕ} {M : List ℕ} (h : HasAvoidP P n k M) :
    HasLongP P n k M := by
  obtain ⟨C, rest, h1, h2, h3, h4⟩ := h
  exact ⟨C, rest, h1, h2, fun i hi hiC _ => by have := h3 i hiC; omega, h4⟩

theorem edge_bound {P : Shape} {N a b : ℕ} (h : s(a, b) ∈ edges P N) :
    a ≤ b + P.maxd ∧ b ≤ a + P.maxd := by
  obtain ⟨i, -, p, hp, he⟩ := mem_edges.1 h
  have hd := P.maxd_ge p hp
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Two vertices of a cycle of length `≤ 5` in a decomposition of `J_N` differ by at most
`2 maxd` (at most two steps apart around the cycle). -/
theorem short_span {P : Shape} {N : ℕ} {cs : List (List ℕ)} (h : IsDecomp (edges P N) cs)
    {l : List ℕ} (hc : l ∈ cs) (hl : l.length ≤ 5) :
    ∀ u ∈ l, ∀ v ∈ l, u ≤ v + 2 * P.maxd := by
  have hE : ∀ a b, s(a, b) ∈ cycleEdges l → a ≤ b + P.maxd ∧ b ≤ a + P.maxd :=
    fun a b he => edge_bound (h.subset _ (mem_edgesOf.2 ⟨l, hc, he⟩))
  have h3 := (h.isCycle l hc).2
  match l, hE, h3, hl with
  | [], _, h3, _ => simp at h3
  | [_], _, h3, _ => simp at h3
  | [_, _], _, h3, _ => simp at h3
  | [a, b, c], hE, _, _ =>
    have hcE : cycleEdges [a, b, c] = [s(a, b), s(b, c), s(c, a)] := by
      rw [cycleEdges_cons]; rfl
    rw [hcE] at hE
    have e1 := hE a b (by simp)
    have e2 := hE b c (by simp)
    have e3 := hE c a (by simp)
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
  | [a, b, c, d], hE, _, _ =>
    have hcE : cycleEdges [a, b, c, d] = [s(a, b), s(b, c), s(c, d), s(d, a)] := by
      rw [cycleEdges_cons]; rfl
    rw [hcE] at hE
    have e1 := hE a b (by simp)
    have e2 := hE b c (by simp)
    have e3 := hE c d (by simp)
    have e4 := hE d a (by simp)
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
  | [a, b, c, d, e], hE, _, _ =>
    have hcE : cycleEdges [a, b, c, d, e] =
        [s(a, b), s(b, c), s(c, d), s(d, e), s(e, a)] := by
      rw [cycleEdges_cons]; rfl
    rw [hcE] at hE
    have e1 := hE a b (by simp)
    have e2 := hE b c (by simp)
    have e3 := hE c d (by simp)
    have e4 := hE d e (by simp)
    have e5 := hE e a (by simp)
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _, _, hl => simp only [List.length_cons] at hl; omega

/-- For `n ≥ minOrder` no cycle of length `≤ 5` of `J_n` contains both `i` and `i + n`. -/
theorem sep_short {P : Shape} {n : ℕ} (hn : P.minOrder ≤ n) {cs : List (List ℕ)}
    (h : IsDecomp (edges P n) cs) {c : List ℕ} (hc : c ∈ cs) (hl : c.length ≤ 5) :
    ∀ i < P.width, i ∈ c → i + n ∉ c := by
  intro i _ hi hin
  have := short_span h hc hl (i + n) hin i hi
  have := P.maxd_lt
  omega

/-- The fold (V §6.1.1-6.1.6, e.g. Lemmas 51 and 57): a base decomposition for `k ≤ 5` and a
long-cycle decomposition for `k ≥ 6` give an `(M, k)`-decomposition of `⟨S⟩_n`. -/
theorem foldCirc {P : Shape} {n : ℕ} [NeZero n] (hn : P.minOrder ≤ n) {k : ℕ} {M : List ℕ}
    (hM : Small M) (base : k ≤ 5 → HasDecomp P n (k :: M)) (long : 6 ≤ k → HasLongP P n k M) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n P.differences) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hfold : ∀ cs : List (List ℕ), IsDecomp (edges P n) cs →
      (cs.map List.length).Perm (k :: M) → (∀ c ∈ cs, ∀ i < P.width, i ∈ c → i + n ∉ c) →
      ∃ cs : List (List (ZMod n)), IsDecomp (circulant n P.differences) cs ∧
        (cs.map List.length).Perm (k :: M) := by
    intro cs h hl hsep
    obtain ⟨h1, h2⟩ := fold_decomp hn h hsep
    exact ⟨_, h1, by rw [h2]; exact hl⟩
  by_cases h5 : k ≤ 5
  · obtain ⟨cs, h, hl⟩ := base h5
    refine hfold cs h hl fun c hc => sep_short hn h hc ?_
    have hmem : c.length ∈ k :: M := hl.subset (List.mem_map_of_mem hc)
    rcases List.mem_cons.1 hmem with h' | h'
    · omega
    · rcases hM _ h' with h'' | h'' | h'' <;> omega
  · obtain ⟨C, rest, h, hl, hsepC, hr⟩ := long (by omega)
    refine hfold (C :: rest) h (by rw [List.map_cons, hl]; exact hr.cons k) ?_
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hsepC
    · refine sep_short hn h (List.mem_cons_of_mem _ hc) ?_
      have hmem : c.length ∈ M := hr.subset (List.mem_map_of_mem hc)
      rcases hM _ hmem with h | h | h <;> omega

end SofG

end Alspach.JFW
