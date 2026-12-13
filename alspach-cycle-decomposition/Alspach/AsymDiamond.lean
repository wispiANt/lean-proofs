module

public import Alspach.AsymPath
public import Alspach.LongLocal

@[expose] public section

/-!
# Asym Lemmas 2.9 and 2.10, `n` odd

Bryant-Horsley, "An asymptotic solution to the cycle decomposition problem for complete graphs",
JCTA 117 (2010), p. 1263-1264. Packings are cycle packings of `K_V` (`IsPacking (completeEdges V)
P`), so `n = |V|` is odd, as for `asym_2_3`. "The only non-trivial component of the leave is H"
is `leave (completeEdges V) P = H` as an edge set (isolated vertices carry no edges).

* `asym_2_9_local`: a `(1, a, b, c)`-diamond leave (`a ≥ 4`, `b, c ≥ 2`), `m₁ + m₂ = a + b + c + 1`,
  `m₁, m₂ ≥ 4`: either an `(M, m₁, m₂)*`-decomposition, or an `(M)*`-packing whose leave is an
  `(a - 1, b + 1, c + 1)`-chain.
* `asym_2_10_local`: an `(a, b, c)`-chain leave, `m₁ + m₂ = a + b + c`, `m₁, m₂ ≥ 3`: either an
  `(M, m₁, m₂)*`-decomposition, or an `(M)*`-packing whose leave is a `(1, a, b - 1, c)`-diamond.

`(M, m₁, m₂)*`-decomposition: `Q ++ [D₁, D₂]` decomposes `K_V`, `Q` has the lengths of `P`
(the list `M`), `D₁`, `D₂` have lengths `m₁`, `m₂` (as in `LongLemma12`).

Both are also proved in V's `U`-local form (`asym_2_9_local`, `asym_2_10_local`): if the leave
lies inside `U` (`LeaveIn U P`), the new packing or decomposition is equivalent to `P` off `U`
(`EquivOff U`), the new leave lies inside `U`, and the two new cycles lie inside `U`. The plain
forms are the case `U = univ`. Lemma 2.2 is applied as Long Lemma 1.2 (`long_lemma_1_2_local`), the switch as `asym_2_3` / `switch_spec`.
-/

namespace Alspach

section A29210

variable {V : Type*} [DecidableEq V]

/-! ## Counting tools: sub-multisets of a duplicate-free list -/

theorem nodup_of_count_le {α : Type*} [DecidableEq α] {l l' : List α} (h : l'.Nodup)
    (hc : ∀ e, l.count e ≤ l'.count e) : l.Nodup :=
  List.nodup_iff_count_le_one.2 fun a => (hc a).trans (List.nodup_iff_count_le_one.1 h a)

theorem ne_of_count_le {α : Type*} [DecidableEq α] {l' : List α} {a b : α} (h : l'.Nodup)
    (hc : ∀ e, [a, b].count e ≤ l'.count e) : a ≠ b := by
  have h2 := nodup_of_count_le h hc
  intro hab
  exact (List.nodup_cons.1 h2).1 (by simp [hab])

theorem not_mem_of_count_le {α : Type*} [DecidableEq α] {l l' : List α} {a : α} (h : l'.Nodup)
    (hc : ∀ e, (a :: l).count e ≤ l'.count e) : a ∉ l :=
  (List.nodup_cons.1 (nodup_of_count_le h hc)).1

theorem disj_of_count_le {α : Type*} [DecidableEq α] {l₁ l₂ l' : List α} (h : l'.Nodup)
    (hc : ∀ e, (l₁ ++ l₂).count e ≤ l'.count e) ⦃a : α⦄ (h1 : a ∈ l₁) (h2 : a ∈ l₂) : False :=
  List.disjoint_of_nodup_append (nodup_of_count_le h hc) h1 h2

/-- `count_tac`: a count goal `∀ e, l.count e ≤ l'.count e` (or `=`) where both sides are built
from the same atoms by `::`, `++` and `reverse`. -/
macro "count_tac" : tactic =>
  `(tactic| (intro e; simp only [List.count_cons, List.count_append, List.count_nil, List.count_reverse, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]; omega))

/-- `len_tac`: a linear goal about lengths of lists built by `::`, `++`, `reverse`. -/
macro "len_tac" : tactic =>
  `(tactic| ((try simp only [List.length_cons, List.length_append, List.length_nil, List.length_reverse, List.nil_append, List.singleton_append]); omega))

theorem nodup_append_pair {α : Type*} [DecidableEq α] {l : List α} {x y : α} (hl : l.Nodup)
    (hx : x ∉ l) (hy : y ∉ l) (hxy : x ≠ y) : (l ++ [x, y]).Nodup := by
  refine List.nodup_append.2 ⟨hl, by simp [hxy], ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hx ha
  · exact hy ha

/-! ## Edges -/

theorem s_ne_left {a b c d : V} (h1 : a ≠ c) (h2 : a ≠ d) : s(a, b) ≠ s(c, d) := by
  intro h
  have : a ∈ s(c, d) := h ▸ Sym2.mem_mk_left a b
  rcases Sym2.mem_iff.1 this with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem s_ne_right {a b c d : V} (h1 : b ≠ c) (h2 : b ≠ d) : s(a, b) ≠ s(c, d) := by
  rw [Sym2.eq_swap]
  exact s_ne_left h1 h2

theorem not_mem_pe_left {l : List V} {a b : V} (h : a ∉ l) : s(a, b) ∉ pe l :=
  fun he => not_mem_of_mem_pe he h (Sym2.mem_mk_left a b)

theorem not_mem_pe_right {l : List V} {a b : V} (h : b ∉ l) : s(a, b) ∉ pe l :=
  fun he => not_mem_of_mem_pe he h (Sym2.mem_mk_right a b)

theorem mem_cyc_cons2 {a b c : V} {t : List V} {e : Sym2 V} :
    e ∈ cyc (a :: b :: (t ++ [c])) ↔ e ∈ pe (a :: b :: (t ++ [c])) ∨ e = s(c, a) :=
  @mem_cyc_snoc V _ a c (b :: t) e

theorem two_le_inter {c d : List V} {u v : V} (huv : u ≠ v) (hu1 : u ∈ c) (hv1 : v ∈ c)
    (hu2 : u ∈ d) (hv2 : v ∈ d) : 2 ≤ (c.toFinset ∩ d.toFinset).card := by
  calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
    _ ≤ _ := Finset.card_le_card (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 hu1, List.mem_toFinset.2 hu2⟩
      · exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 hv1, List.mem_toFinset.2 hv2⟩)

variable [Fintype V]

open L34 in
/-- Lemma 2.2 as the proofs of 2.9 and 2.10 use it (via Long Lemma 1.2, local form): a leave that
is two edge-disjoint cycles `c`, `d` sharing at least two vertices, with `|c| ≤ m₁, m₂` and
`m₁ + m₂ = |c| + |d|`, gives an `(M, m₁, m₂)*`-decomposition, equivalent to `P` off `U` when the
leave lies in `U`. -/
theorem finish_pair_local (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {c d : List V} (hc : IsCycleList c) (hd : IsCycleList d)
    (hdisj : Disjoint (cyc c) (cyc d)) (hL : leave (completeEdges V) P = cyc c ∪ cyc d)
    (hsh : 2 ≤ (c.toFinset ∩ d.toFinset).card) {m₁ m₂ : ℕ} (h1 : c.length ≤ m₁)
    (h2 : c.length ≤ m₂) (hs : m₁ + m₂ = c.length + d.length) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ ∧
      (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U P Q := by
  have hcU : ∀ x ∈ c, x ∈ U := Loc.mem_of_leaveIn hU hc fun e he => by
    rw [hL]; exact Finset.mem_union_left _ (mem_cyc.2 he)
  have hdU : ∀ x ∈ d, x ∈ U := Loc.mem_of_leaveIn hU hd fun e he => by
    rw [hL]; exact Finset.mem_union_right _ (mem_cyc.2 he)
  have hdec : IsDecomp (leave (completeEdges V) P) [c, d] := by
    refine isDecomp_of_split (H := cyc c) hc hd (fun e => mem_cyc.symm) (fun e => ?_) ?_
    · rw [hL, Finset.mem_union, mem_cyc, mem_cyc]
      constructor
      · intro h
        exact ⟨Or.inr h, fun h' => Finset.disjoint_left.1 hdisj (mem_cyc.2 h') (mem_cyc.2 h)⟩
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
    · rw [hL]; exact Finset.subset_union_left
  have hK := isDecomp_append_join hP hdec
  rcases le_total m₁ m₂ with hle | hle
  · obtain ⟨Q, D₁, D₂, hQ, hlen, hl1, hl2, hD1, hD2, hEq, -⟩ :=
      long_lemma_1_2_local U P c d m₁ m₂ hK hcU hdU hsh h1 hle (by omega) hs
    exact ⟨Q, D₁, D₂, hQ, hlen, hl1, hl2, hD1, hD2, hEq⟩
  · obtain ⟨Q, D₁, D₂, hQ, hlen, hl1, hl2, hD1, hD2, hEq, -⟩ :=
      long_lemma_1_2_local U P c d m₂ m₁ hK hcU hdU hsh h2 hle (by omega) (by omega)
    refine ⟨Q, D₂, D₁, hQ.of_perm ?_ ?_, hlen, hl2, hl1, hD2, hD1, hEq⟩
    · rw [edgesOf_append, edgesOf_append, edgesOf_pair, edgesOf_pair]
      exact List.Perm.append_left _ List.perm_append_comm
    · intro x hx
      apply hQ.isCycle
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)

/-! ## Asym Lemma 2.9 -/

set_option maxHeartbeats 2000000 in
/-- **Asym Lemma 2.9**, `U`-local form, `n` odd. `P` is an `(M)*`-packing of `K_V` whose leave is
a `(1, a, b, c)`-diamond inside `U`, `a ≥ 4`, `b, c ≥ 2`, `m₁ + m₂ = a + b + c + 1`,
`m₁, m₂ ≥ 4`. Then either there is an `(M, m₁, m₂)*`-decomposition `Q ++ [D₁, D₂]` of `K_V`
(equivalent to `P` off `U`, `D₁`, `D₂` inside `U`), or an `(M)*`-packing `P'` (same lengths,
equivalent to `P` off `U`) whose leave is an `(a - 1, b + 1, c + 1)`-chain inside `U`. -/
theorem asym_2_9_local (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {a b c m₁ m₂ : ℕ} (ha : 4 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hm : m₁ + m₂ = a + b + c + 1) (hm₁ : 4 ≤ m₁) (hm₂ : 4 ≤ m₂)
    (hD : IsDiamond (leave (completeEdges V) P) 1 a b c) :
    (∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ ∧
      (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U P Q) ∨
    (∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      IsChain (leave (completeEdges V) P') [a - 1, b + 1, c + 1] ∧ LeaveIn U P' ∧
      EquivOff U P P') := by
  obtain ⟨u, v, W, X, Y, Z, hW, hX, hY, hZ, hnd, hEn, hL⟩ := hD
  have hW0 : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hW0
  obtain ⟨x1, x2, x3, Xr, rfl⟩ : ∃ x1 x2 x3 Xr, X = x1 :: x2 :: x3 :: Xr := by
    rcases X with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, Xr⟩⟩⟩
    all_goals simp only [List.length_cons, List.length_nil] at hX
    · omega
    · omega
    · omega
    · exact ⟨_, _, _, _, rfl⟩
  obtain ⟨Zi, zl, rfl⟩ : ∃ Zi zl, Z = Zi ++ [zl] := by
    rcases List.eq_nil_or_concat Z with rfl | ⟨Zi, zl, rfl⟩
    · simp at hZ; omega
    · exact ⟨Zi, zl, List.concat_eq_append ..⟩
  simp only [List.length_cons, List.length_append, List.length_nil] at hX hZ
  -- the path pieces of the diamond
  have hz : pe (u :: (Zi ++ [zl] ++ [v])) = pe (u :: (Zi ++ [zl])) ++ [s(zl, v)] := by
    rw [show u :: (Zi ++ [zl] ++ [v]) = (u :: Zi) ++ zl :: [v] by simp, pe_append (u :: Zi) zl [v]]
    simp
  have hDE : diamondEdges u v [] (x1 :: x2 :: x3 :: Xr) Y (Zi ++ [zl]) =
      s(u, v) :: s(u, x1) :: s(x1, x2) :: (pe (x2 :: x3 :: (Xr ++ [v])) ++
        pe (u :: (Y ++ [v])) ++ (pe (u :: (Zi ++ [zl])) ++ [s(zl, v)])) := by
    simp only [diamondEdges, hz]
    simp
  rw [hDE] at hEn hL
  have hmemL : ∀ e, e ∈ leave (completeEdges V) P ↔ e = s(u, v) ∨ e = s(u, x1) ∨
      e = s(x1, x2) ∨ e ∈ pe (x2 :: x3 :: (Xr ++ [v])) ∨ e ∈ pe (u :: (Y ++ [v])) ∨
      e ∈ pe (u :: (Zi ++ [zl])) ∨ e = s(zl, v) := by
    intro e
    rw [hL, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc]
  -- vertex facts
  have h_u_x1 : u ≠ x1 := ne_of_count_le hnd (by count_tac)
  have h_u_x2 : u ≠ x2 := ne_of_count_le hnd (by count_tac)
  have h_u_zl : u ≠ zl := ne_of_count_le hnd (by count_tac)
  have h_u_v : u ≠ v := ne_of_count_le hnd (by count_tac)
  have h_v_x1 : v ≠ x1 := ne_of_count_le hnd (by count_tac)
  have h_v_x2 : v ≠ x2 := ne_of_count_le hnd (by count_tac)
  have h_v_x3 : v ≠ x3 := ne_of_count_le hnd (by count_tac)
  have h_v_zl : v ≠ zl := ne_of_count_le hnd (by count_tac)
  have h_x1_x2 : x1 ≠ x2 := ne_of_count_le hnd (by count_tac)
  have h_x1_zl : x1 ≠ zl := ne_of_count_le hnd (by count_tac)
  have h_x2_zl : x2 ≠ zl := ne_of_count_le hnd (by count_tac)
  have hx1X : x1 ∉ x2 :: x3 :: (Xr ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have hx1Y : x1 ∉ u :: (Y ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have hx1Z : x1 ∉ u :: (Zi ++ [zl]) := not_mem_of_count_le hnd (by count_tac)
  have hx2Y : x2 ∉ u :: (Y ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have hx2Z : x2 ∉ u :: (Zi ++ [zl]) := not_mem_of_count_le hnd (by count_tac)
  have hXnd : (x2 :: x3 :: (Xr ++ [v])).Nodup := nodup_of_count_le hnd (by count_tac)
  -- edge facts
  have hx1x2L : s(x1, x2) ∈ leave (completeEdges V) P := (hmemL _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hzlvL : s(zl, v) ∈ leave (completeEdges V) P :=
    (hmemL _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hzlx1L : s(zl, x1) ∉ leave (completeEdges V) P := by
    rw [hmemL]
    rintro (h | h | h | h | h | h | h)
    · exact s_ne_left h_u_zl.symm h_v_zl.symm h
    · exact s_ne_left h_u_zl.symm h_x1_zl.symm h
    · exact s_ne_left h_x1_zl.symm h_x2_zl.symm h
    · exact not_mem_pe_right hx1X h
    · exact not_mem_pe_right hx1Y h
    · exact not_mem_pe_right hx1Z h
    · exact s_ne_right h_x1_zl h_v_x1.symm h
  have hx2vL : s(x2, v) ∉ leave (completeEdges V) P := by
    rw [hmemL]
    rintro (h | h | h | h | h | h | h)
    · exact s_ne_left h_u_x2.symm h_v_x2.symm h
    · exact s_ne_left h_u_x2.symm h_x1_x2.symm h
    · exact s_ne_right h_v_x1 h_v_x2 h
    · have := pe_head_eq hXnd h (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.1 this with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact h_v_x3 h'
      · exact h_v_x2 h'
    · exact not_mem_pe_left hx2Y h
    · exact not_mem_pe_left hx2Z h
    · exact s_ne_left h_x2_zl h_v_x2.symm h
  have hx2U : x2 ∈ U := hU _ hx1x2L x2 (Sym2.mem_mk_right _ _)
  have hx1U : x1 ∈ U := hU _ hx1x2L x1 (Sym2.mem_mk_left _ _)
  have hzlU : zl ∈ U := hU _ hzlvL zl (Sym2.mem_mk_left _ _)
  -- the switch: (x2, zl)-switch with origin x1
  have hZx1 : InZ (leave (completeEdges V) P) x2 zl x1 :=
    ⟨h_x1_x2, h_x1_zl, Or.inl ⟨by rw [Sym2.eq_swap]; exact hx1x2L, hzlx1L⟩⟩
  obtain ⟨-, -, -, -, hZt, -⟩ := switch_spec h_x2_zl hP hZx1
  have htU : pairZ x2 zl P x1 ∈ U := Loc.inZ_mem hU hZt
  -- Lemma 2.3 with the path [x2, x1, u, v, zl]
  obtain ⟨bm, yl, hT⟩ : ∃ bm yl, Xr ++ v :: (Y.reverse ++ u :: Zi) = bm ++ [yl] := by
    rcases List.eq_nil_or_concat (Xr ++ v :: (Y.reverse ++ u :: Zi)) with h | ⟨bm, yl, h⟩
    · simp at h
    · exact ⟨bm, yl, h.trans (List.concat_eq_append ..)⟩
  have hTl := congrArg List.length hT
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at hTl
  have hpath : x2 :: x3 :: (bm ++ [yl, zl]) =
      x2 :: x3 :: (Xr ++ v :: (Y.reverse ++ u :: Zi) ++ [zl]) := by
    rw [hT]; simp
  have hYn : (x2 :: x3 :: (bm ++ [yl, zl])).Nodup := by
    rw [hpath]; exact nodup_of_count_le hnd (by count_tac)
  have hXn : (x2 :: x1 :: ([u] ++ [v, zl])).Nodup := nodup_of_count_le hnd (by count_tac)
  have hylT : yl ∈ Xr ++ v :: (Y.reverse ++ u :: Zi) := by rw [hT]; simp
  have hx1yl : x1 ≠ yl := fun h =>
    not_mem_of_count_le (a := x1) (l := Xr ++ v :: (Y.reverse ++ u :: Zi)) hnd (by count_tac)
      (h ▸ hylT)
  have hpe2 : pe (x2 :: x3 :: (bm ++ [yl, zl])) = pe (x2 :: x3 :: (Xr ++ [v])) ++
      (pe (u :: (Y ++ [v]))).reverse ++ pe (u :: (Zi ++ [zl])) := by
    rw [hpath, show x2 :: x3 :: (Xr ++ v :: (Y.reverse ++ u :: Zi) ++ [zl]) =
      (x2 :: x3 :: Xr) ++ v :: (Y.reverse ++ u :: (Zi ++ [zl])) by simp,
      pe_append (x2 :: x3 :: Xr) v (Y.reverse ++ u :: (Zi ++ [zl])),
      show v :: (Y.reverse ++ u :: (Zi ++ [zl])) = (v :: Y.reverse) ++ u :: (Zi ++ [zl]) by simp,
      pe_append (v :: Y.reverse) u (Zi ++ [zl]),
      show (v :: Y.reverse) ++ [u] = (u :: (Y ++ [v])).reverse by simp,
      pe_reverse (u :: (Y ++ [v]))]
    simp
  have hpe1 : pe (x2 :: x1 :: ([u] ++ [v, zl])) = [s(x1, x2), s(u, x1), s(u, v), s(zl, v)] := by
    simp only [List.singleton_append, pe_cons_cons, pe_single]
    rw [Sym2.eq_swap (a := x2) (b := x1), Sym2.eq_swap (a := x1) (b := u),
      Sym2.eq_swap (a := v) (b := zl)]
  have hperm : (pe (x2 :: x1 :: ([u] ++ [v, zl])) ++ pe (x2 :: x3 :: (bm ++ [yl, zl]))).Perm
      (s(u, v) :: s(u, x1) :: s(x1, x2) :: (pe (x2 :: x3 :: (Xr ++ [v])) ++
        pe (u :: (Y ++ [v])) ++ (pe (u :: (Zi ++ [zl])) ++ [s(zl, v)]))) := by
    rw [hpe1, hpe2, List.perm_iff_count]
    count_tac
  have hE := hperm.nodup_iff.2 hEn
  have hLf : leave (completeEdges V) P =
      (pe (x2 :: x1 :: ([u] ++ [v, zl])) ++ pe (x2 :: x3 :: (bm ++ [yl, zl]))).toFinset := by
    rw [hL]; exact List.toFinset_eq_of_perm _ _ hperm.symm
  obtain ⟨P', hP', hlen, hEq, hLP', -, hcase⟩ :=
    asym_2_3 (x0 := x2) (x1 := x1) (xl := v) (xk := zl) (y1 := x3) (yl := yl) (am := [u])
      (bm := bm) hP hXn hYn hE hLf hx1yl
  have hEqU : EquivOff U P P' := Loc.equivOff_of_switch hx2U hzlU hEq
  have hUP' : LeaveIn U P' := fun e he => by
    rw [hLP'] at he
    exact Loc.leaveIn_symmDiff hU (Loc.four_in hx2U hzlU hx1U htU) e he
  have huv' : u ∈ x2 :: x3 :: (bm ++ [yl]) ∧ v ∈ x2 :: x3 :: (bm ++ [yl]) ∧
      u ∈ x3 :: (bm ++ [yl, zl]) ∧ v ∈ x3 :: (bm ++ [yl, zl]) := by
    have hu : u ∈ bm ++ [yl] := by rw [← hT]; simp
    have hv : v ∈ bm ++ [yl] := by rw [← hT]; simp
    have key : ∀ w, w ∈ bm ++ [yl] →
        w ∈ x2 :: x3 :: (bm ++ [yl]) ∧ w ∈ x3 :: (bm ++ [yl, zl]) := fun w hw =>
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), List.mem_cons_of_mem _ (by
        rw [show bm ++ [yl, zl] = (bm ++ [yl]) ++ [zl] by simp]
        exact List.mem_append_left _ hw)⟩
    exact ⟨(key u hu).1, (key v hv).1, (key u hu).2, (key v hv).2⟩
  have hcyc1 : IsCycleList (x1 :: ([u] ++ [v, zl])) := ⟨(List.nodup_cons.1 hXn).2, by simp⟩
  rcases hcase with ht | ⟨-, hL', hdj⟩ | ⟨-, hL', hdj⟩
  · -- terminus v: the leave becomes an (a - 1, b + 1, c + 1)-chain
    right
    rw [ht] at hLP'
    refine ⟨P', hP', hlen, ?_, hUP', hEqU⟩
    have hS : ∀ e, e ∈ ({s(x2, x1), s(zl, x1), s(x2, v), s(zl, v)} : Finset (Sym2 V)) ↔
        e = s(x1, x2) ∨ e = s(zl, v) ∨ e = s(zl, x1) ∨ e = s(x2, v) := by
      intro e
      rw [Sym2.eq_swap (a := x2) (b := x1)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      clear * -
      tauto
    -- the three cycles
    have hC1 : IsCycleList (x2 :: x3 :: (Xr ++ [v])) := ⟨hXnd, by simp⟩
    have hC2 : IsCycleList (u :: (Y ++ [v])) :=
      ⟨nodup_of_count_le hnd (by count_tac), by len_tac⟩
    have hC3 : IsCycleList (x1 :: u :: (Zi ++ [zl])) :=
      ⟨nodup_of_count_le hnd (by count_tac), by simp⟩
    have hd12 := disj_of_count_le (l₁ := x2 :: x3 :: Xr) (l₂ := u :: (Y ++ [v])) hnd
      (by count_tac)
    have hd23 := disj_of_count_le (l₁ := Y ++ [v]) (l₂ := x1 :: u :: (Zi ++ [zl])) hnd
      (by count_tac)
    have hd13 := disj_of_count_le (l₁ := x2 :: x3 :: (Xr ++ [v]))
      (l₂ := x1 :: u :: (Zi ++ [zl])) hnd (by count_tac)
    have hlens : a - 1 = (x2 :: x3 :: (Xr ++ [v])).length ∧ b + 1 = (u :: (Y ++ [v])).length ∧
        c + 1 = (x1 :: u :: (Zi ++ [zl])).length := by
      refine ⟨?_, ?_, ?_⟩ <;> len_tac
    rw [hlens.1, hlens.2.1, hlens.2.2]
    -- edge facts for the set equality
    have hn := fun (l : List (Sym2 V)) (f : Sym2 V)
        (hc : ∀ e, (f :: l).count e ≤ (s(u, v) :: s(u, x1) :: s(x1, x2) ::
          (pe (x2 :: x3 :: (Xr ++ [v])) ++ pe (u :: (Y ++ [v])) ++
            (pe (u :: (Zi ++ [zl])) ++ [s(zl, v)]))).count e) => not_mem_of_count_le hEn hc
    have a1 := hn (pe (x2 :: x3 :: (Xr ++ [v]))) (s(x1, x2)) (by count_tac)
    have a2 := hn (pe (u :: (Y ++ [v]))) (s(x1, x2)) (by count_tac)
    have a3 := hn (pe (u :: (Zi ++ [zl]))) (s(x1, x2)) (by count_tac)
    have a4 := hn [s(u, v), s(u, x1)] (s(x1, x2)) (by count_tac)
    have b1 := hn (pe (x2 :: x3 :: (Xr ++ [v]))) (s(zl, v)) (by count_tac)
    have b2 := hn (pe (u :: (Y ++ [v]))) (s(zl, v)) (by count_tac)
    have b3 := hn (pe (u :: (Zi ++ [zl]))) (s(zl, v)) (by count_tac)
    have b4 := hn [s(u, v), s(u, x1)] (s(zl, v)) (by count_tac)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a4 b4
    have hLc : leave (completeEdges V) P' =
        cyc (x2 :: x3 :: (Xr ++ [v])) ∪ cyc (u :: (Y ++ [v])) ∪ cyc (x1 :: u :: (Zi ++ [zl])) := by
      ext e
      rw [hLP', mem_symmDiff_swap hS hx1x2L hzlvL hzlx1L hx2vL e, hmemL e]
      simp only [Finset.mem_union]
      rw [mem_cyc_cons2, mem_cyc_snoc, mem_cyc_cons2, pe_cons_cons x1 u (Zi ++ [zl]),
        List.mem_cons, Sym2.eq_swap (a := v) (b := x2), Sym2.eq_swap (a := v) (b := u),
        Sym2.eq_swap (a := x1) (b := u)]
      have f1 : e ∈ pe (x2 :: x3 :: (Xr ++ [v])) → ¬ e = s(x1, x2) := fun h h' => a1 (h' ▸ h)
      have f2 : e ∈ pe (u :: (Y ++ [v])) → ¬ e = s(x1, x2) := fun h h' => a2 (h' ▸ h)
      have f3 : e ∈ pe (u :: (Zi ++ [zl])) → ¬ e = s(x1, x2) := fun h h' => a3 (h' ▸ h)
      have f4 : e = s(u, v) → ¬ e = s(x1, x2) := fun h h' => a4.1 (h'.symm.trans h)
      have f5 : e = s(u, x1) → ¬ e = s(x1, x2) := fun h h' => a4.2 (h'.symm.trans h)
      have g1 : e ∈ pe (x2 :: x3 :: (Xr ++ [v])) → ¬ e = s(zl, v) := fun h h' => b1 (h' ▸ h)
      have g2 : e ∈ pe (u :: (Y ++ [v])) → ¬ e = s(zl, v) := fun h h' => b2 (h' ▸ h)
      have g3 : e ∈ pe (u :: (Zi ++ [zl])) → ¬ e = s(zl, v) := fun h h' => b3 (h' ▸ h)
      have g4 : e = s(u, v) → ¬ e = s(zl, v) := fun h h' => b4.1 (h'.symm.trans h)
      have g5 : e = s(u, x1) → ¬ e = s(zl, v) := fun h h' => b4.2 (h'.symm.trans h)
      constructor
      · rintro (⟨h | h | h | h | h | h | h, n1, n2⟩ | h | h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact absurd h n1
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact absurd h n2
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
      · rintro (((h | h) | (h | h)) | ((h | h) | h))
        · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), f1 h, g1 h⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), f2 h, g2 h⟩
        · exact Or.inl ⟨Or.inl h, f4 h, g4 h⟩
        · exact Or.inl ⟨Or.inr (Or.inl h), f5 h, g5 h⟩
        · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), f3 h, g3 h⟩
        · exact Or.inr (Or.inl h)
    refine isChain_three (u := v) (v := u) hC1 hC2 hC3 ?_ ?_ ?_ ?_ hLc
    · intro y
      constructor
      · rintro ⟨h1, h2⟩
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1
        rcases h1 with h | h | h | h
        · exact (hd12 (by simp [h]) h2).elim
        · exact (hd12 (by simp [h]) h2).elim
        · exact (hd12 (by simp [h]) h2).elim
        · exact h
      · rintro rfl; simp
    · intro y
      constructor
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with h | h
        · exact h
        · exact (hd23 h h2).elim
      · rintro rfl; simp
    · intro y h1 h2
      exact hd13 h1 h2
    · rw [hLc]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_cyc_snoc.2 (Or.inr rfl)))
  · -- terminus x3: a 4-cycle and an (a + b + c - 3)-cycle through u and v
    left
    have hcyc2 : IsCycleList (x3 :: (bm ++ [yl, zl])) := ⟨(List.nodup_cons.1 hYn).2, by len_tac⟩
    obtain ⟨Q, D₁, D₂, hQ, hl, h1, h2, hD1, hD2, hE'⟩ :=
      finish_pair_local U hP' hUP' hcyc1 hcyc2 hdj hL'
        (two_le_inter h_u_v (by simp) (by simp) huv'.2.2.1 huv'.2.2.2)
        (m₁ := m₁) (m₂ := m₂) (by len_tac) (by len_tac) (by len_tac)
    exact ⟨Q, D₁, D₂, hQ, hl.trans hlen, h1, h2, hD1, hD2, hEqU.trans hE'⟩
  · -- terminus yl: a 4-cycle and an (a + b + c - 3)-cycle through u and v
    left
    have hcyc2 : IsCycleList (x2 :: x3 :: (bm ++ [yl])) :=
      ⟨nodup_of_count_le hYn (by count_tac), by len_tac⟩
    obtain ⟨Q, D₁, D₂, hQ, hl, h1, h2, hD1, hD2, hE'⟩ :=
      finish_pair_local U hP' hUP' hcyc1 hcyc2 hdj hL'
        (two_le_inter h_u_v (by simp) (by simp) huv'.1 huv'.2.1)
        (m₁ := m₁) (m₂ := m₂) (by len_tac) (by len_tac) (by len_tac)
    exact ⟨Q, D₁, D₂, hQ, hl.trans hlen, h1, h2, hD1, hD2, hEqU.trans hE'⟩

/-! ## Asym Lemma 2.10 -/

set_option maxHeartbeats 2000000 in
/-- **Asym Lemma 2.10**, `U`-local form, `n` odd. `P` is an `(M)*`-packing of `K_V` whose leave
is an `(a, b, c)`-chain inside `U`, `m₁ + m₂ = a + b + c`, `m₁, m₂ ≥ 3`. Then either there is an
`(M, m₁, m₂)*`-decomposition `Q ++ [D₁, D₂]` of `K_V` (equivalent to `P` off `U`, `D₁`, `D₂`
inside `U`), or an `(M)*`-packing `P'` (same lengths, equivalent to `P` off `U`) whose leave is
a `(1, a, b - 1, c)`-diamond inside `U`. -/
theorem asym_2_10_local (U : Set V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn U P) {a b c m₁ m₂ : ℕ} (hm : m₁ + m₂ = a + b + c) (hm₁ : 3 ≤ m₁)
    (hm₂ : 3 ≤ m₂) (hC : IsChain (leave (completeEdges V) P) [a, b, c]) :
    (∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ ∧
      (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧ EquivOff U P Q) ∨
    (∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      IsDiamond (leave (completeEdges V) P') 1 a (b - 1) c ∧ LeaveIn U P' ∧
      EquivOff U P P') := by
  obtain ⟨A, x, hA, hmap, hL⟩ := hC
  rcases A with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, _ | ⟨A4, A'⟩⟩⟩⟩ <;> simp at hmap
  obtain ⟨ha1, ha2, ha3⟩ := hmap
  have hlx := hA.length_x
  rcases x with _ | ⟨u, _ | ⟨v, _ | ⟨w, x'⟩⟩⟩ <;> simp at hlx
  have hm0 : ∀ y, (y ∈ A1 ∧ y ∈ A2) ↔ y = u := fun y => by simpa using hA.meet 0 (by simp) y
  have hm1 : ∀ y, (y ∈ A2 ∧ y ∈ A3) ↔ y = v := fun y => by simpa using hA.meet 1 (by simp) y
  have hap : ∀ y ∈ A1, y ∉ A3 := fun y hy => by
    simpa using hA.apart 0 2 (by simp) (by omega) y (by simpa using hy)
  have hadj : s(u, v) ∈ cycs [A1, A2, A3] := by simpa using hA.adj 0 (by simp)
  have hc1 : IsCycleList A1 := hA.isCycle _ (by simp)
  have hc2 : IsCycleList A2 := hA.isCycle _ (by simp)
  have hc3 : IsCycleList A3 := hA.isCycle _ (by simp)
  have hu1 : u ∈ A1 := ((hm0 u).2 rfl).1
  have hv3 : v ∈ A3 := ((hm1 v).2 rfl).2
  have hu3 : u ∉ A3 := hap u hu1
  have hv1 : v ∉ A1 := fun h => hap v h hv3
  have huvA2 : s(v, u) ∈ cycleEdges A2 := by
    obtain ⟨d, hd, he⟩ := mem_cycs.1 hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact absurd (mem_of_mem_cycleEdges he (Sym2.mem_mk_right _ _)) hv1
    · rw [Sym2.eq_swap]; exact he
    · exact absurd (mem_of_mem_cycleEdges he (Sym2.mem_mk_left _ _)) hu3
  -- read A1 from u, A2 as u, Q, v (closing edge vu), A3 from v
  obtain ⟨k1, l1, hk1⟩ := exists_rotate_eq_cons hu1
  obtain ⟨k3, l3, hk3⟩ := exists_rotate_eq_cons hv3
  obtain ⟨q, r, hV2, hE2⟩ := exists_form2 hc2 huvA2
  have hl1 : 3 ≤ (u :: l1).length := by rw [← hk1, List.length_rotate]; exact hc1.2
  have hl3 : 3 ≤ (v :: l3).length := by rw [← hk3, List.length_rotate]; exact hc3.2
  obtain ⟨r1, r2, R1, rfl⟩ : ∃ r1 r2 R1, l1 = r1 :: r2 :: R1 := by
    rcases l1 with _ | ⟨r1, _ | ⟨r2, R1⟩⟩
    · simp at hl1
    · simp at hl1
    · exact ⟨_, _, _, rfl⟩
  obtain ⟨β, r3, R3, rfl⟩ : ∃ β r3 R3, l3 = β :: r3 :: R3 := by
    rcases l3 with _ | ⟨β, _ | ⟨r3, R3⟩⟩
    · simp at hl3
    · simp at hl3
    · exact ⟨_, _, _, rfl⟩
  have hrot2 : (v :: u :: q :: r).rotate 1 = u :: ((q :: r) ++ [v]) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, List.rotate_cons_succ, List.rotate_zero]
    simp
  have hV1 : (u :: r1 :: r2 :: R1).Perm A1 := by rw [← hk1]; exact List.rotate_perm A1 k1
  have hV3 : (v :: β :: r3 :: R3).Perm A3 := by rw [← hk3]; exact List.rotate_perm A3 k3
  have hV2' : (u :: ((q :: r) ++ [v])).Perm A2 := by
    rw [← hrot2]; exact (List.rotate_perm _ 1).trans hV2
  have hE1 : (cycleEdges (u :: r1 :: r2 :: R1)).Perm (cycleEdges A1) := by
    rw [← hk1]; exact cycleEdges_rotate A1 k1
  have hE3 : (cycleEdges (v :: β :: r3 :: R3)).Perm (cycleEdges A3) := by
    rw [← hk3]; exact cycleEdges_rotate A3 k3
  have hE2' : (cycleEdges (u :: ((q :: r) ++ [v]))).Perm (cycleEdges A2) := by
    rw [← hrot2]; exact (cycleEdges_rotate _ 1).trans hE2
  -- name Q := q :: r
  generalize hQdef : q :: r = Q at hV2' hE2'
  have hn1 : (u :: r1 :: r2 :: R1).Nodup := hV1.nodup_iff.2 hc1.1
  have hn2 : (u :: (Q ++ [v])).Nodup := hV2'.nodup_iff.2 hc2.1
  have hn3 : (v :: β :: r3 :: R3).Nodup := hV3.nodup_iff.2 hc3.1
  have hmem1 : ∀ y, y ∈ u :: r1 :: r2 :: R1 ↔ y ∈ A1 := fun y => hV1.mem_iff
  have hmem2 : ∀ y, y ∈ u :: (Q ++ [v]) ↔ y ∈ A2 := fun y => hV2'.mem_iff
  have hmem3 : ∀ y, y ∈ v :: β :: r3 :: R3 ↔ y ∈ A3 := fun y => hV3.mem_iff
  -- all vertices: u :: v :: (S1 ++ (Q ++ S3)) is duplicate-free
  have hnd : (u :: v :: ((r1 :: r2 :: R1) ++ (Q ++ (β :: r3 :: R3)))).Nodup := by
    have hS1 := (List.nodup_cons.1 hn1).2
    have hS3 := (List.nodup_cons.1 hn3).2
    have hQv := (List.nodup_cons.1 hn2).2
    have hQn : Q.Nodup := hQv.sublist (List.sublist_append_left _ _)
    have huQ : u ∉ Q := fun h => (List.nodup_cons.1 hn2).1 (List.mem_append_left _ h)
    have hvQ : v ∉ Q := fun h => (List.nodup_append.1 hQv).2.2 v h v (by simp) rfl
    have huv : u ≠ v := fun h => hv1 (h ▸ hu1)
    have hin1 : ∀ y ∈ r1 :: r2 :: R1, y ∈ A1 := fun y hy =>
      (hmem1 y).1 (List.mem_cons_of_mem _ hy)
    have hin3 : ∀ y ∈ β :: r3 :: R3, y ∈ A3 := fun y hy =>
      (hmem3 y).1 (List.mem_cons_of_mem _ hy)
    have hinQ : ∀ y ∈ Q, y ∈ A2 := fun y hy => (hmem2 y).1 (by simp [hy])
    have huS1 := (List.nodup_cons.1 hn1).1
    have hvS3 := (List.nodup_cons.1 hn3).1
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hS1,
      List.nodup_append.2 ⟨hQn, hS3, ?_⟩, ?_⟩⟩⟩
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact huv h
      rcases List.mem_append.1 h with h | h
      · exact huS1 h
      rcases List.mem_append.1 h with h | h
      · exact huQ h
      · exact hu3 (hin3 u h)
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact hv1 (hin1 v h)
      rcases List.mem_append.1 h with h | h
      · exact hvQ h
      · exact hvS3 h
    · intro y hy z hz hyz
      have hz' : y ∈ β :: r3 :: R3 := by rw [hyz]; exact hz
      have hyv := (hm1 y).1 ⟨hinQ y hy, hin3 y hz'⟩
      rw [hyv] at hy
      exact hvQ hy
    · intro y hy z hz hyz
      have hz' : y ∈ Q ++ (β :: r3 :: R3) := by rw [hyz]; exact hz
      rcases List.mem_append.1 hz' with hz' | hz'
      · have hyu := (hm0 y).1 ⟨hin1 y hy, hinQ y hz'⟩
        rw [hyu] at hy
        exact huS1 hy
      · exact hap y (hin1 y hy) (hin3 y hz')
  -- the edges of the leave
  have hce1 : cycleEdges (u :: r1 :: r2 :: R1) = s(u, r1) :: pe (r1 :: r2 :: (R1 ++ [u])) := by
    rw [cycleEdges_cons]; simp
  have hce2 : cycleEdges (u :: (Q ++ [v])) = pe (u :: (Q ++ [v])) ++ [s(v, u)] := by
    rw [cycleEdges_cons, show u :: (Q ++ [v] ++ [u]) = (u :: Q) ++ v :: [u] by simp,
      pe_append (u :: Q) v [u]]
    simp
  have hce3 : cycleEdges (v :: β :: r3 :: R3) = s(v, β) :: pe (β :: r3 :: (R3 ++ [v])) := by
    rw [cycleEdges_cons]; simp
  have hLperm : (s(u, r1) :: pe (r1 :: r2 :: (R1 ++ [u])) ++
      (pe (u :: (Q ++ [v])) ++ [s(v, u)]) ++ (s(v, β) :: pe (β :: r3 :: (R3 ++ [v])))).Perm
      (edgesOf [A1, A2, A3]) := by
    rw [← hce1, ← hce2, ← hce3]
    simp only [edgesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.append_assoc]
    exact hE1.append (hE2'.append hE3)
  have hLn := hLperm.nodup_iff.2 hA.nodup_edgesOf
  have hmemL : ∀ e, e ∈ leave (completeEdges V) P ↔ e = s(u, r1) ∨
      e ∈ pe (r1 :: r2 :: (R1 ++ [u])) ∨ e ∈ pe (u :: (Q ++ [v])) ∨ e = s(v, u) ∨
      e = s(v, β) ∨ e ∈ pe (β :: r3 :: (R3 ++ [v])) := by
    intro e
    rw [hL, cycs, List.mem_toFinset, ← hLperm.mem_iff]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc]
  have hLfin : leave (completeEdges V) P = (s(u, r1) :: pe (r1 :: r2 :: (R1 ++ [u])) ++
      (pe (u :: (Q ++ [v])) ++ [s(v, u)]) ++
        (s(v, β) :: pe (β :: r3 :: (R3 ++ [v])))).toFinset := by
    ext e; rw [hmemL, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc]
  -- vertex facts
  have h_u_r1 : u ≠ r1 := ne_of_count_le hnd (by count_tac)
  have h_u_β : u ≠ β := ne_of_count_le hnd (by count_tac)
  have h_u_v : u ≠ v := ne_of_count_le hnd (by count_tac)
  have h_u_r3 : u ≠ r3 := ne_of_count_le hnd (by count_tac)
  have h_v_r1 : v ≠ r1 := ne_of_count_le hnd (by count_tac)
  have h_v_β : v ≠ β := ne_of_count_le hnd (by count_tac)
  have h_r1_β : r1 ≠ β := ne_of_count_le hnd (by count_tac)
  have hβ1 : β ∉ r1 :: r2 :: (R1 ++ [u]) := not_mem_of_count_le hnd (by count_tac)
  have hβ2 : β ∉ u :: (Q ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have hu3' : u ∉ β :: r3 :: (R3 ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have hv1' : v ∉ r1 :: r2 :: (R1 ++ [u]) := not_mem_of_count_le hnd (by count_tac)
  have hr12 : r1 ∉ u :: (Q ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  have hr13 : r1 ∉ β :: r3 :: (R3 ++ [v]) := not_mem_of_count_le hnd (by count_tac)
  -- edge facts
  have hr1uL : s(u, r1) ∈ leave (completeEdges V) P := (hmemL _).2 (Or.inl rfl)
  have hvβL : s(v, β) ∈ leave (completeEdges V) P :=
    (hmemL _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hβuL : s(β, u) ∉ leave (completeEdges V) P := by
    rw [hmemL]
    rintro (h | h | h | h | h | h)
    · exact s_ne_left h_u_β.symm h_r1_β.symm h
    · exact not_mem_pe_left hβ1 h
    · exact not_mem_pe_left hβ2 h
    · exact s_ne_left h_v_β.symm h_u_β.symm h
    · exact s_ne_right h_u_v h_u_β h
    · exact not_mem_pe_right hu3' h
  have hr1vL : s(r1, v) ∉ leave (completeEdges V) P := by
    rw [hmemL]
    rintro (h | h | h | h | h | h)
    · exact s_ne_right h_u_v.symm h_v_r1 h
    · exact not_mem_pe_right hv1' h
    · exact not_mem_pe_left hr12 h
    · exact s_ne_left h_v_r1.symm h_u_r1.symm h
    · exact s_ne_left h_v_r1.symm h_r1_β h
    · exact not_mem_pe_left hr13 h
  have hr1U : r1 ∈ U := hU _ hr1uL r1 (Sym2.mem_mk_right _ _)
  have huU : u ∈ U := hU _ hr1uL u (Sym2.mem_mk_left _ _)
  have hβU : β ∈ U := hU _ hvβL β (Sym2.mem_mk_right _ _)
  -- the switch: (r1, β)-switch with origin u
  have hZu : InZ (leave (completeEdges V) P) r1 β u :=
    ⟨h_u_r1, h_u_β, Or.inl ⟨by rw [Sym2.eq_swap]; exact hr1uL, hβuL⟩⟩
  obtain ⟨-, -, -, -, hZt, -⟩ := switch_spec h_r1_β hP hZu
  have htU : pairZ r1 β P u ∈ U := Loc.inZ_mem hU hZt
  -- Lemma 2.3 with the path [r1, u, v, β]
  have hXn : (r1 :: u :: ([] ++ [v, β])).Nodup := nodup_of_count_le hnd (by count_tac)
  have hYn : (r1 :: r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3, β])).Nodup :=
    nodup_of_count_le hnd (by count_tac)
  have hpe1 : pe (r1 :: u :: ([] ++ [v, β])) = [s(u, r1), s(v, u), s(v, β)] := by
    simp only [List.nil_append, pe_cons_cons, pe_single]
    rw [Sym2.eq_swap (a := r1) (b := u), Sym2.eq_swap (a := u) (b := v)]
  have hpe2 : pe (r1 :: r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3, β])) =
      pe (r1 :: r2 :: (R1 ++ [u])) ++ pe (u :: (Q ++ [v])) ++
        (pe (β :: r3 :: (R3 ++ [v]))).reverse := by
    rw [show r1 :: r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3, β]) =
      (r1 :: r2 :: R1) ++ u :: (Q ++ v :: (R3.reverse ++ [r3, β])) by simp,
      pe_append (r1 :: r2 :: R1) u (Q ++ v :: (R3.reverse ++ [r3, β])),
      show u :: (Q ++ v :: (R3.reverse ++ [r3, β])) = (u :: Q) ++ v :: (R3.reverse ++ [r3, β]) by
        simp,
      pe_append (u :: Q) v (R3.reverse ++ [r3, β]),
      show v :: (R3.reverse ++ [r3, β]) = (β :: r3 :: (R3 ++ [v])).reverse by simp,
      pe_reverse (β :: r3 :: (R3 ++ [v]))]
    simp
  have hperm : (pe (r1 :: u :: ([] ++ [v, β])) ++
      pe (r1 :: r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3, β]))).Perm
      (s(u, r1) :: pe (r1 :: r2 :: (R1 ++ [u])) ++
        (pe (u :: (Q ++ [v])) ++ [s(v, u)]) ++ (s(v, β) :: pe (β :: r3 :: (R3 ++ [v])))) := by
    rw [hpe1, hpe2, List.perm_iff_count]
    count_tac
  have hE := hperm.nodup_iff.2 hLn
  have hLf : leave (completeEdges V) P = (pe (r1 :: u :: ([] ++ [v, β])) ++
      pe (r1 :: r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3, β]))).toFinset := by
    rw [hLfin]; exact List.toFinset_eq_of_perm _ _ hperm.symm
  obtain ⟨P', hP', hlen, hEq, hLP', -, hcase⟩ :=
    asym_2_3 (x0 := r1) (x1 := u) (xl := v) (xk := β) (y1 := r2) (yl := r3) (am := [])
      (bm := R1 ++ u :: (Q ++ v :: R3.reverse)) hP hXn hYn hE hLf h_u_r3
  have hEqU : EquivOff U P P' := Loc.equivOff_of_switch hr1U hβU hEq
  have hUP' : LeaveIn U P' := fun e he => by
    rw [hLP'] at he
    exact Loc.leaveIn_symmDiff hU (Loc.four_in hr1U hβU huU htU) e he
  have hla : a = (u :: r1 :: r2 :: R1).length := by rw [← ha1]; exact hV1.length_eq.symm
  have hlb : b = (u :: (Q ++ [v])).length := by rw [← ha2]; exact hV2'.length_eq.symm
  have hlc : c = (v :: β :: r3 :: R3).length := by rw [← ha3]; exact hV3.length_eq.symm
  simp only [List.length_cons, List.length_append, List.length_nil] at hla hlb hlc
  have hcyc1 : IsCycleList (u :: ([] ++ [v, β])) := ⟨(List.nodup_cons.1 hXn).2, by simp⟩
  rcases hcase with ht | ⟨-, hL', hdj⟩ | ⟨-, hL', hdj⟩
  · -- terminus v: the leave becomes a (1, a, b - 1, c)-diamond
    right
    rw [ht] at hLP'
    refine ⟨P', hP', hlen, ?_, hUP', hEqU⟩
    have hS : ∀ e, e ∈ ({s(r1, u), s(β, u), s(r1, v), s(β, v)} : Finset (Sym2 V)) ↔
        e = s(u, r1) ∨ e = s(v, β) ∨ e = s(β, u) ∨ e = s(r1, v) := by
      intro e
      rw [Sym2.eq_swap (a := r1) (b := u), Sym2.eq_swap (a := β) (b := v)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      clear * -
      tauto
    have hd0 : pe (u :: ([] ++ [v])) = [s(v, u)] := by
      rw [Sym2.eq_swap]; simp
    have hd1 : pe (u :: ((r1 :: r2 :: R1).reverse ++ [v])) =
        (pe (r1 :: r2 :: (R1 ++ [u]))).reverse ++ [s(r1, v)] := by
      rw [show u :: ((r1 :: r2 :: R1).reverse ++ [v]) = (u :: (R1.reverse ++ [r2])) ++ r1 :: [v] by
        simp, pe_append (u :: (R1.reverse ++ [r2])) r1 [v],
        show (u :: (R1.reverse ++ [r2])) ++ [r1] = (r1 :: r2 :: (R1 ++ [u])).reverse by simp,
        pe_reverse (r1 :: r2 :: (R1 ++ [u]))]
      simp
    have hd3 : pe (u :: ((β :: r3 :: R3) ++ [v])) = s(β, u) :: pe (β :: r3 :: (R3 ++ [v])) := by
      rw [Sym2.eq_swap]; simp
    have hDE : diamondEdges u v [] (r1 :: r2 :: R1).reverse Q (β :: r3 :: R3) =
        s(v, u) :: ((pe (r1 :: r2 :: (R1 ++ [u]))).reverse ++ [s(r1, v)] ++
          pe (u :: (Q ++ [v])) ++ s(β, u) :: pe (β :: r3 :: (R3 ++ [v]))) := by
      simp only [diamondEdges, hd0, hd1, hd3]
      simp
    have hDn : (diamondEdges u v [] (r1 :: r2 :: R1).reverse Q (β :: r3 :: R3)).Nodup := by
      have hbig := nodup_append_pair hLn (x := s(β, u)) (y := s(r1, v))
        (fun h => hβuL (by rw [hLfin]; exact List.mem_toFinset.2 h))
        (fun h => hr1vL (by rw [hLfin]; exact List.mem_toFinset.2 h))
        (s_ne_left h_r1_β.symm h_v_β.symm)
      rw [hDE]
      exact nodup_of_count_le hbig (by count_tac)
    have hdia := isDiamond_mk (u := u) (v := v) (X := (r1 :: r2 :: R1).reverse) (Y := Q)
      (Z := β :: r3 :: R3) (nodup_of_count_le hnd (by count_tac))
      (nodup_of_count_le hnd (by count_tac))
      (fun z hz hz' => disj_of_count_le (l₁ := (r1 :: r2 :: R1).reverse)
        (l₂ := Q ++ (β :: r3 :: R3)) hnd (by count_tac) hz hz') (List.Perm.refl _) hDn
    have hlen1 : (r1 :: r2 :: R1).reverse.length + 1 = a := by len_tac
    have hlen2 : Q.length + 1 = b - 1 := by len_tac
    have hlen3 : (β :: r3 :: R3).length + 1 = c := by len_tac
    rw [hlen1, hlen2, hlen3] at hdia
    convert hdia using 1
    -- the leave is the diamond's edge set
    have hn := fun (l : List (Sym2 V)) (f : Sym2 V)
        (hc : ∀ e, (f :: l).count e ≤ (s(u, r1) :: pe (r1 :: r2 :: (R1 ++ [u])) ++
          (pe (u :: (Q ++ [v])) ++ [s(v, u)]) ++
            (s(v, β) :: pe (β :: r3 :: (R3 ++ [v])))).count e) => not_mem_of_count_le hLn hc
    have a1 := hn (pe (r1 :: r2 :: (R1 ++ [u]))) (s(u, r1)) (by count_tac)
    have a2 := hn (pe (u :: (Q ++ [v]))) (s(u, r1)) (by count_tac)
    have a3 := hn (pe (β :: r3 :: (R3 ++ [v]))) (s(u, r1)) (by count_tac)
    have a4 := hn [s(v, u)] (s(u, r1)) (by count_tac)
    have b1 := hn (pe (r1 :: r2 :: (R1 ++ [u]))) (s(v, β)) (by count_tac)
    have b2 := hn (pe (u :: (Q ++ [v]))) (s(v, β)) (by count_tac)
    have b3 := hn (pe (β :: r3 :: (R3 ++ [v]))) (s(v, β)) (by count_tac)
    have b4 := hn [s(v, u)] (s(v, β)) (by count_tac)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a4 b4
    ext e
    rw [hLP', mem_symmDiff_swap hS hr1uL hvβL hβuL hr1vL e, hmemL e, hDE, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false]
    have f1 : e ∈ pe (r1 :: r2 :: (R1 ++ [u])) → ¬ e = s(u, r1) := fun h h' => a1 (h' ▸ h)
    have f2 : e ∈ pe (u :: (Q ++ [v])) → ¬ e = s(u, r1) := fun h h' => a2 (h' ▸ h)
    have f3 : e ∈ pe (β :: r3 :: (R3 ++ [v])) → ¬ e = s(u, r1) := fun h h' => a3 (h' ▸ h)
    have f4 : e = s(v, u) → ¬ e = s(u, r1) := fun h h' => a4 (h'.symm.trans h)
    have g1 : e ∈ pe (r1 :: r2 :: (R1 ++ [u])) → ¬ e = s(v, β) := fun h h' => b1 (h' ▸ h)
    have g2 : e ∈ pe (u :: (Q ++ [v])) → ¬ e = s(v, β) := fun h h' => b2 (h' ▸ h)
    have g3 : e ∈ pe (β :: r3 :: (R3 ++ [v])) → ¬ e = s(v, β) := fun h h' => b3 (h' ▸ h)
    have g4 : e = s(v, u) → ¬ e = s(v, β) := fun h h' => b4 (h'.symm.trans h)
    simp only [ne_eq]
    clear * - f1 f2 f3 f4 g1 g2 g3 g4
    generalize (e ∈ pe (r1 :: r2 :: (R1 ++ [u]))) = P1 at f1 g1 ⊢
    generalize (e ∈ pe (u :: (Q ++ [v]))) = P2 at f2 g2 ⊢
    generalize (e ∈ pe (β :: r3 :: (R3 ++ [v]))) = P3 at f3 g3 ⊢
    generalize (e = s(v, u)) = Lvu at f4 g4 ⊢
    generalize (e = s(u, r1)) = Lur1 at f1 f2 f3 f4 ⊢
    generalize (e = s(v, β)) = Lvb at g1 g2 g3 g4 ⊢
    generalize (e = s(β, u)) = Ebu
    generalize (e = s(r1, v)) = Er1v
    tauto
  · -- terminus r2: a 3-cycle and an (a + b + c - 3)-cycle through u and v
    left
    have hcyc2 : IsCycleList (r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3, β])) :=
      ⟨(List.nodup_cons.1 hYn).2, by len_tac⟩
    obtain ⟨Q', D₁, D₂, hQ, hl, h1, h2, hD1, hD2, hE'⟩ :=
      finish_pair_local U hP' hUP' hcyc1 hcyc2 hdj hL'
        (two_le_inter h_u_v (by simp) (by simp) (by simp) (by simp))
        (m₁ := m₁) (m₂ := m₂) (by len_tac) (by len_tac) (by len_tac)
    exact ⟨Q', D₁, D₂, hQ, hl.trans hlen, h1, h2, hD1, hD2, hEqU.trans hE'⟩
  · -- terminus r3: a 3-cycle and an (a + b + c - 3)-cycle through u and v
    left
    have hcyc2 : IsCycleList (r1 :: r2 :: (R1 ++ u :: (Q ++ v :: R3.reverse) ++ [r3])) :=
      ⟨nodup_of_count_le hYn (by count_tac), by len_tac⟩
    obtain ⟨Q', D₁, D₂, hQ, hl, h1, h2, hD1, hD2, hE'⟩ :=
      finish_pair_local U hP' hUP' hcyc1 hcyc2 hdj hL'
        (two_le_inter h_u_v (by simp) (by simp) (by simp) (by simp))
        (m₁ := m₁) (m₂ := m₂) (by len_tac) (by len_tac) (by len_tac)
    exact ⟨Q', D₁, D₂, hQ, hl.trans hlen, h1, h2, hD1, hD2, hEqU.trans hE'⟩

end A29210

end Alspach
