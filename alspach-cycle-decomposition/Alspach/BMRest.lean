module

public import Alspach.BMH1

@[expose] public section

/-!
# BM `h = 1` for `n ≡ 0, 16, 18 (mod 24)`: `BMH1.OneHamRest` proved

`K_n - F` (`n` even) is `a` triangles plus one Hamilton cycle. Every construction invariant under
`x ↦ x + p` with `n / p` even fails for `n ≡ 0, 16 (mod 24)` (the parity of the differences), so
this one is cyclic except at one spot (a *trade*).

Differences `{1, ..., n/2 - 1}` (BM Lemma 3.1 adds `F` = difference `n/2`, `from_head`):
* cyclic difference triples on `S`, including `{1, a, a+1}` and `{3, a-1, a+2}`; they give the
  triangles `t1 = (0, 1, a+1)` and `t2 = (-1, 2, a+1)`;
* a gadget on `G` (`S ∪ G = {1, ..., n/2 - 1}`): triangles `Q` and a 2-factor `H₀` with two
  components, one containing the edge `{0, 2}`, the other `{-1, 1}`;
* the trade: `t1, t2, {0,2}, {-1,1}` are replaced by `(0, 2, a+1)`, `(-1, 1, a+1)`, `{0,1}`, `{-1,2}`;
  `H₀` becomes one Hamilton cycle `H` (`trade`).

Gadgets:
* `n ≡ 4 (mod 6)`: `G = {2}`, `Q = ∅`, `H = 0, 1, 3, ..., n-1, 2, 4, ..., n-2` (`vA`);
* `n ≡ 0 (mod 6)`: `G = {2, 4}`, `Q` = triangles `(6i+1, 6i+3, 6i+5)`, `(6i+2, 6i+4, 6i+6)`
  (BM Lemma 3.2 on each half), `H` = the two Lemma 3.2 cycles joined (`vB`).

Triples: `a = n/2 - 3`, plus perfect Langford of defect 4, order `4k` (`n = 24k + 16`, `k ≥ 2`), or
defect 5, order `4k - 3` (`n = 24k`, `k ≥ 3`) / `4k` (`n = 24k + 18`, `k ≥ 3`); explicit lists for
`n = 16, 18, 24, 40, 42, 48, 66`.
-/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]

/-! ## Small tools -/

/-- A list of (possibly wrapped) triples with pairwise disjoint difference sets and union `D`. -/
def DTPL (n : ℕ) (T : List (ℕ × ℕ)) (D : Finset ℕ) : Prop :=
  (∀ p ∈ T, tgoodw n p) ∧ T.Pairwise (fun p q => Disjoint (tsetw n p) (tsetw n q)) ∧
    dsetw n T = D

theorem cast_cg {x y : ℕ} (h : cg n x y) : ((x : ℕ) : ZMod n) = ((y : ℕ) : ZMod n) := by
  rcases h with rfl | rfl | rfl
  · rfl
  · simp
  · simp

theorem sum_len3 {cs : List (List (ZMod n))} (h : ∀ c ∈ cs, c.length = 3) :
    (cs.map List.length).sum = 3 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, h c List.mem_cons_self,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd)), List.length_cons]
    ring

theorem circ_mono {S S' : Finset ℕ} (h : S ⊆ S') {e : Sym2 (ZMod n)} (he : e ∈ circulant n S) :
    e ∈ circulant n S' := by
  obtain ⟨hd, x, s, hs, rfl⟩ := mem_circulant.1 he
  exact mem_circulant.2 ⟨hd, x, s, h hs, rfl⟩

theorem mem_eo {cs : List (List (ZMod n))} {c : List (ZMod n)} {e : Sym2 (ZMod n)}
    (hc : c ∈ cs) (he : e ∈ cycleEdges c) : e ∈ edgesOf cs :=
  mem_edgesOf.2 ⟨c, hc, he⟩

/-- An edge of the triangle `(a, b, c)`, endpoints matched up to `cg`. -/
theorem tri_edge {a b c x y : ℕ}
    (h : (cg n x a ∧ cg n y b) ∨ (cg n x b ∧ cg n y a) ∨ (cg n x b ∧ cg n y c) ∨
      (cg n x c ∧ cg n y b) ∨ (cg n x c ∧ cg n y a) ∨ (cg n x a ∧ cg n y c)) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ cycleEdges (tri n a b c) := by
  rw [tri_edges]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [cast_cg h1, cast_cg h2] <;> simp [Sym2.eq_swap]

/-- An edge of the Hamilton cycle `hl n v`, endpoints matched up to `cg`, either orientation. -/
theorem hl_edge' {v : ℕ → ℕ} {i x y : ℕ} (hi : i < n)
    (h : (cg n (v i) x ∧ cg n (v ((i + 1) % n)) y) ∨ (cg n (v i) y ∧ cg n (v ((i + 1) % n)) x)) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ cycleEdges (BM31.hl n v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← cast_cg h1, ← cast_cg h2]; exact hl_mem hi rfl rfl
  · rw [Sym2.eq_swap, ← cast_cg h1, ← cast_cg h2]; exact hl_mem hi rfl rfl

theorem tri_in {Q : List (ℕ × ℕ × ℕ)} {p q r : ℕ} (h : (p, q, r) ∈ Q) : tri n p q r ∈ tris n Q :=
  List.mem_map.2 ⟨(p, q, r), h, rfl⟩

/-- The two traded-in triangles. -/
def u1 (n a : ℕ) : List (ZMod n) := tri n 0 2 (a + 1)
def u2 (n a : ℕ) : List (ZMod n) := tri n (n - 1) 1 (a + 1)
/-- The two traded-out triangles (from the triples `(1, a)` at `x = 0` and `(3, a-1)` at `x = n-1`). -/
def w1 (n a : ℕ) : List (ZMod n) := tri n 0 1 (a + 1)
def w2 (n a : ℕ) : List (ZMod n) := tri n (n - 1) (n + 2) (n + a + 1)

/-! ## The trade -/

set_option maxHeartbeats 1000000 in
theorem trade {a : ℕ} {T : List (ℕ × ℕ)} {S G : Finset ℕ} {Q : List (ℕ × ℕ × ℕ)} {v : ℕ → ℕ}
    (hn : 8 ≤ n) (hev : n % 2 = 0)
    (hT : DTPL n ((1, a) :: (3, a - 1) :: T) S) (ha : 4 ≤ a) (ha2 : 2 * (a + 2) < n)
    (hSG : Disjoint S G) (hU : S ∪ G = Finset.Icc 1 (n / 2 - 1))
    (hQok : ∀ t ∈ Q, tok n t)
    (hQsub : ∀ e ∈ edgesOf (tris n Q), e ∈ circulant n (Finset.Icc 1 (n / 2 - 1)))
    (hvlt : ∀ i < n, v i < n) (hvinj : ∀ i < n, ∀ j < n, v i = v j → i = j)
    (hvsub : ∀ i < n, s(((v i : ℕ) : ZMod n), ((v ((i + 1) % n) : ℕ) : ZMod n)) ∈
      circulant n (Finset.Icc 1 (n / 2 - 1)))
    (h01 : s(((0 : ℕ) : ZMod n), ((1 : ℕ) : ZMod n)) ∈ cycleEdges (BM31.hl n v))
    (h2m : s(((n - 1 : ℕ) : ZMod n), ((2 : ℕ) : ZMod n)) ∈ cycleEdges (BM31.hl n v))
    (hGcov : ∀ x < n, ∀ s ∈ G, s(((x : ℕ) : ZMod n), ((x + s : ℕ) : ZMod n)) ∈
      edgesOf (u1 n a :: u2 n a :: (tris n Q ++ [BM31.hl n v])))
    (hcount : 3 * Q.length + n = n * G.card) :
    ∃ ts : List (List (ZMod n)), ∃ H : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 1 (n / 2 - 1))) (ts ++ [H]) ∧
      3 * ts.length + n = n * (n / 2 - 1) ∧ (∀ c ∈ ts, c.length = 3) ∧ H.length = n := by
  obtain ⟨hTg, hTd, hTS⟩ := hT
  set E := circulant n (Finset.Icc 1 (n / 2 - 1)) with hE
  set L := tris n (dtsL n ((1, a) :: (3, a - 1) :: T)) with hL
  have hold : IsDecomp (circulant n S) L := by rw [← hTS]; exact dtsw_decomp hTg hTd
  have hLeq : L = tris n (dtL n 1 a) ++ (tris n (dtL n 3 (a - 1)) ++ tris n (dtsL n T)) := by
    rw [hL]; simp only [dtsL, tris_append]
  have hw1 : w1 n a ∈ L := by
    have hm : (0, 0 + 1, 0 + 1 + a) ∈ dtL n 1 a :=
      List.mem_map.2 ⟨0, List.mem_range.2 (NeZero.pos n), rfl⟩
    have e : w1 n a = tri n 0 (0 + 1) (0 + 1 + a) := by
      rw [w1, show 0 + 1 + a = a + 1 by omega]
    rw [hLeq, e]
    exact List.mem_append_left _ (tri_in hm)
  have hw2 : w2 n a ∈ L := by
    have hm : (n - 1, n - 1 + 3, n - 1 + 3 + (a - 1)) ∈ dtL n 3 (a - 1) :=
      List.mem_map.2 ⟨n - 1, List.mem_range.2 (by omega), rfl⟩
    have e : w2 n a = tri n (n - 1) (n - 1 + 3) (n - 1 + 3 + (a - 1)) := by
      rw [w2, show n - 1 + 3 = n + 2 by omega, show n + 2 + (a - 1) = n + a + 1 by omega]
    rw [hLeq, e]
    exact List.mem_append_right _ (List.mem_append_left _ (tri_in hm))
  have hw12 : w1 n a ≠ w2 n a := by
    intro h
    have := congrArg List.head? h
    simp only [w1, w2, tri, List.head?_cons, Option.some.injEq] at this
    exact BM31.natCast_ne (n := n) (show 0 < n by omega) (show n - 1 < n by omega) (by omega)
      this
  set L' := (L.erase (w1 n a)).erase (w2 n a) with hL'
  have hL'sub : ∀ c ∈ L', c ∈ L := fun c hc =>
    List.mem_of_mem_erase (List.mem_of_mem_erase hc)
  have hw2' : w2 n a ∈ L.erase (w1 n a) := (List.mem_erase_of_ne hw12.symm).2 hw2
  have hlenL' : L'.length = L.length - 2 := by
    rw [hL', List.length_erase_of_mem hw2', List.length_erase_of_mem hw1]; omega
  have hlenL : L.length = n * (T.length + 2) := by
    rw [hL, tris_length, len_dtsL]; simp only [List.length_cons]
  have hL3 : ∀ c ∈ L, c.length = 3 := tris_len3 _
  -- the counts
  have hSc : n * S.card = 3 * (n * (T.length + 2)) := by
    have h1 := hold.sum_length
    rw [sum_len3 hL3, hlenL] at h1
    rw [h1, card_circulant]
    intro s hs
    have : s ∈ S ∪ G := Finset.mem_union_left _ hs
    rw [hU, Finset.mem_Icc] at this; omega
  have hUc : S.card + G.card = n / 2 - 1 := by
    rw [← Finset.card_union_of_disjoint hSG, hU, Nat.card_Icc]; omega
  have hEc : E.card = n * (n / 2 - 1) := by
    rw [hE, card_circulant (fun s hs => by rw [Finset.mem_Icc] at hs; omega), Nat.card_Icc,
      Nat.add_sub_cancel]
  -- the new triangles and Hamilton cycle
  have hu1 : IsCycleList (u1 n a) := by
    unfold u1; exact tri_cycle (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu2 : IsCycleList (u2 n a) := by
    unfold u2; exact tri_cycle (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hH := BM31.hl_cycle (n := n) (by omega) hvlt hvinj
  have hIcc : ∀ s, 1 ≤ s → 2 * s < n → s ∈ Finset.Icc 1 (n / 2 - 1) := by
    intro s h1 h2; rw [Finset.mem_Icc]; omega
  have hu1s : ∀ e ∈ cycleEdges (u1 n a), e ∈ E := by
    intro e he
    simp only [u1, tri_edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact edge_d (s := 2) (hIcc 2 (by norm_num) (by omega)) (by norm_num) (by omega) (by omega)
        (by omega) (by omega)
    · exact edge_d (s := a - 1) (hIcc _ (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · exact edge_d (s := a + 1) (hIcc _ (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  have hu2s : ∀ e ∈ cycleEdges (u2 n a), e ∈ E := by
    intro e he
    simp only [u2, tri_edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact edge_d (s := 2) (hIcc 2 (by norm_num) (by omega)) (by norm_num) (by omega) (by omega)
        (by omega) (by omega)
    · exact edge_d (s := a) (hIcc _ (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · exact edge_d (s := a + 2) (hIcc _ (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  have hSE : ∀ e ∈ circulant n S, e ∈ E := fun e he =>
    circ_mono (fun s hs => by rw [← hU]; exact Finset.mem_union_left _ hs) he
  have hts3 : ∀ c ∈ L' ++ (u1 n a :: u2 n a :: tris n Q), c.length = 3 := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | hc
    · exact hL3 c (hL'sub c hc)
    · rfl
    · rfl
    · exact tris_len3 _ c hc
  have hcnt : 3 * (L' ++ (u1 n a :: u2 n a :: tris n Q)).length + n = n * (n / 2 - 1) := by
    simp only [List.length_append, List.length_cons, tris_length, hlenL', hlenL]
    have h2 : 2 ≤ n * (T.length + 2) := by nlinarith
    have hsplit : n * (n / 2 - 1) = n * S.card + n * G.card := by rw [← hUc, Nat.mul_add]
    omega
  refine ⟨L' ++ (u1 n a :: u2 n a :: tris n Q), BM31.hl n v, ?_, ?_, ?_, BM31.hl_length _⟩
  · apply decomp_of_cover
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with (hc | rfl | rfl | hc) | rfl
      · exact hold.toIsPacking.isCycle c (hL'sub c hc)
      · exact hu1
      · exact hu2
      · exact tris_cycles hQok c hc
      · exact hH
    · intro e he
      obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with (hc | rfl | rfl | hc) | rfl
      · exact hSE e (hold.toIsPacking.subset e (mem_eo (hL'sub c hc) he))
      · exact hu1s e he
      · exact hu2s e he
      · exact hQsub e (mem_eo hc he)
      · exact BM31.hl_sub hvsub e he
    · intro e he
      have hsub : ∀ e, e ∈ edgesOf (u1 n a :: u2 n a :: (tris n Q ++ [BM31.hl n v])) →
          e ∈ edgesOf ((L' ++ u1 n a :: u2 n a :: tris n Q) ++ [BM31.hl n v]) := by
        intro e he
        obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
        refine mem_eo ?_ he
        simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hc ⊢
        tauto
      have hu1m : ∀ e ∈ cycleEdges (u1 n a),
          e ∈ edgesOf ((L' ++ u1 n a :: u2 n a :: tris n Q) ++ [BM31.hl n v]) :=
        fun e he => mem_eo (by simp) he
      have hu2m : ∀ e ∈ cycleEdges (u2 n a),
          e ∈ edgesOf ((L' ++ u1 n a :: u2 n a :: tris n Q) ++ [BM31.hl n v]) :=
        fun e he => mem_eo (by simp) he
      have hHm : ∀ e ∈ cycleEdges (BM31.hl n v),
          e ∈ edgesOf ((L' ++ u1 n a :: u2 n a :: tris n Q) ++ [BM31.hl n v]) :=
        fun e he => mem_eo (by simp) he
      obtain ⟨x, y, s, hx, hy, hs, rfl, hxy⟩ := circ_edge he (by
        intro s hs; rw [Finset.mem_Icc] at hs; omega)
      by_cases hsG : s ∈ G
      · refine hsub _ ?_
        have := hGcov x hx s hsG
        have e : ((y : ℕ) : ZMod n) = ((x + s : ℕ) : ZMod n) :=
          cast_cg (by unfold cg; omega)
        rwa [e]
      · have hsS : s ∈ S := by
          rw [← hU, Finset.mem_union] at hs; tauto
        have heS : s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n S := by
          rw [Finset.mem_Icc] at hs
          exact edge_d hsS (by omega) (by omega) hx hy (by omega)
        obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 (hold.cover _ heS)
        by_cases h1 : c = w1 n a
        · subst h1
          simp only [w1, tri_edges, List.mem_cons, List.not_mem_nil, or_false] at hec
          rcases hec with h | h | h <;> rw [h]
          · exact hHm _ h01
          · exact hu2m _ (tri_edge (by unfold cg; omega))
          · exact hu1m _ (tri_edge (by unfold cg; omega))
        by_cases h2 : c = w2 n a
        · subst h2
          simp only [w2, tri_edges, List.mem_cons, List.not_mem_nil, or_false] at hec
          rcases hec with h | h | h <;> rw [h]
          · have e2 : (((n + 2 : ℕ)) : ZMod n) = ((2 : ℕ) : ZMod n) :=
              cast_cg (by unfold cg; omega)
            rw [e2]; exact hHm _ h2m
          · exact hu1m _ (tri_edge (by unfold cg; omega))
          · exact hu2m _ (tri_edge (by unfold cg; omega))
        · have hcL' : c ∈ L' := (List.mem_erase_of_ne h2).2 ((List.mem_erase_of_ne h1).2 hc)
          exact mem_eo (by simp [hcL']) hec
    · rw [List.map_append, List.sum_append, sum_len3 hts3, hEc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BM31.hl_length]
      omega
  · exact hcnt
  · exact hts3

/-- The head decomposition: `⟨{1, ..., n/2 - 1}⟩_n` into triangles and one Hamilton cycle. -/
def Head (n : ℕ) [NeZero n] : Prop :=
  ∃ ts : List (List (ZMod n)), ∃ H : List (ZMod n),
    IsDecomp (circulant n (Finset.Icc 1 (n / 2 - 1))) (ts ++ [H]) ∧
    3 * ts.length + n = n * (n / 2 - 1) ∧ (∀ c ∈ ts, c.length = 3) ∧ H.length = n

/-- An edge with a small difference `s`, `2s < n`, endpoints below `3n`. -/
theorem eI {x y s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 1 ≤ n / 2)
    (h : x = y + s ∨ y = x + s ∨ x + n = y + s ∨ y + n = x + s ∨
      x = y + s + n ∨ y = x + s + n ∨ x + 2 * n = y + s ∨ y + 2 * n = x + s) :
    s(((x : ℕ) : ZMod n), ((y : ℕ) : ZMod n)) ∈ circulant n (Finset.Icc 1 (n / 2 - 1)) :=
  edge_mod (by rw [Finset.mem_Icc]; omega) hs1 (by omega) h

theorem gl_mem {a : ℕ} {Q : List (ℕ × ℕ × ℕ)} {v : ℕ → ℕ} {c : List (ZMod n)}
    {e : Sym2 (ZMod n)} (hc : c = u1 n a ∨ c = u2 n a ∨ c = BM31.hl n v ∨ c ∈ tris n Q)
    (he : e ∈ cycleEdges c) :
    e ∈ edgesOf (u1 n a :: u2 n a :: (tris n Q ++ [BM31.hl n v])) := by
  refine mem_eo ?_ he
  simp only [List.mem_cons, List.mem_append, List.mem_singleton]
  tauto

/-! ## Gadget A: `n ≡ 4 (mod 6)`, `G = {2}` -/

/-- `H = 0, 1, 3, 5, ..., n-1, 2, 4, ..., n-2`. -/
def vA (n i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ n / 2 then 2 * i - 1 else 2 * (i - n / 2)

set_option maxHeartbeats 2000000 in
theorem gadgetA {a : ℕ} {T : List (ℕ × ℕ)} {S : Finset ℕ} (hn : 8 ≤ n) (hev : n % 2 = 0)
    (hT : DTPL n ((1, a) :: (3, a - 1) :: T) S) (ha : 4 ≤ a) (ha2 : 2 * (a + 2) < n)
    (hS : S = Finset.Icc 1 (n / 2 - 1) \ {2}) : Head n := by
  subst hS
  refine trade (G := {2}) (Q := []) (v := vA n) hn hev hT ha ha2 Finset.sdiff_disjoint ?_
    (by simp) (by simp [tris]) ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
  · ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega
  · intro i hi; unfold vA; split_ifs <;> first | contradiction | omega
  · intro i hi j hj h; unfold vA at h; split_ifs at h <;> omega
  · intro i hi
    rw [succ_mod_eq hi]
    unfold vA
    split_ifs <;> first
      | contradiction
      | exact eI (s := 1) (by omega) (by omega) (by omega)
      | exact eI (s := 2) (by omega) (by omega) (by omega)
      | exact eI (s := 3) (by omega) (by omega) (by omega)
  · exact hl_edge' (i := 0) (by omega) (by rw [succ_mod_eq (i := 0) (k := n) (by omega)]; unfold vA cg; split_ifs <;> first | contradiction | omega)
  · exact hl_edge' (i := n / 2) (by omega)
      (by rw [succ_mod_eq (i := n / 2) (k := n) (by omega)]; unfold vA cg; split_ifs <;> first | contradiction | omega)
  · intro x hx s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    by_cases h0 : x = 0
    · exact gl_mem (Or.inl rfl) (tri_edge (by unfold cg; omega))
    by_cases h1 : x = n - 1
    · exact gl_mem (Or.inr (Or.inl rfl)) (tri_edge (by unfold cg; omega))
    by_cases h2 : x = n - 2
    · exact gl_mem (Or.inr (Or.inr (Or.inl rfl))) (hl_edge' (i := n - 1) (by omega)
        (by rw [succ_mod_eq (i := n - 1) (k := n) (by omega)]; unfold vA cg; split_ifs <;> first | contradiction | omega))
    rcases Nat.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact gl_mem (Or.inr (Or.inr (Or.inl rfl))) (hl_edge' (i := n / 2 + r) (by omega)
        (by rw [succ_mod_eq (i := n / 2 + r) (k := n) (by omega)]; unfold vA cg; split_ifs <;> first | contradiction | omega))
    · exact gl_mem (Or.inr (Or.inr (Or.inl rfl))) (hl_edge' (i := r + 1) (by omega)
        (by rw [succ_mod_eq (i := r + 1) (k := n) (by omega)]; unfold vA cg; split_ifs <;> first | contradiction | omega))


end BMRest
end Alspach
