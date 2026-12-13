module

public import Alspach.AsymOneDeg4
public import Alspach.AsymEquitFull

@[expose] public section

/-!
# Asym Lemma 3.1, `n` odd

Bryant-Horsley 2010, Lemma 3.1 (p. 1267-1268): if `h ≥ (m + m')/2`, `m + m' + h ≤ n + 1` and `K_n`
has an `(M, h, m, m')*`-decomposition, then it has an `(M, h, m + m')*`-decomposition.

Lean form (`asym_3_1`): `IsDecomp (completeEdges V) (P ++ [C, D, D'])` with `|C| = h`, `|D| = m`,
`|D'| = m'`, `m + m' ≤ 2h`, `h + m + m' ≤ |V| + 1` gives `Q ++ [D₁, D₂]` decomposing `K_V`, `Q` with
the lengths of `P`, `|D₁| = h`, `|D₂| = m + m'`. V never cites this lemma in a `U`-local form
(it enters only through Asym Thm 4.1, cases (1b) and Thm 4.2), so only the plain form is given.

Proof (the paper's, with one bookkeeping change). `L₀ = C ∪ D ∪ D'` is the leave of `P`.
* Case 1 (the three cycles are vertex-disjoint): the `(y, z)`-switch with origin `x`
  (`y ∈ D`, `z ∈ D'`, `x` a neighbour of `y`). Terminus the other neighbour of `y`: the leave is
  `C` plus an `(m, m')`-chain, finish with 2.14 (`case1a`). Terminus a neighbour of `z`: the leave
  is `C` plus one `(m + m')`-cycle (`case1b`).
* Otherwise the paper's Cases 2 and 3: repeat 2.15 (isolated `u`, `v` of degree `≥ 4`) down to two
  degree-4 vertices (via the adjacent 2.15 step at a degree-6 vertex), then 2.11 if the leave is
  connected, else one more 2.15 step and 2.14 (`stage1`, `stage2`, `stage2'`, `reduceX`).
  The paper's `r` is the excess `ex L = Σ_v (deg v / 2 - 1)` (`|L| = nv L + ex L`, `nv` the number
  of non-isolated vertices). The paper picks `v` of maximum degree; any `v` of degree `≥ 4` works.
  Case 3a (`h ≤ m + m'`) uses `|L| ≥ 3(k + 1)` (`three_mul_le_card`). Case 3b (`h > m + m'`) is
  carried as the invariant `k + h + ex L ≤ |L|` (2.15 (iii): `k` grows by at most one while `ex`
  drops by one; (i): neither changes). Initially it is `k₀ + h ≤ nv L₀`, true unless `k₀ = 1` and
  every vertex of `L₀` lies on `C`; there the first step uses 2.15 (ii) (no cut-vertex, as `C` is
  a Hamilton cycle of `L₀`), exactly the paper's special case `k₀ = 1, r = m + m'`.
-/

namespace Alspach

namespace A31

open Finset EF

section Count

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The excess `Σ_v (deg_L(v)/2 - 1)`. For even degrees it is `|L|` minus the number of
non-isolated vertices; Asym's `r` (Lemma 3.1, Case 3) is the excess of `L₀`. -/
def ex (L : Finset (Sym2 V)) : ℕ := ∑ v, (deg L v / 2 - 1)

/-- The number of non-isolated vertices. -/
def nv (L : Finset (Sym2 V)) : ℕ := (univ.filter (fun v => deg L v ≠ 0)).card

theorem card_eq_nv_add_ex {L : Finset (Sym2 V)} (hL : NoLoop L) (hev : ∀ v, Even (deg L v)) :
    L.card = nv L + ex L := by
  have hs := sum_deg L hL
  have hpt : ∀ v, deg L v = 2 * ((if deg L v ≠ 0 then 1 else 0) + (deg L v / 2 - 1)) := by
    intro v
    obtain ⟨j, hj⟩ := hev v
    split_ifs with h <;> omega
  have h2 : ∑ v, deg L v = 2 * (nv L + ex L) := by
    rw [nv, ex, Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => hpt v)
  omega

theorem exists_iso {L : Finset (Sym2 V)} (hL : NoLoop L) (hev : ∀ v, Even (deg L v))
    (hcard : L.card ≤ Fintype.card V + 1) (hex : 2 ≤ ex L) : ∃ u, deg L u = 0 := by
  by_contra hno
  push_neg at hno
  have hf : univ.filter (fun v => deg L v ≠ 0) = univ :=
    Finset.filter_true_of_mem (fun v _ => hno v)
  have h := card_eq_nv_add_ex hL hev
  rw [nv, hf, Finset.card_univ] at h
  omega

theorem exists_big {L : Finset (Sym2 V)} (hex : 1 ≤ ex L) : ∃ v, 4 ≤ deg L v := by
  by_contra hno
  push_neg at hno
  have h0 : ex L = 0 := by
    unfold ex
    exact Finset.sum_eq_zero (fun v _ => by have := hno v; show deg L v / 2 - 1 = 0; omega)
  omega

theorem single_le_ex (L : Finset (Sym2 V)) (v : V) : deg L v / 2 - 1 ≤ ex L :=
  Finset.single_le_sum (f := fun v => deg L v / 2 - 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

theorem pair_le_ex (L : Finset (Sym2 V)) {v w : V} (h : v ≠ w) :
    (deg L v / 2 - 1) + (deg L w / 2 - 1) ≤ ex L :=
  calc _ = ∑ x ∈ ({v, w} : Finset V), (deg L x / 2 - 1) := (Finset.sum_pair h).symm
    _ ≤ ∑ x, (deg L x / 2 - 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem triple_le_ex (L : Finset (Sym2 V)) {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) :
    (deg L u / 2 - 1) + (deg L v / 2 - 1) + (deg L w / 2 - 1) ≤ ex L :=
  calc _ = ∑ x ∈ ({u, v, w} : Finset V), (deg L x / 2 - 1) := by
        rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw, add_assoc]
    _ ≤ ∑ x, (deg L x / 2 - 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Excess 1: one vertex of degree 4, every other of degree 0 or 2. -/
theorem shape1 {L : Finset (Sym2 V)} (hev : ∀ v, Even (deg L v)) (hex : ex L = 1) :
    ∃ w, deg L w = 4 ∧ ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2 := by
  obtain ⟨w, hw⟩ := exists_big (L := L) (by omega)
  have h1 := single_le_ex L w
  obtain ⟨j, hj⟩ := hev w
  refine ⟨w, by omega, fun v hv => ?_⟩
  have h2 := pair_le_ex L hv
  obtain ⟨i, hi⟩ := hev v
  omega

/-- Excess 2: one vertex of degree 6, or two of degree 4; every other of degree 0 or 2. -/
theorem shape2 {L : Finset (Sym2 V)} (hev : ∀ v, Even (deg L v)) (hex : ex L = 2) :
    (∃ v, deg L v = 6 ∧ ∀ x, x ≠ v → deg L x = 0 ∨ deg L x = 2) ∨
    (∃ u v, u ≠ v ∧ deg L u = 4 ∧ deg L v = 4 ∧
      ∀ x, x ≠ u → x ≠ v → deg L x = 0 ∨ deg L x = 2) := by
  obtain ⟨w, hw⟩ := exists_big (L := L) (by omega)
  have h1 := single_le_ex L w
  obtain ⟨j, hj⟩ := hev w
  by_cases h6 : deg L w = 6
  · left
    refine ⟨w, h6, fun x hx => ?_⟩
    have h2 := pair_le_ex L hx
    obtain ⟨i, hi⟩ := hev x
    omega
  · right
    have hw4 : deg L w = 4 := by omega
    have hex' : ∃ u, u ≠ w ∧ 1 ≤ deg L u / 2 - 1 := by
      by_contra hno
      push_neg at hno
      have h3 : ex L = deg L w / 2 - 1 := by
        unfold ex
        exact Finset.sum_eq_single w
          (fun b _ hb => by have := hno b hb; show deg L b / 2 - 1 = 0; omega) (by simp)
      omega
    obtain ⟨u, huw, hu⟩ := hex'
    have h2 := pair_le_ex L huw
    obtain ⟨i, hi⟩ := hev u
    refine ⟨u, w, huw, by omega, hw4, fun x hxu hxw => ?_⟩
    have h3 := triple_le_ex L hxu hxw huw
    obtain ⟨l, hl⟩ := hev x
    omega

theorem sum_change {f g : V → ℕ} {u v : V} (huv : u ≠ v)
    (h : ∀ x, x ≠ u → x ≠ v → g x = f x) :
    ∑ x, g x + f u + f v = ∑ x, f x + g u + g v := by
  have hg := Finset.add_sum_erase univ g (mem_univ u)
  have hf := Finset.add_sum_erase univ f (mem_univ u)
  have hv : v ∈ univ.erase u := Finset.mem_erase.2 ⟨huv.symm, mem_univ v⟩
  have hg2 := Finset.add_sum_erase (univ.erase u) g hv
  have hf2 := Finset.add_sum_erase (univ.erase u) f hv
  have hr : ∑ x ∈ (univ.erase u).erase v, g x = ∑ x ∈ (univ.erase u).erase v, f x :=
    Finset.sum_congr rfl (fun x hx => by
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact h x hx.2.1 hx.1)
  omega

/-- How a 2.15 step (`u` gains 2, `v` loses 2) changes the excess. -/
theorem ex_step {L L' : Finset (Sym2 V)} {u v : V} (huv : u ≠ v)
    (ho : ∀ x, x ≠ u → x ≠ v → deg L' x = deg L x) :
    ex L' + (deg L u / 2 - 1) + (deg L v / 2 - 1) =
      ex L + (deg L' u / 2 - 1) + (deg L' v / 2 - 1) :=
  sum_change (f := fun x => deg L x / 2 - 1) (g := fun x => deg L' x / 2 - 1) huv
    (fun x h1 h2 => by simp only [ho x h1 h2])

theorem even_step {L L' : Finset (Sym2 V)} {u v : V}
    (hu : deg L' u = deg L u + 2) (hv : deg L' v + 2 = deg L v)
    (ho : ∀ x, x ≠ u → x ≠ v → deg L' x = deg L x) (hev : ∀ x, Even (deg L x)) :
    ∀ x, Even (deg L' x) := by
  intro x
  by_cases hxu : x = u
  · subst hxu
    obtain ⟨j, hj⟩ := hev x
    exact ⟨j + 1, by omega⟩
  by_cases hxv : x = v
  · subst hxv
    obtain ⟨j, hj⟩ := hev x
    exact ⟨j - 1, by omega⟩
  rw [ho x hxu hxv]
  exact hev x

theorem card_leave_eq {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hl : P'.map List.length = P.map List.length) :
    (leave (completeEdges V) P').card = (leave (completeEdges V) P).card := by
  have h1 := hP.sum_add_card_leave
  have h2 := hP'.sum_add_card_leave
  rw [hl] at h2
  omega

theorem oneComp_of_ncomp_one {L : Finset (Sym2 V)} (h : NComp L 1) : OneComp L := by
  obtain ⟨Ps, hl, h1, -, hL⟩ := h
  rcases Ps with _ | ⟨P, _ | ⟨Q, Ps⟩⟩
  · simp at hl
  · simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hL
    rw [hL]
    exact h1 P (by simp)
  · simp at hl

theorem three_mul_length_le :
    ∀ (B : List (List V)), (∀ c ∈ B, IsCycleList c) → 3 * B.length ≤ (B.map List.length).sum
  | [], _ => by simp
  | c :: B, h => by
    have h1 := (h c (by simp)).2
    have h2 := three_mul_length_le B (fun d hd => h d (by simp [hd]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- One vertex of degree 4, the rest of degree 0 or 2, `k` non-trivial components: the leave is a
2-chain and `k - 1` cycles (`classify_one_deg4_ncomp`), so it has at least `3(k + 1)` edges. -/
theorem three_mul_le_card {L : Finset (Sym2 V)} (hL : NoLoop L) {w : V} (hw : deg L w = 4)
    (h02 : ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2) {k : ℕ} (hk : NComp L k) :
    3 * (k + 1) ≤ L.card := by
  obtain ⟨x, y, B, -, hch, hB, hvd, hoff, hLe, hBk⟩ := classify_one_deg4_ncomp hL hw h02 hk
  have hc1 : (cycs (chain2 x w y)).card = ((chain2 x w y).map List.length).sum :=
    card_cycs hch.nodup_edgesOf
  have hB1 : (edgesOf B).Nodup :=
    nodup_edgesOf_of_meet hB (List.Pairwise.imp (fun h a ha _ _ had _ => absurd had (h a ha)) hvd)
  have hcB : (cycs B).card = (B.map List.length).sum := card_cycs hB1
  have hdisj : Disjoint (cycs (chain2 x w y)) (cycs B) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨c, hc, hec⟩ := mem_cycs.1 hf
    obtain ⟨d, hd, hed⟩ := mem_cycs.1 he
    have ha : e.out.1 ∈ c := mem_of_mem_cycleEdges hec e.out_fst_mem
    have had : e.out.1 ∈ d := mem_of_mem_cycleEdges hed e.out_fst_mem
    apply hoff c hc _ ha
    simp only [chain2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [List.mem_append, List.mem_singleton] at had
      simp only [List.mem_append, List.mem_cons]
      tauto
    · simp only [List.mem_cons] at had
      simp only [List.mem_append, List.mem_cons]
      tauto
  have hx := (hch.isCycle (x ++ [w]) (by simp [chain2])).2
  have hy := (hch.isCycle (w :: y) (by simp [chain2])).2
  have h3 := three_mul_length_le B hB
  rw [hLe, Finset.card_union_of_disjoint hdisj, hc1, hcB]
  simp only [chain2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_append, List.length_cons, List.length_nil] at hx hy ⊢
  omega

end Count

section Stages

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An `(M, a, b)*`-decomposition, `M` the lengths of `P`. -/
def Goal (P : List (List V)) (a b : ℕ) : Prop :=
  ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
    Q.map List.length = P.map List.length ∧ D₁.length = a ∧ D₂.length = b

theorem Goal.of {P P' : List (List V)} {a b : ℕ}
    (hl : P'.map List.length = P.map List.length) (h : Goal P' a b) : Goal P a b := by
  obtain ⟨Q, D₁, D₂, h1, h2, h3, h4⟩ := h
  exact ⟨Q, D₁, D₂, h1, h2.trans hl, h3, h4⟩

/-- Excess 1 (the leave `L‡`): Asym 2.14, with Case 3a / 3b giving `k + 1 ≤ h, m + m'`. -/
theorem stage1 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {h M k : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h)
    (hcard : (leave (completeEdges V) P).card = h + M) {w : V}
    (hw : deg (leave (completeEdges V) P) w = 4)
    (h02 : ∀ v, v ≠ w →
      deg (leave (completeEdges V) P) v = 0 ∨ deg (leave (completeEdges V) P) v = 2)
    (hk : NComp (leave (completeEdges V) P) k) (hk2 : 2 ≤ k)
    (hinv : M < h → k + h + 1 ≤ h + M) : Goal P h M := by
  have h3 := three_mul_le_card (noLoop_leave P) hw h02 hk
  have hk1 : k + 1 ≤ h ∧ k + 1 ≤ M := by
    by_cases hc : M < h
    · have := hinv hc
      omega
    · omega
  exact OD4.asym_2_14 hP hh hM hk1.1 hk1.2 hcard hw h02 hk (fun h1 => absurd h1 (by omega))

/-- Two vertices of degree 4: Asym 2.11 if the leave is connected, else one more 2.15 step. -/
theorem stage2 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {h M k : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h) (hn : h + M ≤ Fintype.card V + 1)
    (hcard : (leave (completeEdges V) P).card = h + M) {u v : V} (huv : u ≠ v)
    (hu : deg (leave (completeEdges V) P) u = 4) (hv : deg (leave (completeEdges V) P) v = 4)
    (h02 : ∀ x, x ≠ u → x ≠ v →
      deg (leave (completeEdges V) P) x = 0 ∨ deg (leave (completeEdges V) P) x = 2)
    (hk : NComp (leave (completeEdges V) P) k)
    (hinv : M < h → k + h + 2 ≤ h + M) : Goal P h M := by
  by_cases hk1 : k = 1
  · subst hk1
    exact asym_2_11 hP hh hM (by omega) hcard (oneComp_of_ncomp_one hk) huv hu hv h02
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (leave (completeEdges V) P).card)
  have hk0 := EF.NComp.pos hk he
  obtain ⟨y, hy⟩ := exists_isolated (noLoop_leave P) huv hu hv h02 (by omega)
  obtain ⟨P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdy, hdv, hdo, -, -, hiii⟩ :=
    asym_2_15_full hP (u := y) (v := v) (by omega)
  have hyv : y ≠ v := by rintro rfl; omega
  have hyu : y ≠ u := by rintro rfl; omega
  have hc' := card_leave_eq hP hP' hlen
  have hu' : deg (leave (completeEdges V) P') u = 4 := by rw [hdo u (Ne.symm hyu) huv]; exact hu
  have h02' : ∀ x, x ≠ u → deg (leave (completeEdges V) P') x = 0 ∨
      deg (leave (completeEdges V) P') x = 2 := by
    intro x hxu
    by_cases hxy : x = y
    · subst hxy; right; omega
    by_cases hxv : x = v
    · subst hxv; right; omega
    rw [hdo x hxy hxv]
    exact h02 x hxu hxv
  rcases hiii hy k hk with hk' | hk'
  · exact Goal.of hlen (stage1 hP' hh hM h2h (by omega) hu' h02' hk' (by omega)
      (fun hc => by have := hinv hc; omega))
  · exact Goal.of hlen (stage1 hP' hh hM h2h (by omega) hu' h02' hk' (by omega)
      (fun hc => by have := hinv hc; omega))

/-- One vertex of degree 6: the 2.15 step towards a neighbour (claim (i)) gives two of degree 4. -/
theorem stage2' {P : List (List V)} (hP : IsPacking (completeEdges V) P) {h M k : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h) (hn : h + M ≤ Fintype.card V + 1)
    (hcard : (leave (completeEdges V) P).card = h + M) {v : V}
    (hv : deg (leave (completeEdges V) P) v = 6)
    (h02 : ∀ x, x ≠ v →
      deg (leave (completeEdges V) P) x = 0 ∨ deg (leave (completeEdges V) P) x = 2)
    (hk : NComp (leave (completeEdges V) P) k)
    (hinv : M < h → k + h + 2 ≤ h + M) : Goal P h M := by
  obtain ⟨e, he, hve⟩ := deg_pos_iff.1 (by omega : 0 < deg (leave (completeEdges V) P) v)
  obtain ⟨u, rfl⟩ : ∃ u, e = s(v, u) := ⟨Sym2.Mem.other hve, (Sym2.other_spec hve).symm⟩
  have huv : u ≠ v := by
    rintro rfl
    exact noLoop_leave P _ he (Sym2.mk_isDiag_iff.2 rfl)
  have hu : deg (leave (completeEdges V) P) u = 2 := by
    have hpos := deg_pos_iff.2 ⟨_, he, Sym2.mem_mk_right v u⟩
    rcases h02 u huv with h0 | h0 <;> omega
  have huvL : s(u, v) ∈ leave (completeEdges V) P := by rw [Sym2.eq_swap]; exact he
  obtain ⟨P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdu, hdv, hdo, hi, -, -⟩ :=
    asym_2_15_full hP (u := u) (v := v) (by omega)
  have hc' := card_leave_eq hP hP' hlen
  exact Goal.of hlen (stage2 hP' hh hM h2h hn (by omega) huv (by omega) (by omega)
    (fun x hxu hxv => by rw [hdo x hxu hxv]; exact h02 x hxv) (hi huvL k hk) hinv)

/-- Excess `X ≥ 2`: 2.15 steps (isolated `u`, `deg v ≥ 4`) down to excess 2. -/
theorem reduceX {h M : ℕ} (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h)
    (hn : h + M ≤ Fintype.card V + 1) :
    ∀ X, 2 ≤ X → ∀ (P : List (List V)) (k : ℕ), IsPacking (completeEdges V) P →
      (leave (completeEdges V) P).card = h + M →
      (∀ v, Even (deg (leave (completeEdges V) P) v)) →
      ex (leave (completeEdges V) P) = X → NComp (leave (completeEdges V) P) k →
      (M < h → k + h + X ≤ h + M) → Goal P h M := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base =>
    intro P k hP hcard hev hex hk hinv
    rcases shape2 hev hex with ⟨v, hv, h02⟩ | ⟨u, v, huv, hu, hv, h02⟩
    · exact stage2' hP hh hM h2h hn hcard hv h02 hk hinv
    · exact stage2 hP hh hM h2h hn hcard huv hu hv h02 hk hinv
  | succ X hX ih =>
    intro P k hP hcard hev hex hk hinv
    obtain ⟨v, hv⟩ := exists_big (L := leave (completeEdges V) P) (by omega)
    obtain ⟨u, hu⟩ := exists_iso (noLoop_leave P) hev (by omega) (by omega)
    obtain ⟨P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdu, hdv, hdo, -, -, hiii⟩ :=
      asym_2_15_full hP (u := u) (v := v) (by omega)
    have huv : u ≠ v := by rintro rfl; omega
    have hc' := card_leave_eq hP hP' hlen
    have hev' := even_step hdu hdv hdo hev
    have hex' := ex_step huv hdo
    have hX' : ex (leave (completeEdges V) P') = X := by omega
    rcases hiii hu k hk with hk' | hk'
    · exact Goal.of hlen (ih P' k hP' (by omega) hev' hX' hk'
        (fun hc => by have := hinv hc; omega))
    · exact Goal.of hlen (ih P' (k + 1) hP' (by omega) hev' hX' hk'
        (fun hc => by have := hinv hc; omega))

/-- Any excess `X ≥ 1`, with `k ≥ 2` when `X = 1`. -/
theorem fromX {P : List (List V)} (hP : IsPacking (completeEdges V) P) {h M k X : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h) (hn : h + M ≤ Fintype.card V + 1)
    (hcard : (leave (completeEdges V) P).card = h + M)
    (hev : ∀ v, Even (deg (leave (completeEdges V) P) v))
    (hex : ex (leave (completeEdges V) P) = X) (hX : 1 ≤ X)
    (hk : NComp (leave (completeEdges V) P) k) (hk1 : X = 1 → 2 ≤ k)
    (hinv : M < h → k + h + X ≤ h + M) : Goal P h M := by
  rcases Nat.lt_or_ge X 2 with hX2 | hX2
  · obtain rfl : X = 1 := by omega
    obtain ⟨w, hw, h02⟩ := shape1 hev hex
    exact stage1 hP hh hM h2h hcard hw h02 hk (hk1 rfl) hinv
  · exact reduceX hh hM h2h hn X hX2 P k hP hcard hev hex hk hinv

end Stages

section Initial

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem split_decomp {P T : List (List V)} (hD : IsDecomp (completeEdges V) (P ++ T)) :
    IsPacking (completeEdges V) P ∧ (∀ c ∈ T, IsCycleList c) ∧ (edgesOf T).Nodup ∧
      leave (completeEdges V) P = cycs T := by
  have hn := hD.nodup
  rw [edgesOf_append, List.nodup_append] at hn
  refine ⟨⟨fun c hc => hD.isCycle c (List.mem_append_left _ hc), hn.1,
    fun e he => hD.subset e (by rw [edgesOf_append]; exact List.mem_append_left _ he)⟩,
    fun c hc => hD.isCycle c (List.mem_append_right _ hc), hn.2.1, ?_⟩
  ext e
  rw [mem_leave, cycs, List.mem_toFinset]
  constructor
  · rintro ⟨he, hnP⟩
    have h := hD.cover e he
    rw [edgesOf_append, List.mem_append] at h
    exact h.resolve_left hnP
  · intro he
    exact ⟨hD.subset e (by rw [edgesOf_append]; exact List.mem_append_right _ he),
      fun hP => hn.2.2 e hP e he rfl⟩

theorem deg3 {C D D' : List V} (hc : ∀ c ∈ [C, D, D'], IsCycleList c)
    (hn : (edgesOf [C, D, D']).Nodup) (v : V) :
    deg (cycs [C, D, D']) v = 2 * ((if v ∈ C then 1 else 0) + (if v ∈ D then 1 else 0) +
      (if v ∈ D' then 1 else 0)) := by
  rw [deg_cycs hc hn, countP_mem_cons, countP_mem_cons, countP_mem_cons, List.countP_nil]
  omega

theorem cycs3 (C D D' : List V) : cycs [C, D, D'] = cyc C ∪ cyc D ∪ cyc D' := by
  simp only [cycs_cons, cycs_nil, Finset.union_empty, Finset.union_assoc]

theorem nv_ge1 {L : Finset (Sym2 V)} {C : List V} (hC : IsCycleList C) (hCL : cyc C ⊆ L) :
    C.length ≤ nv L := by
  have hsub : C.toFinset ⊆ univ.filter (fun v => deg L v ≠ 0) := by
    intro v hv
    rw [Finset.mem_filter]
    have := two_le_deg_of_mem hC hCL (List.mem_toFinset.1 hv)
    exact ⟨mem_univ _, by omega⟩
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hC.1] at this

theorem nv_ge2 {L : Finset (Sym2 V)} {C c : List V} (hC : IsCycleList C) (hc : IsCycleList c)
    (hCL : cyc C ⊆ L) (hcL : cyc c ⊆ L) (hd : ∀ a ∈ c, a ∉ C) :
    C.length + c.length ≤ nv L := by
  have hsub : C.toFinset ∪ c.toFinset ⊆ univ.filter (fun v => deg L v ≠ 0) := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hv with h | h
    · have := two_le_deg_of_mem hC hCL (List.mem_toFinset.1 h); omega
    · have := two_le_deg_of_mem hc hcL (List.mem_toFinset.1 h); omega
  have hdisj : Disjoint C.toFinset c.toFinset := Finset.disjoint_left.2
    (fun a ha hb => hd a (List.mem_toFinset.1 hb) (List.mem_toFinset.1 ha))
  have := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hC.1,
    List.toFinset_card_of_nodup hc.1] at this

/-- `Z` apart from `X` and `Y`, which meet: two non-trivial components. -/
theorem ncomp2 {Z X Y : List V} (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hsX : ∀ a ∈ Z, a ∉ X) (hsY : ∀ a ∈ Z, a ∉ Y) (hXY : ∃ a ∈ X, a ∈ Y) :
    NComp (cyc Z ∪ (cyc X ∪ cyc Y)) 2 := by
  obtain ⟨a, haX, haY⟩ := hXY
  refine ⟨[cyc Z, cyc X ∪ cyc Y], rfl, ?_, ?_, ?_⟩
  · intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl
    · exact oneComp_cyc hZ
    · exact oneComp_union (oneComp_cyc hX) (oneComp_cyc hY) (exists_edge_of_mem hX haX)
        (exists_edge_of_mem hY haY)
  · refine List.pairwise_pair.2 (fun e he f hf b hbe hbf => ?_)
    have hbZ := mem_of_mem_cycleEdges (mem_cyc.1 he) hbe
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hsX b hbZ (mem_of_mem_cycleEdges (mem_cyc.1 hf) hbf)
    · exact hsY b hbZ (mem_of_mem_cycleEdges (mem_cyc.1 hf) hbf)
  · simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]

theorem oneComp3 {Z X Y : List V} (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hZX : ∃ a ∈ Z, a ∈ X) (hZY : ∃ a ∈ Z, a ∈ Y) : OneComp (cyc Z ∪ (cyc X ∪ cyc Y)) := by
  obtain ⟨a, haZ, haX⟩ := hZX
  obtain ⟨b, hbZ, hbY⟩ := hZY
  rw [← Finset.union_assoc]
  refine oneComp_union (oneComp_union (oneComp_cyc hZ) (oneComp_cyc hX) (exists_edge_of_mem hZ haZ)
    (exists_edge_of_mem hX haX)) (oneComp_cyc hY) ?_ (exists_edge_of_mem hY hbY)
  obtain ⟨e, he, hbe⟩ := exists_edge_of_mem hZ hbZ
  exact ⟨e, Finset.mem_union_left _ he, hbe⟩

/-- Asym's "neither Case 1 nor Case 2", with two meeting pairs: the leave is connected. -/
theorem hub_case {P : List (List V)} (hP : IsPacking (completeEdges V) P) {C Z X Y : List V}
    {M : ℕ} (hC : IsCycleList C) (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hL : leave (completeEdges V) P = cyc Z ∪ (cyc X ∪ cyc Y))
    (hCL : cyc C ⊆ leave (completeEdges V) P)
    (hcard : (leave (completeEdges V) P).card = C.length + M) (hM : 3 ≤ M)
    (h2h : M ≤ 2 * C.length) (hn : C.length + M ≤ Fintype.card V + 1)
    (hdeg : ∀ v, deg (leave (completeEdges V) P) v = 2 * ((if v ∈ Z then 1 else 0) +
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0)))
    (hZX : ∃ a ∈ Z, a ∈ X) (hZY : ∃ a ∈ Z, a ∈ Y) : Goal P C.length M := by
  have hh := hC.2
  have hev : ∀ v, Even (deg (leave (completeEdges V) P) v) := fun v => by
    rw [hdeg v]; exact even_two_mul _
  have hce := card_eq_nv_add_ex (noLoop_leave P) hev
  have hk : NComp (leave (completeEdges V) P) 1 := by
    rw [hL]; exact ncomp_one (oneComp3 hZ hX hY hZX hZY)
  have hex2 : 2 ≤ ex (leave (completeEdges V) P) := by
    obtain ⟨a, haZ, haX⟩ := hZX
    obtain ⟨b, hbZ, hbY⟩ := hZY
    have ha := hdeg a
    have hb := hdeg b
    rw [if_pos haZ, if_pos haX] at ha
    rw [if_pos hbZ, if_pos hbY] at hb
    by_cases hab : a = b
    · rw [← hab] at hbY
      rw [if_pos hbY] at ha
      have := single_le_ex (leave (completeEdges V) P) a
      omega
    · have := pair_le_ex (leave (completeEdges V) P) hab
      omega
  have hnv := nv_ge1 hC hCL
  by_cases hsp : M < C.length ∧ nv (leave (completeEdges V) P) = C.length
  · -- the paper's special case `k₀ = 1, r = m + m'`: `C` passes through every vertex of `L₀`
    obtain ⟨hMh, hnvC⟩ := hsp
    have hfe : C.toFinset = univ.filter (fun v => deg (leave (completeEdges V) P) v ≠ 0) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        rw [Finset.mem_filter]
        have := two_le_deg_of_mem hC hCL (List.mem_toFinset.1 hv)
        exact ⟨mem_univ _, by omega⟩
      · rw [List.toFinset_card_of_nodup hC.1]
        exact hnvC.le
    have hall : ∀ e ∈ leave (completeEdges V) P, ∀ a ∈ e, a ∈ C := by
      intro e he a ha
      have hpos := deg_pos_iff.2 ⟨e, he, ha⟩
      have : a ∈ univ.filter (fun v => deg (leave (completeEdges V) P) v ≠ 0) :=
        Finset.mem_filter.2 ⟨mem_univ _, by omega⟩
      rw [← hfe] at this
      exact List.mem_toFinset.1 this
    obtain ⟨v, hv⟩ := exists_big (L := leave (completeEdges V) P) (by omega)
    obtain ⟨u, hu⟩ := exists_iso (noLoop_leave P) hev (by omega) hex2
    obtain ⟨P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdu, hdv, hdo, -, hii, -⟩ :=
      asym_2_15_full hP (u := u) (v := v) (by omega)
    have huv : u ≠ v := by rintro rfl; omega
    have hk' := hii hu (notCut_of_cycle (noLoop_leave P) hC hCL hall v) 1 hk
    have hc' := card_leave_eq hP hP' hlen
    have hev' := even_step hdu hdv hdo hev
    have hex' := ex_step huv hdo
    exact Goal.of hlen (fromX hP' hh hM h2h hn (by omega) hev' rfl (by omega) hk'
      (fun h1 => by omega) (fun _ => by omega))
  · exact fromX hP hh hM h2h hn hcard hev rfl (by omega) hk (fun h1 => by omega)
      (fun hMh => by
        have : nv (leave (completeEdges V) P) ≠ C.length := fun h => hsp ⟨hMh, h⟩
        omega)

/-- Asym's Case 2 and its excess-`≥ 2` relatives: one cycle `Z` apart, `X` and `Y` meeting. -/
theorem lone_case {P : List (List V)} (hP : IsPacking (completeEdges V) P) {C Z X Y c : List V}
    {M : ℕ} (hC : IsCycleList C) (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hL : leave (completeEdges V) P = cyc Z ∪ (cyc X ∪ cyc Y))
    (hCL : cyc C ⊆ leave (completeEdges V) P)
    (hcard : (leave (completeEdges V) P).card = C.length + M) (hM : 3 ≤ M)
    (h2h : M ≤ 2 * C.length) (hn : C.length + M ≤ Fintype.card V + 1)
    (hdeg : ∀ v, deg (leave (completeEdges V) P) v = 2 * ((if v ∈ Z then 1 else 0) +
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0)))
    (hsX : ∀ a ∈ Z, a ∉ X) (hsY : ∀ a ∈ Z, a ∉ Y) (hXY : ∃ a ∈ X, a ∈ Y)
    (hc : IsCycleList c) (hcL : cyc c ⊆ leave (completeEdges V) P) (hcC : ∀ a ∈ c, a ∉ C) :
    Goal P C.length M := by
  have hh := hC.2
  have hev : ∀ v, Even (deg (leave (completeEdges V) P) v) := fun v => by
    rw [hdeg v]; exact even_two_mul _
  have hce := card_eq_nv_add_ex (noLoop_leave P) hev
  have hk : NComp (leave (completeEdges V) P) 2 := by
    rw [hL]; exact ncomp2 hZ hX hY hsX hsY hXY
  have hex1 : 1 ≤ ex (leave (completeEdges V) P) := by
    obtain ⟨a, haX, haY⟩ := hXY
    have ha := hdeg a
    rw [if_pos haX, if_pos haY] at ha
    have := single_le_ex (leave (completeEdges V) P) a
    omega
  have hnv := nv_ge2 hC hc hCL hcL hcC
  have hc3 := hc.2
  exact fromX hP hh hM h2h hn hcard hev rfl hex1 hk (fun _ => le_refl 2) (fun _ => by omega)

end Initial

section Case1

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem cons3 {c : List V} (hc : IsCycleList c) : ∃ a b r d, c = a :: b :: (r ++ [d]) := by
  rcases c with _ | ⟨a, _ | ⟨b, r2⟩⟩
  · exact absurd hc.2 (by simp)
  · exact absurd hc.2 (by simp)
  · by_cases h0 : r2 = []
    · subst h0
      exact absurd hc.2 (by simp)
    · exact ⟨a, b, r2.dropLast, r2.getLast h0, by rw [List.dropLast_append_getLast h0]⟩

theorem pe_cons_split (a : V) (l : List V) (b : V) (l₂ : List V) :
    pe (a :: (l ++ b :: l₂)) = pe (a :: (l ++ [b])) ++ pe (b :: l₂) := pe_append (a :: l) b l₂

theorem disj_of_nodup2 {c d : List V} (h : (edgesOf [c, d]).Nodup) : Disjoint (cyc c) (cyc d) := by
  rw [edgesOf_cons, List.nodup_append] at h
  rw [Finset.disjoint_left]
  intro e he hf
  exact h.2.2 e (mem_cyc.1 he) e (mem_edgesOf.2 ⟨d, by simp, mem_cyc.1 hf⟩) rfl

/-- The second reading of a cycle `z, w, s, w'`: `z, w', reverse s, w`. -/
theorem rev3 {z w w' : V} {s : List V} :
    cyc (z :: w' :: (s.reverse ++ [w])) = cyc (z :: w :: (s ++ [w'])) ∧
      (z :: w' :: (s.reverse ++ [w])).Perm (z :: w :: (s ++ [w'])) := by
  have hr : (w :: (s ++ [w'])).reverse = w' :: (s.reverse ++ [w]) := by simp
  refine ⟨?_, ?_⟩
  · ext e
    rw [mem_cyc_cons3, mem_cyc_cons3, ← hr, pe_reverse, List.mem_reverse,
      Sym2.eq_swap (a := z) (b := w'), Sym2.eq_swap (a := w) (b := z)]
    tauto
  · rw [← hr]
    exact (List.reverse_perm _).cons z

/-- Case 1, terminus a neighbour `w` of `z`: the leave is `C` plus one `(m + m')`-cycle. -/
theorem case1b {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hlen : P'.map List.length = P.map List.length)
    {C : List V} (hC : IsCycleList C) {y x x' z w w' : V} {r s : List V}
    (hD : IsCycleList (y :: x :: (r ++ [x']))) (hD' : IsCycleList (z :: w :: (s ++ [w'])))
    (hCD : ∀ a ∈ C, a ∉ y :: x :: (r ++ [x'])) (hCD' : ∀ a ∈ C, a ∉ z :: w :: (s ++ [w']))
    (hDD' : ∀ a ∈ y :: x :: (r ++ [x']), a ∉ z :: w :: (s ++ [w']))
    (hL : leave (completeEdges V) P =
      cyc C ∪ cyc (y :: x :: (r ++ [x'])) ∪ cyc (z :: w :: (s ++ [w'])))
    (hcard : (leave (completeEdges V) P).card =
      C.length + (y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length)
    (hL' : leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
      {s(y, x), s(z, x), s(y, w), s(z, w)}) :
    Goal P C.length ((y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length) := by
  have hperm : (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))).Perm
      ((y :: x :: (r ++ [x'])) ++ (z :: w :: (s ++ [w']))) := by
    have h1 : x :: (r ++ x' :: y :: w :: (s ++ [w', z])) =
        (x :: (r ++ [x'])) ++ y :: ((w :: (s ++ [w'])) ++ [z]) := by simp
    rw [h1]
    exact List.perm_middle.trans
      ((List.perm_append_singleton z _).append_left (y :: x :: (r ++ [x'])))
  have hEn : (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))).Nodup :=
    hperm.nodup_iff.2 (List.nodup_append.2 ⟨hD.1, hD'.1,
      fun a ha b hb hab => hDD' a ha (hab ▸ hb)⟩)
  have hEc : IsCycleList (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))) :=
    ⟨hEn, by simp only [List.length_cons, List.length_append, List.length_nil]; omega⟩
  have hmemE : ∀ e, e ∈ cyc (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))) ↔
      e ∈ pe (x :: (r ++ [x'])) ∨ e = s(x', y) ∨ e = s(y, w) ∨ e ∈ pe (w :: (s ++ [w'])) ∨
        e = s(w', z) ∨ e = s(z, x) := by
    intro e
    have hl : (r ++ x' :: y :: w :: (s ++ [w', z])) ++ [x] =
        r ++ x' :: y :: w :: (s ++ [w', z, x]) := by simp
    rw [mem_cyc, cycleEdges_cons, hl, pe_cons_split x r x' (y :: w :: (s ++ [w', z, x])),
      pe_cons_cons, pe_cons_cons, pe_cons_split w s w' [z, x]]
    simp only [pe_cons_cons, pe_single, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc]
  have hsub : leave (completeEdges V) P' ⊆
      cycs [C, x :: (r ++ x' :: y :: w :: (s ++ [w', z]))] := by
    intro e he
    rw [cycs_cons, cycs_cons, cycs_nil, Finset.union_empty, Finset.mem_union, hmemE]
    rw [hL', Finset.mem_symmDiff, hL] at he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_cyc_cons3] at he
    tauto
  have hlen' : (edgesOf [C, x :: (r ++ x' :: y :: w :: (s ++ [w', z]))]).length ≤
      (leave (completeEdges V) P').card := by
    rw [length_edgesOf, card_leave_eq hP hP' hlen, hcard]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_append, List.length_nil]
    omega
  obtain ⟨hLeq, hnd⟩ := RG.eq_of_sub_card hsub hlen'
  have hL2 : leave (completeEdges V) P' =
      cyc C ∪ cyc (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))) := by
    rw [hLeq]
    show cycs _ = _
    simp only [cycs_cons, cycs_nil, Finset.union_empty]
  refine ⟨P', C, x :: (r ++ x' :: y :: w :: (s ++ [w', z])),
    CL.decomp_of_leave_pair hP' hC hEc (disj_of_nodup2 hnd) hL2, hlen, rfl, ?_⟩
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

/-- Case 1, terminus the other neighbour `x'` of `y`: the leave is `C` plus an `(m, m')`-chain
(the cycle `D` with `y` replaced by `z`, and `D'`); Asym 2.14 with `k = 2`. -/
theorem case1a {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (hlen : P'.map List.length = P.map List.length)
    {C : List V} (hC : IsCycleList C) {y x x' z w w' : V} {r s : List V}
    (hD : IsCycleList (y :: x :: (r ++ [x']))) (hD' : IsCycleList (z :: w :: (s ++ [w'])))
    (hCD : ∀ a ∈ C, a ∉ y :: x :: (r ++ [x'])) (hCD' : ∀ a ∈ C, a ∉ z :: w :: (s ++ [w']))
    (hDD' : ∀ a ∈ y :: x :: (r ++ [x']), a ∉ z :: w :: (s ++ [w']))
    (hL : leave (completeEdges V) P =
      cyc C ∪ cyc (y :: x :: (r ++ [x'])) ∪ cyc (z :: w :: (s ++ [w'])))
    (hcard : (leave (completeEdges V) P).card =
      C.length + (y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length)
    (hL' : leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
      {s(y, x), s(z, x), s(y, x'), s(z, x')}) :
    Goal P C.length ((y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length) := by
  rw [Sym2.eq_swap (a := y) (b := x'), Sym2.eq_swap (a := z) (b := x')] at hL'
  have hzD' : z ∈ z :: w :: (s ++ [w']) := by simp
  have hzD : z ∉ x :: (r ++ [x']) := fun h => hDD' z (List.mem_cons_of_mem _ h) hzD'
  have hDz : IsCycleList (z :: x :: (r ++ [x'])) :=
    ⟨List.nodup_cons.2 ⟨hzD, (List.nodup_cons.1 hD.1).2⟩, by simp⟩
  have hsub : leave (completeEdges V) P' ⊆
      cycs [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])] := by
    intro e he
    rw [cycs3, Finset.mem_union, Finset.mem_union, mem_cyc_cons3, mem_cyc_cons3]
    rw [hL', Finset.mem_symmDiff, hL] at he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_cyc_cons3] at he
    tauto
  have hlen' : (edgesOf [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])]).length ≤
      (leave (completeEdges V) P').card := by
    rw [length_edgesOf, card_leave_eq hP hP' hlen, hcard]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_append, List.length_nil]
    omega
  obtain ⟨hLeq, hnd⟩ := RG.eq_of_sub_card hsub hlen'
  have hL3 : leave (completeEdges V) P' =
      cycs [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])] := hLeq
  have hcyc : ∀ c ∈ [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])], IsCycleList c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hC
    · exact hDz
    · exact hD'
  have hdeg : ∀ v, deg (leave (completeEdges V) P') v =
      2 * ((if v ∈ C then 1 else 0) + (if v ∈ z :: x :: (r ++ [x']) then 1 else 0) +
        (if v ∈ z :: w :: (s ++ [w']) then 1 else 0)) := fun v => by
    rw [hL3]; exact deg3 hcyc hnd v
  have hzDz : z ∈ z :: x :: (r ++ [x']) := by simp
  have hzC : z ∉ C := fun h => hCD' z h hzD'
  have hw : deg (leave (completeEdges V) P') z = 4 := by
    have := hdeg z
    rw [if_neg hzC, if_pos hzDz, if_pos hzD'] at this
    omega
  have h02 : ∀ v, v ≠ z → deg (leave (completeEdges V) P') v = 0 ∨
      deg (leave (completeEdges V) P') v = 2 := by
    intro v hvz
    rw [hdeg v]
    have h1 : v ∈ C → v ∉ z :: x :: (r ++ [x']) := by
      intro hv hv'
      rcases List.mem_cons.1 hv' with h | h
      · exact hvz h
      · exact hCD v hv (List.mem_cons_of_mem _ h)
    have h2 : v ∈ C → v ∉ z :: w :: (s ++ [w']) := hCD' v
    have h3 : v ∈ z :: x :: (r ++ [x']) → v ∉ z :: w :: (s ++ [w']) := by
      intro hv hv'
      rcases List.mem_cons.1 hv with h | h
      · exact hvz h
      · exact hDD' v (List.mem_cons_of_mem _ h) hv'
    split_ifs <;> first | omega | (exfalso; tauto)
  have hk : NComp (leave (completeEdges V) P') 2 := by
    have h := ncomp2 hC hDz hD' (fun a ha h => by
        rcases List.mem_cons.1 h with h | h
        · exact hCD' a ha (h ▸ hzD')
        · exact hCD a ha (List.mem_cons_of_mem _ h))
      (fun a ha => hCD' a ha) ⟨z, hzDz, hzD'⟩
    rw [hL3]
    simpa only [cycs_cons, cycs_nil, Finset.union_empty] using h
  have hc' := card_leave_eq hP hP' hlen
  have hh := hC.2
  have hm := hD.2
  have hm' := hD'.2
  exact Goal.of hlen (OD4.asym_2_14 hP' hh (by omega) (k := 2) (by omega) (by omega)
    (by rw [hc', hcard]; omega) hw h02 hk (fun h1 => absurd h1 (by omega)))

/-- Asym 3.1, Case 1: the three cycles are pairwise vertex-disjoint. -/
theorem case1 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {C D D' : List V}
    (hC : IsCycleList C) (hD : IsCycleList D) (hD' : IsCycleList D')
    (hL : leave (completeEdges V) P = cyc C ∪ cyc D ∪ cyc D')
    (hcard : (leave (completeEdges V) P).card = C.length + D.length + D'.length)
    (hCD : ∀ a ∈ C, a ∉ D) (hCD' : ∀ a ∈ C, a ∉ D') (hDD' : ∀ a ∈ D, a ∉ D') :
    Goal P C.length (D.length + D'.length) := by
  obtain ⟨y, x, r, x', rfl⟩ := cons3 hD
  obtain ⟨z, w1, s, w2, rfl⟩ := cons3 hD'
  have hyD : y ∈ y :: x :: (r ++ [x']) := by simp
  have hzD' : z ∈ z :: w1 :: (s ++ [w2]) := by simp
  have hyt : y ∉ x :: (r ++ [x']) := (List.nodup_cons.1 hD.1).1
  have hzt : z ∉ w1 :: (s ++ [w2]) := (List.nodup_cons.1 hD'.1).1
  have hNy : ∀ v, s(y, v) ∈ leave (completeEdges V) P → v = x ∨ v = x' := by
    intro v h
    rw [hL] at h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd hyD (hCD y (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)))
      · rcases mem_cyc_cons3.1 h with h | h | h
        · exact Or.inl (Sym2.congr_right.1 h)
        · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) hyt
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (show y ∈ x :: (r ++ [x']) by rw [h1]; simp) hyt
          · exact Or.inr h2
    · exact absurd (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)) (hDD' y hyD)
  have hNz : ∀ v, s(z, v) ∈ leave (completeEdges V) P → v = w1 ∨ v = w2 := by
    intro v h
    rw [hL] at h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd hzD' (hCD' z (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)))
      · exact absurd hzD' (hDD' z (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)))
    · rcases mem_cyc_cons3.1 h with h | h | h
      · exact Or.inl (Sym2.congr_right.1 h)
      · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) hzt
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd (show z ∈ w1 :: (s ++ [w2]) by rw [h1]; simp) hzt
        · exact Or.inr h2
  have hyz : y ≠ z := fun h => hDD' y hyD (h ▸ hzD')
  have hxD : x ∈ y :: x :: (r ++ [x']) := by simp
  have hxy : x ≠ y := fun h => hyt (h ▸ (by simp : x ∈ x :: (r ++ [x'])))
  have hxz : x ≠ z := fun h => hDD' x hxD (h ▸ hzD')
  have hyxL : s(y, x) ∈ leave (completeEdges V) P := by
    rw [hL]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_cyc_cons3.2 (Or.inl rfl)))
  have hzxL : s(z, x) ∉ leave (completeEdges V) P := fun h => by
    rcases hNz x h with h | h
    · exact hDD' x hxD (by rw [h]; simp)
    · exact hDD' x hxD (by rw [h]; simp)
  have hZ : InZ (leave (completeEdges V) P) y z x := ⟨hxy, hxz, Or.inl ⟨hyxL, hzxL⟩⟩
  obtain ⟨P', hP', hlenP, -, hZv, hvne, hL', -⟩ := switch_spec hyz hP hZ
  obtain ⟨v, hv⟩ : ∃ v, pairZ y z P x = v := ⟨_, rfl⟩
  rw [hv] at hZv hvne hL'
  obtain ⟨-, -, hxor⟩ := hZv
  rcases hxor with ⟨hyv, -⟩ | ⟨hzv, -⟩
  · rcases hNy v hyv with h | h
    · exact absurd h hvne
    · rw [h] at hL'
      exact case1a hP hP' hlenP hC hD hD' hCD hCD' hDD' hL hcard hL'
  · rcases hNz v hzv with h | h
    · rw [h] at hL'
      exact case1b hP hP' hlenP hC hD hD' hCD hCD' hDD' hL hcard hL'
    · rw [h] at hL'
      obtain ⟨hcr, hpr⟩ := rev3 (z := z) (w := w1) (w' := w2) (s := s)
      have hD'r : IsCycleList (z :: w2 :: (s.reverse ++ [w1])) :=
        ⟨hpr.nodup_iff.2 hD'.1, by rw [hpr.length_eq]; exact hD'.2⟩
      have hres := case1b hP hP' hlenP hC hD hD'r hCD
        (fun a ha h => hCD' a ha (hpr.mem_iff.1 h))
        (fun a ha h => hDD' a ha (hpr.mem_iff.1 h)) (by rw [hcr]; exact hL)
        (by rw [hpr.length_eq]; exact hcard) hL'
      rwa [hpr.length_eq] at hres

end Case1

section Main

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 3.1** (`n` odd). If `h ≥ (m + m')/2`, `m + m' + h ≤ n + 1` and `K_n` has an
`(M, h, m, m')*`-decomposition `P ++ [C, D, D']` (`|C| = h`, `|D| = m`, `|D'| = m'`), then it has
an `(M, h, m + m')*`-decomposition `Q ++ [D₁, D₂]` (`Q` with the lengths `M` of `P`). -/
theorem asym_3_1 {P : List (List V)} {C D D' : List V} {h m m' : ℕ}
    (hD : IsDecomp (completeEdges V) (P ++ [C, D, D']))
    (hCl : C.length = h) (hDl : D.length = m) (hD'l : D'.length = m')
    (h2 : m + m' ≤ 2 * h) (hn : m + m' + h ≤ Fintype.card V + 1) :
    ∃ (Q : List (List V)) (D₁ D₂ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = h ∧ D₂.length = m + m' := by
  subst hCl hDl hD'l
  obtain ⟨hP, hcyc, hnd, hL⟩ := split_decomp hD
  have hC := hcyc C (by simp)
  have hDc := hcyc D (by simp)
  have hD'c := hcyc D' (by simp)
  have hcard : (leave (completeEdges V) P).card = C.length + (D.length + D'.length) := by
    rw [hL, card_cycs hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hL3 : leave (completeEdges V) P = cyc C ∪ cyc D ∪ cyc D' := by rw [hL, cycs3]
  have hdeg0 : ∀ v, deg (leave (completeEdges V) P) v = 2 * ((if v ∈ C then 1 else 0) +
      (if v ∈ D then 1 else 0) + (if v ∈ D' then 1 else 0)) := fun v => by
    rw [hL]; exact deg3 hcyc hnd v
  have hM : 3 ≤ D.length + D'.length := by have := hDc.2; omega
  have hn' : C.length + (D.length + D'.length) ≤ Fintype.card V + 1 := by omega
  have hCL : cyc C ⊆ leave (completeEdges V) P := by
    rw [hL3]; intro e he; simp [he]
  have hDL : cyc D ⊆ leave (completeEdges V) P := by
    rw [hL3]; intro e he; simp [he]
  have hD'L : cyc D' ⊆ leave (completeEdges V) P := by
    rw [hL3]; intro e he; simp [he]
  have perm : ∀ {Z X Y : List V}, (∀ e, e ∈ cyc C ∪ cyc D ∪ cyc D' ↔
      e ∈ cyc Z ∪ (cyc X ∪ cyc Y)) → leave (completeEdges V) P = cyc Z ∪ (cyc X ∪ cyc Y) :=
    fun hiff => by rw [hL3]; ext e; exact hiff e
  by_cases hCD : ∃ a ∈ C, a ∈ D
  · by_cases hCD' : ∃ a ∈ C, a ∈ D'
    · exact hub_case hP hC hC hDc hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
        hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]) hCD hCD'
    · by_cases hDD' : ∃ a ∈ D, a ∈ D'
      · exact hub_case hP hC hDc hC hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (by obtain ⟨a, h1, h2⟩ := hCD; exact ⟨a, h2, h1⟩) hDD'
      · exact lone_case hP hC hD'c hC hDc (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (fun a ha h => hCD' ⟨a, h, ha⟩) (fun a ha h => hDD' ⟨a, h, ha⟩) hCD
          hD'c hD'L (fun a ha h => hCD' ⟨a, h, ha⟩)
  · by_cases hCD' : ∃ a ∈ C, a ∈ D'
    · by_cases hDD' : ∃ a ∈ D, a ∈ D'
      · exact hub_case hP hC hD'c hC hDc (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (by obtain ⟨a, h1, h2⟩ := hCD'; exact ⟨a, h2, h1⟩)
          (by obtain ⟨a, h1, h2⟩ := hDD'; exact ⟨a, h2, h1⟩)
      · exact lone_case hP hC hDc hC hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (fun a ha h => hCD ⟨a, h, ha⟩) (fun a ha h => hDD' ⟨a, ha, h⟩) hCD'
          hDc hDL (fun a ha h => hCD ⟨a, h, ha⟩)
    · by_cases hDD' : ∃ a ∈ D, a ∈ D'
      · exact lone_case hP hC hC hDc hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]) (fun a ha h => hCD ⟨a, ha, h⟩)
          (fun a ha h => hCD' ⟨a, ha, h⟩) hDD' hDc hDL (fun a ha h => hCD ⟨a, h, ha⟩)
      · have := case1 hP hC hDc hD'c hL3 (by omega) (fun a ha h => hCD ⟨a, ha, h⟩)
          (fun a ha h => hCD' ⟨a, ha, h⟩) (fun a ha h => hDD' ⟨a, ha, h⟩)
        exact this

end Main

end A31

end Alspach
