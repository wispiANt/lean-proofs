module

public import Mathlib.Data.List.GetD
public import Alspach.Sof3L48

@[expose] public section

/-!
# SOF, strip `S = {1,2,3}`: V Lemmas 49, 50 and 51 (arXiv:1204.3709, §6.1.1, pp. 28-29)

* `lemma49`: `J_n → M, n∗` for `n ≥ 11` (induction with `J⁺5 → 5², 5⁺∗`, `J⁺6 → 4³, 6⁺∗`,
  `J⁺6 → 3⁴, 6⁺∗` and `splice_star`);
* `lemma50_avoid`: for `11 ≤ k ≤ n`, `J_n → M, k` whose `k`-cycle avoids `{0, 1, 2}` (Case 1:
  concatenation with `J_1`, `J_3`, `J_4`, `J_5`; Case 2: the table on p. 29, `splice` with the
  `J⁺_y → M', l⁺` entries); `lemma50`: the paper's form for `6 ≤ k ≤ n`;
* `span_small`, `sep_small`: a cycle of length `≤ 5` in `J_n`, `n ≥ 7`, never contains both
  `i` and `i + n` (edges of `J_n` have span `≤ 3`);
* `lemma51`: the `(M, k)`-decomposition of `⟨{1,2,3}⟩_n` (fold with `JFW.fold_decomp`).

The J18 → 5⁸, 14 special case of the paper's Lemma 50 proof is not needed here: `k = 14` is
covered by Lemma 48.
-/

namespace Alspach.JFW.Sof3

open Alspach.JFW

/-! ## Lemma 49 -/

theorem HasStar.splice_star {x y : ℕ} {X Y : List ℕ} {ds : List (List ℕ)} {p : List ℕ}
    (hX : HasStar x x X) (hP : IsPlusDecomp [s(0, 2)] .s3 y ds p) (hs : PlusStar y p)
    (hl : (ds.map List.length).Perm Y) : HasStar (x + y) (x + y) (X ++ Y) := by
  obtain ⟨C, rest, hC, hk, hr⟩ := hX
  obtain ⟨C', h1, h2⟩ := Alspach.JFW.Sof3.splice_star hC hk hP hs
  exact ⟨C', _, h1, h2, by rw [List.map_append, map_length_map]; exact hr.append hl⟩

theorem step49 {n y a b c : ℕ} {M : List ℕ} {ds : List (List ℕ)} {p : List ℕ}
    (ih : ∀ m < n, 11 ≤ m → ∀ M : List ℕ, Small M → M.sum + m = 3 * m → HasStar m m M)
    (hP : IsPlusDecomp [s(0, 2)] .s3 y ds p) (hps : PlusStar y p)
    (hl : (ds.map List.length).Perm (rep a b c)) (hy : 3 * a + 4 * b + 5 * c = 2 * y)
    (hny : 11 + y ≤ n) (hy1 : 1 ≤ y)
    (hM : Small M) (hs : M.sum + n = 3 * n) (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : HasStar n n M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := ih (n - y) (by omega) (by omega) Y hYs (by omega)
  have h := hX.splice_star hP hps hl
  rw [show n - y + y = n by omega] at h
  obtain ⟨C, rest, e1, e2, e3⟩ := h
  exact ⟨C, rest, e1, e2, e3.trans (List.perm_append_comm.trans hY.symm)⟩

/-- **V Lemma 49.** For `n ≥ 11` and `M` a list of 3s, 4s and 5s with `ΣM = 2n`,
there is `J_n → M, n∗`. -/
theorem lemma49 (n : ℕ) : 11 ≤ n → ∀ M : List ℕ, Small M → M.sum + n = 3 * n →
    HasStar n n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn M hM hs
  by_cases h16 : n ≤ 16
  · exact lemma48 hn h16 le_rfl hM hs
  have hc := sum_eq_counts hM
  have key : 2 ≤ M.count 5 ∨ 3 ≤ M.count 4 ∨ 4 ≤ M.count 3 := by omega
  rcases key with h | h | h
  · exact step49 ih p5_55_l5s_dec p5_55_l5s_side (by decide +kernel) (by norm_num) (by omega)
      (by norm_num) hM hs (Nat.zero_le _) (Nat.zero_le _) h
  · exact step49 ih p6_444_l6s_dec p6_444_l6s_side (by decide +kernel) (by norm_num) (by omega)
      (by norm_num) hM hs (Nat.zero_le _) h (Nat.zero_le _)
  · exact step49 ih p6_3333_l6s_dec p6_3333_l6s_side (by decide +kernel) (by norm_num) (by omega)
      (by norm_num) hM hs h (Nat.zero_le _) (Nat.zero_le _)

/-! ## Lemma 50 -/

/-- `J_n → M, k` with the `k`-cycle first and avoiding the vertices `{0, 1, 2}`. -/
def HasAvoid (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges .s3 n) (C :: rest) ∧ C.length = k ∧ (∀ v ∈ C, 3 ≤ v) ∧
    (rest.map List.length).Perm M

theorem HasStar.avoid {n k : ℕ} {M : List ℕ} (h : HasStar n k M) (hk : k ≤ n) :
    HasAvoid n k M := by
  obtain ⟨C, rest, h1, ⟨hl, hv, -⟩, h3⟩ := h
  exact ⟨C, rest, h1, hl, fun v hv' => by have := hv v hv'; omega, h3⟩

theorem HasAvoid.concat {x y k : ℕ} {X Y : List ℕ} (h : HasAvoid x k X)
    (hY : HasDecomp .s3 y Y) : HasAvoid (x + y) k (X ++ Y) := by
  obtain ⟨C, rest, h1, h2, h3, h4⟩ := h
  obtain ⟨ds, hds, hdl⟩ := hY
  obtain ⟨h, -⟩ := Alspach.JFW.concat h1 hds
  exact ⟨C, rest ++ ds.map (List.map (fun v => x + v)), h, h2, h3,
    by rw [List.map_append, map_length_map]; exact h4.append hdl⟩

theorem HasStar.splice_plus {x y l : ℕ} {X Y : List ℕ} {ds : List (List ℕ)} {p : List ℕ}
    (hX : HasStar x x X) (hP : IsPlusDecomp [s(0, 2)] .s3 y ds p) (hl : PlusPath l p)
    (hlen : (ds.map List.length).Perm Y) : HasAvoid (x + y) (x + l) (X ++ Y) := by
  obtain ⟨C, rest, hC, hk, hr⟩ := hX
  obtain ⟨C', h1, h2, h3, -⟩ := splice hC hk hP hl
  exact ⟨C', _, h1, h2, fun v hv => by have := h3 v hv; omega,
    by rw [List.map_append, map_length_map]; exact hr.append hlen⟩

/-- Lemma 50, Case 1 (and the first steps of Case 2): concatenate `J_{n-y} → X, k` with a base
decomposition `J_y → Y` of Lemma 46. -/
theorem step50a {n k y a b c : ℕ} {M : List ℕ}
    (ih : ∀ m < n, ∀ k, 11 ≤ k → k ≤ m → ∀ M : List ℕ, Small M → M.sum + k = 3 * m →
      HasAvoid m k M)
    (hb : HasDecomp .s3 y (rep a b c)) (hy : 3 * a + 4 * b + 5 * c = 3 * y) (hy1 : 1 ≤ y)
    (hk : 11 ≤ k) (hky : k + y ≤ n)
    (hM : Small M) (hs : M.sum + k = 3 * n) (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : HasAvoid n k M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := ih (n - y) (by omega) k hk (by omega) Y hYs (by omega)
  have h := hX.concat hb
  rw [show n - y + y = n by omega] at h
  obtain ⟨C, rest, e1, e2, e3, e4⟩ := h
  exact ⟨C, rest, e1, e2, e3, e4.trans (List.perm_append_comm.trans hY.symm)⟩

/-- Lemma 50, Case 2 (the table on p. 29): `J_{n-y} → X, (n-y)∗` from Lemma 49 spliced with
`J⁺_y → Y, l⁺`. -/
theorem step50b {n k y l a b c : ℕ} {M : List ℕ} {ds : List (List ℕ)} {p : List ℕ}
    (hP : IsPlusDecomp [s(0, 2)] .s3 y ds p) (hpl : PlusPath l p)
    (hl : (ds.map List.length).Perm (rep a b c)) (hy : 3 * a + 4 * b + 5 * c + l = 3 * y)
    (hny : 11 + y ≤ n) (hk : k + y = n + l)
    (hM : Small M) (hs : M.sum + k = 3 * n) (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : HasAvoid n k M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := lemma49 (n - y) (by omega) Y hYs (by omega)
  have h := hX.splice_plus hP hpl hl
  rw [show n - y + y = n by omega, show n - y + l = k by omega] at h
  obtain ⟨C, rest, e1, e2, e3, e4⟩ := h
  exact ⟨C, rest, e1, e2, e3, e4.trans (List.perm_append_comm.trans hY.symm)⟩

/-- V Lemma 50 for `k ≥ 11`, with the `k`-cycle avoiding `{0, 1, 2}` (the proof's induction
hypothesis). -/
theorem lemma50_avoid (n : ℕ) : ∀ k, 11 ≤ k → k ≤ n → ∀ M : List ℕ, Small M →
    M.sum + k = 3 * n → HasAvoid n k M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hkn M hM hs
  by_cases h16 : k ≤ 16
  · exact (lemma48 hk h16 hkn hM hs).avoid hkn
  by_cases hkn' : k = n
  · subst hkn'; exact (lemma49 k hk M hM hs).avoid le_rfl
  have hc := sum_eq_counts hM
  have key : 1 ≤ M.count 3 ∨ (k + 3 ≤ n ∧ 1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨
      (k + 4 ≤ n ∧ 3 ≤ M.count 4) ∨ (k + 5 ≤ n ∧ 3 ≤ M.count 5) ∨
      (k + 4 = n ∧ 4 ≤ M.count 5) ∨ (k + 3 = n ∧ 3 ≤ M.count 5) ∨
      (k + 2 = n ∧ 2 ≤ M.count 4) ∨ (k + 2 = n ∧ 2 ≤ M.count 5) ∨
      (k + 1 = n ∧ 1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨ (k + 1 = n ∧ 3 ≤ M.count 5) := by
    omega
  rcases key with h | ⟨hy, h4, h5⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ |
    ⟨hy, h⟩ | ⟨hy, h4, h5⟩ | ⟨hy, h⟩
  · exact step50a ih base_j1 rfl le_rfl hk (by omega) hM hs h (Nat.zero_le _) (Nat.zero_le _)
  · exact step50a ih base_j3 rfl (by norm_num) hk hy hM hs (Nat.zero_le _) h4 h5
  · exact step50a ih base_j4 rfl (by norm_num) hk hy hM hs (Nat.zero_le _) h (Nat.zero_le _)
  · exact step50a ih base_j5 rfl (by norm_num) hk hy hM hs (Nat.zero_le _) (Nat.zero_le _) h
  · exact step50b p8_5555_l4_dec p8_5555_l4_side (by decide +kernel) (by norm_num) (by omega)
      (by omega) hM hs (Nat.zero_le _) (Nat.zero_le _) h
  · exact step50b p6_555_l3_dec p6_555_l3_side (by decide +kernel) (by norm_num) (by omega)
      (by omega) hM hs (Nat.zero_le _) (Nat.zero_le _) h
  · exact step50b p3_44_l1_dec p3_44_l1_side (by decide +kernel) (by norm_num) (by omega)
      (by omega) hM hs (Nat.zero_le _) h (Nat.zero_le _)
  · exact step50b p4_55_l2_dec p4_55_l2_side (by decide +kernel) (by norm_num) (by omega)
      (by omega) hM hs (Nat.zero_le _) (Nat.zero_le _) h
  · exact step50b p4_45_l3_dec p4_45_l3_side (by decide +kernel) (by norm_num) (by omega)
      (by omega) hM hs (Nat.zero_le _) h4 h5
  · exact step50b p7_555_l6_dec p7_555_l6_side (by decide +kernel) (by norm_num) (by omega)
      (by omega) hM hs (Nat.zero_le _) (Nat.zero_le _) h

/-- `J_n → M, k` with the `k`-cycle first, never containing both `i` and `i + n` (`i < 3`). -/
def HasLong (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges .s3 n) (C :: rest) ∧ C.length = k ∧
    (∀ i < 3, i ∈ C → i + n ∉ C) ∧ (rest.map List.length).Perm M

/-- **V Lemma 50.** For `6 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with `ΣM = 3n - k`, there is
`J_n → M, k` whose `k`-cycle contains no pair `i`, `i + n` with `i ∈ {0,1,2}`. (The paper's
"furthermore" for the 3-, 4- and 5-cycles is `sep_small` below.) -/
theorem lemma50 {n k : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 3 * n) : HasLong n k M := by
  by_cases h10 : k ≤ 10
  · obtain ⟨C, rest, h1, ⟨hl, hv⟩, h3⟩ := lemma47 hk h10 hkn hM hs
    exact ⟨C, rest, h1, hl, fun i _ _ hin => by have := hv _ hin; omega, h3⟩
  · obtain ⟨C, rest, h1, h2, h3, h4⟩ := lemma50_avoid n k (by omega) hkn M hM hs
    exact ⟨C, rest, h1, h2, fun i hi hiC _ => by have := h3 i hiC; omega, h4⟩

/-! ## Short cycles do not wrap; Lemma 51 -/

theorem edge_s3_bound {N a b : ℕ} (h : s(a, b) ∈ edges .s3 N) : a ≤ b + 3 ∧ b ≤ a + 3 := by
  obtain ⟨i, -, p, hp, he⟩ := mem_edges.1 h
  have hp' : p = (0, 1) ∨ p = (1, 2) ∨ p = (0, 3) := by simpa [Shape.pattern] using hp
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp' with rfl | rfl | rfl <;>
    (try dsimp only at h1 h2) <;> omega

/-- Two vertices of a cycle of a decomposition of `J_n` (S = {1,2,3}) differ by at most
`3 ⌊len/2⌋`. -/
theorem span_small {N : ℕ} {cs : List (List ℕ)} (h : IsDecomp (edges .s3 N) cs) {l : List ℕ}
    (hc : l ∈ cs) : ∀ u ∈ l, ∀ v ∈ l, u ≤ v + 3 * (l.length / 2) := by
  have hcy := (h.isCycle l hc).2
  have hstep : ∀ j, j < l.length → l.getD j 0 ≤ l.getD ((j + 1) % l.length) 0 + 3 ∧
      l.getD ((j + 1) % l.length) 0 ≤ l.getD j 0 + 3 := by
    intro j hj
    have hj' : (j + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    have he : s(l[j], l[(j + 1) % l.length]'hj') ∈ cycleEdges l := mem_cycleEdges.2 ⟨j, hj, rfl⟩
    have := edge_s3_bound (h.subset _ (mem_edgesOf.2 ⟨l, hc, he⟩))
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
    omega
  have fwd : ∀ d p, p + d < l.length → l.getD (p + d) 0 ≤ l.getD p 0 + 3 * d ∧
      l.getD p 0 ≤ l.getD (p + d) 0 + 3 * d := by
    intro d
    induction d with
    | zero => intro p _; simp
    | succ d ih =>
      intro p hp
      have h1 := ih p (by omega)
      have h2 := hstep (p + d) (by omega)
      rw [Nat.mod_eq_of_lt (show p + d + 1 < l.length by omega)] at h2
      rw [show p + (d + 1) = p + d + 1 by omega]
      omega
  have wrap := hstep (l.length - 1) (by omega)
  rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self] at wrap
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj]
  rcases le_total i j with hij | hij
  · have a1 := fwd (j - i) i (by omega)
    have a2 := fwd i 0 (by omega)
    have a3 := fwd (l.length - 1 - j) j (by omega)
    rw [show i + (j - i) = j by omega] at a1
    rw [show j + (l.length - 1 - j) = l.length - 1 by omega] at a3
    simp only [Nat.zero_add] at a2
    omega
  · have a1 := fwd (i - j) j (by omega)
    have a2 := fwd j 0 (by omega)
    have a3 := fwd (l.length - 1 - i) i (by omega)
    rw [show j + (i - j) = i by omega] at a1
    rw [show i + (l.length - 1 - i) = l.length - 1 by omega] at a3
    simp only [Nat.zero_add] at a2
    omega

/-- V p. 28: for `n ≥ 7` no 3-, 4- or 5-cycle of `J_n` contains both `i` and `i + n`. -/
theorem sep_small {n : ℕ} (hn : 7 ≤ n) {cs : List (List ℕ)} (h : IsDecomp (edges .s3 n) cs)
    {c : List ℕ} (hc : c ∈ cs) (hl : c.length ≤ 5) : ∀ i < 3, i ∈ c → i + n ∉ c := by
  intro i _ hi hin
  have := span_small h hc (i + n) hin i hi
  omega

/-- **V Lemma 51.** For `S = {1,2,3}`, `n ≥ 7`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with
`ΣM + k = 3n`, there is an `(M, k)`-decomposition of `⟨S⟩_n`. -/
theorem lemma51 {n : ℕ} [NeZero n] (hn : 7 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 3 * n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3}) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hfold : ∀ cs : List (List ℕ), IsDecomp (edges .s3 n) cs →
      (cs.map List.length).Perm (k :: M) → (∀ c ∈ cs, ∀ i < 3, i ∈ c → i + n ∉ c) →
      ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3}) cs ∧
        (cs.map List.length).Perm (k :: M) := by
    intro cs h hl hsep
    obtain ⟨h1, h2⟩ := fold_decomp (P := .s3) hn h hsep
    rw [differences_s3] at h1
    exact ⟨_, h1, by rw [h2]; exact hl⟩
  by_cases h5 : k ≤ 5
  · have hM' : Small (k :: M) := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · exact hM m hm
    obtain ⟨cs, h, hl⟩ := lemma46 n (k :: M) hM' (by simp; omega)
    refine hfold cs h hl fun c hc => sep_small hn h hc ?_
    have hmem : c.length ∈ k :: M := hl.subset (List.mem_map_of_mem hc)
    rcases hM' _ hmem with h | h | h <;> omega
  · obtain ⟨C, rest, h, hl, hsepC, hr⟩ := lemma50 (by omega) hkn hM hs
    refine hfold (C :: rest) h (by rw [List.map_cons, hl]; exact hr.cons k) ?_
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hsepC
    · refine sep_small hn h (List.mem_cons_of_mem _ hc) ?_
      have hmem : c.length ∈ M := hr.subset (List.mem_map_of_mem hc)
      rcases hM _ hmem with h | h | h <;> omega

end Alspach.JFW.Sof3
