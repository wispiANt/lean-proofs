module

public import Alspach.IndHyp
public import Alspach.Check
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# V Lemma 28 (SmallishCases) at `n ∈ {15, 16, 17, 18}`, the checker

V (Bryant–Horsley–Pettersson, arXiv:1204.3709) Lemma 28: for `n ∈ {15, ..., 20, 22, 24, 26}` and
an `n`-ancestor list `M` with `ν_n(M) = 1`, `ν₅(M) ≥ 3`, `K_n` has an `(M)`-decomposition. V proves
`n = 15, 16` by computer search (12 and 26 lists). O5 uses the lemma only at `n ∈ {15, 16, 17, 18}`;
here every one of those cases (12 + 26 + 28 + 38 lists) is a computer certificate, checked by
`decide +kernel` (Small28Data).

* `certOK n h fl cs`: the cycles `cs` and the pairs `fl` (a perfect matching when `n` is even, empty
  when `n` is odd) have distinct edges, `n(n-1)/2` of them, all cycles are cycles, and every vertex
  is in exactly one pair (`n` even). `mdecomp_of_certOK` is its soundness: an `(cs lengths)`-
  decomposition of `K_n` (`MDecomp`, IndHyp).
* `canonL n a b c ko = (3^a, 4^b, 5^c, ko, n)`; `perm_canon`: an `n`-ancestor list with `ν_n = 1`
  is a reordering of one of these, `k ∈ ko` in `[6, n-1]` (the "at most one middle length").
* `finiteOK n cands`: every `(a, b, ko)` with `a < 4`, `b < 8`, `ko ∈ {none} ∪ [6, n-1]`, `c` fixed
  by the sum, whose `canonL` is an ancestor list with `c ≥ 3`, is in `cands`.
* `small28_of`: these three give V Lemma 28's statement at `n` (`7 ≤ n ≤ 19`).
-/

namespace Alspach
namespace Small

/-- `a mod n` in `Fin n`. -/
def toFin (n a : ℕ) (h : 0 < n) : Fin n := ⟨a % n, Nat.mod_lt _ h⟩

/-- The edges of a list of vertex pairs. -/
def pairEdges {V : Type*} (fl : List (V × V)) : List (Sym2 V) := fl.map (fun p => s(p.1, p.2))

/-- After sorting the edge keys, only consecutive keys need to be compared. -/
def increasingFrom (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys => decide (x < y) && increasingFrom y ys

private theorem increasingFrom_iff (x : ℕ) (xs : List ℕ) :
    increasingFrom x xs = true ↔ (x :: xs).IsChain (· < ·) := by
  induction xs generalizing x with
  | nil => simp [increasingFrom]
  | cons y ys ih =>
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq, ih, List.isChain_cons_cons]

def distinctKeys (xs : List ℕ) : Bool :=
  match List.insertionSort (· ≤ ·) xs with
  | [] => true
  | x :: ys => increasingFrom x ys

private theorem nodup_of_distinctKeys {xs : List ℕ} (h : distinctKeys xs = true) : xs.Nodup := by
  apply (List.perm_insertionSort (· ≤ ·) xs).nodup_iff.mp
  unfold distinctKeys at h
  split at h
  · simp_all
  · rename_i x ys he
    rw [he]
    have hp := List.isChain_iff_pairwise.1 ((increasingFrom_iff x ys).1 h)
    exact hp.imp (fun hlt => Nat.ne_of_lt hlt)

/-- The certificate check. -/
def certOK (n : ℕ) (h : 0 < n) (fl : List (Fin n × Fin n)) (cs : List (List (Fin n))) : Bool :=
  cs.all (fun c => decide (IsCycleList c)) &&
  fl.all (fun p => decide (p.1 ≠ p.2)) &&
  distinctKeys ((edgesOf cs ++ pairEdges fl).map (ekey n)) &&
  decide ((edgesOf cs ++ pairEdges fl).length = n * (n - 1) / 2) &&
  decide (n % 2 = 1 → fl = []) &&
  (decide (n % 2 = 1) ||
    (List.range n).all (fun i =>
      decide ((fl.filter (fun p => decide (p.1 = toFin n i h ∨ p.2 = toFin n i h))).length = 1)))

theorem exists_eq_singleton {α : Type*} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  match l, h with
  | [a], _ => exact ⟨a, rfl⟩

/-- Soundness of `certOK`. -/
theorem mdecomp_of_certOK {n : ℕ} {h0 : 0 < n} {fl : List (Fin n × Fin n)}
    {cs : List (List (Fin n))} (h : certOK n h0 fl cs = true) :
    MDecomp (Fin n) (cs.map List.length) := by
  simp only [certOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc, hp⟩, hnd⟩, hlen⟩, hodd⟩, hev⟩ := h
  have hLnd : (edgesOf cs ++ pairEdges fl).Nodup := List.Nodup.of_map _ (nodup_of_distinctKeys hnd)
  have hdiag : ∀ e ∈ edgesOf cs ++ pairEdges fl, ¬ e.IsDiag := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨c, hcs, hec⟩ := mem_edgesOf.1 he
      exact not_isDiag_of_mem_cycleEdges (hc c hcs) hec
    · obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 he
      rw [Sym2.mk_isDiag_iff]
      exact hp p hpm
  have hcover : ∀ e ∈ completeEdges (Fin n), e ∈ edgesOf cs ++ pairEdges fl := by
    have hsub : (edgesOf cs ++ pairEdges fl).toFinset ⊆ completeEdges (Fin n) := fun e he =>
      mem_completeEdges.2 (hdiag e (List.mem_toFinset.1 he))
    have hcard : (completeEdges (Fin n)).card ≤ (edgesOf cs ++ pairEdges fl).toFinset.card := by
      rw [List.toFinset_card_of_nodup hLnd, hlen, card_completeEdges, Fintype.card_fin,
        Nat.choose_two_right]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro e he
    rw [← heq] at he
    exact List.mem_toFinset.1 he
  have hdisj := List.disjoint_of_nodup_append hLnd
  refine ⟨(pairEdges fl).toFinset, cs, ?_, ?_, ?_, rfl⟩
  · intro ho
    have h1 : n % 2 = 1 := by rw [Fintype.card_fin] at ho; exact Nat.odd_iff.1 ho
    simp [hodd h1, pairEdges]
  · intro he
    have h1 : n % 2 = 0 := by rw [Fintype.card_fin] at he; exact Nat.even_iff.1 he
    have hev' : ∀ i ∈ List.range n,
        (fl.filter (fun p => decide (p.1 = toFin n i h0 ∨ p.2 = toFin n i h0))).length = 1 := by
      rcases hev with h2 | h2
      · omega
      · exact h2
    refine ⟨fun e he' => hdiag e (List.mem_append_right _ (List.mem_toFinset.1 he')), fun v => ?_⟩
    have hv : toFin n v.val h0 = v := Fin.ext (by simp [toFin, Nat.mod_eq_of_lt v.isLt])
    have hlen1 := hev' v.val (List.mem_range.2 v.isLt)
    rw [hv] at hlen1
    obtain ⟨p, hp1⟩ := exists_eq_singleton hlen1
    have hpm : p ∈ fl.filter (fun p => decide (p.1 = v ∨ p.2 = v)) := by
      rw [hp1]; exact List.mem_singleton_self p
    obtain ⟨hpfl, hpv⟩ := List.mem_filter.1 hpm
    rw [decide_eq_true_eq] at hpv
    refine ⟨s(p.1, p.2), ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨p, hpfl, rfl⟩), ?_⟩, ?_⟩
    · rcases hpv with h2 | h2
      · rw [← h2]; exact Sym2.mem_mk_left _ _
      · rw [← h2]; exact Sym2.mem_mk_right _ _
    · rintro e ⟨he1, he2⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he1)
      have hqf : q ∈ fl.filter (fun p => decide (p.1 = v ∨ p.2 = v)) := by
        refine List.mem_filter.2 ⟨hq, ?_⟩
        rw [decide_eq_true_eq]
        rcases Sym2.mem_iff.1 he2 with h2 | h2
        · exact Or.inl h2.symm
        · exact Or.inr h2.symm
      rw [hp1, List.mem_singleton] at hqf
      rw [hqf]
  · refine ⟨⟨hc, hLnd.sublist (List.sublist_append_left _ _), fun e he => ?_⟩, fun e he => ?_⟩
    · exact Finset.mem_sdiff.2 ⟨mem_completeEdges.2 (hdiag e (List.mem_append_left _ he)),
        fun hF => hdisj he (List.mem_toFinset.1 hF)⟩
    · obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
      rcases List.mem_append.1 (hcover e he1) with h2 | h2
      · exact h2
      · exact absurd (List.mem_toFinset.2 h2) he2

/-! ## Certificates given as natural-number lists -/

/-- The cycles of a raw certificate, in `Fin n`. -/
def finCs (n : ℕ) (h : 0 < n) (r : List (List ℕ)) : List (List (Fin n)) :=
  r.map (List.map (fun a => toFin n a h))

/-- The perfect matching `{2i, 2i+1}` of `K_n`, `n` even; empty for `n` odd. -/
def stdMatch (n : ℕ) (h : 0 < n) : List (Fin n × Fin n) :=
  if n % 2 = 0 then (List.range (n / 2)).map (fun i => (toFin n (2 * i) h, toFin n (2 * i + 1) h))
  else []

/-- Every raw certificate passes `certOK` with the standard matching. -/
def allOK (n : ℕ) (h : 0 < n) (raw : List (List (List ℕ))) : Bool :=
  raw.all (fun r => certOK n h (stdMatch n h) (finCs n h r))

theorem allOK_append {n : ℕ} {h : 0 < n} (a b : List (List (List ℕ))) :
    allOK n h (a ++ b) = (allOK n h a && allOK n h b) := by
  simp [allOK, List.all_append]

theorem mdecomp_of_allOK {n : ℕ} {h : 0 < n} {raw : List (List (List ℕ))}
    (hok : allOK n h raw = true) {M : List ℕ} (hM : M ∈ raw.map (fun r => r.map List.length)) :
    MDecomp (Fin n) M := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
  have h1 := mdecomp_of_certOK (List.all_eq_true.1 hok r hr)
  have e : (finCs n h r).map List.length = r.map List.length := by
    simp [finCs, Function.comp_def]
  rwa [e] at h1

/-! ## Reduction to canonical lists -/

/-- `(3^a, 4^b, 5^c, ko, n)`. -/
def canonL (n a b c : ℕ) (ko : Option ℕ) : List ℕ :=
  List.replicate a 3 ++ List.replicate b 4 ++ List.replicate c 5 ++ ko.toList ++ [n]

theorem count_filter' (p : ℕ → Bool) (a : ℕ) (l : List ℕ) :
    (l.filter p).count a = if p a = true then l.count a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hb : p b = true
    · rw [List.filter_cons_of_pos hb, List.count_cons, List.count_cons, ih]
      by_cases hab : b = a
      · subst hab; simp [hb]
      · simp [hab]
    · rw [List.filter_cons_of_neg hb, ih, List.count_cons]
      by_cases hab : b = a
      · subst hab; simp [hb]
      · simp [hab]

theorem filter_beq' (l : List ℕ) (a : ℕ) :
    l.filter (fun m => m == a) = List.replicate (l.count a) a := by
  rw [List.eq_replicate_iff]
  refine ⟨?_, fun b hb => by simpa using (List.mem_filter.1 hb).2⟩
  rw [List.count, List.countP_eq_length_filter]

theorem perm_split {n : ℕ} (hn : 7 ≤ n) {M : List ℕ} (hM : ∀ m ∈ M, 3 ≤ m ∧ m ≤ n) :
    M.Perm (M.filter (fun m => m == 3) ++ M.filter (fun m => m == 4) ++
      M.filter (fun m => m == 5) ++ M.filter (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) ++
      M.filter (fun m => m == n)) := by
  rw [List.perm_iff_count]
  intro x
  have key : M.count x = 0 ∨ (3 ≤ x ∧ x ≤ n) := by
    by_cases hx : x ∈ M
    · exact Or.inr (hM x hx)
    · exact Or.inl (List.count_eq_zero.2 hx)
  simp only [List.count_append, count_filter', beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> omega

theorem perm_canon {n : ℕ} (hn : 7 ≤ n) {M : List ℕ} (hM : ∀ m ∈ M, 3 ≤ m ∧ m ≤ n)
    (hmid : nuMid n M ≤ 1) (hnn : nu n M = 1) :
    ∃ ko : Option ℕ, (∀ k ∈ ko, 6 ≤ k ∧ k + 1 ≤ n) ∧
      M.Perm (canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko) := by
  have hp := perm_split hn hM
  rw [filter_beq', filter_beq', filter_beq', filter_beq'] at hp
  have hl : (M.filter (fun m => decide (6 ≤ m ∧ m + 1 ≤ n))).length ≤ 1 := by
    rw [← List.countP_eq_length_filter]; exact hmid
  unfold nu at hnn ⊢
  rw [hnn] at hp
  generalize hf : M.filter (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) = f at hp hl
  match f, hl with
  | [], _ =>
    exact ⟨none, by simp, by simpa [canonL] using hp⟩
  | [k], _ =>
    have hk : k ∈ M.filter (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) := by
      rw [hf]; exact List.mem_singleton_self k
    have hk2 := (List.mem_filter.1 hk).2
    rw [decide_eq_true_eq] at hk2
    exact ⟨some k, by simpa using hk2, by simpa [canonL] using hp⟩

theorem isAncestor_perm {n : ℕ} {M M' : List ℕ} (hp : M.Perm M') (h : IsAncestor n M) :
    IsAncestor n M' := by
  unfold IsAncestor IsAdmissible nu nuMid at h ⊢
  simp only [hp.count_eq, List.Perm.countP_eq _ hp, hp.sum_eq] at h
  refine ⟨⟨fun m hm => h.1.1 m (hp.mem_iff.2 hm), h.1.2⟩, h.2⟩

/-- `c` from the sum `3a + 4b + 5c + k + n = n ⌊(n-1)/2⌋`. -/
def cOf (n a b : ℕ) (ko : Option ℕ) : ℕ := (n * ((n - 1) / 2) - n - 3 * a - 4 * b - ko.getD 0) / 5

/-- The finite check over all candidate shapes. -/
def finiteOK (n : ℕ) (cands : List (List ℕ)) : Bool :=
  (List.range 4).all fun a => (List.range 8).all fun b =>
    (none :: (List.range' 6 (n - 6)).map some).all fun ko =>
      !(decide (IsAncestor n (canonL n a b (cOf n a b ko) ko)) && decide (3 ≤ cOf n a b ko)) ||
        decide (canonL n a b (cOf n a b ko) ko ∈ cands)

/-- V Lemma 28 at `n` from the finite check and certificates for every candidate. -/
theorem small28_of {n : ℕ} (hn : 7 ≤ n) (hn19 : n ≤ 19) {cands : List (List ℕ)}
    (hfin : finiteOK n cands = true) (hc : ∀ L ∈ cands, MDecomp (Fin n) L) :
    ∀ M : List ℕ, IsAncestor n M → nu n M = 1 → 3 ≤ nu 5 M → (n = 24 → 2 ≤ nu 4 M) →
      MDecomp (Fin n) M := by
  intro M hA hnn h5 _
  have hA' := hA
  obtain ⟨⟨hrange, hsum⟩, hmid, h4, h3, -, -, -⟩ := hA'
  obtain ⟨ko, hko, hp⟩ := perm_canon hn hrange hmid hnn
  have hAc := isAncestor_perm hp hA
  have hb : 2 * nu 4 M + 6 ≤ n := h4 h5
  have ha : 3 * nu 3 M + 10 ≤ n := h3 (by omega)
  have hs := hp.sum_eq
  rw [hsum] at hs
  have hsc : (canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko).sum =
      3 * nu 3 M + 4 * nu 4 M + 5 * nu 5 M + ko.getD 0 + n := by
    cases ko <;> simp [canonL, List.sum_append, List.sum_replicate] <;> ring
  rw [hsc] at hs
  have hcv : nu 5 M = cOf n (nu 3 M) (nu 4 M) ko := by
    unfold cOf
    generalize n * ((n - 1) / 2) = S at hs ⊢
    omega
  have hko' : ko ∈ none :: (List.range' 6 (n - 6)).map some := by
    cases ko with
    | none => exact List.mem_cons_self ..
    | some k =>
      have := hko k rfl
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨this.1, by omega⟩, rfl⟩)
  have hrun := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hfin (nu 3 M)
    (List.mem_range.2 (by omega))) (nu 4 M) (List.mem_range.2 (by omega))) ko hko'
  rw [← hcv] at hrun
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq] at hrun
  have hmem : canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko ∈ cands := by
    rcases hrun with (h1 | h1) | h1
    · exact absurd hAc h1
    · exact absurd h5 h1
    · exact h1
  exact (hc _ hmem).of_perm hp.symm

end Small
end Alspach
