module

public import Alspach.O5Full
public import Alspach.O3K36
public import Alspach.O345Odd
public import Alspach.O345Even

@[expose] public section

/-!
# V Lemma 45: the case `ν_n(M) = 1`

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemma 45: "If Theorem 1 holds for `K_{n-1}`,
`K_{n-2}` and `K_{n-3}`, then there is an `(M)`-decomposition of `K_n` for each `n`-ancestor list
`M` satisfying `ν_n(M) = 1`." V's proof: "By Lemma 2 we can assume that `n ≥ 15`." Let `k` be the
one length in `[6, n-1]` (or `0`). Then `3ν₃ + 4ν₄ + 5ν₅ + k + n = n⌊(n-1)/2⌋` forces one of:

* Case 1, `n` odd: (i) `n ∈ {15, 17, 19}`, `ν₅ ≥ 3` (Lemma 28); (ii) `ν₃ ≥ (n-5)/2` (Lemmas 29,
  30, 36); (iii) `ν₄ ≥ (n-3)/2` (Lemma 37); (iv) `ν₅ ≥ (3n-11)/2` (Lemma 43).
* Case 2, `n` even: (i) `n ∈ {16, ..., 26}`, `ν₅ ≥ 3`, `ν₄ ≥ 2` if `n = 24` (Lemma 28);
  (ii) `ν₃ ≥ (3n-14)/2` (Lemmas 31, 32, 36); (iii) `ν₄ ≥ (n-2)/2` (Lemma 38);
  (iv) `ν₅ ≥ 2n-9` (Lemma 44).

The inductive hypothesis is `IndHyp n` (IndHyp.lean), as in L0H. Lemma 36 (`O3K.oneHamNo4sOr5s`)
takes its base cases `(3^s, r, n)`, `r ∈ {3, 4, 5}`, `s ≥ (3n-14)/2`, as `hbase`; here `hbase` is
proved (`hbase_of`): `r = 4, 5` from Lemmas 29-32 (O345; their fixed numbers of 3s, `(n-5)/2`,
`(3n-14)/2`, `(n-6)/2`, are all `≤ (3n-14)/2`, so they cover every `s` in `hbase`'s range), and
`r = 3` from Bryant-Maenhaut's main theorem for `h = 1`.

Two hypotheses are taken explicitly here and discharged later (`General.lean`, `L1HFull`):

* `BMPos` is the statement of `Alspach.BMRest.bm_thm_pos`, with the same definition of `BMDec` as
  `Alspach.BM4.BMDec`; this module does not import the Bryant–Maenhaut proof. `mdecomp_of_bmDec`
  converts its result to `MDecomp`.
* `SmallRest`: V Lemma 28 (`O5.Small28`) at `n = 19, 20, 22, 24, 26`. The base proves it only at
  `n = 15, ..., 18` (Small28D15-18, `O5.small28_15` ...); `L1HFull` proves the rest.

* `L1H.mainLemmaOneHam_odd`, `L1H.mainLemmaOneHam_even`, `L1H.mainLemmaOneHam`.
-/

namespace Alspach.L1H

open Alspach

/-! ## Bryant-Maenhaut, `h ≥ 1` (hypothesis) and its conversion -/

/-- Copy of `Alspach.BM4.BMDec`, body unchanged: `a` triangles and `h`
Hamilton cycles packing `K_n`; they decompose `K_n` for odd `n`, and the leave is a perfect
matching for even `n`. -/
def BMDec (n : ℕ) [NeZero n] (a h : ℕ) : Prop :=
  ∃ ts hs : List (List (ZMod n)), ts.length = a ∧ (∀ c ∈ ts, c.length = 3) ∧ hs.length = h ∧
    (∀ c ∈ hs, c.length = n) ∧ IsPacking (completeEdges (ZMod n)) (ts ++ hs) ∧
    (n % 2 = 1 → IsDecomp (completeEdges (ZMod n)) (ts ++ hs)) ∧
    (n % 2 = 0 → ∀ v, Alspach.deg (leave (completeEdges (ZMod n)) (ts ++ hs)) v = 1)

/-- The statement of `Alspach.BMRest.bm_thm_pos`: BM Theorems 4.1
and 4.2 for `h ≥ 1`. -/
def BMPos : Prop :=
  ∀ {n a h : ℕ} [NeZero n], 1 ≤ h → 3 * a + h * n = n * ((n - 1) / 2) → BMDec n a h

/-- V Lemma 28 at the orders the base does not prove. -/
def SmallRest : Prop :=
  O5.Small28 19 ∧ O5.Small28 20 ∧ O5.Small28 22 ∧ O5.Small28 24 ∧ O5.Small28 26

section Conv

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem isDecomp_sdiff_leave {E : Finset (Sym2 V)} {cs : List (List V)} (h : IsPacking E cs) :
    IsDecomp (E \ leave E cs) cs :=
  ⟨⟨h.isCycle, h.nodup, fun e he =>
      Finset.mem_sdiff.2 ⟨h.subset e he, fun hl => (mem_leave.1 hl).2 he⟩⟩,
    fun e he => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
      by_contra hc
      exact h2 (mem_leave.2 ⟨h1, hc⟩)⟩

theorem isOneFactor_leave {cs : List (List V)}
    (h : ∀ v, Alspach.deg (leave (completeEdges V) cs) v = 1) :
    IsOneFactor (leave (completeEdges V) cs) := by
  refine ⟨fun e he => mem_completeEdges.1 (leave_subset he), fun v => ?_⟩
  have hv := h v
  unfold Alspach.deg at hv
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hv
  have hmem : e ∈ (leave (completeEdges V) cs).filter (fun e => v ∈ e) := by
    rw [he]; exact Finset.mem_singleton_self e
  refine ⟨e, Finset.mem_filter.1 hmem, fun e' he' => ?_⟩
  have h' : e' ∈ (leave (completeEdges V) cs).filter (fun e => v ∈ e) := Finset.mem_filter.2 he'
  rw [he] at h'
  exact Finset.mem_singleton.1 h'

end Conv

/-- `BMDec n a 1` is an `(3^a, n)`-decomposition of `K_n` in V's sense. -/
theorem mdecomp_of_bmDec {n a : ℕ} [NeZero n] (h : BMDec n a 1) :
    MDecomp (Fin n) (List.replicate a 3 ++ [n]) := by
  obtain ⟨ts, hs, hta, ht3, hsl, hsn, hP, hodd, hev⟩ := h
  obtain ⟨H, rfl⟩ := Small.exists_eq_singleton hsl
  have hlen : (ts ++ [H]).map List.length = List.replicate a 3 ++ [n] := by
    rw [List.map_append, List.map_singleton, hsn H (List.mem_singleton_self H)]
    congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, hta], fun b hb => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact ht3 c hc
  have hcard : Fintype.card (ZMod n) = n := ZMod.card n
  have hM : MDecomp (ZMod n) (List.replicate a 3 ++ [n]) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact MDecomp.of_even (by rw [hcard]; exact Nat.even_iff.2 h0) (isOneFactor_leave (hev h0))
        (isDecomp_sdiff_leave hP) hlen
    · exact MDecomp.of_odd (by rw [hcard]; exact Nat.odd_iff.2 h1) (hodd h1) hlen
  exact hM.congr (Fintype.equivFinOfCardEq hcard)

/-! ## Counting `ν` on short lists -/

theorem nu_rep2 (x s y r n : ℕ) : nu x (List.replicate s y ++ [r, n]) =
    (if y = x then s else 0) + (if r = x then 1 else 0) + (if n = x then 1 else 0) := by
  simp only [nu, List.count_append, List.count_cons, List.count_nil, List.count_replicate,
    beq_iff_eq]
  split_ifs <;> omega

theorem nu_rep1 (x s y n : ℕ) : nu x (List.replicate s y ++ [n]) =
    (if y = x then s else 0) + (if n = x then 1 else 0) := by
  simp only [nu, List.count_append, List.count_cons, List.count_nil, List.count_replicate,
    beq_iff_eq]
  split_ifs <;> omega

/-- If every entry of `T` occurs in `M` at least as often, `M` is a reordering of `M' ++ T`. -/
theorem split_off (T : List ℕ) :
    ∀ M : List ℕ, (∀ x, T.count x ≤ M.count x) → ∃ M', M.Perm (M' ++ T) := by
  induction T with
  | nil => exact fun M _ => ⟨M, by simp⟩
  | cons t T ih =>
    intro M h
    have h1 := h t
    rw [List.count_cons_self] at h1
    have ht : t ∈ M := List.count_pos_iff.1 (by omega)
    have hpe := List.perm_cons_erase ht
    have h' : ∀ x, T.count x ≤ (M.erase t).count x := by
      intro x
      have hx := h x
      have hc := hpe.count_eq x
      rw [List.count_cons] at hx hc
      split_ifs at hx hc <;> omega
    obtain ⟨M', hp⟩ := ih (M.erase t) h'
    exact ⟨M', hpe.trans ((hp.cons t).trans List.perm_middle.symm)⟩

/-- Pull `(y^f, r, n)` out of `M` and apply a lemma stated for `(M', y^f, r, n)`. -/
theorem via2 {n f y r : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1)
    (hy : f ≤ nu y M) (hr : 1 ≤ nu r M) (hyr : y ≠ r) (hyn : y ≠ n) (hrn : r ≠ n)
    (L : ∀ M', IsAncestor n (M' ++ List.replicate f y ++ [r, n]) → nu n M' = 0 →
      MDecomp (Fin n) (M' ++ List.replicate f y ++ [r, n])) :
    MDecomp (Fin n) M := by
  have hcnt : ∀ x, (List.replicate f y ++ [r, n]).count x ≤ M.count x := by
    intro x
    have := nu_rep2 x f y r n
    unfold nu at this hy hr hM
    rw [this]
    split_ifs <;> subst_vars <;> omega
  obtain ⟨M', hp⟩ := split_off _ M hcnt
  have hz : nu n M' = 0 := by
    have h1 := hp.count_eq n
    have h2 := nu_rep2 n f y r n
    rw [if_neg hyn, if_neg hrn, if_pos rfl] at h2
    unfold nu at h2 hM ⊢
    rw [List.count_append] at h1
    omega
  rw [← List.append_assoc] at hp
  exact (L M' (Small.isAncestor_perm hp hA) hz).of_perm hp.symm

/-- Pull `(y^f, n)` out of `M` and apply a lemma stated for `(M', y^f, n)`. -/
theorem via1 {n f y : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1)
    (hy : f ≤ nu y M) (hyn : y ≠ n)
    (L : ∀ M', IsAncestor n (M' ++ List.replicate f y ++ [n]) → nu n M' = 0 →
      MDecomp (Fin n) (M' ++ List.replicate f y ++ [n])) :
    MDecomp (Fin n) M := by
  have hcnt : ∀ x, (List.replicate f y ++ [n]).count x ≤ M.count x := by
    intro x
    have := nu_rep1 x f y n
    unfold nu at this hy hM
    rw [this]
    split_ifs <;> subst_vars <;> omega
  obtain ⟨M', hp⟩ := split_off _ M hcnt
  have hz : nu n M' = 0 := by
    have h1 := hp.count_eq n
    have h2 := nu_rep1 n f y n
    rw [if_neg hyn, if_pos rfl] at h2
    unfold nu at h2 hM ⊢
    rw [List.count_append] at h1
    omega
  rw [← List.append_assoc] at hp
  exact (L M' (Small.isAncestor_perm hp hA) hz).of_perm hp.symm

/-! ## Lemma 36's base cases `hbase` -/

/-- `(3^s, r, n)` with `r ∈ {3, 4, 5}`, `n ≥ 15`, admissible, is an `n`-ancestor list. -/
theorem anc_base {n s r : ℕ} (h15 : 15 ≤ n) (hr : 3 ≤ r) (hr5 : r ≤ 5)
    (hadm : IsAdmissible n (List.replicate s 3 ++ [r, n])) :
    IsAncestor n (List.replicate s 3 ++ [r, n]) := by
  have hmid : nuMid n (List.replicate s 3 ++ [r, n]) = 0 := by
    unfold nuMid
    rw [List.countP_eq_zero]
    intro m hm
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    simp only [decide_eq_true_eq]
    rcases hm with ⟨-, rfl⟩ | rfl | rfl <;> omega
  have z : ∀ x, x ≠ 3 → x ≠ r → x ≠ n → nu x (List.replicate s 3 ++ [r, n]) = 0 := by
    intro x h1 h2 h3
    rw [nu_rep2]
    split_ifs <;> omega
  have o : ∀ x, x ≠ 3 → x ≠ n → nu x (List.replicate s 3 ++ [r, n]) ≤ 1 := by
    intro x h1 h3
    rw [nu_rep2]
    split_ifs <;> omega
  have h45 : nu 4 (List.replicate s 3 ++ [r, n]) + nu 5 (List.replicate s 3 ++ [r, n]) ≤ 1 := by
    rw [nu_rep2, nu_rep2]
    split_ifs <;> omega
  have z1 := z (n - 1) (by omega) (by omega) (by omega)
  have z2 := z (n - 2) (by omega) (by omega) (by omega)
  have z3 := z (n - 3) (by omega) (by omega) (by omega)
  have z4 := z (n - 4) (by omega) (by omega) (by omega)
  have o4 := o 4 (by omega) (by omega)
  have o5 := o 5 (by omega) (by omega)
  unfold IsAncestor
  exact ⟨hadm, by omega, fun h => by omega, fun h => by omega, fun h h' => by omega,
    fun h => by omega, fun h => by omega⟩

theorem nu_rep3 {n t : ℕ} (h : n ≠ 3) : nu n (List.replicate t 3) = 0 :=
  List.count_eq_zero.2 (fun hm => h (List.eq_of_mem_replicate hm))

theorem rep_split {s f : ℕ} (h : f ≤ s) (r n : ℕ) :
    List.replicate s 3 ++ [r, n] = List.replicate (s - f) 3 ++ List.replicate f 3 ++ [r, n] := by
  rw [← List.replicate_add, Nat.sub_add_cancel h]

/-- `r = 3`: `(3^s, 3, n) = (3^{s+1}, n)` from Bryant-Maenhaut. -/
theorem base3 (hBM : BMPos) {n s : ℕ} (h15 : 15 ≤ n)
    (hadm : IsAdmissible n (List.replicate s 3 ++ [3, n])) :
    MDecomp (Fin n) (List.replicate s 3 ++ [3, n]) := by
  have : NeZero n := ⟨by omega⟩
  have hsum := hadm.2
  rw [O3K.sum_list] at hsum
  have hEq : 3 * (s + 1) + 1 * n = n * ((n - 1) / 2) := by
    rw [← hsum]; ring
  have e : List.replicate s 3 ++ [3, n] = List.replicate (s + 1) 3 ++ [n] := by
    rw [List.replicate_succ']; simp
  rw [e]
  exact mdecomp_of_bmDec (hBM (le_refl 1) hEq)

/-- Lemma 36's `hbase`: `r = 4, 5` from V Lemmas 29-32, `r = 3` from `BMPos`. -/
theorem hbase_of {n : ℕ} (hIH : IndHyp n) (hBM : BMPos) (h15 : 15 ≤ n) :
    ∀ s r : ℕ, 3 ≤ r → r ≤ 5 → (3 * n - 14) / 2 ≤ s →
      IsAdmissible n (List.replicate s 3 ++ [r, n]) →
        MDecomp (Fin n) (List.replicate s 3 ++ [r, n]) := by
  intro s r hr3 hr5 hs hadm
  have hA := anc_base h15 hr3 hr5 hadm
  rcases (show r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl
  · exact base3 hBM h15 hadm
  · rcases Nat.even_or_odd n with he | ho
    · rw [rep_split (f := (3 * n - 14) / 2) hs] at hA ⊢
      exact O345.nEvenOneHamMany3sAtLeastOne4 hIH he (by omega) hA (nu_rep3 (by omega))
    · rw [rep_split (f := (n - 5) / 2) (by omega)] at hA ⊢
      exact O345.nOddOneHamMany3sAtLeastOne4 hIH ho (by omega) hA (nu_rep3 (by omega))
  · rcases Nat.even_or_odd n with he | ho
    · rw [rep_split (f := (n - 6) / 2) (by omega)] at hA ⊢
      exact O345.nEvenOneHamMany3sAtLeastOne5 hIH he (by omega) hA (nu_rep3 (by omega))
    · rw [rep_split (f := (n - 5) / 2) (by omega)] at hA ⊢
      exact O345.nOddOneHamMany3sAtLeastOne5 hIH ho (by omega) hA (nu_rep3 (by omega))

/-! ## V's counting (proof of Lemma 45) -/

/-- Case 1: `n` odd, `n ≥ 15`. -/
theorem count_odd {n a b c k : ℕ} (hn : Odd n) (h15 : 15 ≤ n)
    (hsum : 3 * a + 4 * b + 5 * c + k + n = n * ((n - 1) / 2))
    (hk : k + 1 ≤ n) (hk5 : 1 ≤ c → k + 5 ≤ n)
    (hb : 3 ≤ c → 2 * b + 6 ≤ n) (ha : 2 ≤ c → 3 * a + 10 ≤ n) :
    (n ≤ 19 ∧ 3 ≤ c) ∨ (n - 5) / 2 ≤ a ∨ (n - 3) / 2 ≤ b ∨ (3 * n - 11) / 2 ≤ c := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 15 := ⟨(n - 15) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  have e : (2 * j + 15) * ((2 * j + 15 - 1) / 2) = 2 * (j * j) + 29 * j + 105 := by
    rw [show (2 * j + 15 - 1) / 2 = j + 7 by omega]; ring
  rw [e] at hsum
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2, c3, c4⟩ := hcon
  by_cases h3 : 3 ≤ c
  · have hj : 3 ≤ j := by
      by_contra hj
      have := c1 (by omega)
      omega
    have hJ : 3 * j ≤ j * j := Nat.mul_le_mul_right j hj
    have h1 := hb h3
    have h2 := ha (by omega)
    have h4 := hk5 (by omega)
    generalize j * j = J at hsum hJ
    omega
  · generalize j * j = J at hsum
    omega

/-- Case 2: `n` even, `n ≥ 16`. -/
theorem count_even {n a b c k : ℕ} (hn : Even n) (h16 : 16 ≤ n)
    (hsum : 3 * a + 4 * b + 5 * c + k + n = n * ((n - 1) / 2))
    (hk : k + 1 ≤ n) (hk5 : 1 ≤ c → k + 5 ≤ n)
    (hb : 3 ≤ c → 2 * b + 6 ≤ n) (ha : 2 ≤ c → 3 * a + 10 ≤ n)
    (hab : 1 ≤ b → 1 ≤ c → 3 * a + 9 ≤ n) :
    (n ≤ 26 ∧ 3 ≤ c ∧ (n = 24 → 2 ≤ b)) ∨ (3 * n - 14) / 2 ≤ a ∨ (n - 2) / 2 ≤ b ∨
      2 * n - 9 ≤ c := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 16 := ⟨(n - 16) / 2, by have := Nat.even_iff.1 hn; omega⟩
  have e : (2 * j + 16) * ((2 * j + 16 - 1) / 2) = 2 * (j * j) + 30 * j + 112 := by
    rw [show (2 * j + 16 - 1) / 2 = j + 7 by omega]; ring
  rw [e] at hsum
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2, c3, c4⟩ := hcon
  by_cases h3 : 3 ≤ c
  · have h1 := hb h3
    have h2 := ha (by omega)
    have h4 := hk5 (by omega)
    by_cases hj : 6 ≤ j
    · have hJ : 6 * j ≤ j * j := Nat.mul_le_mul_right j hj
      generalize j * j = J at hsum hJ
      omega
    · have h5 := c1 (by omega) h3
      have hj4 : j = 4 := by omega
      subst hj4
      omega
  · by_cases hc0 : c = 0
    · generalize j * j = J at hsum
      omega
    · have h4 := hk5 (by omega)
      by_cases hb0 : b = 0
      · generalize j * j = J at hsum
        omega
      · have h5 := hab (by omega) (by omega)
        generalize j * j = J at hsum
        omega

/-! ## V Lemma 45 -/

/-- The facts of an `n`-ancestor list with `ν_n = 1` that the case split uses. -/
theorem shape {n : ℕ} (h15 : 15 ≤ n) {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1) :
    ∃ ko : Option ℕ, (∀ k ∈ ko, 6 ≤ k ∧ k + 1 ≤ n) ∧
      M.Perm (Small.canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko) ∧
      3 * nu 3 M + 4 * nu 4 M + 5 * nu 5 M + ko.getD 0 + n = n * ((n - 1) / 2) ∧
      ko.getD 0 + 1 ≤ n ∧ (1 ≤ nu 5 M → ko.getD 0 + 5 ≤ n) := by
  obtain ⟨⟨hrange, hsum⟩, hmid, -, -, -, c12, c34⟩ := id hA
  obtain ⟨ko, hko, hp⟩ := Small.perm_canon (by omega) hrange hmid hM
  have hs := hp.sum_eq
  rw [hsum] at hs
  have hsc : (Small.canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko).sum =
      3 * nu 3 M + 4 * nu 4 M + 5 * nu 5 M + ko.getD 0 + n := by
    cases ko <;> simp [Small.canonL, List.sum_append, List.sum_replicate] <;> ring
  rw [hsc] at hs
  refine ⟨ko, hko, hp, hs.symm, ?_, ?_⟩
  · cases ko with
    | none => simp only [Option.getD_none]; omega
    | some k => simp only [Option.getD_some]; exact (hko k rfl).2
  · intro h1
    cases ko with
    | none => simp only [Option.getD_none]; omega
    | some k =>
      simp only [Option.getD_some]
      have hk1 := hko k rfl
      have hkm : 0 < nu k M := List.count_pos_iff.2 (hp.mem_iff.2 (by simp [Small.canonL]))
      by_contra hc
      rcases (show k = n - 1 ∨ k = n - 2 ∨ k = n - 3 ∨ k = n - 4 by omega) with h | h | h | h <;>
        rw [h] at hkm
      · have := (c12 (by omega)).2; omega
      · have := (c12 (by omega)).2; omega
      · have := c34 (by omega); omega
      · have := c34 (by omega); omega

/-- No 4- or 5-cycles: `M` is `(3^t, k, n)` with `3 ≤ k ≤ n - 1`, V Lemma 36. -/
theorem no45 {n : ℕ} (hIH : IndHyp n) (hBM : BMPos) (h15 : 15 ≤ n) {M : List ℕ}
    (hA : IsAncestor n M) {ko : Option ℕ} (hko : ∀ k ∈ ko, 6 ≤ k ∧ k + 1 ≤ n)
    (hp : M.Perm (Small.canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko)) (h3 : 1 ≤ nu 3 M)
    (hb : nu 4 M = 0) (hc : nu 5 M = 0) : MDecomp (Fin n) M := by
  rw [hb, hc] at hp
  cases ko with
  | none =>
    obtain ⟨t, ht⟩ : ∃ t, nu 3 M = t + 1 := ⟨nu 3 M - 1, by omega⟩
    rw [ht] at hp
    have e : Small.canonL n (t + 1) 0 0 none = List.replicate t 3 ++ [3, n] := by
      simp [Small.canonL, List.replicate_succ']
    rw [e] at hp
    exact (O3K.oneHamNo4sOr5s h15 (hbase_of hIH hBM h15) le_rfl (by omega)
      (Small.isAncestor_perm hp hA)).of_perm hp.symm
  | some k =>
    have hk1 := hko k rfl
    have e : Small.canonL n (nu 3 M) 0 0 (some k) = List.replicate (nu 3 M) 3 ++ [k, n] := by
      simp [Small.canonL]
    rw [e] at hp
    exact (O3K.oneHamNo4sOr5s h15 (hbase_of hIH hBM h15) (by omega) hk1.2
      (Small.isAncestor_perm hp hA)).of_perm hp.symm

/-- **V Lemma 45**, Case 1 (`n` odd). -/
theorem mainLemmaOneHam_odd {n : ℕ} (hIH : IndHyp n) (hBM : BMPos) (hS : SmallRest)
    (hn : Odd n) (h15 : 15 ≤ n) {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1) :
    MDecomp (Fin n) M := by
  obtain ⟨-, -, c5, c3, -, -, -⟩ := id hA
  obtain ⟨ko, hko, hp, hsum, hk, hk5⟩ := shape h15 hA hM
  rcases count_odd hn h15 hsum hk hk5 c5 c3 with ⟨h19, h5⟩ | h3s | h4s | h5s
  · rcases (show n = 15 ∨ n = 17 ∨ n = 19 by have := Nat.odd_iff.1 hn; omega) with
      rfl | rfl | rfl
    · exact O5.small28_15 M hA hM h5 (by omega)
    · exact O5.small28_17 M hA hM h5 (by omega)
    · exact hS.1 M hA hM h5 (by omega)
  · by_cases hb : 1 ≤ nu 4 M
    · exact via2 hA hM h3s hb (by omega) (by omega) (by omega) (fun M' h1 h2 =>
        O345.nOddOneHamMany3sAtLeastOne4 hIH hn (by omega) h1 h2)
    · by_cases hc : 1 ≤ nu 5 M
      · exact via2 hA hM h3s hc (by omega) (by omega) (by omega) (fun M' h1 h2 =>
          O345.nOddOneHamMany3sAtLeastOne5 hIH hn (by omega) h1 h2)
      · exact no45 hIH hBM h15 hA hko hp (by omega) (by omega) (by omega)
  · exact via1 hA hM h4s (by omega) (fun M' h1 h2 => O4.nOddOneHamMany4s hIH hn (by omega) h1 h2)
  · exact via1 hA hM h5s (by omega) (fun M' h1 h2 => O5.nOddOneHamMany5sFull hn h15 h1 h2)

/-- **V Lemma 45**, Case 2 (`n` even). -/
theorem mainLemmaOneHam_even {n : ℕ} (hIH : IndHyp n) (hBM : BMPos) (hS : SmallRest)
    (hn : Even n) (h15 : 15 ≤ n) {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1) :
    MDecomp (Fin n) M := by
  have h16 : 16 ≤ n := by have := Nat.even_iff.1 hn; omega
  obtain ⟨-, -, c5, c3, c45, -, -⟩ := id hA
  obtain ⟨ko, hko, hp, hsum, hk, hk5⟩ := shape h15 hA hM
  rcases count_even hn h16 hsum hk hk5 c5 c3 c45 with ⟨h26, h5, h24⟩ | h3s | h4s | h5s
  · rcases (show n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 by
      have := Nat.even_iff.1 hn; omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact O5.small28_16 M hA hM h5 h24
    · exact O5.small28_18 M hA hM h5 h24
    · exact hS.2.1 M hA hM h5 h24
    · exact hS.2.2.1 M hA hM h5 h24
    · exact hS.2.2.2.1 M hA hM h5 h24
    · exact hS.2.2.2.2 M hA hM h5 h24
  · by_cases hb : 1 ≤ nu 4 M
    · exact via2 hA hM h3s hb (by omega) (by omega) (by omega) (fun M' h1 h2 =>
        O345.nEvenOneHamMany3sAtLeastOne4 hIH hn (by omega) h1 h2)
    · by_cases hc : 1 ≤ nu 5 M
      · exact via2 hA hM (le_trans (by omega) h3s : (n - 6) / 2 ≤ nu 3 M) hc (by omega)
          (by omega) (by omega) (fun M' h1 h2 =>
            O345.nEvenOneHamMany3sAtLeastOne5 hIH hn (by omega) h1 h2)
      · exact no45 hIH hBM h15 hA hko hp (by omega) (by omega) (by omega)
  · exact via1 hA hM h4s (by omega) (fun M' h1 h2 => O4.nEvenOneHamMany4s hIH hn (by omega) h1 h2)
  · exact via1 hA hM h5s (by omega) (fun M' h1 h2 => O5.nEvenOneHamMany5sFull hn h16 h1 h2)

/-- **V Lemma 45** (`Mainlemmaforoneham`), both parities, `n ≥ 15`: if Theorem 1 holds below `n`,
then `K_n` has an `(M)`-decomposition for every `n`-ancestor list `M` with `ν_n(M) = 1`.
Hypotheses `BMPos` (Bryant-Maenhaut, `h ≥ 1`) and `SmallRest` (V Lemma 28 at
`n = 19, 20, 22, 24, 26`) as in the module docstring. -/
theorem mainLemmaOneHam {n : ℕ} (hIH : IndHyp n) (hBM : BMPos) (hS : SmallRest)
    (h15 : 15 ≤ n) {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1) :
    MDecomp (Fin n) M := by
  rcases Nat.even_or_odd n with he | ho
  · exact mainLemmaOneHam_even hIH hBM hS he h15 hA hM
  · exact mainLemmaOneHam_odd hIH hBM hS ho h15 hA hM

end Alspach.L1H
