module

public import Alspach.AsymRed34
public import Alspach.LongL34
public import Alspach.IndHyp

@[expose] public section

/-!
# Asym Theorem 4.1, `n` odd

Bryant-Horsley 2010 ("Asym"), p. 1269-1270: if `K_n` has an `(M')*`-decomposition for every
`n`-ancestor list `M'` (`IsAncestor`, Lists.lean, the six conditions verbatim), then it has an
`(M)*`-decomposition for every `n`-admissible list `M`.

* `asym_4_1`: the cycle-decomposition form (`Dec V M`: a decomposition of `K_V` into cycles of
  lengths `M`), any vertex type with `|V| = n ≥ 10`.
* `asym_4_1_mdecomp`: V's vocabulary (`MDecomp`, IndHyp.lean), `n` odd, `n ≥ 11`.
* `thm1_of_ancestors`: `Thm1 n` from the ancestor lists, `n` odd, `n ≥ 11` (V's use).

Proof (Asym's): a largest counterexample `M` violates one of the six conditions; each failure
gives a larger admissible `M'`, whose decomposition is turned back into one for `M` by
Long Lemma 1.2 (= Asym 2.2, `long_lemma_1_2`), Asym 2.14 (`OD4.asym_2_14`), 3.1, 3.2, 3.3, 3.4.
"Larger" is the measure `mu` (number of entries, then sum of squares), bounded on
admissible lists, so the proof is a strong induction on `top n - mu n M`.

Bound `n ≥ 10`: Lemmas 3.3/3.4 (via 2.16 with `e ≤ n + 1`) need `n ≥ 9`. At `n = 9` Asym's
case (6) can name the same entry twice (`y = n - 4 = 5`; e.g. `M = 9,9,9,5,4` violates only
condition (6) and has a single 5), so the paper's step does not apply there.
-/

namespace Alspach

namespace T41

section Lists

/-- The sum of squares of a list. -/
def sq (M : List ℕ) : ℕ := (M.map fun m => m * m).sum

theorem sq_append (A B : List ℕ) : sq (A ++ B) = sq A + sq B := by
  simp [sq, List.map_append, List.sum_append]

theorem sq_perm {A B : List ℕ} (h : A.Perm B) : sq A = sq B := (h.map _).sum_eq

theorem three_mul_length_le : ∀ (M : List ℕ), (∀ m ∈ M, 3 ≤ m) → 3 * M.length ≤ M.sum
  | [], _ => by simp
  | a :: M, h => by
    have := three_mul_length_le M (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have ha := h a List.mem_cons_self
    simp only [List.length_cons, List.sum_cons]
    omega

theorem sq_le (n : ℕ) : ∀ (M : List ℕ), (∀ m ∈ M, m ≤ n) → sq M ≤ n * M.sum
  | [], _ => by simp [sq]
  | a :: M, h => by
    have ih := sq_le n M (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have ha : a * a ≤ n * a := Nat.mul_le_mul_right a (h a List.mem_cons_self)
    simp only [sq, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.mul_add]
    exact Nat.add_le_add ha ih

/-- The sum of an `n`-admissible list. -/
def tot (n : ℕ) : ℕ := n * ((n - 1) / 2)

/-- Asym Thm 4.1's order, as a number: entries first, then the sum of squares. -/
def mu (n : ℕ) (M : List ℕ) : ℕ := (n * tot n + 1) * M.length + sq M

/-- A bound for `mu` on admissible lists. -/
def top (n : ℕ) : ℕ := (n * tot n + 1) * tot n + n * tot n

theorem sq_le_adm {n : ℕ} {M : List ℕ} (h : IsAdmissible n M) : sq M ≤ n * tot n := by
  have h2 := sq_le n M (fun m hm => (h.1 m hm).2)
  have hs : M.sum = tot n := h.2
  rwa [hs] at h2

theorem mu_le {n : ℕ} {M : List ℕ} (h : IsAdmissible n M) : mu n M ≤ top n := by
  have h1 := three_mul_length_le M (fun m hm => (h.1 m hm).1)
  have hs : M.sum = tot n := h.2
  rw [hs] at h1
  have hl : M.length ≤ tot n := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hl) (sq_le_adm h)

theorem mu_lt_of_length {n : ℕ} {M M' : List ℕ} (h : IsAdmissible n M)
    (hl : M.length < M'.length) : mu n M < mu n M' := by
  have h2 := sq_le_adm h
  have h3 : (n * tot n + 1) * (M.length + 1) ≤ (n * tot n + 1) * M'.length :=
    Nat.mul_le_mul_left _ hl
  rw [Nat.mul_add, Nat.mul_one] at h3
  unfold mu
  omega

theorem mu_lt_of_sq {n : ℕ} {M M' : List ℕ} (hl : M.length = M'.length) (hs : sq M < sq M') :
    mu n M < mu n M' := by
  unfold mu
  rw [hl]
  omega

theorem sq_two_lt {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * x + y * y < (x - 1) * (x - 1) + (y + 1) * (y + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

theorem mu_lt_two {n : ℕ} {M R : List ℕ} {x y : ℕ} (hp : M.Perm (R ++ [x, y])) (hx : 1 ≤ x)
    (hxy : x ≤ y) : mu n M < mu n (R ++ [x - 1, y + 1]) := by
  apply mu_lt_of_sq
  · rw [hp.length_eq]
    simp
  · rw [sq_perm hp, sq_append, sq_append]
    have := sq_two_lt hx hxy
    simp only [sq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem mu_lt_len {n : ℕ} {M R S S' : List ℕ} (hM : IsAdmissible n M) (hp : M.Perm (R ++ S))
    (hl : S.length < S'.length) : mu n M < mu n (R ++ S') :=
  mu_lt_of_length hM (by rw [hp.length_eq, List.length_append, List.length_append]; omega)

theorem adm_repl {n : ℕ} {M R S S' : List ℕ} (h : IsAdmissible n M) (hM : M.Perm (R ++ S))
    (hb : ∀ m ∈ S', 3 ≤ m ∧ m ≤ n) (hs : S'.sum = S.sum) : IsAdmissible n (R ++ S') := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.1 m (hM.symm.subset (List.mem_append_left _ hm))
    · exact hb m hm
  · rw [List.sum_append, hs, ← List.sum_append, ← hM.sum_eq]
    exact h.2

/-- `k` copies of `a` split off a list with at least `k` of them. -/
theorem perm_rep {M : List ℕ} {a k : ℕ} (h : k ≤ M.count a) :
    ∃ R, M.Perm (R ++ List.replicate k a) := by
  obtain ⟨R, hR⟩ := (List.replicate_sublist_iff.2 h).exists_perm_append
  exact ⟨R, hR.trans List.perm_append_comm⟩

theorem perm_one {M : List ℕ} {a : ℕ} (h : 1 ≤ M.count a) : ∃ R, M.Perm (R ++ [a]) :=
  perm_rep h

theorem count_of_perm1 {M R : List ℕ} {y a : ℕ} (hp : M.Perm (R ++ [y])) (h : a ≠ y) :
    M.count a = R.count a := by
  rw [hp.count_eq, List.count_append]
  simp [List.count_cons, h, Ne.symm h]

/-- Two entries with property `p`. -/
theorem two_of_countP {M : List ℕ} {p : ℕ → Bool} (h : 2 ≤ M.countP p) :
    ∃ x y R, M.Perm (R ++ [x, y]) ∧ p x = true ∧ p y = true := by
  rw [List.countP_eq_length_filter] at h
  obtain ⟨x, y, t, ht⟩ : ∃ x y t, M.filter p = x :: y :: t := by
    rcases hf : M.filter p with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp [hf] at h
    · simp [hf] at h
    · exact ⟨x, y, t, by simp [hf]⟩
  have hfs : (M.filter p).Sublist M := List.filter_sublist (l := M)
  rw [ht] at hfs
  have hs : [x, y].Sublist M := (List.Sublist.cons₂ x (List.Sublist.cons₂ y (List.nil_sublist t))).trans hfs
  obtain ⟨R, hR⟩ := hs.exists_perm_append
  have hx : x ∈ M.filter p := by rw [ht]; simp
  have hy : y ∈ M.filter p := by rw [ht]; simp
  exact ⟨x, y, R, hR.trans List.perm_append_comm, (List.mem_filter.1 hx).2,
    (List.mem_filter.1 hy).2⟩

end Lists

section Dec

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A decomposition of `K_V` into cycles of lengths `M` (in this order). For `|V|` odd this is
an `(M)*`-decomposition (`dec_iff_mdecomp`). -/
def Dec (V : Type*) [DecidableEq V] [Fintype V] (M : List ℕ) : Prop :=
  ∃ cs : List (List V), IsDecomp (completeEdges V) cs ∧ cs.map List.length = M

theorem Dec.perm {M M' : List ℕ} (h : Dec V M) (hp : M.Perm M') : Dec V M' := by
  obtain ⟨cs, hD, rfl⟩ := h
  obtain ⟨cs', hcs, hm⟩ := A3234.exists_perm_map List.length M' cs hp
  exact ⟨cs', A3234.isDecomp_perm hD hcs.symm, hm⟩

theorem map_split {α : Type*} (f : α → ℕ) : ∀ (l : List α) (R S : List ℕ), l.map f = R ++ S →
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.map f = R ∧ l₂.map f = S
  | l, [], S, h => ⟨[], l, rfl, rfl, by simpa using h⟩
  | [], r :: R, S, h => by simp at h
  | a :: l, r :: R, S, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := map_split f l R S h.2
    exact ⟨a :: l₁, l₂, rfl, by simp [h1, h.1], h2⟩

theorem Dec.split {R S : List ℕ} (h : Dec V (R ++ S)) :
    ∃ Q T : List (List V), IsDecomp (completeEdges V) (Q ++ T) ∧ Q.map List.length = R ∧
      T.map List.length = S := by
  obtain ⟨cs, hD, hM⟩ := h
  obtain ⟨Q, T, rfl, hQ, hT⟩ := map_split List.length cs R S hM
  exact ⟨Q, T, hD, hQ, hT⟩

theorem Dec.split2 {R : List ℕ} {a b : ℕ} (h : Dec V (R ++ [a, b])) :
    ∃ (Q : List (List V)) (C₁ C₂ : List V), IsDecomp (completeEdges V) (Q ++ [C₁, C₂]) ∧
      Q.map List.length = R ∧ C₁.length = a ∧ C₂.length = b := by
  obtain ⟨Q, T, hD, hQ, hT⟩ := Dec.split h
  rcases T with _ | ⟨C₁, _ | ⟨C₂, _ | ⟨C₃, T⟩⟩⟩ <;> simp at hT
  exact ⟨Q, C₁, C₂, hD, hQ, hT.1, hT.2⟩

theorem Dec.split3 {R : List ℕ} {a b c : ℕ} (h : Dec V (R ++ [a, b, c])) :
    ∃ (Q : List (List V)) (C₁ C₂ C₃ : List V),
      IsDecomp (completeEdges V) (Q ++ [C₁, C₂, C₃]) ∧
      Q.map List.length = R ∧ C₁.length = a ∧ C₂.length = b ∧ C₃.length = c := by
  obtain ⟨Q, T, hD, hQ, hT⟩ := Dec.split h
  rcases T with _ | ⟨C₁, _ | ⟨C₂, _ | ⟨C₃, _ | ⟨C₄, T⟩⟩⟩⟩ <;> simp at hT
  exact ⟨Q, C₁, C₂, C₃, hD, hQ, hT.1, hT.2.1, hT.2.2⟩

theorem Dec.split4 {R : List ℕ} {a b c d : ℕ} (h : Dec V (R ++ [a, b, c, d])) :
    ∃ (Q : List (List V)) (C₁ C₂ C₃ C₄ : List V),
      IsDecomp (completeEdges V) (Q ++ [C₁, C₂, C₃, C₄]) ∧
      Q.map List.length = R ∧ C₁.length = a ∧ C₂.length = b ∧ C₃.length = c ∧
      C₄.length = d := by
  obtain ⟨Q, T, hD, hQ, hT⟩ := Dec.split h
  rcases T with _ | ⟨C₁, _ | ⟨C₂, _ | ⟨C₃, _ | ⟨C₄, _ | ⟨C₅, T⟩⟩⟩⟩⟩ <;> simp at hT
  exact ⟨Q, C₁, C₂, C₃, C₄, hD, hQ, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩

theorem Dec.of {Q T : List (List V)} {R S : List ℕ} (h : IsDecomp (completeEdges V) (Q ++ T))
    (hQ : Q.map List.length = R) (hT : T.map List.length = S) : Dec V (R ++ S) :=
  ⟨Q ++ T, h, by rw [List.map_append, hQ, hT]⟩

/-- Two cycles of lengths summing to more than `n + 1` share at least two vertices. -/
theorem inter_ge {C₁ C₂ : List V} (h1 : C₁.Nodup) (h2 : C₂.Nodup) :
    C₁.length + C₂.length ≤ Fintype.card V + (C₁.toFinset ∩ C₂.toFinset).card := by
  have h := Finset.card_union_add_card_inter C₁.toFinset C₂.toFinset
  have hu := Finset.card_le_univ (C₁.toFinset ∪ C₂.toFinset)
  rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2] at h
  omega

/-- Cases (1a), (5) and (6, two shared vertices): Asym Lemma 2.2 (Long Lemma 1.2). -/
theorem viaLong {R : List ℕ} {a b a' b' : ℕ} (h : Dec V (R ++ [a, b]))
    (hn : Fintype.card V + 2 ≤ a + b) (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b)
    (hs : a' + b' = a + b) : Dec V (R ++ [a', b']) := by
  obtain ⟨Q, C₁, C₂, hD, hQ, rfl, rfl⟩ := Dec.split2 h
  have hc1 := (hD.isCycle C₁ (by simp)).1
  have hc2 := (hD.isCycle C₂ (by simp)).1
  have := inter_ge hc1 hc2
  obtain ⟨Q', D₁, D₂, hD', hQ', hd1, hd2⟩ :=
    long_lemma_1_2 Q C₁ C₂ a' b' hD (by omega) h1 h2 h3 hs
  exact Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2])

/-- Case (6): a 4-cycle and a `(y+1)`-cycle, `y + 4 ≥ n`. Two shared vertices: Lemma 2.2;
exactly one: the leave is a `(4, y+1)`-chain, Lemma 2.14 with `k = 1`. -/
theorem via6 {R : List ℕ} {y : ℕ} (h : Dec V (R ++ [5 - 1, y + 1])) (hy : 5 ≤ y)
    (hn : Fintype.card V ≤ y + 4) : Dec V (R ++ [5, y]) := by
  obtain ⟨Q, X, Y, hD, hQ, hX, hY⟩ := Dec.split2 h
  have hXc := hD.isCycle X (by simp)
  have hYc := hD.isCycle Y (by simp)
  have hge := inter_ge hXc.1 hYc.1
  by_cases h2 : 2 ≤ (X.toFinset ∩ Y.toFinset).card
  · obtain ⟨Q', D₁, D₂, hD', hQ', hd1, hd2⟩ :=
      long_lemma_1_2 Q X Y 5 y hD h2 (by omega) (by omega) (by omega) (by omega)
    exact Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2])
  · have h1 : (X.toFinset ∩ Y.toFinset).card = 1 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
    have hwXY : w ∈ X.toFinset ∩ Y.toFinset := by rw [hw]; exact Finset.mem_singleton_self w
    have hwX : w ∈ X := List.mem_toFinset.1 (Finset.mem_inter.1 hwXY).1
    have hwY : w ∈ Y := List.mem_toFinset.1 (Finset.mem_inter.1 hwXY).2
    have honly : ∀ v, v ∈ X → v ∈ Y → v = w := fun v hvX hvY => by
      have hv : v ∈ X.toFinset ∩ Y.toFinset :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 hvX, List.mem_toFinset.2 hvY⟩
      rw [hw] at hv
      exact Finset.mem_singleton.1 hv
    obtain ⟨hP, hcyc, hnd, hL⟩ := A31.split_decomp hD
    have hdeg : ∀ v, deg (leave (completeEdges V) Q) v =
        2 * ((if v ∈ Y then 1 else 0) + (if v ∈ X then 1 else 0)) := fun v => by
      rw [hL, deg_cycs hcyc hnd, countP_mem_cons, countP_mem_cons, List.countP_nil]
      omega
    have hcard : (leave (completeEdges V) Q).card = 5 + y := by
      rw [hL, card_cycs hnd]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hX, hY]
      omega
    have hw4 : deg (leave (completeEdges V) Q) w = 4 := by
      have := hdeg w
      rw [if_pos hwX, if_pos hwY] at this
      omega
    have h02 : ∀ v, v ≠ w → deg (leave (completeEdges V) Q) v = 0 ∨
        deg (leave (completeEdges V) Q) v = 2 := fun v hv => by
      have := hdeg v
      by_cases hvX : v ∈ X
      · have hvY : v ∉ Y := fun hvY => hv (honly v hvX hvY)
        rw [if_pos hvX, if_neg hvY] at this
        omega
      · rw [if_neg hvX] at this
        by_cases hvY : v ∈ Y
        · rw [if_pos hvY] at this; omega
        · rw [if_neg hvY] at this; omega
    have hk : NComp (leave (completeEdges V) Q) 1 := by
      have hc : cycs [X, Y] = cyc X ∪ cyc Y := by
        simp only [cycs_cons, cycs_nil, Finset.union_empty]
      rw [hL, hc]
      exact EF.ncomp_one (oneComp_union (oneComp_cyc hXc) (oneComp_cyc hYc)
        (exists_edge_of_mem hXc hwX) (exists_edge_of_mem hYc hwY))
    have hodd : 1 = 1 → ∀ as, IsChain (leave (completeEdges V) Q) as → ChainOdd as →
        5 % 2 = 1 ∧ y % 2 = 1 := by
      intro _ as hch hco
      obtain ⟨a, b, rfl⟩ := A3234.chain_two h02 hch
      have hc : (leave (completeEdges V) Q).card = a + b := by rw [hch.card]; simp
      have ha : a % 2 = 1 := hco.1 a rfl
      have hb : b % 2 = 1 := hco.2 b (by simp)
      omega
    obtain ⟨Q', D₁, D₂, hD', hQ', hd1, hd2⟩ := OD4.asym_2_14 (k := 1) (m₁ := 5) (m₂ := y) hP
      (by norm_num) (by omega) (by norm_num) (by omega) hcard hw4 h02 hk hodd
    exact Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2])

/-- Case (1b): Asym Lemma 3.1 with `m = 3`, `m' = x - 3`, `h = y`. -/
theorem via31 {R : List ℕ} {x y : ℕ} (h : Dec V (R ++ [y, 3, x - 3])) (hx : 6 ≤ x)
    (hxy : x ≤ y) (hn : x + y ≤ Fintype.card V + 1) : Dec V (R ++ [x, y]) := by
  obtain ⟨Q, C, D, D', hD, hQ, hC, hD1, hD2⟩ := Dec.split3 h
  obtain ⟨Q', D₁, D₂, hD', hQ', hd1, hd2⟩ :=
    A31.asym_3_1 hD hC hD1 hD2 (by omega) (by omega)
  have hd2' : D₂.length = x := by omega
  have h' : Dec V (R ++ [y, x]) := Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2'])
  exact h'.perm (List.Perm.append_left R (List.Perm.swap x y []))

/-- Case (4): Asym Lemma 3.2. -/
theorem via32 {R : List ℕ} (h : Dec V (R ++ [3, 3, 3]))
    (hnu : Fintype.card V ≤ 3 * R.count 3 + 8) (hn : 8 ≤ Fintype.card V) :
    Dec V (R ++ [4, 5]) := by
  obtain ⟨Q, A, B, C, hD, hQ, hA, hB, hC⟩ := Dec.split3 h
  obtain ⟨Q', D₁, D₂, hD', hQ', hd1, hd2⟩ :=
    A3234.asym_3_2 hD hA hB hC (by rw [hQ]; exact hnu) hn
  exact Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2])

/-- Case (3): Asym Lemma 3.3. -/
theorem via33 {R : List ℕ} (h : Dec V (R ++ [3, 3, 4]))
    (hnu : Fintype.card V ≤ 3 * R.count 3 + 9) (hn : 9 ≤ Fintype.card V) :
    Dec V (R ++ [5, 5]) := by
  obtain ⟨Q, A, B, C, hD, hQ, hA, hB, hC⟩ := Dec.split3 h
  obtain ⟨Q', D₁, D₂, hD', hQ', hd1, hd2⟩ :=
    A3234.asym_3_3 hD hA hB hC (by rw [hQ]; exact hnu) hn
  exact Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2])

/-- Case (2): Asym Lemma 3.4. -/
theorem via34 {R : List ℕ} (h : Dec V (R ++ [3, 4, 4, 4]))
    (hnu : Fintype.card V ≤ 2 * R.count 4 + 5) (hn : 9 ≤ Fintype.card V) :
    Dec V (R ++ [5, 5, 5]) := by
  obtain ⟨Q, A, B, C, D, hD, hQ, hA, hB, hC, hDl⟩ := Dec.split4 h
  obtain ⟨Q', D₁, D₂, D₃, hD', hQ', hd1, hd2, hd3⟩ :=
    A3234.asym_3_4 hD hA hB hC hDl (by rw [hQ]; exact hnu) hn
  exact Dec.of hD' (hQ'.trans hQ) (by simp [hd1, hd2, hd3])

/-- One step of the induction: replace the sublist `S` of `M` by `S'`. -/
theorem step {n : ℕ} {M R S S' : List ℕ} (hM : IsAdmissible n M) (hp : M.Perm (R ++ S))
    (hb : ∀ m ∈ S', 3 ≤ m ∧ m ≤ n) (hs : S'.sum = S.sum) (hmu : mu n M < mu n (R ++ S'))
    (IH : ∀ M', IsAdmissible n M' → mu n M < mu n M' → Dec V M')
    (hconv : Dec V (R ++ S') → Dec V (R ++ S)) : Dec V M :=
  (hconv (IH _ (adm_repl hM hp hb hs) hmu)).perm hp.symm

/-- **Asym Theorem 4.1** (cycle-decomposition form, `|V| = n ≥ 10`): if `K_V` has a
decomposition into cycles of lengths `M'` for every `n`-ancestor list `M'`, then it has one for
every `n`-admissible list `M`. -/
theorem asym_4_1 {n : ℕ} (hV : Fintype.card V = n) (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → Dec V M) : ∀ M, IsAdmissible n M → Dec V M := by
  suffices H : ∀ d M, IsAdmissible n M → top n - mu n M = d → Dec V M from
    fun M hM => H _ M hM rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih => ?_
  intro M hM hd
  have IH : ∀ M', IsAdmissible n M' → mu n M < mu n M' → Dec V M' := fun M' hM' hlt =>
    ih _ (by have := mu_le hM'; have := mu_le hM; omega) M' hM' rfl
  by_cases hA : IsAncestor n M
  · exact hanc M hA
  -- Cases (1a), (5): Lemma 2.2 on an `(x-1)`- and a `(y+1)`-cycle.
  have long2 : ∀ R x y, M.Perm (R ++ [x, y]) → 4 ≤ x → x ≤ y → y + 1 ≤ n → n + 2 ≤ x + y →
      Dec V M := fun R x y hp h4 hxy hy hxy2 =>
    step hM hp (S' := [x - 1, y + 1]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_two hp (by omega) hxy) IH
      (fun h => viaLong h (by omega) (by omega) (by omega) (by omega) (by omega))
  -- Case (1).
  have case1 : ∀ R x y, M.Perm (R ++ [x, y]) → 6 ≤ x → x ≤ y → y + 1 ≤ n → Dec V M := by
    intro R x y hp h6 hxy hy
    by_cases h2 : n + 2 ≤ x + y
    · exact long2 R x y hp (by omega) hxy hy h2
    · exact step hM hp (S' := [y, 3, x - 3]) (fun m hm => by simp at hm; omega)
        (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
        (fun h => via31 h h6 hxy (by omega))
  by_cases c1 : nuMid n M ≤ 1
  swap
  · unfold nuMid at c1
    obtain ⟨x, y, R, hp, hx, hy⟩ := two_of_countP (by omega : 2 ≤ M.countP
      (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)))
    simp only [decide_eq_true_eq] at hx hy
    rcases le_total x y with hxy | hxy
    · exact case1 R x y hp hx.1 hxy hy.2
    · exact case1 R y x (hp.trans (List.Perm.append_left R (List.Perm.swap y x [])))
        hy.1 hxy hx.2
  by_cases c2 : 3 ≤ M.count 5 → 2 * M.count 4 + 6 ≤ n
  swap
  · obtain ⟨h5, h4⟩ := not_imp.1 c2
    obtain ⟨R, hp⟩ := perm_rep h5
    have hr : List.replicate 3 5 = [5, 5, 5] := rfl
    rw [hr] at hp
    have hc : M.count 4 = R.count 4 := by
      rw [hp.count_eq, List.count_append]; simp
    exact step hM hp (S' := [3, 4, 4, 4]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
      (fun h => via34 h (by omega) (by omega))
  by_cases c3 : 2 ≤ M.count 5 → 3 * M.count 3 + 10 ≤ n
  swap
  · obtain ⟨h5, h3⟩ := not_imp.1 c3
    obtain ⟨R, hp⟩ := perm_rep h5
    have hr : List.replicate 2 5 = [5, 5] := rfl
    rw [hr] at hp
    have hc : M.count 3 = R.count 3 := by
      rw [hp.count_eq, List.count_append]; simp
    exact step hM hp (S' := [3, 3, 4]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
      (fun h => via33 h (by omega) (by omega))
  by_cases c4 : 1 ≤ M.count 4 → 1 ≤ M.count 5 → 3 * M.count 3 + 9 ≤ n
  swap
  · obtain ⟨h4, c4'⟩ := not_imp.1 c4
    obtain ⟨h5, h3⟩ := not_imp.1 c4'
    obtain ⟨R1, hp1⟩ := perm_one h5
    have h4' : 1 ≤ R1.count 4 := by rw [← count_of_perm1 hp1 (by norm_num)]; exact h4
    obtain ⟨R, hp2⟩ := perm_one h4'
    have hp : M.Perm (R ++ [4, 5]) :=
      (hp1.trans (hp2.append_right [5])).trans (List.Perm.of_eq (by simp))
    have hc : M.count 3 = R.count 3 := by
      rw [hp.count_eq, List.count_append]; simp
    exact step hM hp (S' := [3, 3, 3]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
      (fun h => via32 h (by omega) (by omega))
  by_cases c5 : 1 ≤ M.count (n - 2) + M.count (n - 1) → M.count 4 = 0 ∧ M.count 5 = 0
  swap
  · obtain ⟨hy, hx⟩ := not_imp.1 c5
    obtain ⟨y, hyM, hyv⟩ : ∃ y, 1 ≤ M.count y ∧ (y = n - 2 ∨ y = n - 1) := by
      by_cases h : 1 ≤ M.count (n - 2)
      · exact ⟨n - 2, h, Or.inl rfl⟩
      · exact ⟨n - 1, by omega, Or.inr rfl⟩
    obtain ⟨R1, hp1⟩ := perm_one hyM
    have e4 := count_of_perm1 hp1 (a := 4) (by omega)
    have e5 := count_of_perm1 hp1 (a := 5) (by omega)
    obtain ⟨x, hxR, hxv⟩ : ∃ x, 1 ≤ R1.count x ∧ (x = 4 ∨ x = 5) := by
      by_cases h : 1 ≤ R1.count 4
      · exact ⟨4, h, Or.inl rfl⟩
      · exact ⟨5, by omega, Or.inr rfl⟩
    obtain ⟨R, hp2⟩ := perm_one hxR
    have hp : M.Perm (R ++ [x, y]) :=
      (hp1.trans (hp2.append_right [y])).trans (List.Perm.of_eq (by simp))
    exact long2 R x y hp (by omega) (by omega) (by omega) (by omega)
  by_cases c6 : 1 ≤ M.count (n - 4) + M.count (n - 3) → M.count 5 = 0
  swap
  · obtain ⟨hy, h5⟩ := not_imp.1 c6
    obtain ⟨y, hyM, hyv⟩ : ∃ y, 1 ≤ M.count y ∧ (y = n - 4 ∨ y = n - 3) := by
      by_cases h : 1 ≤ M.count (n - 4)
      · exact ⟨n - 4, h, Or.inl rfl⟩
      · exact ⟨n - 3, by omega, Or.inr rfl⟩
    obtain ⟨R1, hp1⟩ := perm_one hyM
    have e5 := count_of_perm1 hp1 (a := 5) (by omega)
    obtain ⟨R, hp2⟩ := perm_one (a := 5) (M := R1) (by omega)
    have hp : M.Perm (R ++ [5, y]) :=
      (hp1.trans (hp2.append_right [y])).trans (List.Perm.of_eq (by simp))
    exact step hM hp (S' := [5 - 1, y + 1]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_two hp (by norm_num) (by omega))
      IH (fun h => via6 h (by omega) (by omega))
  exact (hA (by unfold IsAncestor nu; exact ⟨hM, c1, c2, c3, c4, c5, c6⟩)).elim

/-- For `|V|` odd, `Dec` is V's `(M)`-decomposition. -/
theorem dec_iff_mdecomp (ho : Odd (Fintype.card V)) (M : List ℕ) : Dec V M ↔ MDecomp V M :=
  ⟨fun ⟨_, hD, hM⟩ => MDecomp.of_odd ho hD hM, fun h => h.odd ho⟩

/-- **Asym Theorem 4.1** in V's vocabulary, `n` odd, `n ≥ 11`: if `K_V` (`|V| = n`) has an
`(M')`-decomposition for every `n`-ancestor list `M'`, it has an `(M)`-decomposition for every
`n`-admissible list `M`. -/
theorem asym_4_1_mdecomp {n : ℕ} (hV : Fintype.card V = n) (ho : Odd n) (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → MDecomp V M) : ∀ M, IsAdmissible n M → MDecomp V M := by
  have ho' : Odd (Fintype.card V) := by rw [hV]; exact ho
  intro M hM
  exact (dec_iff_mdecomp ho' M).1 (asym_4_1 hV hn
    (fun M' hM' => (dec_iff_mdecomp ho' M').2 (hanc M' hM')) M hM)

end Dec

/-- V's use of Asym Theorem 4.1 (`n` odd, `n ≥ 11`): `(M)`-decompositions of `K_n` for all
`n`-ancestor lists give Theorem 1 for `K_n`. -/
theorem thm1_of_ancestors {n : ℕ} (ho : Odd n) (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → MDecomp (Fin n) M) : Thm1 n :=
  fun M hM => asym_4_1_mdecomp (Fintype.card_fin n) ho hn hanc M hM

end T41

end Alspach
