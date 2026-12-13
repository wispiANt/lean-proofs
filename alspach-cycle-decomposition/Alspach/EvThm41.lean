module

public import Alspach.EvR34
public import Alspach.EvenL34
public import Alspach.AsymThm41

@[expose] public section

/-!
# Asym Theorem 4.1, `n` even (`K_n` minus a 1-factor)

Bryant-Horsley 2010 ("Asym"), Theorem 4.1 (p. 1269-1270) for even `n`, as V (arXiv:1204.3709)
uses it: if `K_n` has an `(M')*`-decomposition (cycles of lengths `M'` and a 1-factor) for every
`n`-ancestor list `M'` (`IsAncestor`, Lists.lean), then it has one for every `n`-admissible `M`.

* `asym_4_1_even`: the form `EDec V M` (a 1-factor `F` and a decomposition of `K_V - F` into
  cycles of lengths `M`), any vertex type with `|V| = n ≥ 10`.
* `asym_4_1_mdecomp_even`: V's vocabulary (`MDecomp`, IndHyp.lean), `n` even.
* `thm1_of_ancestors_even`: `Thm1 n` from the ancestor lists, `n` even, `n ≥ 10`;
  `thm1_of_ancestors_all`: both parities, `n ≥ 10`.

Route. The encoding route (run the odd 3.1-3.4 on `K_{V+∞}` with the 1-factor as triangles at
`∞`, then decode) does not work for whole lemmas: the odd 3.1-3.4 return no equivalence off the
leave, and their 2.15 steps pick an arbitrary isolated leave vertex, which may be `∞`. So the odd
3.1-3.4 are ported to even packings (EvR31, EvR3233, EvR34) on even primitives that use the
encoding one step at a time (EvR41Base: 2.15 and the switch via `enc`/`decode`; 2.11 and 2.14
from EvenAsym). Long 1.2 is EvenL34's `even_long_lemma_1_2`. The proof below is AsymThm41's
with `Dec` replaced by `EDec`; the list and measure lemmas (`T41.mu`, ...) are reused.
-/

namespace Alspach

namespace T41

section EDec

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A decomposition of `K_V` minus a 1-factor into cycles of lengths `M` (in this order). For
`|V|` even this is V's `(M)`-decomposition (`edec_iff_mdecomp`). -/
def EDec (V : Type*) [DecidableEq V] [Fintype V] (M : List ℕ) : Prop :=
  ∃ (F : Finset (Sym2 V)) (cs : List (List V)), IsOneFactor F ∧
    IsDecomp (completeEdges V \ F) cs ∧ cs.map List.length = M

theorem EDec.perm {M M' : List ℕ} (h : EDec V M) (hp : M.Perm M') : EDec V M' := by
  obtain ⟨F, cs, hF, hD, rfl⟩ := h
  obtain ⟨cs', hcs, hm⟩ := A3234.exists_perm_map List.length M' cs hp
  exact ⟨F, cs', hF, A3234.isDecomp_perm hD hcs.symm, hm⟩

theorem EDec.split {R S : List ℕ} (h : EDec V (R ++ S)) :
    ∃ (F : Finset (Sym2 V)) (Q T : List (List V)), IsOneFactor F ∧ IsDecomp (completeEdges V \ F) (Q ++ T) ∧ Q.map List.length = R ∧
      T.map List.length = S := by
  obtain ⟨F, cs, hF, hD, hM⟩ := h
  obtain ⟨Q, T, rfl, hQ, hT⟩ := map_split List.length cs R S hM
  exact ⟨F, Q, T, hF, hD, hQ, hT⟩

theorem EDec.split2 {R : List ℕ} {a b : ℕ} (h : EDec V (R ++ [a, b])) :
    ∃ (F : Finset (Sym2 V)) (Q : List (List V)) (C₁ C₂ : List V), IsOneFactor F ∧
      IsDecomp (completeEdges V \ F) (Q ++ [C₁, C₂]) ∧
      Q.map List.length = R ∧ C₁.length = a ∧ C₂.length = b := by
  obtain ⟨F, Q, T, hF, hD, hQ, hT⟩ := EDec.split h
  rcases T with _ | ⟨C₁, _ | ⟨C₂, _ | ⟨C₃, T⟩⟩⟩ <;> simp at hT
  exact ⟨F, Q, C₁, C₂, hF, hD, hQ, hT.1, hT.2⟩

theorem EDec.split3 {R : List ℕ} {a b c : ℕ} (h : EDec V (R ++ [a, b, c])) :
    ∃ (F : Finset (Sym2 V)) (Q : List (List V)) (C₁ C₂ C₃ : List V), IsOneFactor F ∧
      IsDecomp (completeEdges V \ F) (Q ++ [C₁, C₂, C₃]) ∧
      Q.map List.length = R ∧ C₁.length = a ∧ C₂.length = b ∧ C₃.length = c := by
  obtain ⟨F, Q, T, hF, hD, hQ, hT⟩ := EDec.split h
  rcases T with _ | ⟨C₁, _ | ⟨C₂, _ | ⟨C₃, _ | ⟨C₄, T⟩⟩⟩⟩ <;> simp at hT
  exact ⟨F, Q, C₁, C₂, C₃, hF, hD, hQ, hT.1, hT.2.1, hT.2.2⟩

theorem EDec.split4 {R : List ℕ} {a b c d : ℕ} (h : EDec V (R ++ [a, b, c, d])) :
    ∃ (F : Finset (Sym2 V)) (Q : List (List V)) (C₁ C₂ C₃ C₄ : List V), IsOneFactor F ∧
      IsDecomp (completeEdges V \ F) (Q ++ [C₁, C₂, C₃, C₄]) ∧
      Q.map List.length = R ∧ C₁.length = a ∧ C₂.length = b ∧ C₃.length = c ∧
      C₄.length = d := by
  obtain ⟨F, Q, T, hF, hD, hQ, hT⟩ := EDec.split h
  rcases T with _ | ⟨C₁, _ | ⟨C₂, _ | ⟨C₃, _ | ⟨C₄, _ | ⟨C₅, T⟩⟩⟩⟩⟩ <;> simp at hT
  exact ⟨F, Q, C₁, C₂, C₃, C₄, hF, hD, hQ, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩

theorem EDec.ofGoal {R : List ℕ} {Q : List (List V)} {a b : ℕ} (hQ : Q.map List.length = R)
    (h : EvR.GoalE Q a b) : EDec V (R ++ [a, b]) := by
  obtain ⟨F', Q', D₁, D₂, hF', hD, hQ', h1, h2⟩ := h
  exact ⟨F', Q' ++ [D₁, D₂], hF', hD, by simp [hQ', hQ, h1, h2]⟩

theorem EDec.of {F : Finset (Sym2 V)} {Q T : List (List V)} {R S : List ℕ} (hF : IsOneFactor F)
    (h : IsDecomp (completeEdges V \ F) (Q ++ T))
    (hQ : Q.map List.length = R) (hT : T.map List.length = S) : EDec V (R ++ S) :=
  ⟨F, Q ++ T, hF, h, by rw [List.map_append, hQ, hT]⟩

/-- Cases (1a), (5) and (6, two shared vertices): Asym Lemma 2.2 (Long Lemma 1.2). -/
theorem viaLongE {R : List ℕ} {a b a' b' : ℕ} (h : EDec V (R ++ [a, b]))
    (hn : Fintype.card V + 2 ≤ a + b) (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b)
    (hs : a' + b' = a + b) : EDec V (R ++ [a', b']) := by
  obtain ⟨F, Q, C₁, C₂, hF, hD, hQ, rfl, rfl⟩ := EDec.split2 h
  have hc1 := (hD.isCycle C₁ (by simp)).1
  have hc2 := (hD.isCycle C₂ (by simp)).1
  have := inter_ge hc1 hc2
  obtain ⟨F', Q', D₁, D₂, hF', hD', hQ', hd1, hd2⟩ :=
    even_long_lemma_1_2 F Q C₁ C₂ a' b' hF hD (by omega) h1 h2 h3 hs
  exact EDec.of hF' hD' (hQ'.trans hQ) (by simp [hd1, hd2])

/-- Case (6): a 4-cycle and a `(y+1)`-cycle, `y + 4 ≥ n`. Two shared vertices: Lemma 2.2;
exactly one: the leave is a `(4, y+1)`-chain, Lemma 2.14 with `k = 1`. -/
theorem via6E {R : List ℕ} {y : ℕ} (h : EDec V (R ++ [5 - 1, y + 1])) (hy : 5 ≤ y)
    (hn : Fintype.card V ≤ y + 4) : EDec V (R ++ [5, y]) := by
  obtain ⟨F, Q, X, Y, hF, hD, hQ, hX, hY⟩ := EDec.split2 h
  have hXc := hD.isCycle X (by simp)
  have hYc := hD.isCycle Y (by simp)
  have hge := inter_ge hXc.1 hYc.1
  by_cases h2 : 2 ≤ (X.toFinset ∩ Y.toFinset).card
  · obtain ⟨F', Q', D₁, D₂, hF', hD', hQ', hd1, hd2⟩ :=
      even_long_lemma_1_2 F Q X Y 5 y hF hD h2 (by omega) (by omega) (by omega) (by omega)
    exact EDec.of hF' hD' (hQ'.trans hQ) (by simp [hd1, hd2])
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
    obtain ⟨hP, hcyc, hnd, hL⟩ := EvR.even_split_decomp hF hD
    have hdeg : ∀ v, deg (evenLeave F Q) v =
        2 * ((if v ∈ Y then 1 else 0) + (if v ∈ X then 1 else 0)) := fun v => by
      rw [hL, deg_cycs hcyc hnd, countP_mem_cons, countP_mem_cons, List.countP_nil]
      omega
    have hcard : (evenLeave F Q).card = 5 + y := by
      rw [hL, card_cycs hnd]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hX, hY]
      omega
    have hw4 : deg (evenLeave F Q) w = 4 := by
      have := hdeg w
      rw [if_pos hwX, if_pos hwY] at this
      omega
    have h02 : ∀ v, v ≠ w → deg (evenLeave F Q) v = 0 ∨
        deg (evenLeave F Q) v = 2 := fun v hv => by
      have := hdeg v
      by_cases hvX : v ∈ X
      · have hvY : v ∉ Y := fun hvY => hv (honly v hvX hvY)
        rw [if_pos hvX, if_neg hvY] at this
        omega
      · rw [if_neg hvX] at this
        by_cases hvY : v ∈ Y
        · rw [if_pos hvY] at this; omega
        · rw [if_neg hvY] at this; omega
    have hk : NComp (evenLeave F Q) 1 := by
      have hc : cycs [X, Y] = cyc X ∪ cyc Y := by
        simp only [cycs_cons, cycs_nil, Finset.union_empty]
      rw [hL, hc]
      exact EF.ncomp_one (oneComp_union (oneComp_cyc hXc) (oneComp_cyc hYc)
        (exists_edge_of_mem hXc hwX) (exists_edge_of_mem hYc hwY))
    have hodd : 1 = 1 → ∀ as, IsChain (evenLeave F Q) as → ChainOdd as →
        5 % 2 = 1 ∧ y % 2 = 1 := by
      intro _ as hch hco
      obtain ⟨a, b, rfl⟩ := A3234.chain_two h02 hch
      have hc : (evenLeave F Q).card = a + b := by rw [hch.card]; simp
      have ha : a % 2 = 1 := hco.1 a rfl
      have hb : b % 2 = 1 := hco.2 b (by simp)
      omega
    exact EDec.ofGoal hQ (EvR.even_2_14 (k := 1) (m₁ := 5) (m₂ := y) hP
      (by norm_num) (by omega) (by norm_num) (by omega) hcard hw4 h02 hk hodd)

/-- Case (1b): Asym Lemma 3.1 with `m = 3`, `m' = x - 3`, `h = y`. -/
theorem via31E {R : List ℕ} {x y : ℕ} (h : EDec V (R ++ [y, 3, x - 3])) (hx : 6 ≤ x)
    (hxy : x ≤ y) (hn : x + y ≤ Fintype.card V + 1) : EDec V (R ++ [x, y]) := by
  obtain ⟨F, Q, C, D, D', hF, hD, hQ, hC, hD1, hD2⟩ := EDec.split3 h
  have h0 := EDec.ofGoal hQ (EvR.asym_3_1E hF hD hC hD1 hD2 (by omega) (by omega))
  have hx3 : 3 + (x - 3) = x := by omega
  rw [hx3] at h0
  have h' : EDec V (R ++ [y, x]) := h0
  exact h'.perm (List.Perm.append_left R (List.Perm.swap x y []))

/-- Case (4): Asym Lemma 3.2. -/
theorem via32E {R : List ℕ} (h : EDec V (R ++ [3, 3, 3]))
    (hnu : Fintype.card V ≤ 3 * R.count 3 + 8) (hn : 8 ≤ Fintype.card V) :
    EDec V (R ++ [4, 5]) := by
  obtain ⟨F, Q, A, B, C, hF, hD, hQ, hA, hB, hC⟩ := EDec.split3 h
  exact EDec.ofGoal hQ (EvR.asym_3_2E hF hD hA hB hC (by rw [hQ]; exact hnu) hn)

/-- Case (3): Asym Lemma 3.3. -/
theorem via33E {R : List ℕ} (h : EDec V (R ++ [3, 3, 4]))
    (hnu : Fintype.card V ≤ 3 * R.count 3 + 9) (hn : 9 ≤ Fintype.card V) :
    EDec V (R ++ [5, 5]) := by
  obtain ⟨F, Q, A, B, C, hF, hD, hQ, hA, hB, hC⟩ := EDec.split3 h
  exact EDec.ofGoal hQ (EvR.asym_3_3E hF hD hA hB hC (by rw [hQ]; exact hnu) hn)

/-- Case (2): Asym Lemma 3.4. -/
theorem via34E {R : List ℕ} (h : EDec V (R ++ [3, 4, 4, 4]))
    (hnu : Fintype.card V ≤ 2 * R.count 4 + 5) (hn : 9 ≤ Fintype.card V) :
    EDec V (R ++ [5, 5, 5]) := by
  obtain ⟨F, Q, A, B, C, D, hF, hD, hQ, hA, hB, hC, hDl⟩ := EDec.split4 h
  obtain ⟨F', Q', D₁, D₂, D₃, hF', hD', hQ', hd1, hd2, hd3⟩ :=
    EvR.asym_3_4E hF hD hA hB hC hDl (by rw [hQ]; exact hnu) hn
  exact EDec.of hF' hD' (hQ'.trans hQ) (by simp [hd1, hd2, hd3])

/-- One step of the induction: replace the sublist `S` of `M` by `S'`. -/
theorem stepE {n : ℕ} {M R S S' : List ℕ} (hM : IsAdmissible n M) (hp : M.Perm (R ++ S))
    (hb : ∀ m ∈ S', 3 ≤ m ∧ m ≤ n) (hs : S'.sum = S.sum) (hmu : mu n M < mu n (R ++ S'))
    (IH : ∀ M', IsAdmissible n M' → mu n M < mu n M' → EDec V M')
    (hconv : EDec V (R ++ S') → EDec V (R ++ S)) : EDec V M :=
  (hconv (IH _ (adm_repl hM hp hb hs) hmu)).perm hp.symm

/-- **Asym Theorem 4.1, `n` even** (`|V| = n ≥ 10`): if `K_V` minus a 1-factor has a
decomposition into cycles of lengths `M'` for every `n`-ancestor list `M'`, then it has one for
every `n`-admissible list `M`. -/
theorem asym_4_1_even {n : ℕ} (hV : Fintype.card V = n) (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → EDec V M) : ∀ M, IsAdmissible n M → EDec V M := by
  suffices H : ∀ d M, IsAdmissible n M → top n - mu n M = d → EDec V M from
    fun M hM => H _ M hM rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih => ?_
  intro M hM hd
  have IH : ∀ M', IsAdmissible n M' → mu n M < mu n M' → EDec V M' := fun M' hM' hlt =>
    ih _ (by have := mu_le hM'; have := mu_le hM; omega) M' hM' rfl
  by_cases hA : IsAncestor n M
  · exact hanc M hA
  -- Cases (1a), (5): Lemma 2.2 on an `(x-1)`- and a `(y+1)`-cycle.
  have long2 : ∀ R x y, M.Perm (R ++ [x, y]) → 4 ≤ x → x ≤ y → y + 1 ≤ n → n + 2 ≤ x + y →
      EDec V M := fun R x y hp h4 hxy hy hxy2 =>
    stepE hM hp (S' := [x - 1, y + 1]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_two hp (by omega) hxy) IH
      (fun h => viaLongE h (by omega) (by omega) (by omega) (by omega) (by omega))
  -- Case (1).
  have case1 : ∀ R x y, M.Perm (R ++ [x, y]) → 6 ≤ x → x ≤ y → y + 1 ≤ n → EDec V M := by
    intro R x y hp h6 hxy hy
    by_cases h2 : n + 2 ≤ x + y
    · exact long2 R x y hp (by omega) hxy hy h2
    · exact stepE hM hp (S' := [y, 3, x - 3]) (fun m hm => by simp at hm; omega)
        (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
        (fun h => via31E h h6 hxy (by omega))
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
    exact stepE hM hp (S' := [3, 4, 4, 4]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
      (fun h => via34E h (by omega) (by omega))
  by_cases c3 : 2 ≤ M.count 5 → 3 * M.count 3 + 10 ≤ n
  swap
  · obtain ⟨h5, h3⟩ := not_imp.1 c3
    obtain ⟨R, hp⟩ := perm_rep h5
    have hr : List.replicate 2 5 = [5, 5] := rfl
    rw [hr] at hp
    have hc : M.count 3 = R.count 3 := by
      rw [hp.count_eq, List.count_append]; simp
    exact stepE hM hp (S' := [3, 3, 4]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
      (fun h => via33E h (by omega) (by omega))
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
    exact stepE hM hp (S' := [3, 3, 3]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_len hM hp (by simp)) IH
      (fun h => via32E h (by omega) (by omega))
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
    exact stepE hM hp (S' := [5 - 1, y + 1]) (fun m hm => by simp at hm; omega)
      (by simp only [List.sum_cons, List.sum_nil] <;> omega) (mu_lt_two hp (by norm_num) (by omega))
      IH (fun h => via6E h (by omega) (by omega))
  exact (hA (by unfold IsAncestor nu; exact ⟨hM, c1, c2, c3, c4, c5, c6⟩)).elim

/-- For `|V|` even, `EDec` is V's `(M)`-decomposition. -/
theorem edec_iff_mdecomp (he : Even (Fintype.card V)) (M : List ℕ) : EDec V M ↔ MDecomp V M :=
  ⟨fun ⟨_, _, hF, hD, hM⟩ => MDecomp.of_even he hF hD hM, fun h => h.even he⟩

/-- **Asym Theorem 4.1** in V's vocabulary, `n` even, `n ≥ 10`: if `K_V` (`|V| = n`) has an
`(M')`-decomposition for every `n`-ancestor list `M'`, it has an `(M)`-decomposition for every
`n`-admissible list `M`. -/
theorem asym_4_1_mdecomp_even {n : ℕ} (hV : Fintype.card V = n) (he : Even n) (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → MDecomp V M) : ∀ M, IsAdmissible n M → MDecomp V M := by
  have he' : Even (Fintype.card V) := by rw [hV]; exact he
  intro M hM
  exact (edec_iff_mdecomp he' M).1 (asym_4_1_even hV hn
    (fun M' hM' => (edec_iff_mdecomp he' M').2 (hanc M' hM')) M hM)

end EDec

/-- V's use of Asym Theorem 4.1, `n` even, `n ≥ 10`: `(M)`-decompositions of `K_n` for all
`n`-ancestor lists give Theorem 1 for `K_n`. -/
theorem thm1_of_ancestors_even {n : ℕ} (he : Even n) (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → MDecomp (Fin n) M) : Thm1 n :=
  fun M hM => asym_4_1_mdecomp_even (Fintype.card_fin n) he hn hanc M hM

/-- Both parities, `n ≥ 10`: ancestor lists give Theorem 1 for `K_n` (`thm1_of_ancestors` for
odd `n`, `thm1_of_ancestors_even` for even `n`). -/
theorem thm1_of_ancestors_all {n : ℕ} (hn : 10 ≤ n)
    (hanc : ∀ M, IsAncestor n M → MDecomp (Fin n) M) : Thm1 n := by
  rcases Nat.even_or_odd n with he | ho
  · exact thm1_of_ancestors_even he hn hanc
  · exact thm1_of_ancestors ho hn hanc

end T41

end Alspach
