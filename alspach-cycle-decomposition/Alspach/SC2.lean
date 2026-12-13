module

public import Alspach.Sof3L51
public import Alspach.Sof4L57
public import Alspach.SCDec
public import Alspach.Multiplier

@[expose] public section

/-!
# SC2: V Lemma 15 (`specialcase2`, arXiv:1204.3709 pp. 7-8), `n = 25, 26, 31`

V Lemma 15 covers the exceptions of Lemma 11 (`h = 2`, `S = {1,…,7}`, `(n, t) ∈ {(25,1), (26,1),
(31,2)}`): `∑ M_s = 7n` and `M̄_s = (3^{tn}, n²)`. V splits `M_s` into `M¹_s` (sum `3n`) and `M²_s`
(sum `4n`) and decomposes `K_n` (minus a 1-factor for `n = 26`) into a copy of `⟨{1,2,3}⟩_n`, a copy
of `⟨{1,2,3,4}⟩_n`, `tn` triangles and two Hamilton cycles:

* `n = 25`: `⟨{2,4,6}⟩ = 2·⟨{1,2,3}⟩`, `⟨{1,7,8,9}⟩ = 8·⟨{1,2,3,4}⟩`, triple `{3,10,12}` (mod 25),
  Hamilton pair `{5,11}`;
* `n = 26`: `⟨{1,2,3}⟩`, `⟨{5,6,10,11}⟩ = 5·⟨{1,2,3,4}⟩`, triple `{4,8,12}`, pair `{7,9}`, and the
  1-factor `⟨{13}⟩`;
* `n = 31`: `⟨{1,2,3}⟩`, `⟨{4,8,12,15}⟩ = 4·⟨{1,2,3,4}⟩`, triples `{5,6,11}` and `{7,10,14}`
  (mod 31), pair `{9,13}`.

The pieces are V Lemma 7 for `{1,2,3}` and `{1,2,3,4}` (`Sof3.lemma51`, `Sof4.lemma57`), the
multiplier (`IsDecomp.mul`, `circulant_congr`), and KS34Core's `tri_sum`, `tri_wrap`, `plain_pair`
(Theorem 87), `dec_half`, glued with `Plain.union` / `Dec.union_plain`.

The counts 25, 26, 62 in V's hypotheses refer to the complement of `M_s`. When `M_s` itself
has at least `n` triangles and only lengths 3, 4 and 5, `split` takes `M¹_s = 3^n`. For the
general case the three `dec…_of_parts` lemmas accept any split admitting the two circulant
decompositions. The resulting lengths are `M_s ++ 3^{tn} ++ (n, n)`.
-/

namespace Alspach
namespace SC2

open Finset KS34
open Alspach.JFW.Sof3 (Small)

/-- V Lemma 15's split, with `M¹_s = 3^n`: `⟨{1,2,3}⟩_n` and `⟨{1,2,3,4}⟩_n` take `M_s`. -/
theorem split {n : ℕ} [NeZero n] (hn : 9 ≤ n) {Ms : List ℕ} (hM : Small Ms)
    (hsum : Ms.sum = 7 * n) (h3 : n ≤ Ms.count 3) :
    ∃ M₁ M₂ : List ℕ, Plain n {1, 2, 3} M₁ ∧ Plain n {1, 2, 3, 4} M₂ ∧ Ms.Perm (M₁ ++ M₂) := by
  obtain ⟨M₂, hp⟩ := (List.replicate_sublist_iff.2 h3).exists_perm_append
  have hs2 : M₂.sum = 4 * n := by
    have := hp.sum_eq
    rw [List.sum_append, List.sum_replicate_nat] at this
    omega
  have hM₂ : Small M₂ := fun m hm => hM m (hp.symm.subset (List.mem_append_right _ hm))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨List.replicate (m + 1) 3, M₂, ?_, ?_, hp⟩
  · have := JFW.Sof3.lemma51 (n := m + 1) (by omega) (k := 3) le_rfl (by omega)
      (M := List.replicate m 3) (fun x hx => Or.inl (List.eq_of_mem_replicate hx))
      (by rw [List.sum_replicate_nat]; ring)
    rwa [← List.replicate_succ] at this
  · match M₂, hM₂, hs2 with
    | [], _, hs2 => rw [List.sum_nil] at hs2; omega
    | k :: M, hM₂, hs2 =>
      have hk := hM₂ k List.mem_cons_self
      exact JFW.Sof4.lemma57 (n := m + 1) hn (by omega) (by omega)
        (fun x hx => hM₂ x (List.mem_cons_of_mem _ hx)) (by rw [List.sum_cons] at hs2; omega)

/-- A unit multiplier `a` carries `Plain n S L` to `Plain n T L` when `⟨aS⟩_n = ⟨T⟩_n`. -/
theorem plain_mul {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) {S T : Finset ℕ} {L : List ℕ}
    (h : Plain n S L) (hT : circulant n (mulDiffs (a : ZMod n) S) = circulant n T) :
    Plain n T L := by
  obtain ⟨cs, hd, hl⟩ := h
  exact ⟨cs.map (List.map (fun x : ZMod n => (a : ZMod n) * x)), by rw [← hT]; exact hd.mul a,
    by rw [map_length_map]; exact hl⟩

/-- The two lists assigned to the circulants in the proof of Lemma 15.
The difference-set construction below uses only this split. -/
def Parts (n : ℕ) [NeZero n] (Ms : List ℕ) : Prop :=
  ∃ M₁ M₂ : List ℕ, Plain n {1, 2, 3} M₁ ∧ Plain n {1, 2, 3, 4} M₂ ∧ Ms.Perm (M₁ ++ M₂)

/-- **V Lemma 15, `n = 25`.** -/
theorem dec25_of_parts {Ms : List ℕ} (h : Parts 25 Ms) :
    Dec 25 (Icc 1 (25 / 2)) (Ms ++ List.replicate 25 3 ++ [25, 25]) := by
  obtain ⟨M₁, M₂, h1, h2, hp⟩ := h
  have hA : Plain 25 {2, 4, 6} M₁ := plain_mul (ZMod.unitOfCoprime 2 (by norm_num)) h1
    (by rw [ZMod.coe_unitOfCoprime]; congr 1)
  have hB : Plain 25 {1, 7, 8, 9} M₂ := plain_mul (ZMod.unitOfCoprime 8 (by norm_num)) h2
    (by rw [ZMod.coe_unitOfCoprime]; exact circulant_congr (by decide +kernel) (by decide +kernel))
  have hC : Plain 25 {3, 10, 12} (List.replicate 25 3) :=
    tri_wrap (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH : Plain 25 {5, 11} [25, 25] :=
    plain_pair (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAB := hA.union hB (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have hABC := hAB.union hC (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have hall := hABC.union hH (by decide) (by unfold Good; decide) (by unfold Good; decide)
  refine ((Dec.of_plain_odd (by norm_num) hall).congr (by decide)).perm ?_
  exact (List.Perm.of_eq (by simp)).trans ((hp.append_right _).append_right _).symm

/-- **V Lemma 15, `n = 26`** (`F = ⟨{13}⟩_26`). -/
theorem dec26_of_parts {Ms : List ℕ} (h : Parts 26 Ms) :
    Dec 26 (Icc 1 (26 / 2)) (Ms ++ List.replicate 26 3 ++ [26, 26]) := by
  obtain ⟨M₁, M₂, h1, h2, hp⟩ := h
  have hB : Plain 26 {5, 6, 10, 11} M₂ := plain_mul (ZMod.unitOfCoprime 5 (by norm_num)) h2
    (by rw [ZMod.coe_unitOfCoprime]; exact circulant_congr (by decide +kernel) (by decide +kernel))
  have hC : Plain 26 {4, 8, 12} (List.replicate 26 3) :=
    tri_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH : Plain 26 {7, 9} [26, 26] :=
    plain_pair (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF : Dec 26 {13} [] := (dec_half (n := 26) (by norm_num)).congr (by decide)
  have hAB := h1.union hB (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have hABC := hAB.union hC (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have hP := hABC.union hH (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have hall := Dec.union_plain hP hF (by decide) (by unfold Good; decide) (by unfold Good; decide)
  refine (hall.congr (by decide)).perm ?_
  exact (List.Perm.of_eq (by simp)).trans ((hp.append_right _).append_right _).symm

/-- **V Lemma 15, `n = 31`.** -/
theorem dec31_of_parts {Ms : List ℕ} (h : Parts 31 Ms) :
    Dec 31 (Icc 1 (31 / 2)) (Ms ++ List.replicate 62 3 ++ [31, 31]) := by
  obtain ⟨M₁, M₂, h1, h2, hp⟩ := h
  have hB : Plain 31 {4, 8, 12, 15} M₂ := plain_mul (ZMod.unitOfCoprime 4 (by norm_num)) h2
    (by rw [ZMod.coe_unitOfCoprime]; exact circulant_congr (by decide +kernel) (by decide +kernel))
  have hC : Plain 31 {5, 6, 11} (List.replicate 31 3) :=
    tri_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC' : Plain 31 {7, 10, 14} (List.replicate 31 3) :=
    tri_wrap (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH : Plain 31 {9, 13} [31, 31] :=
    plain_pair (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := h1.union hB (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have h3' := h12.union hC (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have h4 := h3'.union hC' (by decide) (by unfold Good; decide) (by unfold Good; decide)
  have hall := h4.union hH (by decide) (by unfold Good; decide) (by unfold Good; decide)
  refine ((Dec.of_plain_odd (by norm_num) hall).congr (by decide)).perm ?_
  have h62 : List.replicate 62 3 = List.replicate 31 3 ++ List.replicate 31 3 := by
    rw [List.replicate_append_replicate]
  rw [h62]
  exact (List.Perm.of_eq (by simp)).trans ((hp.append_right _).append_right _).symm

end SC2
end Alspach
