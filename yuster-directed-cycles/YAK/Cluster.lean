module

public import YAK.Statement
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The clique lemma

A loopless digraph on `s` vertices without directed `k`-cycles has at most about `s² / 2` arcs, and
fewer if many vertices are dead (start no path with `k - 3` arcs). The removal argument generalizes
the module `YC4.Internal` of the `k = 4` development. -/

namespace YusterAllK

open Finset
open scoped Classical

/-! ## Paths and cycles as functions on `ℕ` -/

/-- `p 0, …, p L` is a directed path that starts at `u`. -/
def PathFrom {W : Type*} (R : W → W → Prop) (L : ℕ) (u : W) (p : ℕ → W) : Prop :=
  p 0 = u ∧ (∀ i ≤ L, ∀ j ≤ L, p i = p j → i = j) ∧ ∀ i < L, R (p i) (p (i + 1))

/-- A directed path with `L` arcs starts at `u`. -/
def Live {W : Type*} (R : W → W → Prop) (L : ℕ) (u : W) : Prop := ∃ p, PathFrom R L u p

/-- No directed `k`-cycle. -/
def NoCycle {W : Type*} (R : W → W → Prop) (k : ℕ) : Prop :=
  ∀ f : ℕ → W, (∀ i < k, ∀ j < k, f i = f j → i = j) → (∀ i, i + 1 < k → R (f i) (f (i + 1))) →
    ¬ R (f (k - 1)) (f 0)

variable {W : Type*}

lemma Live.mono {R : W → W → Prop} {L L' : ℕ} (h : L' ≤ L) {u : W} (hu : Live R L u) :
    Live R L' u := by
  obtain ⟨p, h0, h1, h2⟩ := hu
  exact ⟨p, h0, fun i hi j hj => h1 i (hi.trans h) j (hj.trans h), fun i hi => h2 i (by omega)⟩

/-- A list gives a path. -/
lemma live_of_list {R : W → W → Prop} {u : W} {l : List W} (hn : (u :: l).Nodup)
    (hc : List.IsChain R (u :: l)) : Live R l.length u := by
  have hlen : (u :: l).length = l.length + 1 := rfl
  refine ⟨fun i => if h : i < (u :: l).length then (u :: l)[i] else u, by simp,
    fun i hi j hj h => ?_, fun i hi => ?_⟩
  · have hi' : i < (u :: l).length := by omega
    have hj' : j < (u :: l).length := by omega
    simp only [hi', hj', dite_true] at h
    exact (hn.getElem_inj_iff).1 h
  · have hi' : i < (u :: l).length := by omega
    have hj' : i + 1 < (u :: l).length := by omega
    simp only [hi', hj', dite_true]
    exact List.isChain_iff_getElem.1 hc i hj'

/-- Inserting a vertex into a path of a semicomplete set. -/
lemma chain_insert {R : W → W → Prop} (v : W) (l : List W) (h : ∀ w ∈ l, R v w ∨ R w v)
    (hc : List.IsChain R l) : ∃ l' : List W, l'.Perm (v :: l) ∧ List.IsChain R l' ∧
      (l'.head? = some v ∨ l'.head? = l.head?) := by
  induction l with
  | nil => exact ⟨[v], List.Perm.refl _, by simp, by simp⟩
  | cons a l ih =>
    by_cases hva : R v a
    · exact ⟨v :: a :: l, List.Perm.refl _, List.isChain_cons_cons.2 ⟨hva, hc⟩, by simp⟩
    · have hav : R a v := (h a List.mem_cons_self).resolve_left hva
      obtain ⟨l', h1, h2, h3⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) hc.tail
      refine ⟨a :: l', (h1.cons a).trans (List.Perm.swap _ _ _), ?_, by simp⟩
      refine List.isChain_cons.2 ⟨fun y hy => ?_, h2⟩
      rcases h3 with h3 | h3
      · rw [h3] at hy
        obtain rfl : v = y := by simpa using hy
        exact hav
      · rw [h3] at hy
        exact (List.isChain_cons.1 hc).1 y hy

/-- A semicomplete set has a Hamiltonian path. -/
lemma exists_chain {R : W → W → Prop} (A : Finset W)
    (h : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → R u w ∨ R w u) :
    ∃ l : List W, l.Nodup ∧ (∀ w, w ∈ l ↔ w ∈ A) ∧ l.length = #A ∧ List.IsChain R l := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert v A hv ih =>
    obtain ⟨l, h1, hmem, h2, h3⟩ := ih fun u hu w hw =>
      h u (mem_insert_of_mem hu) w (mem_insert_of_mem hw)
    obtain ⟨l', p1, p2, _⟩ := chain_insert (R := R) v l (fun w hw => h v (mem_insert_self _ _) w
      (mem_insert_of_mem ((hmem w).1 hw)) fun e => hv (e ▸ (hmem w).1 hw)) h3
    refine ⟨l', p1.nodup_iff.2 (List.nodup_cons.2 ⟨fun h => hv ((hmem v).1 h), h1⟩), fun w => ?_, ?_, p2⟩
    · rw [p1.mem_iff, List.mem_cons, mem_insert, hmem]
    · rw [p1.length_eq, List.length_cons, h2, card_insert_of_notMem hv]

/-! ## Ordered pairs of a symmetric relation -/

/-- Number of ordered pairs in `T` related by `S`. -/
noncomputable def cnt (S : W → W → Prop) (T : Finset W) : ℕ := ∑ u ∈ T, #(T.filter (S u))

lemma cnt_insert {S : W → W → Prop} (hs : ∀ u w, S u w → S w u) (hi : ∀ u, ¬ S u u) {v : W}
    {U : Finset W} (hv : v ∉ U) : cnt S (insert v U) = cnt S U + 2 * #(U.filter (S v)) := by
  have h : ∀ u, #((insert v U).filter (S u)) = #(U.filter (S u)) + if S u v then 1 else 0 := by
    intro u
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem fun hm => hv (mem_filter.1 hm).1]
    · simp
  have h2 : (∑ u ∈ U, if S u v then 1 else 0) = #(U.filter (S v)) := by
    rw [← card_filter]
    exact congrArg card (filter_congr fun u _ => ⟨hs _ _, hs _ _⟩)
  unfold cnt
  rw [sum_insert hv]
  simp_rw [h]
  rw [sum_add_distrib, h2, ite_eq_right (hi v)]
  omega

section
variable [Fintype W] (R : W → W → Prop) (k : ℕ)

/-- Both arcs are present. -/
def Mut (u w : W) : Prop := R u w ∧ R w u

/-- Two different live vertices without an arc between them. -/
def Gap (u w : W) : Prop := u ≠ w ∧ Live R (k - 3) u ∧ Live R (k - 3) w ∧ ¬ R u w ∧ ¬ R w u

/-- Two different dead vertices without an arc between them. -/
def DGap (u w : W) : Prop := u ≠ w ∧ ¬ Live R (k - 3) u ∧ ¬ Live R (k - 3) w ∧ ¬ R u w ∧ ¬ R w u

variable {R k}

omit [Fintype W] in
/-- One removal. -/
lemma one_removal (hk : 4 ≤ k) (hirr : ∀ v, ¬ R v v) (hC : NoCycle R k) (T : Finset W) (v : W)
    (hv : v ∈ T) (hmin : ∀ u ∈ T, #(T.filter (Mut R v)) ≤ #(T.filter (Mut R u))) :
    #(T.filter (Mut R v)) ≤ #(T.filter (Gap R k v)) + (k - 1) := by
  by_cases hd : #(T.filter (Mut R v)) ≤ k - 1
  · omega
  -- a mutual path
  have hpath : ∀ L ≤ k - 2, ∃ p : ℕ → W, p 0 = v ∧ (∀ i ≤ L, p i ∈ T) ∧
      (∀ i ≤ L, ∀ j ≤ L, p i = p j → i = j) ∧ ∀ i < L, Mut R (p i) (p (i + 1)) := by
    intro L
    induction L with
    | zero => exact fun _ => ⟨fun _ => v, rfl, fun _ _ => hv, fun i hi j hj _ => by omega,
        fun i hi => by omega⟩
    | succ L ih =>
      intro hL
      obtain ⟨p, h0, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨z, hz⟩ : (T.filter (Mut R (p L)) \ (range (L + 1)).image p).Nonempty := by
        rw [← card_pos]
        have a1 := le_card_sdiff ((range (L + 1)).image p) (T.filter (Mut R (p L)))
        have a2 := (card_image_le (s := range (L + 1)) (f := p)).trans_eq (card_range _)
        have a3 := hmin (p L) (h1 L le_rfl)
        omega
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      obtain ⟨hzT, hzR⟩ := mem_filter.1 hz1
      have hne : ∀ i ≤ L, p i ≠ z := fun i hi h =>
        hz2 (mem_image.2 ⟨i, mem_range.2 (by omega), h⟩)
      refine ⟨fun i => if i ≤ L then p i else z, by simpa using h0, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h : i ≤ L
        · simpa [h] using h1 i h
        · simpa [h] using hzT
      · intro i hi j hj h
        by_cases a : i ≤ L <;> by_cases b : j ≤ L <;> simp only [a, b, ite_true, ite_false] at h
        · exact h2 i a j b h
        · exact absurd h (hne i a)
        · exact absurd h.symm (hne j b)
        · omega
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · have a : i ≤ L := by omega
          have b : i + 1 ≤ L := by omega
          simpa only [a, b, ite_true] using h3 i h
        · simpa using hzR
  obtain ⟨p, h0, h1, h2, h3⟩ := hpath (k - 2) le_rfl
  have hsub : T.filter (Mut R (p (k - 2))) \ (range (k - 2)).image p ⊆ T.filter (Gap R k v) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    obtain ⟨hzT, hzR⟩ := mem_filter.1 hz1
    have hne : ∀ i ≤ k - 2, p i ≠ z := by
      intro i hi h
      by_cases h' : i = k - 2
      · subst h'; rw [h] at hzR; exact hirr _ hzR.1
      · exact hz2 (mem_image.2 ⟨i, mem_range.2 (by omega), h⟩)
    -- the reversed path from `z`
    let q : ℕ → W := fun i => if i = 0 then z else p (k - 1 - i)
    have q0 : q 0 = z := rfl
    have qs : ∀ i, i ≠ 0 → q i = p (k - 1 - i) := fun i hi => by simp [q, hi]
    have qinj : ∀ i < k, ∀ j < k, q i = q j → i = j := by
      intro i hi j hj h
      by_cases a : i = 0 <;> by_cases b : j = 0
      · omega
      · rw [a, q0, qs j b] at h; exact absurd h.symm (hne _ (by omega))
      · rw [b, q0, qs i a] at h; exact absurd h (hne _ (by omega))
      · rw [qs i a, qs j b] at h
        have := h2 _ (by omega) _ (by omega) h
        omega
    have qarc : ∀ i, i + 1 < k → R (q i) (q (i + 1)) := by
      intro i hi
      by_cases a : i = 0
      · subst a
        rw [q0, qs _ (by omega), show k - 1 - (0 + 1) = k - 2 by omega]
        exact hzR.2
      · rw [qs i a, qs _ (by omega)]
        have := (h3 (k - 1 - (i + 1)) (by omega)).2
        rwa [show k - 1 - (i + 1) + 1 = k - 1 - i by omega] at this
    have qlast : q (k - 1) = v := by rw [qs _ (by omega), Nat.sub_self, h0]
    refine mem_filter.2 ⟨hzT, fun h => hne 0 (by omega) (h0.trans h), ?_, ?_, ?_, ?_⟩
    · exact ⟨p, h0, fun i hi j hj => h2 i (by omega) j (by omega),
        fun i hi => (h3 i (by omega)).1⟩
    · exact ⟨q, q0, fun i hi j hj => qinj i (by omega) j (by omega),
        fun i hi => qarc i (by omega)⟩
    · intro hvz
      have := hC q qinj qarc
      rw [qlast, q0] at this
      exact this hvz
    · intro hzv
      refine hC (fun i => if i ≤ k - 2 then p i else z) ?_ ?_ ?_
      · intro i hi j hj h
        by_cases a : i ≤ k - 2 <;> by_cases b : j ≤ k - 2 <;>
          simp only [a, b, ite_true, ite_false] at h
        · exact h2 i a j b h
        · exact absurd h (hne i a)
        · exact absurd h.symm (hne j b)
        · omega
      · intro i hi
        by_cases h : i = k - 2
        · subst h
          simpa using hzR.1
        · have a : i ≤ k - 2 := by omega
          have b : i + 1 ≤ k - 2 := by omega
          simpa only [a, b, ite_true] using (h3 i (by omega)).1
      · have a : ¬ k - 1 ≤ k - 2 := by omega
        simpa only [a, ite_false, Nat.zero_le, ite_true, h0] using hzv
  have a1 := le_card_sdiff ((range (k - 2)).image p) (T.filter (Mut R (p (k - 2))))
  have a2 := (card_image_le (s := range (k - 2)) (f := p)).trans_eq (card_range _)
  have a3 := hmin (p (k - 2)) (h1 _ le_rfl)
  have a4 := card_le_card hsub
  omega

omit [Fintype W] in
lemma mut_le (hk : 4 ≤ k) (hirr : ∀ v, ¬ R v v) (hC : NoCycle R k) (T : Finset W) :
    cnt (Mut R) T ≤ cnt (Gap R k) T + 2 * (k - 1) * #T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [cnt]
  obtain ⟨v, hv, hmin⟩ := exists_min_image T (fun u => #(T.filter (Mut R u))) hT
  have hvU : v ∉ T.erase v := notMem_erase v T
  have h1 := ih _ (erase_ssubset hv)
  have h2 := one_removal hk hirr hC T v hv hmin
  have m1 : ∀ u w, Mut R u w → Mut R w u := fun _ _ h => ⟨h.2, h.1⟩
  have m2 : ∀ u, ¬ Mut R u u := fun u h => hirr u h.1
  have g1 : ∀ u w, Gap R k u w → Gap R k w u :=
    fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
  have g2 : ∀ u, ¬ Gap R k u u := fun u h => h.1 rfl
  have e : ∀ S : W → W → Prop, ¬ S v v → T.filter (S v) = (T.erase v).filter (S v) := by
    intro S hS
    ext w
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨fun e => hS (e ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [e _ (m2 v), e _ (g2 v)] at h2
  have h3 := cnt_insert m1 m2 hvU
  have h4 := cnt_insert g1 g2 hvU
  have h5 := card_erase_add_one hv
  rw [insert_erase hv] at h3 h4
  rw [h3, h4, ← h5, mul_add]
  omega

/-- Many gaps between dead vertices. -/
lemma dgap_ge (hk : 4 ≤ k) : #(univ.filter fun v => ¬ Live R (k - 3) v) ^ 2 ≤
    k * cnt (DGap R k) univ + k * #(univ.filter fun v => ¬ Live R (k - 3) v) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [Nat.add_sub_cancel]
  let G : SimpleGraph {v // ¬ Live R r v} :=
    { Adj := fun u w => u ≠ w ∧ (R u w ∨ R w u)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hfree : G.CliqueFree (r + 1) := by
    intro A hA
    obtain ⟨l, h1, _, h2, h3⟩ := exists_chain (R := fun u w : {v // ¬ Live R r v} => R u w) A
      fun u hu w hw hne => (hA.isClique hu hw hne).2
    have h4 : l.length = r + 1 := by rw [h2, hA.card_eq]
    rcases l with _ | ⟨u, l⟩
    · simp at h4
    · have h5 := live_of_list h1 h3
      rw [show l.length = r by simpa using h4] at h5
      obtain ⟨p, p0, p1, p2⟩ := h5
      exact u.2 ⟨fun i => p i, congrArg Subtype.val p0, fun i hi j hj h => p1 i hi j hj (Subtype.ext h), p2⟩
  have hT := hfree.card_edgeFinset_le
  have hT2 := SimpleGraph.mul_turanNumber_le (n := Fintype.card {v // ¬ Live R r v}) (r := r)
  have hdeg := G.sum_degrees_eq_twice_card_edges
  set b := #(univ.filter fun v => ¬ Live R r v) with hb
  have hbc : Fintype.card {v // ¬ Live R r v} = b := Fintype.card_subtype _
  rw [hbc] at hT hT2
  have hpt : b * b ≤ ∑ u : {v // ¬ Live R r v}, G.degree u + b + cnt (DGap R (r + 3)) univ := by
    have h1 : ∀ u : {v // ¬ Live R r v}, b ≤ G.degree u + 1 +
        #(univ.filter (DGap R (r + 3) u)) := by
      intro u
      have h2 : univ.filter (fun v => ¬ Live R r v) ⊆
          ((G.neighborFinset u).map (Function.Embedding.subtype _) ∪ {u.1}) ∪
            univ.filter (DGap R (r + 3) u) := by
        intro w hw
        have hw := (mem_filter.1 hw).2
        by_cases e : w = u
        · exact mem_union_left _ (mem_union_right _ (mem_singleton.2 e))
        by_cases h : R u w ∨ R w u
        · refine mem_union_left _ (mem_union_left _ (mem_map.2 ⟨⟨w, hw⟩, ?_, rfl⟩))
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => e (congrArg Subtype.val h).symm, h⟩
        · rw [not_or] at h
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun h => e h.symm, u.2, hw, h⟩)
      have h3 := card_le_card h2
      have h4 := card_union_le ((G.neighborFinset u).map (Function.Embedding.subtype _) ∪ {u.1})
        (univ.filter (DGap R (r + 3) u))
      have h5 := card_union_le ((G.neighborFinset u).map (Function.Embedding.subtype _)) {u.1}
      rw [card_map, card_singleton, G.card_neighborFinset_eq_degree] at h5
      omega
    have h2 := sum_le_sum fun u (_ : u ∈ (univ : Finset {v // ¬ Live R r v})) => h1 u
    rw [sum_const, card_univ, hbc, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const,
      card_univ, hbc, smul_eq_mul, mul_one] at h2
    have h3 : ∑ u : {v // ¬ Live R r v}, #(univ.filter (DGap R (r + 3) u)) ≤
        cnt (DGap R (r + 3)) univ := by
      have := sum_map univ (Function.Embedding.subtype fun v => ¬ Live R r v)
        (fun u => #(univ.filter (DGap R (r + 3) u)))
      exact this.symm.trans_le (sum_le_sum_of_subset (subset_univ _))
    omega
  rw [hdeg] at hpt
  have h6 := Nat.mul_le_mul_left (2 * r) hT
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hT2
  nlinarith [Nat.mul_le_mul_left (q + 1) hpt]

/-- The clique lemma, for ordered pairs. -/
theorem cluster_bound (hk : 4 ≤ k) (hirr : ∀ v, ¬ R v v) (hC : NoCycle R k) :
    2 * k * #(univ.filter fun e : W × W => R e.1 e.2) +
      #(univ.filter fun v => ¬ Live R (k - 3) v) ^ 2 ≤
      k * Fintype.card W ^ 2 + 2 * k ^ 2 * Fintype.card W := by
  have h1 := mut_le hk hirr hC univ
  have h2 := dgap_ge (R := R) hk
  have h3 : #(univ.filter fun v => ¬ Live R (k - 3) v) ≤ Fintype.card W := card_le_univ _
  have hc : ∀ S : W → W → Prop, cnt S univ = ∑ u : W, ∑ w : W, if S u w then 1 else 0 := by
    intro S
    simp only [cnt, card_filter]
  have ha : #(univ.filter fun e : W × W => R e.1 e.2) = cnt R univ := by
    rw [hc, card_filter, Fintype.sum_prod_type]
  have ha' : cnt R univ = ∑ u : W, ∑ w : W, if R w u then 1 else 0 := by rw [hc, sum_comm]
  have h4 : cnt R univ + cnt R univ + cnt (Gap R k) univ + cnt (DGap R k) univ ≤
      Fintype.card W ^ 2 + cnt (Mut R) univ := by
    have e : Fintype.card W ^ 2 = ∑ _u : W, ∑ _w : W, 1 := by simp [sq]
    nth_rw 1 [ha']
    rw [e, hc, hc, hc, hc]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun u _ => sum_le_sum fun w _ => ?_
    by_cases a : R u w <;> by_cases b : R w u <;> by_cases c : Live R (k - 3) u <;>
      by_cases d : Live R (k - 3) w <;> simp [Mut, Gap, DGap, a, b, c, d] <;> split_ifs <;> simp
  rw [card_univ] at h1
  rw [ha]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have h5 := Nat.mul_le_mul_left (j + 1) h4
  have h6 := Nat.mul_le_mul_left (j + 1) h1
  have h7 := Nat.mul_le_mul_left (j + 1) h3
  nlinarith

end

end YusterAllK
