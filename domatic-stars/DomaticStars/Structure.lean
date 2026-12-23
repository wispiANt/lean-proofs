module

public import DomaticStars.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic

@[expose] public section

/-! # Deterministic lemmas on greedy independent sets, double counting and Lemmas A and D -/

namespace DomaticStars
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Greedy fact: `r * d` vertices of degree below `d` contain `r` independent ones. -/
lemma exists_indep {d : ℕ} (hd : 0 < d) (r : ℕ) (X : Finset V) (hdeg : ∀ x ∈ X, G.degree x < d)
    (h : r * d ≤ X.card) :
    ∃ Y ⊆ X, Y.card = r ∧ ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y := by
  induction r generalizing X with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ r ih =>
    have hX : X.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) h)
    obtain ⟨x, hx⟩ := hX
    have h1 : (insert x (G.neighborFinset x)).card ≤ d :=
      (card_insert_le _ _).trans (by rw [G.card_neighborFinset_eq_degree]; exact hdeg x hx)
    have h2 := le_card_sdiff (insert x (G.neighborFinset x)) X
    obtain ⟨Y, hY, hc, hi⟩ := ih (X \ insert x (G.neighborFinset x))
      (fun y hy => hdeg y (mem_sdiff.1 hy).1) (by rw [Nat.succ_mul] at h; omega)
    have hxy : ∀ y ∈ Y, y ≠ x ∧ ¬ G.Adj x y := fun y hy => by
      have := (mem_sdiff.1 (hY hy)).2
      simpa [not_or] using this
    refine ⟨insert x Y, insert_subset hx (hY.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem fun h => (hxy x h).1 rfl, hc]
    · intro a ha b hb
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · subst ha' hb'; exact G.irrefl
      · subst ha'; exact (hxy b hb').2
      · subst hb'; exact fun h => (hxy a ha').2 h.symm
      · exact hi a ha' b hb'

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Two adjacent centres with suitable independent leaf sets give an induced `S(r,r)`. -/
lemma not_free_of_star {r : ℕ} {u w : V} {A B : Finset V} (huw : G.Adj u w)
    (hA : A.card = r) (hB : B.card = r)
    (hAu : ∀ a ∈ A, G.Adj u a) (hAw : ∀ a ∈ A, ¬ G.Adj w a) (hwA : w ∉ A)
    (hBw : ∀ b ∈ B, G.Adj w b) (hBu : ∀ b ∈ B, ¬ G.Adj u b) (huB : u ∉ B)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : ¬ InducedFree (doubleStar r) G := by
  intro hfree
  let eA : Fin r ≃ A := (finCongr hA.symm).trans A.equivFin.symm
  let eB : Fin r ≃ B := (finCongr hB.symm).trans B.equivFin.symm
  let f : Bool × Option (Fin r) → V := fun x => match x with
    | (true, none) => u
    | (false, none) => w
    | (true, some i) => eA i
    | (false, some i) => eB i
  have huA : u ∉ A := fun h => G.irrefl (hAu u h)
  have hwB : w ∉ B := fun h => G.irrefl (hBw w h)
  have a1 : ∀ i, G.Adj u (eA i) := fun i => hAu _ (eA i).2
  have a2 : ∀ i, ¬ G.Adj w (eA i) := fun i => hAw _ (eA i).2
  have b1 : ∀ i, G.Adj w (eB i) := fun i => hBw _ (eB i).2
  have b2 : ∀ i, ¬ G.Adj u (eB i) := fun i => hBu _ (eB i).2
  have ab : ∀ i j, ¬ G.Adj (eA i) (eB j) := fun i j => hAB _ (eA i).2 _ (eB j).2
  have aa : ∀ i j, ¬ G.Adj (eA i) (eA j) := fun i j => hAi _ (eA i).2 _ (eA j).2
  have bb : ∀ i j, ¬ G.Adj (eB i) (eB j) := fun i j => hBi _ (eB i).2 _ (eB j).2
  have c1 : ∀ i, (eA i : V) ≠ u := fun i h => huA (h ▸ (eA i).2)
  have c2 : ∀ i, (eA i : V) ≠ w := fun i h => hwA (h ▸ (eA i).2)
  have c3 : ∀ i, (eB i : V) ≠ u := fun i h => huB (h ▸ (eB i).2)
  have c4 : ∀ i, (eB i : V) ≠ w := fun i h => hwB (h ▸ (eB i).2)
  have c5 : ∀ i j, (eA i : V) ≠ eB j := fun i j h => a2 i (h ▸ b1 j)
  have inj : Function.Injective f := by
    rintro ⟨_ | _, _ | i⟩ ⟨_ | _, _ | j⟩ h <;>
      simp only [f, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq] at h <;>
      first
        | rfl
        | (subst h; rfl)
        | exact absurd h huw.ne
        | exact absurd h.symm huw.ne
        | exact absurd h (c1 _)
        | exact absurd h (c2 _)
        | exact absurd h (c3 _)
        | exact absurd h (c4 _)
        | exact absurd h (c5 _ _)
        | exact absurd h.symm (c1 _)
        | exact absurd h.symm (c2 _)
        | exact absurd h.symm (c3 _)
        | exact absurd h.symm (c4 _)
        | exact absurd h.symm (c5 _ _)
  refine hfree.false ⟨⟨f, inj⟩, ?_⟩
  rintro ⟨_ | _, _ | i⟩ ⟨_ | _, _ | j⟩ <;>
    simp [f, doubleStar, huw, huw.symm, a1, a2, b1, b2, ab, aa, bb, (a1 _).symm, (b1 _).symm,
      G.adj_comm (eA _ : V) w, G.adj_comm (eB _ : V) u, G.adj_comm (eB _ : V) (eA _ : V)]

omit [DecidableEq V] in
/-- Double counting: few vertices of `Y` have many neighbours in a set `X` of low degree. -/
lemma card_many_mul_le (X Y : Finset V) (d q m : ℕ) (hX : ∀ x ∈ X, G.degree x ≤ d) :
    (Y.filter fun y => m ≤ q * (X.filter fun x => G.Adj y x).card).card * m ≤ q * (X.card * d) := by
  set Z := Y.filter fun y => m ≤ q * (X.filter fun x => G.Adj y x).card
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Z) (t := X) (fun y x => G.Adj y x)
  have h1 : Z.card * m ≤ ∑ y ∈ Z, q * (X.filter fun x => G.Adj y x).card := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy => (mem_filter.1 hy).2
  have h2 : ∑ x ∈ X, (Z.filter fun y => G.Adj y x).card ≤ X.card * d := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => le_trans (card_le_card fun y hy => ?_)
      ((G.card_neighborFinset_eq_degree x).le.trans (hX x hx))
    exact (G.mem_neighborFinset _ _).2 (mem_filter.1 hy).2.symm
  rw [← mul_sum] at h1
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [h] at h1
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- Lemma A when the leaf set `A` has the smaller degree bound. -/
lemma lemmaA_aux {r d e : ℕ} (hr : 0 < r) (hd : 0 < d) (hde : d ≤ e)
    (hfree : InducedFree (doubleStar r) G) {u w : V} (huw : G.Adj u w) {A B : Finset V}
    (hA : ∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj w a ∧ a ≠ w ∧ G.degree a < d)
    (hB : ∀ b ∈ B, G.Adj w b ∧ ¬ G.Adj u b ∧ b ≠ u ∧ G.degree b < e) :
    A.card < 4 * r * d ∨ B.card < 4 * r * e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hAc, hBc⟩ := hcon
  have hrd : 0 < r * d := Nat.mul_pos hr hd
  have hre : r * d ≤ r * e := Nat.mul_le_mul_left _ hde
  have hAc' : 4 * (r * d) ≤ A.card := by rw [← mul_assoc]; exact hAc
  have hBc' : 4 * (r * e) ≤ B.card := by rw [← mul_assoc]; exact hBc
  have hc := card_many_mul_le (G := G) A B d (2 * r) A.card fun a ha => (hA a ha).2.2.2.le
  set Z := B.filter fun b => A.card ≤ 2 * r * (A.filter fun a => G.Adj b a).card with hZ
  have hZc : Z.card ≤ 2 * (r * d) := by
    refine Nat.le_of_mul_le_mul_right (c := A.card) ?_ (by omega)
    calc _ ≤ _ := hc
      _ = _ := by ring
  have hBZ := le_card_sdiff Z B
  obtain ⟨B', hB', hB'c, hB'i⟩ := exists_indep (G := G) (lt_of_lt_of_le hd hde) r (B \ Z)
    (fun b hb => (hB b (mem_sdiff.1 hb).1).2.2.2) (by omega)
  have hB'B : B' ⊆ B := hB'.trans sdiff_subset
  set R := B'.biUnion fun b => A.filter fun a => G.Adj b a with hR
  have hRc : 2 * R.card ≤ A.card := by
    refine Nat.le_of_mul_le_mul_left (c := r) ?_ hr
    calc r * (2 * R.card) = 2 * r * R.card := by ring
      _ ≤ 2 * r * ∑ b ∈ B', (A.filter fun a => G.Adj b a).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ b ∈ B', 2 * r * (A.filter fun a => G.Adj b a).card := mul_sum _ _ _
      _ ≤ B'.card • A.card := by
          refine sum_le_card_nsmul _ _ _ fun b hb => ?_
          have h := (mem_sdiff.1 (hB' hb)).2
          rw [hZ, mem_filter, not_and, not_le] at h
          exact (h (hB'B hb)).le
      _ = r * A.card := by rw [hB'c, smul_eq_mul]
  have hAR := le_card_sdiff R A
  obtain ⟨A', hA', hA'c, hA'i⟩ := exists_indep (G := G) hd r (A \ R)
    (fun a ha => (hA a (mem_sdiff.1 ha).1).2.2.2) (by omega)
  have hA'A : A' ⊆ A := hA'.trans sdiff_subset
  refine not_free_of_star huw hA'c hB'c (fun a ha => (hA a (hA'A ha)).1)
    (fun a ha => (hA a (hA'A ha)).2.1) (fun h => (hA w (hA'A h)).2.2.1 rfl)
    (fun b hb => (hB b (hB'B hb)).1) (fun b hb => (hB b (hB'B hb)).2.1)
    (fun h => (hB u (hB'B h)).2.2.1 rfl) hA'i hB'i (fun a ha b hb hab => ?_) hfree
  exact (mem_sdiff.1 (hA' ha)).2
    (mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hA'A ha, hab.symm⟩⟩)

/-- **Lemma A.** Private neighbourhoods along an edge cannot both be large. -/
lemma lemmaA {r d e : ℕ} (hr : 0 < r) (hd : 0 < d) (he : 0 < e)
    (hfree : InducedFree (doubleStar r) G) {u w : V} (huw : G.Adj u w) {A B : Finset V}
    (hA : ∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj w a ∧ a ≠ w ∧ G.degree a < d)
    (hB : ∀ b ∈ B, G.Adj w b ∧ ¬ G.Adj u b ∧ b ≠ u ∧ G.degree b < e) :
    A.card < 4 * r * d ∨ B.card < 4 * r * e := by
  rcases le_total d e with h | h
  · exact lemmaA_aux hr hd h hfree huw hA hB
  · exact (lemmaA_aux hr he h hfree huw.symm hB hA).symm

/-- **Lemma D.** `X` consists of neighbours of `u` with no neighbour in `B`. -/
lemma lemmaD {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hfree : InducedFree (doubleStar r) G) {u v : V} (huv : G.Adj u v) {B X : Finset V}
    (hBc : B.card = r) (hBv : ∀ b ∈ B, G.Adj v b) (hBu : ∀ b ∈ B, ¬ G.Adj u b) (huB : u ∉ B)
    (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hX : ∀ x ∈ X, G.Adj u x ∧ G.degree x < d ∧ ∀ b ∈ B, ¬ G.Adj x b)
    (hgood : (X.filter fun x => G.Adj v x).card ≤ 4 * d) :
    X.card ≤ (r + 4) * d := by
  by_contra hcon
  have h := card_filter_add_card_filter_not (s := X) (fun x => G.Adj v x)
  rw [add_mul] at hcon
  obtain ⟨A, hA, hAc, hAi⟩ := exists_indep (G := G) hd r (X.filter fun x => ¬ G.Adj v x)
    (fun x hx => (hX x (mem_filter.1 hx).1).2.1) (by omega)
  have hA1 : ∀ a ∈ A, a ∈ X := fun a ha => (mem_filter.1 (hA ha)).1
  obtain ⟨b, hb⟩ := card_pos.1 (hBc ▸ hr)
  exact not_free_of_star huv hAc hBc (fun a ha => (hX a (hA1 a ha)).1)
    (fun a ha => (mem_filter.1 (hA ha)).2)
    (fun h => (hX v (hA1 v h)).2.2 b hb (hBv b hb)) hBv hBu huB hAi hBi
    (fun a ha b hb => (hX a (hA1 a ha)).2.2 b hb) hfree

end DomaticStars
