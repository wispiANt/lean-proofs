module

public import YC4.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # live-class charging

Buckets `A_j` (low degree), `C_j` (class pair (1,1)), `H_j` (H on (0,1), (1,2)), `F_j` (`Fwd`).
`C_j` is charged to `D3` (fibres ≤ 6, witnesses ≥ (K-b)(K-2b) = 3126 ≥ 6), `H_j` to `D2`
(fibres ≤ 4, witnesses ≥ K-b = 3126 ≥ 4). Mathlib: `Finset.card_le_mul_card_image_of_maps_to`,
`Finset.mul_card_image_le_card_of_maps_to`. -/

namespace YusterC4

open Finset
open scoped Classical

/-! ## Helpers -/

private lemma mem_LiveMH {σ : Setup} {S : Finset (V × V)} {j : Fin s} {e : V × V} :
    e ∈ LiveMH σ S j ↔ e.1.2 = j ∧ (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S ∧
      Live S e.1 ∧ Live S e.2 := by
  simp only [LiveMH, mem_filter, mem_univ, true_and]

private lemma MH_label {σ : Setup} {u w : V} (h : IsMArc σ u w ∨ IsHArc σ u w) :
    u.2 = w.2 ∧ ∃ l : Lab, σ.ell l.2 = 1 ∧ w.1 = u.1 + gen (σ.par l.1) l.2 := by
  rcases h with ⟨h2, i, -, c, hc, hw⟩ | ⟨h2, i, -, c, hc, hw⟩
  · exact ⟨h2, (i, c), hc, hw⟩
  · exact ⟨h2, (i, c), hc, hw⟩

private lemma MH_of_label {σ : Setup} {x : X} {k : Fin s} (l : Lab) (hl : σ.ell l.2 = 1) :
    IsMArc σ (x, k) (x + gen (σ.par l.1) l.2, k) ∨ IsHArc σ (x, k) (x + gen (σ.par l.1) l.2, k) := by
  by_cases ht : t ≤ l.1.val
  · exact Or.inl ⟨rfl, l.1, ht, l.2, hl, rfl⟩
  · exact Or.inr ⟨rfl, l.1, by omega, l.2, hl, rfl⟩

private lemma adm1 {σ : Setup} {l : Lab} (h : σ.ell l.2 = 1) : Adm σ {l} :=
  ⟨by simp, by simpa using h, by simp⟩

private lemma adm2 {σ : Setup} {l1 l2 : Lab} (h1 : σ.ell l1.2 = 1) (h2 : σ.ell l2.2 = 1)
    (h12 : l1.1 ≠ l2.1) : Adm σ {l1, l2} := by
  refine ⟨card_le_two.trans (by norm_num), ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

private lemma adm3 {σ : Setup} {l1 l2 l3 : Lab} (h1 : σ.ell l1.2 = 1) (h2 : σ.ell l2.2 = 1)
    (h3 : σ.ell l3.2 = 1) (h12 : l1.1 ≠ l2.1) (h13 : l1.1 ≠ l3.1) (h23 : l2.1 ≠ l3.1) :
    Adm σ {l1, l2, l3} := by
  refine ⟨card_le_three, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

private lemma card3 {l1 l2 l3 : Lab} (h12 : l1.1 ≠ l2.1) (h13 : l1.1 ≠ l3.1) (h23 : l2.1 ≠ l3.1) :
    #({l1, l2, l3} : Finset Lab) = 3 := by
  have hn : l1 ∉ ({l2, l3} : Finset Lab) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_apply_ne Prod.fst h12, ne_of_apply_ne Prod.fst h13⟩
  rw [card_insert_of_notMem hn, card_pair (ne_of_apply_ne Prod.fst h23)]

private lemma lsum_pair (σ : Setup) {l1 l2 : Lab} (h12 : l1.1 ≠ l2.1) :
    lsum σ {l1, l2} = gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 := by
  rw [lsum, sum_pair (ne_of_apply_ne Prod.fst h12)]

private lemma lsum_triple (σ : Setup) {l1 l2 l3 : Lab} (h12 : l1.1 ≠ l2.1) (h13 : l1.1 ≠ l3.1)
    (h23 : l2.1 ≠ l3.1) : lsum σ {l1, l2, l3} =
      gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2 := by
  have hn : l1 ∉ ({l2, l3} : Finset Lab) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_apply_ne Prod.fst h12, ne_of_apply_ne Prod.fst h13⟩
  rw [lsum, sum_insert hn, sum_pair (ne_of_apply_ne Prod.fst h23), add_assoc]

private lemma lsum_ne_zero {σ : Setup} (hLF : LabelFacts σ) {A : Finset Lab} (hA : Adm σ A)
    (hne : A.Nonempty) : lsum σ A ≠ 0 := by
  intro h
  have hE : A = ∅ := hLF.1 A ∅ hA ⟨by simp, by simp, by simp⟩ (by rw [h]; simp [lsum])
  exact hne.ne_empty hE

private lemma gen_ne_zero {σ : Setup} (hLF : LabelFacts σ) {l : Lab} (hl : σ.ell l.2 = 1) :
    gen (σ.par l.1) l.2 ≠ 0 := by
  have h := lsum_ne_zero hLF (adm1 hl) (singleton_nonempty l)
  rwa [lsum, sum_singleton] at h

private lemma pair_ne {σ : Setup} (hLF : LabelFacts σ) {l1 l2 : Lab} (h1 : σ.ell l1.2 = 1)
    (h2 : σ.ell l2.2 = 1) (h12 : l1.1 ≠ l2.1) :
    gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 ≠ 0 := by
  rw [← lsum_pair σ h12]
  exact lsum_ne_zero hLF (adm2 h1 h2 h12) (insert_nonempty _ _)

private lemma triple_ne {σ : Setup} (hLF : LabelFacts σ) {l1 l2 l3 : Lab} (h1 : σ.ell l1.2 = 1)
    (h2 : σ.ell l2.2 = 1) (h3 : σ.ell l3.2 = 1) (h12 : l1.1 ≠ l2.1) (h13 : l1.1 ≠ l3.1)
    (h23 : l2.1 ≠ l3.1) :
    gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2 ≠ 0 := by
  rw [← lsum_triple σ h12 h13 h23]
  exact lsum_ne_zero hLF (adm3 h1 h2 h3 h12 h13 h23) (insert_nonempty _ _)

private lemma ne_of_base {u w : V} {g : X} (hw : w.1 = u.1 + g) (hg : g ≠ 0) : u ≠ w := by
  rintro rfl
  apply hg
  have h : u.1 + g = u.1 + 0 := by rw [← hw, add_zero]
  exact add_left_cancel h

private lemma ne_of_base' {u w : V} {g : X} (hw : w.1 = u.1 + g) (hg : g ≠ 0) : w ≠ u :=
  (ne_of_base hw hg).symm

private lemma adj_lab {σ : Setup} (hLF : LabelFacts σ) {x : X} {k : Fin s} {l : Lab}
    (hl : σ.ell l.2 = 1) : (G σ).Adj (x, k) (x + gen (σ.par l.1) l.2, k) := by
  refine ⟨ne_of_base (g := gen (σ.par l.1) l.2) rfl (gen_ne_zero hLF hl), Or.inr ?_⟩
  rcases MH_of_label (x := x) (k := k) l hl with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma close4 {D : Digraph V} {S : Finset (V × V)} (hS : IsCover D S) {a1 a2 a3 a4 : V}
    (h : IsC4 D a1 a2 a3 a4) (s1 : (a1, a2) ∉ S) (s2 : (a2, a3) ∉ S) (s3 : (a3, a4) ∉ S) :
    (a4, a1) ∈ S :=
  (((hS a1 a2 a3 a4 h).resolve_left s1).resolve_left s2).resolve_left s3

/-- Lemma 4.7, forward direction: a retained three-step walk with distinct parameters forces
its closing Z3 arc into the cover. -/
private lemma z3_close {σ : Setup} (hLF : LabelFacts σ) {S : Finset (V × V)}
    (hS : IsCover (G σ) S) {x : X} {k : Fin s} {l1 l2 l3 : Lab}
    (h1 : σ.ell l1.2 = 1) (h2 : σ.ell l2.2 = 1) (h3 : σ.ell l3.2 = 1)
    (h12 : l1.1 ≠ l2.1) (h13 : l1.1 ≠ l3.1) (h23 : l2.1 ≠ l3.1)
    (sa : ((x, k), (x + gen (σ.par l1.1) l1.2, k)) ∉ S)
    (sb : ((x + gen (σ.par l1.1) l1.2, k),
      (x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, k)) ∉ S)
    (sc : ((x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, k),
      (x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2, k)) ∉ S) :
    ((x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2, k), (x, k)) ∈ S ∧
      IsZ3Arc σ (x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2, k)
        (x, k) := by
  have n123 := triple_ne hLF h1 h2 h3 h12 h13 h23
  have e13 : x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2 =
      x + (gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2) := by abel
  have hZ : IsZ3Arc σ
      (x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2, k) (x, k) := by
    refine ⟨rfl, {l1, l2, l3}, card3 h12 h13 h23, adm3 h1 h2 h3 h12 h13 h23, ?_⟩
    rw [lsum_triple σ h12 h13 h23]
    show x = x + _ + _ + _ - (_ + _ + _)
    abel
  refine ⟨close4 hS ⟨ne_of_base rfl (gen_ne_zero hLF h1),
    ne_of_base (add_assoc _ _ _) (pair_ne hLF h1 h2 h12), ne_of_base e13 n123,
    ne_of_base rfl (gen_ne_zero hLF h2), ne_of_base (add_assoc _ _ _) (pair_ne hLF h2 h3 h23),
    ne_of_base rfl (gen_ne_zero hLF h3), adj_lab hLF h1, adj_lab hLF h2, adj_lab hLF h3,
    ⟨ne_of_base' e13 n123, Or.inr (Or.inr (Or.inr (Or.inr hZ)))⟩⟩ sa sb sc, hZ⟩

/-- Lemma 4.9, forward direction: a retained two-step walk with distinct parameters (one H)
followed by a retained L arc forces its closing Z2 arc into the cover. -/
private lemma z2_close {σ : Setup} (hLF : LabelFacts σ) {S : Finset (V × V)}
    (hS : IsCover (G σ) S) {x : X} {k : Fin s} {w : V} {l1 l2 : Lab}
    (h1 : σ.ell l1.2 = 1) (h2 : σ.ell l2.2 = 1) (h12 : l1.1 ≠ l2.1)
    (hH : l1.1.val < t ∨ l2.1.val < t)
    (hL : IsLArc (x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, k) w)
    (sa : ((x, k), (x + gen (σ.par l1.1) l1.2, k)) ∉ S)
    (sb : ((x + gen (σ.par l1.1) l1.2, k),
      (x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, k)) ∉ S)
    (sc : ((x + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, k), w) ∉ S) :
    (w, (x, k)) ∈ S ∧ IsZ2Arc σ w (x, k) := by
  obtain ⟨hw1, hw2⟩ := hL
  have hZ : IsZ2Arc σ w (x, k) := by
    refine ⟨fun h => hw2 h.symm, {l1, l2}, card_pair (ne_of_apply_ne Prod.fst h12),
      adm2 h1 h2 h12, ?_, ?_⟩
    · rcases hH with h | h
      · exact ⟨l1, by simp, h⟩
      · exact ⟨l2, by simp, h⟩
    · rw [lsum_pair σ h12, ← hw1]
      show x = x + _ + _ - (_ + _)
      abel
  have nw : ∀ y : X, (y, k) ≠ w := fun y h => hw2 (by rw [← h])
  refine ⟨close4 hS ⟨ne_of_base rfl (gen_ne_zero hLF h1),
    ne_of_base (add_assoc _ _ _) (pair_ne hLF h1 h2 h12), nw x,
    ne_of_base rfl (gen_ne_zero hLF h2), nw _, nw _, adj_lab hLF h1, adj_lab hLF h2,
    ⟨nw _, Or.inl ⟨hw1, hw2⟩⟩, ⟨(nw x).symm, Or.inr (Or.inr (Or.inr (Or.inl hZ)))⟩⟩ sa sb sc, hZ⟩

/-- Lemma 4.5, in-direction: forbidding one parameter removes at most `b` arcs into `w`. -/
private lemma in_avoid (σ : Setup) (hB : BCard σ) (S : Finset (V × V)) (j : Fin s) (w : V)
    (i : Par) :
    #((LiveMH σ S j).filter fun e => e.2 = w) ≤
      #((LiveMH σ S j).filter fun e => e.2 = w ∧
        ¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c) + b := by
  have hsub : (LiveMH σ S j).filter (fun e => e.2 = w) ⊆
      ((LiveMH σ S j).filter fun e => e.2 = w ∧
        ¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c) ∪
      (Bset σ.ell).image (fun c => ((w.1 - gen (σ.par i) c, w.2), w)) := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨heL, rfl⟩ := he
    rw [mem_union, mem_filter, mem_image]
    by_cases hc : ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c
    · right
      obtain ⟨c, hc1, hc2⟩ := hc
      refine ⟨c, mem_filter.2 ⟨mem_univ _, hc1⟩, Prod.ext (Prod.ext ?_ ?_) rfl⟩
      · show e.2.1 - gen (σ.par i) c = e.1.1
        rw [hc2]
        abel
      · exact ((MH_label (mem_LiveMH.1 heL).2.1).1).symm
    · exact Or.inl ⟨heL, rfl, hc⟩
  rw [← hB]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Lemma 4.5, out-direction, one parameter. -/
private lemma out_avoid (σ : Setup) (hB : BCard σ) (S : Finset (V × V)) (j : Fin s) (w : V)
    (i : Par) :
    #((LiveMH σ S j).filter fun e => e.1 = w) ≤
      #((LiveMH σ S j).filter fun e => e.1 = w ∧
        ¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c) + b := by
  have hsub : (LiveMH σ S j).filter (fun e => e.1 = w) ⊆
      ((LiveMH σ S j).filter fun e => e.1 = w ∧
        ¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c) ∪
      (Bset σ.ell).image (fun c => (w, (w.1 + gen (σ.par i) c, w.2))) := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨heL, rfl⟩ := he
    rw [mem_union, mem_filter, mem_image]
    by_cases hc : ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c
    · right
      obtain ⟨c, hc1, hc2⟩ := hc
      refine ⟨c, mem_filter.2 ⟨mem_univ _, hc1⟩, Prod.ext rfl (Prod.ext ?_ ?_)⟩
      · exact hc2.symm
      · exact (MH_label (mem_LiveMH.1 heL).2.1).1
    · exact Or.inl ⟨heL, rfl, hc⟩
  rw [← hB]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Lemma 4.5, out-direction, two parameters: some successor of `w` avoids both. -/
private lemma succ_avoid2 (σ : Setup) (hB : BCard σ) (S : Finset (V × V)) (j : Fin s) (w : V)
    (i i' : Par) (hout : K ≤ outD σ S j w) :
    ∃ f ∈ LiveMH σ S j, f.1 = w ∧ (¬ ∃ c, σ.ell c = 1 ∧ f.2.1 = f.1.1 + gen (σ.par i) c) ∧
      ¬ ∃ c, σ.ell c = 1 ∧ f.2.1 = f.1.1 + gen (σ.par i') c := by
  have hsub : (LiveMH σ S j).filter (fun e => e.1 = w) ⊆
      ((LiveMH σ S j).filter fun e => e.1 = w ∧
        (¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c) ∧
        ¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i') c) ∪
      ((Bset σ.ell).image (fun c => (w, (w.1 + gen (σ.par i) c, w.2))) ∪
        (Bset σ.ell).image (fun c => (w, (w.1 + gen (σ.par i') c, w.2)))) := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨heL, rfl⟩ := he
    have hl := (MH_label (mem_LiveMH.1 heL).2.1).1
    rw [mem_union, mem_union, mem_filter, mem_image, mem_image]
    by_cases hc : ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c
    · obtain ⟨c, hc1, hc2⟩ := hc
      exact Or.inr (Or.inl ⟨c, mem_filter.2 ⟨mem_univ _, hc1⟩,
        Prod.ext rfl (Prod.ext hc2.symm hl)⟩)
    · by_cases hc' : ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i') c
      · obtain ⟨c, hc1, hc2⟩ := hc'
        exact Or.inr (Or.inr ⟨c, mem_filter.2 ⟨mem_univ _, hc1⟩,
          Prod.ext rfl (Prod.ext hc2.symm hl)⟩)
      · exact Or.inl ⟨heL, rfl, hc, hc'⟩
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  rw [hB] at hc
  unfold outD at hout
  have hK : K = 6251 := rfl
  have hb : b = 3125 := rfl
  have hpos : 0 < #((LiveMH σ S j).filter fun e => e.1 = w ∧
        (¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i) c) ∧
        ¬ ∃ c, σ.ell c = 1 ∧ e.2.1 = e.1.1 + gen (σ.par i') c) := by omega
  obtain ⟨f, hf⟩ := card_pos.1 hpos
  rw [mem_filter] at hf
  exact ⟨f, hf.1, hf.2⟩

private lemma le_of_cover {α β : Type*} {P : Finset α} {T : Finset β} {m r : ℕ}
    (hP : m ≤ #P + r) (g : β → α) (h : ∀ a ∈ P, ∃ d ∈ T, g d = a) : m - r ≤ #T := by
  have : #P ≤ #T := (card_le_card fun a ha => mem_image.2 (h a ha)).trans card_image_le
  omega

private lemma base_card (hF : FieldCard) : Fintype.card X = nV := by
  unfold FieldCard at hF
  simp [X, nV, hF, Fintype.card_pi]

/-- Witness relation for `C_j`: `c` is the central arc of a retained three-step walk with
distinct parameters closed by `d`. -/
private def R3 (σ : Setup) (c d : V × V) : Prop :=
  ∃ l1 l2 l3 : Lab, σ.ell l1.2 = 1 ∧ σ.ell l2.2 = 1 ∧ σ.ell l3.2 = 1 ∧
    l1.1 ≠ l2.1 ∧ l1.1 ≠ l3.1 ∧ l2.1 ≠ l3.1 ∧
    d.1.1 = d.2.1 + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 + gen (σ.par l3.1) l3.2 ∧
    c = ((d.2.1 + gen (σ.par l1.1) l1.2, d.2.2),
      (d.2.1 + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, d.2.2))

/-- Witness relation for `H_j`: `h` is one of the two arcs of a two-step walk with distinct
parameters from the head of `d` to the base of its tail. -/
private def R2 (σ : Setup) (h d : V × V) : Prop :=
  ∃ l1 l2 : Lab, σ.ell l1.2 = 1 ∧ σ.ell l2.2 = 1 ∧ l1.1 ≠ l2.1 ∧
    d.1.1 = d.2.1 + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2 ∧
    (h = (d.2, (d.2.1 + gen (σ.par l1.1) l1.2, d.2.2)) ∨
     h = ((d.2.1 + gen (σ.par l1.1) l1.2, d.2.2),
      (d.2.1 + gen (σ.par l1.1) l1.2 + gen (σ.par l2.1) l2.2, d.2.2)))

/-- Lemma 4.4: arcs of `E_j^ℓ` with head in `U₀` or tail in `U₂`. -/
noncomputable def lowBucket (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  (LiveMH σ S j).filter fun e => e.2.1 ∈ U0 σ S j ∨ e.1.1 ∈ U2 σ S j

/-- `C_j`: arcs of `E_j^ℓ` with both endpoints in `U₁`. -/
noncomputable def cBucket (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  (LiveMH σ S j).filter fun e => e.1.1 ∈ U1 σ S j ∧ e.2.1 ∈ U1 σ S j

/-- `H_j`: H arcs of `E_j^ℓ` on class pairs (0,1) and (1,2). -/
noncomputable def hBucket (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  (LiveMH σ S j).filter fun e => IsHArc σ e.1 e.2 ∧
    ((e.1.1 ∈ U0 σ S j ∧ e.2.1 ∈ U1 σ S j) ∨ (e.1.1 ∈ U1 σ S j ∧ e.2.1 ∈ U2 σ S j))

/-- Lemma 4.4: `|A_j| ≤ (K-1) n`, and `E_j^ℓ ⊆ A_j ∪ C_j ∪ H_j ∪ F_j`. -/
theorem lowBucket_card (σ : Setup) (hF : FieldCard) (S : Finset (V × V)) (j : Fin s) :
    #(lowBucket σ S j) ≤ (K - 1) * nV := by
  have hsub : lowBucket σ S j ⊆
      (U0 σ S j).biUnion (fun x => (LiveMH σ S j).filter fun e => e.2 = (x, j)) ∪
      (U2 σ S j).biUnion (fun x => (LiveMH σ S j).filter fun e => e.1 = (x, j)) := by
    intro e he
    rw [lowBucket, mem_filter] at he
    obtain ⟨heL, hc⟩ := he
    obtain ⟨hj, hk, -⟩ := mem_LiveMH.1 heL
    have hj2 : e.2.2 = j := (MH_label hk).1.symm.trans hj
    rw [mem_union, mem_biUnion, mem_biUnion]
    rcases hc with h | h
    · exact Or.inl ⟨e.2.1, h, mem_filter.2 ⟨heL, Prod.ext rfl hj2⟩⟩
    · exact Or.inr ⟨e.1.1, h, mem_filter.2 ⟨heL, Prod.ext rfl hj⟩⟩
  have h0 : #((U0 σ S j).biUnion (fun x => (LiveMH σ S j).filter fun e => e.2 = (x, j))) ≤
      #(U0 σ S j) * (K - 1) :=
    card_biUnion_le_card_mul _ _ _ fun x hx => by
      have := (mem_filter.1 hx).2.2
      unfold inD at this
      omega
  have h2 : #((U2 σ S j).biUnion (fun x => (LiveMH σ S j).filter fun e => e.1 = (x, j))) ≤
      #(U2 σ S j) * (K - 1) :=
    card_biUnion_le_card_mul _ _ _ fun x hx => by
      have := (mem_filter.1 hx).2.2.2
      unfold outD at this
      omega
  have hU : #(U0 σ S j) + #(U2 σ S j) ≤ nV := by
    rw [← card_union_of_disjoint, ← base_card hF]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro x hx0 hx2
      exact absurd (mem_filter.1 hx2).2.2.1 (not_le.2 (mem_filter.1 hx0).2.2)
  calc #(lowBucket σ S j) ≤ #(U0 σ S j) * (K - 1) + #(U2 σ S j) * (K - 1) :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h0 h2))
    _ = (#(U0 σ S j) + #(U2 σ S j)) * (K - 1) := (add_mul _ _ _).symm
    _ ≤ nV * (K - 1) := Nat.mul_le_mul_right _ hU
    _ = (K - 1) * nV := mul_comm _ _

theorem buckets_cover (σ : Setup) (hLF : LabelFacts σ) (S : Finset (V × V)) (j : Fin s) :
    #(LiveMH σ S j) ≤ #(lowBucket σ S j) + #(cBucket σ S j) + #(hBucket σ S j) + #(Fwd σ S j) := by
  have hsub : LiveMH σ S j ⊆ lowBucket σ S j ∪ cBucket σ S j ∪ hBucket σ S j ∪ Fwd σ S j := by
    intro e he
    obtain ⟨hj, hk, -, hl1, hl2⟩ := mem_LiveMH.1 he
    have hj2 : e.2.2 = j := (MH_label hk).1.symm.trans hj
    have cls : ∀ x : X, Live S (x, j) → x ∈ U0 σ S j ∨ x ∈ U1 σ S j ∨ x ∈ U2 σ S j := by
      intro x hx
      simp only [U0, U1, U2, mem_filter, mem_univ, true_and]
      by_cases h1 : inD σ S j (x, j) < K
      · exact Or.inl ⟨hx, h1⟩
      · by_cases h2 : outD σ S j (x, j) < K
        · exact Or.inr (Or.inr ⟨hx, not_lt.1 h1, h2⟩)
        · exact Or.inr (Or.inl ⟨hx, not_lt.1 h1, not_lt.1 h2⟩)
    have t1 := cls e.1.1 (by rwa [show (e.1.1, j) = e.1 from Prod.ext rfl hj.symm])
    have t2 := cls e.2.1 (by rwa [show (e.2.1, j) = e.2 from Prod.ext rfl hj2.symm])
    simp only [mem_union, lowBucket, cBucket, hBucket, Fwd, mem_filter, he, true_and]
    rcases hk with hM | hH <;> rcases t1 with a | a | a <;> rcases t2 with c | c | c <;> tauto
  have := card_union_le (lowBucket σ S j ∪ cBucket σ S j ∪ hBucket σ S j) (Fwd σ S j)
  have := card_union_le (lowBucket σ S j ∪ cBucket σ S j) (hBucket σ S j)
  have := card_union_le (lowBucket σ S j) (cBucket σ S j)
  have := card_le_card hsub
  omega

/-- Lemmas 4.6–4.7: `|C_j| ≤ |D_{3,j}|`. -/
theorem cBucket_le_D3 (σ : Setup) (hB : BCard σ) (hLF : LabelFacts σ)
    (S : Finset (V × V)) (hS : IsCover (G σ) S) (j : Fin s) :
    #(cBucket σ S j) ≤ #(D3 σ S j) := by
  have hm : ∀ c ∈ cBucket σ S j, 6 ≤ #((D3 σ S j).bipartiteAbove (R3 σ) c) := by
    rintro ⟨⟨x1, k1⟩, x2, k2⟩ hc
    rw [cBucket, mem_filter] at hc
    obtain ⟨hcL, hu1, hv1⟩ := hc
    obtain ⟨hk1, hck, hcS, -, -⟩ := mem_LiveMH.1 hcL
    obtain ⟨hk12, lp, hlp, hx2⟩ := MH_label hck
    simp only at hk1 hk12 hx2 hu1 hv1
    subst k1
    subst k2
    subst x2
    have hin : K ≤ inD σ S j (x1, j) := (mem_filter.1 hu1).2.2.1
    have hout : K ≤ outD σ S j (x1 + gen (σ.par lp.1) lp.2, j) := (mem_filter.1 hv1).2.2.2
    refine le_trans (by decide : 6 ≤ K - b) (le_of_cover (hin.trans (in_avoid σ hB S j (x1, j) lp.1))
      (fun d : V × V => (d.2, (x1, j))) ?_)
    rintro ⟨⟨x0, k0⟩, y, ky⟩ he
    rw [mem_filter] at he
    obtain ⟨heL, he2, hex⟩ := he
    simp only [Prod.mk.injEq] at he2
    obtain ⟨hy, hky⟩ := he2
    subst y
    subst ky
    obtain ⟨-, hek, heS, -, -⟩ := mem_LiveMH.1 heL
    obtain ⟨hk0, l1, hl1, hx1⟩ := MH_label hek
    simp only at hk0 hx1
    subst k0
    subst x1
    have h1p : l1.1 ≠ lp.1 := fun h => hex ⟨l1.2, hl1, by rw [← h]⟩
    obtain ⟨f, hfL, hf1, hfa, hfb⟩ := succ_avoid2 σ hB S j _ lp.1 l1.1 hout
    obtain ⟨⟨z, kz⟩, x3, k3⟩ := f
    simp only [Prod.mk.injEq] at hf1
    obtain ⟨hz, hkz⟩ := hf1
    subst z
    subst kz
    obtain ⟨-, hfk, hfS, -, -⟩ := mem_LiveMH.1 hfL
    obtain ⟨hk3, l3, hl3, hx3⟩ := MH_label hfk
    simp only at hk3 hx3
    subst k3
    subst x3
    have h3p : l3.1 ≠ lp.1 := fun h => hfa ⟨l3.2, hl3, by rw [← h]⟩
    have h31 : l3.1 ≠ l1.1 := fun h => hfb ⟨l3.2, hl3, by rw [← h]⟩
    obtain ⟨hdS, hZ⟩ := z3_close hLF hS hl1 hlp hl3 h1p h31.symm h3p.symm heS hcS hfS
    exact ⟨_, (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨hdS, hZ, rfl⟩,
      l1, lp, l3, hl1, hlp, hl3, h1p, h31.symm, h3p.symm, rfl, rfl⟩, rfl⟩
  have hn : ∀ d ∈ D3 σ S j, #((cBucket σ S j).bipartiteBelow (R3 σ) d) ≤ 6 := by
    intro d hd
    obtain ⟨-, ⟨-, A, hA3, hAadm, hAsum⟩, -⟩ := mem_filter.1 hd
    have hlsA : lsum σ A = d.1.1 - d.2.1 := by rw [hAsum]; abel
    calc #((cBucket σ S j).bipartiteBelow (R3 σ) d)
        ≤ #(A.offDiag.image fun p : Lab × Lab =>
            ((d.2.1 + gen (σ.par p.1.1) p.1.2, d.2.2),
              (d.2.1 + gen (σ.par p.1.1) p.1.2 + gen (σ.par p.2.1) p.2.2, d.2.2))) := by
          apply card_le_card
          intro c hc
          obtain ⟨-, l1, l2, l3, h1, h2, h3, h12, h13, h23, hd1, rfl⟩ := (mem_bipartiteBelow _).1 hc
          have hAeq : ({l1, l2, l3} : Finset Lab) = A :=
            hLF.1 _ _ (adm3 h1 h2 h3 h12 h13 h23) hAadm
              (by rw [lsum_triple σ h12 h13 h23, hlsA, hd1]; abel)
          refine mem_image.2 ⟨(l1, l2), mem_offDiag.2 ⟨?_, ?_, ne_of_apply_ne Prod.fst h12⟩, rfl⟩
          · rw [← hAeq]; simp
          · rw [← hAeq]; simp
      _ ≤ #A.offDiag := card_image_le
      _ = 6 := by rw [offDiag_card, hA3]
  have key := card_mul_le_card_mul (r := R3 σ) (hm := hm) (hn := hn)
  omega

/-- Lemmas 4.8–4.9: `|H_j| ≤ |D_{2,j}|`. -/
theorem hBucket_le_D2 (σ : Setup) (hB : BCard σ) (hLF : LabelFacts σ)
    (S : Finset (V × V)) (hS : IsCover (G σ) S) (j : Fin s) :
    #(hBucket σ S j) ≤ #(D2 σ S j) := by
  have hm : ∀ h ∈ hBucket σ S j, 4 ≤ #((D2 σ S j).bipartiteAbove (R2 σ) h) := by
    rintro ⟨⟨x1, k1⟩, x2, k2⟩ hh
    rw [hBucket, mem_filter] at hh
    obtain ⟨hhL, ⟨hk12, i, hi, ch, hch, hx2⟩, hcls⟩ := hh
    obtain ⟨hk1, -, hhS, -, hvlive⟩ := mem_LiveMH.1 hhL
    simp only at hk1 hk12 hx2 hcls hvlive
    subst k1
    subst k2
    subst x2
    rcases hcls with ⟨-, hv1⟩ | ⟨hu1, -⟩
    · -- classes (0,1): extend forwards from the head
      have hout : K ≤ outD σ S j (x1 + gen (σ.par i) ch, j) := (mem_filter.1 hv1).2.2.2
      refine le_trans (by decide : 4 ≤ K - b) (le_of_cover
        (hout.trans (out_avoid σ hB S j (x1 + gen (σ.par i) ch, j) i))
        (fun d : V × V => ((x1 + gen (σ.par i) ch, j), (d.1.1, j))) ?_)
      rintro ⟨⟨z, kz⟩, x3, k3⟩ hf
      rw [mem_filter] at hf
      obtain ⟨hfL, hf1, hfx⟩ := hf
      simp only [Prod.mk.injEq] at hf1
      obtain ⟨hz, hkz⟩ := hf1
      subst z
      subst kz
      obtain ⟨-, hfk, hfS, -, hwlive⟩ := mem_LiveMH.1 hfL
      obtain ⟨hk3, l2, hl2, hx3⟩ := MH_label hfk
      simp only at hk3 hx3 hwlive
      subst k3
      subst x3
      have h2i : l2.1 ≠ i := fun h => hfx ⟨l2.2, hl2, by rw [← h]⟩
      obtain ⟨w, hwL, hwS⟩ := hwlive
      obtain ⟨hdS, hZ⟩ := z2_close (l1 := (i, ch)) hLF hS hch hl2 (fun h => h2i h.symm)
        (Or.inl hi) hwL hhS hfS hwS
      exact ⟨(w, (x1, j)), (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨hdS, hZ, rfl⟩,
        (i, ch), l2, hch, hl2, (fun h => h2i h.symm), hwL.1.symm, Or.inl rfl⟩,
        Prod.ext rfl (Prod.ext hwL.1.symm rfl)⟩
    · -- classes (1,2): extend backwards from the tail
      have hin : K ≤ inD σ S j (x1, j) := (mem_filter.1 hu1).2.2.1
      refine le_trans (by decide : 4 ≤ K - b) (le_of_cover
        (hin.trans (in_avoid σ hB S j (x1, j) i))
        (fun d : V × V => (d.2, (x1, j))) ?_)
      rintro ⟨⟨x0, k0⟩, y, ky⟩ he
      rw [mem_filter] at he
      obtain ⟨heL, he2, hex⟩ := he
      simp only [Prod.mk.injEq] at he2
      obtain ⟨hy, hky⟩ := he2
      subst y
      subst ky
      obtain ⟨-, hek, heS, -, -⟩ := mem_LiveMH.1 heL
      obtain ⟨hk0, l0, hl0, hx1⟩ := MH_label hek
      simp only at hk0 hx1
      subst k0
      subst x1
      have h0i : l0.1 ≠ i := fun h => hex ⟨l0.2, hl0, by rw [← h]⟩
      obtain ⟨w, hwL, hwS⟩ := hvlive
      obtain ⟨hdS, hZ⟩ := z2_close (l2 := (i, ch)) hLF hS hl0 hch h0i (Or.inr hi) hwL heS hhS hwS
      exact ⟨_, (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨hdS, hZ, rfl⟩,
        l0, (i, ch), hl0, hch, h0i, hwL.1.symm, Or.inr rfl⟩, rfl⟩
  have hn : ∀ d ∈ D2 σ S j, #((hBucket σ S j).bipartiteBelow (R2 σ) d) ≤ 4 := by
    intro d hd
    obtain ⟨-, ⟨-, A, hA2, hAadm, -, hAsum⟩, -⟩ := mem_filter.1 hd
    have hlsA : lsum σ A = d.1.1 - d.2.1 := by rw [hAsum]; abel
    calc #((hBucket σ S j).bipartiteBelow (R2 σ) d)
        ≤ #((A.offDiag.image fun p : Lab × Lab =>
              (d.2, (d.2.1 + gen (σ.par p.1.1) p.1.2, d.2.2))) ∪
            (A.offDiag.image fun p : Lab × Lab =>
              ((d.2.1 + gen (σ.par p.1.1) p.1.2, d.2.2),
                (d.2.1 + gen (σ.par p.1.1) p.1.2 + gen (σ.par p.2.1) p.2.2, d.2.2)))) := by
          apply card_le_card
          intro h hh
          obtain ⟨-, l1, l2, h1, h2, h12, hd1, hh⟩ := (mem_bipartiteBelow _).1 hh
          have hAeq : ({l1, l2} : Finset Lab) = A :=
            hLF.1 _ _ (adm2 h1 h2 h12) hAadm (by rw [lsum_pair σ h12, hlsA, hd1]; abel)
          have hmem : (l1, l2) ∈ A.offDiag := by
            refine mem_offDiag.2 ⟨?_, ?_, ne_of_apply_ne Prod.fst h12⟩
            · rw [← hAeq]; simp
            · rw [← hAeq]; simp
          rcases hh with rfl | rfl
          · exact mem_union.2 (Or.inl (mem_image.2 ⟨(l1, l2), hmem, rfl⟩))
          · exact mem_union.2 (Or.inr (mem_image.2 ⟨(l1, l2), hmem, rfl⟩))
      _ ≤ #A.offDiag + #A.offDiag :=
          (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
      _ = 4 := by rw [offDiag_card, hA2]
  have key := card_mul_le_card_mul (r := R2 σ) (hm := hm) (hn := hn)
  omega

/-- Lemma 4.10 (first part). -/
theorem charging (σ : Setup) (hF : FieldCard) (hB : BCard σ) (hLF : LabelFacts σ) :
    ChargingBound σ := by
  intro S hS j
  have h1 := buckets_cover σ hLF S j
  have h2 := lowBucket_card σ hF S j
  have h3 := cBucket_le_D3 σ hB hLF S hS j
  have h4 := hBucket_le_D2 σ hB hLF S hS j
  generalize (K - 1) * nV = M at h2 ⊢
  omega

#print axioms lowBucket_card
#print axioms buckets_cover
#print axioms cBucket_le_D3
#print axioms hBucket_le_D2
#print axioms charging

end YusterC4
