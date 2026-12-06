module

public import Tuza32.Anchored

@[expose] public section

/-!
# P(10) and P(11) from the anchored averaging (explicit designs)

Anchor `x` (a vertex in the most cyclic triples, after reversing `T` if needed so that
`a = d⁺(x) ≥ b = d⁻(x)`). Vertex classes: `x` (0), `O = N⁺(x)` (1), `I = N⁻(x)` (2). Label classes:
label `n - 1` (0), labels `< a` (1), the rest (2). Blocks: the anchored triangles `{n-1, p, p'}` on a
matching inside each side (always transitive), and an explicit design on labels `0..n-2`.
`y j` counts the cyclic 3-sets avoiding `x` with `j` vertices in `O`; a design triangle with `j`
labels below `a` has transitive fraction at least `1 - y j / (C(a,j) C(b,3-j))`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- Vertex classes for the anchor `x`: `x` (0), out-neighbours (1), in-neighbours (2). -/
def colA (adj : Fin n → Fin n → Prop) (x v : Fin n) : Fin 3 :=
  if v = x then 0 else if adj x v then 1 else 2

/-- Label classes: label `n - 1` (0), labels `< a` (1), the other labels (2). -/
def labA (n a : ℕ) (v : Fin n) : Fin 3 :=
  if v.val + 1 = n then 0 else if v.val < a then 1 else 2

/-- `y_j`: cyclic 3-sets avoiding `x` with exactly `j` out-neighbours of `x`. -/
def yA (adj : Fin n → Fin n → Prop) (x : Fin n) (j : ℕ) : ℕ :=
  ((cycSets adj).filter fun S => x ∉ S ∧ (S.filter fun v => adj x v).card = j).card

/-- Block codes: `j < 4` a design triangle with `j` labels in class 1; `4`, `5` an anchored
triangle with its other two labels in class 1, resp. class 2. -/
def profOf (c : Fin 6) : Fin 3 → ℕ :=
  ![![0, 0, 3], ![0, 1, 2], ![0, 2, 1], ![0, 3, 0], ![1, 2, 0], ![1, 0, 2]] c


/-- `C(a,j) C(n-1-a, 3-j)`: the number of 3-sets avoiding the anchor with `j` vertices in `O`. -/
def NA (n a j : ℕ) : ℕ := a.choose j * (n - 1 - a).choose (3 - j)

/-- Lower bound on the transitive fraction of a block of each code. -/
def lbc (adj : Fin n → Fin n → Prop) (x : Fin n) (n a : ℕ) (c : Fin 6) : ℚ :=
  ![1 - (yA adj x 0 : ℚ) / (NA n a 0 : ℚ), 1 - (yA adj x 1 : ℚ) / (NA n a 1 : ℚ),
    1 - (yA adj x 2 : ℚ) / (NA n a 2 : ℚ), 1 - (yA adj x 3 : ℚ) / (NA n a 3 : ℚ), 1, 1] c

lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp

lemma colA_eq_zero {x v : Fin n} : colA adj x v = 0 ↔ v = x := by
  unfold colA; split_ifs <;> simp_all

lemma colA_eq_one (hT : IsTournament adj) {x v : Fin n} : colA adj x v = 1 ↔ adj x v := by
  unfold colA
  split_ifs with h1 h2
  · subst h1; simp [hT.irrefl]
  · simp [h2]
  · simp [h2]

lemma colA_eq_two {x v : Fin n} : colA adj x v = 2 ↔ v ≠ x ∧ ¬ adj x v := by
  unfold colA; split_ifs <;> simp_all

lemma colA_card (hT : IsTournament adj) (x : Fin n) (c : Fin 3) :
    (univ.filter fun v => colA adj x v = c).card = ![1, outdeg adj x, n - 1 - outdeg adj x] c := by
  have h0 : (univ.filter fun v => colA adj x v = 0) = {x} := by
    ext v; simp [colA_eq_zero]
  have h1 : (univ.filter fun v => colA adj x v = 1) = univ.filter fun v => adj x v := by
    ext v; simp [colA_eq_one hT]
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
    (f := colA adj x) (fun _ _ => mem_univ _)
  rw [Fin.sum_univ_three, h0, h1, card_univ, Fintype.card_fin, card_singleton] at hsum
  rcases fin3_cases c with rfl | rfl | rfl
  · simp [h0]
  · simp [h1, outdeg]
  · show _ = n - 1 - outdeg adj x
    unfold outdeg
    omega

lemma respA (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (hlab : ∀ c : Fin 3, (univ.filter fun v => labA n a v = c).card = ![1, a, n - 1 - a] c) :
    ∃ σ0, Resp (colA adj x) (labA n a) σ0 :=
  exists_perm_fibers _ _ fun c => by rw [hlab c, colA_card hT x c, hx]

lemma sum_profile (col : Fin n → Fin 3) (S : Finset (Fin n)) :
    S.card = (S.filter fun v => col v = 0).card + (S.filter fun v => col v = 1).card +
      (S.filter fun v => col v = 2).card := by
  rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _),
    Fin.sum_univ_three]

lemma typeFrac_eq_one {κ : Type*} [DecidableEq κ] {col lab : Fin n → κ} {B : Finset (Fin n)}
    (hne : (typeSets col lab B).Nonempty)
    (hall : ∀ S ∈ typeSets col lab B, S ∈ transSets adj) : typeFrac adj col lab B = 1 := by
  rw [typeFrac, filter_true_of_mem hall]
  have : ((typeSets col lab B).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
  exact div_self this

lemma mem_transSets_of {a b c : Fin n} (h1 : adj a b) (h2 : adj b c) (h3 : adj a c) :
    ({a, b, c} : Finset (Fin n)) ∈ transSets adj :=
  mem_image.2 ⟨(a, b, c), mem_filter.2 ⟨mem_univ _, And.intro h1 (And.intro h2 h3)⟩, rfl⟩

/-- A 3-set made of the anchor and two vertices on one side is transitive. -/
lemma anch_trans (hT : IsTournament adj) {x : Fin n} {S : Finset (Fin n)} (side : Fin 3)
    (hside : side = 1 ∨ side = 2)
    (h0 : (S.filter fun v => colA adj x v = 0).card = 1)
    (h1 : (S.filter fun v => colA adj x v = side).card = 2)
    (h2 : ∀ v ∈ S, colA adj x v = 0 ∨ colA adj x v = side) : S ∈ transSets adj := by
  obtain ⟨u, w, huw, hUW⟩ := card_eq_two.1 h1
  have hmem : ∀ v, v ∈ S ∧ colA adj x v = side ↔ v = u ∨ v = w := fun v => by
    have := congrArg (v ∈ ·) hUW
    simpa using this
  have hu := (hmem u).2 (Or.inl rfl)
  have hw := (hmem w).2 (Or.inr rfl)
  have hxS : x ∈ S := by
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < (S.filter fun v => colA adj x v = 0).card)
    rw [mem_filter, colA_eq_zero] at hv
    rw [← hv.2]; exact hv.1
  have hS : S = {x, u, w} := by
    ext v
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hv
      rcases h2 v hv with h | h
      · exact Or.inl (colA_eq_zero.1 h)
      · exact Or.inr ((hmem v).1 ⟨hv, h⟩)
    · rintro (rfl | rfl | rfl)
      · exact hxS
      · exact hu.1
      · exact hw.1
  rw [hS]
  rcases hside with rfl | rfl
  · have hxu := (colA_eq_one hT).1 hu.2
    have hxw := (colA_eq_one hT).1 hw.2
    by_cases h : adj u w
    · exact mem_transSets_of hxu h hxw
    · have h' : adj w u := (hT.tour w u (Ne.symm huw)).2 h
      have e : ({x, u, w} : Finset (Fin n)) = {x, w, u} := by
        ext; simp only [mem_insert, mem_singleton]; tauto
      rw [e]; exact mem_transSets_of hxw h' hxu
  · obtain ⟨hux, hxu⟩ := colA_eq_two.1 hu.2
    obtain ⟨hwx, hxw⟩ := colA_eq_two.1 hw.2
    have hux' : adj u x := (hT.tour u x hux).2 hxu
    have hwx' : adj w x := (hT.tour w x hwx).2 hxw
    by_cases h : adj u w
    · have e : ({x, u, w} : Finset (Fin n)) = {u, w, x} := by
        ext; simp only [mem_insert, mem_singleton]; tauto
      rw [e]; exact mem_transSets_of h hwx' hux'
    · have h' : adj w u := (hT.tour w u (Ne.symm huw)).2 h
      have e : ({x, u, w} : Finset (Fin n)) = {w, u, x} := by
        ext; simp only [mem_insert, mem_singleton]; tauto
      rw [e]; exact mem_transSets_of h' hux' hwx'

/-- A design triangle with `j` labels in class 1 has transitive fraction at least
`1 - y_j / (C(a,j) C(b,3-j))`. -/
lemma frac_design (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (σ0 : Equiv.Perm (Fin n)) (hσ0 : Resp (colA adj x) (labA n a) σ0)
    (B : Finset (Fin n)) (j : ℕ) (hj3 : j ≤ 3)
    (hp : ∀ c, (B.filter fun v => labA n a v = c).card = ![0, j, 3 - j] c) :
    1 - (yA adj x j : ℚ) / (NA n a j : ℚ) ≤ typeFrac adj (colA adj x) (labA n a) B := by
  set TS := typeSets (colA adj x) (labA n a) B with hTS
  have hprof : ∀ S ∈ TS, (S.filter fun v => colA adj x v = 0).card = 0 ∧
      (S.filter fun v => colA adj x v = 1).card = j ∧
      (S.filter fun v => colA adj x v = 2).card = 3 - j := by
    intro S hS
    have h := (mem_filter.1 hS).2
    exact ⟨(h 0).trans (hp 0), (h 1).trans (hp 1), (h 2).trans (hp 2)⟩
  have hS0 : B.image σ0 ∈ TS := mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 B⟩
  set O := univ.filter fun v => adj x v with hOdef
  set I := univ.filter fun v => colA adj x v = 2 with hIdef
  have hO : O.card = a := hx
  have hI : I.card = n - 1 - a := by
    have := colA_card hT x 2
    rw [hx] at this
    exact this
  -- the type is realised, so `N > 0`
  have hNpos : 0 < NA n a j := by
    obtain ⟨-, h1, h2⟩ := hprof _ hS0
    have hja : j ≤ a := by
      rw [← h1, ← hO]
      apply card_le_card
      intro v hv
      exact mem_filter.2 ⟨mem_univ _, (colA_eq_one hT).1 (mem_filter.1 hv).2⟩
    have hjb : 3 - j ≤ n - 1 - a := by
      rw [← h2, ← hI]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    exact Nat.mul_pos (Nat.choose_pos hja) (Nat.choose_pos hjb)
  -- `N ≤ |TS|`: a `j`-subset of `O` and a `(3-j)`-subset of `I` give a set of the type
  have hN : NA n a j ≤ TS.card := by
    rw [NA, ← hI, ← hO, ← card_powersetCard, ← card_powersetCard, ← card_product]
    have hsplit : ∀ p ∈ powersetCard j O ×ˢ powersetCard (3 - j) I,
        ((p.1 ∪ p.2).filter fun v => colA adj x v = 0) = ∅ ∧
        ((p.1 ∪ p.2).filter fun v => colA adj x v = 1) = p.1 ∧
        ((p.1 ∪ p.2).filter fun v => colA adj x v = 2) = p.2 := by
      intro p hp'
      obtain ⟨hA, hC⟩ := mem_product.1 hp'
      rw [mem_powersetCard] at hA hC
      have hAc : ∀ v ∈ p.1, colA adj x v = 1 := fun v hv =>
        (colA_eq_one hT).2 (mem_filter.1 (hA.1 hv)).2
      have hCc : ∀ v ∈ p.2, colA adj x v = 2 := fun v hv => (mem_filter.1 (hC.1 hv)).2
      simp only [filter_union]
      refine ⟨?_, ?_, ?_⟩
      · rw [filter_false_of_mem (fun v hv => by rw [hAc v hv]; decide),
          filter_false_of_mem (fun v hv => by rw [hCc v hv]; decide), union_empty]
      · rw [filter_true_of_mem hAc, filter_false_of_mem (fun v hv => by rw [hCc v hv]; decide),
          union_empty]
      · rw [filter_false_of_mem (fun v hv => by rw [hAc v hv]; decide),
          filter_true_of_mem hCc, empty_union]
    refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) ?_ ?_
    · intro p hp'
      have hp' : p ∈ powersetCard j O ×ˢ powersetCard (3 - j) I := by simpa using hp'
      obtain ⟨e0, e1, e2⟩ := hsplit p hp'
      obtain ⟨hA, hC⟩ := mem_product.1 hp'
      rw [mem_powersetCard] at hA hC
      have hmem : p.1 ∪ p.2 ∈ TS := by
        refine mem_filter.2 ⟨mem_univ _, fun c => ?_⟩
        refine Eq.trans ?_ (hp c).symm
        rcases fin3_cases c with rfl | rfl | rfl
        · rw [e0, card_empty]; rfl
        · rw [e1, hA.2]; rfl
        · rw [e2, hC.2]; rfl
      simpa using hmem
    · intro p hp' q hq' hpq
      have hp' : p ∈ powersetCard j O ×ˢ powersetCard (3 - j) I := by simpa using hp'
      have hq' : q ∈ powersetCard j O ×ˢ powersetCard (3 - j) I := by simpa using hq'
      obtain ⟨-, p1, p2⟩ := hsplit p hp'
      obtain ⟨-, q1, q2⟩ := hsplit q hq'
      have hpq' : p.1 ∪ p.2 = q.1 ∪ q.2 := hpq
      rw [hpq'] at p1 p2
      exact Prod.ext (p1.symm.trans q1) (p2.symm.trans q2)
  -- the non-transitive sets of the type are cyclic 3-sets counted by `y_j`
  have hTN : (TS.filter fun S => S ∉ transSets adj).card ≤ yA adj x j := by
    apply card_le_card
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    obtain ⟨h0, h1, h2⟩ := hprof S hS1
    have hc : S.card = 3 := by rw [sum_profile (colA adj x) S, h0, h1, h2]; omega
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, hS2⟩, ?_, ?_⟩
    · intro hxS
      have : x ∈ S.filter fun v => colA adj x v = 0 := mem_filter.2 ⟨hxS, colA_eq_zero.2 rfl⟩
      rw [card_eq_zero.1 h0] at this
      simp at this
    · rw [← h1]; congr 1; ext v; simp [colA_eq_one hT]
  have hsplit : (TS.filter fun S => S ∈ transSets adj).card +
      (TS.filter fun S => S ∉ transSets adj).card = TS.card := card_filter_add_card_filter_not _
  have hTSpos : (0 : ℚ) < TS.card := by exact_mod_cast hNpos.trans_le hN
  have hNq : (0 : ℚ) < NA n a j := by exact_mod_cast hNpos
  have hNle : (NA n a j : ℚ) ≤ TS.card := by exact_mod_cast hN
  have hTNq : ((TS.filter fun S => S ∉ transSets adj).card : ℚ) ≤ yA adj x j := by
    exact_mod_cast hTN
  have hsq : ((TS.filter fun S => S ∈ transSets adj).card : ℚ) +
      (TS.filter fun S => S ∉ transSets adj).card = TS.card := by exact_mod_cast hsplit
  have hy0 : (0 : ℚ) ≤ yA adj x j := Nat.cast_nonneg _
  rw [typeFrac, ← hTS]
  set TF := ((TS.filter fun S => S ∈ transSets adj).card : ℚ)
  set TN := ((TS.filter fun S => S ∉ transSets adj).card : ℚ)
  have hTSne : (TS.card : ℚ) ≠ 0 := hTSpos.ne'
  have hTN0 : 0 ≤ TN := Nat.cast_nonneg _
  have key : TN / TS.card ≤ (yA adj x j : ℚ) / NA n a j := calc
    TN / TS.card ≤ (yA adj x j : ℚ) / TS.card := by gcongr
    _ ≤ (yA adj x j : ℚ) / NA n a j := by gcongr
  have e : TF / TS.card = 1 - TN / TS.card := by
    rw [eq_sub_iff_add_eq, ← add_div, hsq, div_self hTSne]
  rw [e]
  linarith

lemma frac_ge_lbc (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (σ0 : Equiv.Perm (Fin n)) (hσ0 : Resp (colA adj x) (labA n a) σ0)
    (B : Finset (Fin n)) (c : Fin 6)
    (hp : ∀ k, (B.filter fun v => labA n a v = k).card = profOf c k) :
    lbc adj x n a c ≤ typeFrac adj (colA adj x) (labA n a) B := by
  have hne : (typeSets (colA adj x) (labA n a) B).Nonempty :=
    ⟨_, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 B⟩⟩
  have hanch : ∀ side : Fin 3, (side = 1 ∨ side = 2) →
      (B.filter fun v => labA n a v = 0).card = 1 →
      (B.filter fun v => labA n a v = side).card = 2 →
      (∀ k, k ≠ 0 → k ≠ side → (B.filter fun v => labA n a v = k).card = 0) →
      typeFrac adj (colA adj x) (labA n a) B = 1 := by
    intro side hside b0 b1 bo
    refine typeFrac_eq_one hne fun S hS => ?_
    have h := (mem_filter.1 hS).2
    refine anch_trans hT side hside ((h 0).trans b0) ((h side).trans b1) fun v hv => ?_
    by_contra hc
    push_neg at hc
    have hz := h (colA adj x v)
    rw [bo _ hc.1 hc.2] at hz
    have : v ∈ S.filter fun w => colA adj x w = colA adj x v := mem_filter.2 ⟨hv, rfl⟩
    rw [card_eq_zero.1 hz] at this
    simp at this
  fin_cases c
  · simpa [lbc] using frac_design hT hx σ0 hσ0 B 0 (by norm_num)
      fun k => (hp k).trans (by fin_cases k <;> rfl)
  · simpa [lbc] using frac_design hT hx σ0 hσ0 B 1 (by norm_num)
      fun k => (hp k).trans (by fin_cases k <;> rfl)
  · simpa [lbc] using frac_design hT hx σ0 hσ0 B 2 (by norm_num)
      fun k => (hp k).trans (by fin_cases k <;> rfl)
  · simpa [lbc] using frac_design hT hx σ0 hσ0 B 3 (by norm_num)
      fun k => (hp k).trans (by fin_cases k <;> rfl)
  · rw [hanch 1 (Or.inl rfl) ((hp 0).trans rfl) ((hp 1).trans rfl) (fun k h0 h1 => by
      refine (hp k).trans ?_; rcases fin3_cases k with rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
      · rfl)]
    simp [lbc]
  · rw [hanch 2 (Or.inr rfl) ((hp 0).trans rfl) ((hp 2).trans rfl) (fun k h0 h2 => by
      refine (hp k).trans ?_; rcases fin3_cases k with rfl | rfl | rfl
      · exact absurd rfl h0
      · rfl
      · exact absurd rfl h2)]
    simp [lbc]

/-- One anchored design: a packing at least the sum of the per-block lower bounds. -/
theorem case_bound (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (hlab : ∀ c : Fin 3, (univ.filter fun v => labA n a v = c).card = ![1, a, n - 1 - a] c)
    {k : ℕ} (B : Fin k → Finset (Fin n)) (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (code : Fin k → Fin 6)
    (hcode : ∀ i c, ((B i).filter fun v => labA n a v = c).card = profOf (code i) c) :
    ∃ P, IsPacking adj P ∧ ∑ i, lbc adj x n a (code i) ≤ (P.card : ℚ) := by
  obtain ⟨σ0, hσ0⟩ := respA hT hx hlab
  obtain ⟨σ, -, P, hP, -, hc⟩ := theoremP hT B hB univ (fun _ => 0)
    (fun i hi => absurd (mem_univ i) hi) (colA adj x) (labA n a) ⟨σ0, hσ0⟩
  refine ⟨P, hP, ?_⟩
  have h1 := Int.ceil_le.1 hc
  simp only [compl_univ, sum_empty, zero_add, Int.cast_natCast] at h1
  exact (sum_le_sum fun i _ => frac_ge_lbc hT hx σ0 hσ0 (B i) (code i) (hcode i)).trans h1

/-- `y_0 + y_1 + y_2 + y_3 + c_x = c`. -/
lemma sum_yA (x : Fin n) :
    yA adj x 0 + yA adj x 1 + yA adj x 2 + yA adj x 3 + (cycAt adj x).card =
      (cycSets adj).card := by
  have e1 : ((cycSets adj).filter fun S => x ∈ S).card +
      ((cycSets adj).filter fun S => x ∉ S).card = (cycSets adj).card :=
    card_filter_add_card_filter_not _
  have e2 := card_eq_sum_card_fiberwise (s := (cycSets adj).filter fun S => x ∉ S)
    (t := range 4) (f := fun S => (S.filter fun v => adj x v).card) (by
      intro S hS
      have h3 := (mem_powersetCard.1 (mem_filter.1 (mem_filter.1 hS).1).1).2
      have := card_filter_le S (fun v => adj x v)
      show (S.filter fun v => adj x v).card ∈ range 4
      exact mem_range.2 (by omega))
  simp only [sum_range_succ, sum_range_zero, zero_add, filter_filter] at e2
  simp only [yA, cycAt]
  omega

/-- For an anchor in the most cyclic triples, `n ∑ y_j ≤ (n - 3)(C(n,3) - t_min(n))`. -/
lemma ybound (hT : IsTournament adj) {x : Fin n}
    (hmax : ∀ z, (cycAt adj z).card ≤ (cycAt adj x).card) (hn : 3 ≤ n) :
    (n : ℚ) * (yA adj x 0 + yA adj x 1 + yA adj x 2 + yA adj x 3) ≤
      ((n : ℚ) - 3) * ((n.choose 3 : ℚ) - tMin n) := by
  have h1 : ((yA adj x 0 + yA adj x 1 + yA adj x 2 + yA adj x 3 + (cycAt adj x).card : ℕ) : ℚ) =
      (cycSets adj).card := by exact_mod_cast sum_yA x
  have h2 : ((3 * (cycSets adj).card : ℕ) : ℚ) ≤ (n * (cycAt adj x).card : ℕ) := by
    exact_mod_cast three_mul_le_of_max hmax
  have h3 : (((cycSets adj).card + ttCount adj : ℕ) : ℚ) = (n.choose 3 : ℕ) := by
    exact_mod_cast card_cycSets hT
  have h4 := ttCount_ge_tMin hT
  push_cast at h1 h2 h3
  have hn' : (0 : ℚ) ≤ n - 3 := by
    have : (3 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have h5 : ((n : ℚ) - 3) * (cycSets adj).card ≤ ((n : ℚ) - 3) * ((n.choose 3 : ℚ) - tMin n) :=
    mul_le_mul_of_nonneg_left (by linarith) hn'
  nlinarith

/-- Blocks for `n = 10`, `a = 5`: the anchored triangles, then the design. -/
def B10_5 : Fin 13 → Finset (Fin 10) :=
  ![{9, 0, 1}, {9, 2, 3}, {9, 5, 6}, {9, 7, 8}, {1, 2, 4}, {1, 3, 6}, {0, 3, 8}, {0, 4, 7}, {0, 2, 6}, {3, 4, 5}, {1, 5, 7}, {2, 5, 8}, {4, 6, 8}]
def B10_5c : Fin 13 → Fin 6 :=
  ![4, 4, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]

/-- Blocks for `n = 10`, `a = 6`: the anchored triangles, then the design. -/
def B10_6 : Fin 13 → Finset (Fin 10) :=
  ![{9, 0, 1}, {9, 2, 3}, {9, 4, 5}, {9, 6, 7}, {3, 7, 8}, {1, 6, 8}, {0, 3, 4}, {3, 5, 6}, {0, 2, 7}, {1, 2, 5}, {2, 4, 6}, {1, 4, 7}, {0, 5, 8}]
def B10_6c : Fin 13 → Fin 6 :=
  ![4, 4, 4, 5, 1, 1, 3, 2, 2, 3, 2, 2, 2]

/-- Blocks for `n = 10`, `a = 7`: the anchored triangles, then the design. -/
def B10_7 : Fin 13 → Finset (Fin 10) :=
  ![{9, 0, 1}, {9, 2, 3}, {9, 4, 5}, {9, 7, 8}, {0, 4, 6}, {1, 2, 4}, {3, 5, 6}, {0, 3, 7}, {1, 5, 7}, {0, 2, 5}, {3, 4, 8}, {1, 6, 8}, {2, 6, 7}]
def B10_7c : Fin 13 → Fin 6 :=
  ![4, 4, 4, 5, 3, 3, 3, 2, 2, 3, 2, 2, 2]

/-- Blocks for `n = 10`, `a = 8`: the anchored triangles, then the design. -/
def B10_8 : Fin 13 → Finset (Fin 10) :=
  ![{9, 0, 1}, {9, 2, 3}, {9, 4, 5}, {9, 6, 7}, {1, 2, 6}, {0, 3, 7}, {1, 5, 7}, {0, 5, 6}, {3, 4, 6}, {2, 4, 7}, {0, 4, 8}, {2, 5, 8}, {1, 3, 8}]
def B10_8c : Fin 13 → Fin 6 :=
  ![4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2]

/-- Blocks for `n = 10`, `a = 9`: the anchored triangles, then the design. -/
def B10_9 : Fin 13 → Finset (Fin 10) :=
  ![{9, 0, 1}, {9, 2, 3}, {9, 4, 5}, {9, 6, 7}, {0, 3, 5}, {0, 4, 8}, {2, 5, 8}, {3, 7, 8}, {1, 6, 8}, {2, 4, 6}, {1, 3, 4}, {0, 2, 7}, {1, 5, 7}]
def B10_9c : Fin 13 → Fin 6 :=
  ![4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]

/-- Blocks for `n = 11`, `a = 5`, design 1: the anchored triangles, then the design. -/
def B11_5_1 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 5, 6}, {10, 7, 8}, {0, 5, 7}, {0, 6, 8}, {1, 5, 9}, {2, 5, 8}, {2, 6, 9}, {3, 6, 7}, {4, 7, 9}, {0, 3, 9}, {1, 2, 7}, {1, 3, 8}, {1, 4, 6}, {3, 4, 5}, {0, 2, 4}]
def B11_5_1c : Fin 17 → Fin 6 :=
  ![4, 4, 5, 5, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3]

/-- Blocks for `n = 11`, `a = 5`, design 2: the anchored triangles, then the design. -/
def B11_5_2 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 5, 6}, {10, 7, 8}, {5, 7, 9}, {0, 5, 8}, {1, 6, 7}, {2, 6, 8}, {3, 6, 9}, {4, 8, 9}, {0, 2, 9}, {0, 3, 7}, {0, 4, 6}, {1, 2, 5}, {1, 3, 8}, {2, 4, 7}, {3, 4, 5}]
def B11_5_2c : Fin 17 → Fin 6 :=
  ![4, 4, 5, 5, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2]

/-- Blocks for `n = 11`, `a = 6`: the anchored triangles, then the design. -/
def B11_6 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 4, 5}, {10, 6, 7}, {10, 8, 9}, {1, 3, 5}, {1, 2, 4}, {0, 2, 7}, {0, 3, 9}, {2, 5, 6}, {3, 4, 7}, {0, 5, 8}, {0, 4, 6}, {1, 6, 9}, {3, 6, 8}, {1, 7, 8}, {5, 7, 9}]
def B11_6c : Fin 17 → Fin 6 :=
  ![4, 4, 4, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]

/-- Blocks for `n = 11`, `a = 7`, design 1: the anchored triangles, then the design. -/
def B11_7_1 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 4, 5}, {10, 7, 8}, {3, 7, 9}, {6, 8, 9}, {1, 5, 9}, {0, 4, 8}, {5, 6, 7}, {0, 2, 7}, {2, 5, 8}, {1, 3, 8}, {1, 4, 7}, {2, 4, 9}, {1, 2, 6}, {0, 3, 5}, {3, 4, 6}]
def B11_7_1c : Fin 17 → Fin 6 :=
  ![4, 4, 4, 5, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]

/-- Blocks for `n = 11`, `a = 7`, design 2: the anchored triangles, then the design. -/
def B11_7_2 : Fin 16 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 4, 5}, {10, 7, 8}, {0, 7, 9}, {1, 8, 9}, {0, 2, 8}, {1, 3, 7}, {2, 4, 7}, {2, 6, 9}, {3, 5, 9}, {3, 6, 8}, {0, 3, 4}, {0, 5, 6}, {1, 2, 5}, {1, 4, 6}]
def B11_7_2c : Fin 16 → Fin 6 :=
  ![4, 4, 4, 5, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]

/-- Blocks for `n = 11`, `a = 8`: the anchored triangles, then the design. -/
def B11_8 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 4, 5}, {10, 6, 7}, {10, 8, 9}, {2, 5, 7}, {1, 3, 7}, {0, 3, 5}, {1, 2, 6}, {0, 4, 7}, {3, 4, 6}, {1, 5, 9}, {0, 6, 9}, {0, 2, 8}, {2, 4, 9}, {5, 6, 8}, {1, 4, 8}]
def B11_8c : Fin 17 → Fin 6 :=
  ![4, 4, 4, 4, 5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]

/-- Blocks for `n = 11`, `a = 9`: the anchored triangles, then the design. -/
def B11_9 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 4, 5}, {10, 6, 7}, {1, 4, 6}, {3, 5, 8}, {2, 4, 7}, {0, 4, 8}, {1, 3, 7}, {2, 5, 6}, {0, 5, 7}, {0, 3, 6}, {1, 2, 8}, {1, 5, 9}, {6, 8, 9}, {3, 4, 9}, {0, 2, 9}]
def B11_9c : Fin 17 → Fin 6 :=
  ![4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]

/-- Blocks for `n = 11`, `a = 10`: the anchored triangles, then the design. -/
def B11_10 : Fin 17 → Finset (Fin 11) :=
  ![{10, 0, 1}, {10, 2, 3}, {10, 4, 5}, {10, 6, 7}, {10, 8, 9}, {0, 3, 6}, {2, 5, 8}, {1, 2, 6}, {1, 3, 9}, {3, 5, 7}, {0, 2, 4}, {0, 5, 9}, {2, 7, 9}, {0, 7, 8}, {3, 4, 8}, {4, 6, 9}, {1, 4, 7}]
def B11_10c : Fin 17 → Fin 6 :=
  ![4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

/-- P(10) for an anchor with the most cyclic triples and `2 d⁺(x) ≥ 9`. -/
theorem main10 {adj : Fin 10 → Fin 10 → Prop} (hT : IsTournament adj) (x : Fin 10)
    (hmax : ∀ z, (cycAt adj z).card ≤ (cycAt adj x).card) (ha : 9 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ 10 ≤ P.card := by
  have hy := ybound hT hmax (by norm_num)
  rw [tMin_even (by decide), show (10 : ℕ).choose 3 = 120 by decide] at hy
  norm_num at hy
  have h0 : (0 : ℚ) ≤ yA adj x 0 := Nat.cast_nonneg _
  have h1 : (0 : ℚ) ≤ yA adj x 1 := Nat.cast_nonneg _
  have h2 : (0 : ℚ) ≤ yA adj x 2 := Nat.cast_nonneg _
  have h3 : (0 : ℚ) ≤ yA adj x 3 := Nat.cast_nonneg _
  have hle : outdeg adj x ≤ 9 := by have := outdeg_rev hT x; omega
  obtain ⟨a, hx⟩ : ∃ a, outdeg adj x = a := ⟨_, rfl⟩
  rw [hx] at ha hle
  rcases (by omega : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) with h | h | h | h | h <;> subst h
  · -- a = 5
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 5) hT hx (by decide +kernel) B10_5 (by decide +kernel)
      B10_5c (by decide +kernel)
    simp [Fin.sum_univ_succ, B10_5c, lbc, show NA 10 5 0 = 4 by decide, show NA 10 5 1 = 30 by decide, show NA 10 5 2 = 40 by decide, show NA 10 5 3 = 10 by decide] at hc0
    have : (9 : ℚ) < P0.card := by linarith
    have : 9 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 6
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 6) hT hx (by decide +kernel) B10_6 (by decide +kernel)
      B10_6c (by decide +kernel)
    simp [Fin.sum_univ_succ, B10_6c, lbc, show NA 10 6 0 = 1 by decide, show NA 10 6 1 = 18 by decide, show NA 10 6 2 = 45 by decide, show NA 10 6 3 = 20 by decide] at hc0
    have : (9 : ℚ) < P0.card := by linarith
    have : 9 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 7
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 7) hT hx (by decide +kernel) B10_7 (by decide +kernel)
      B10_7c (by decide +kernel)
    simp [Fin.sum_univ_succ, B10_7c, lbc, show NA 10 7 0 = 0 by decide, show NA 10 7 1 = 7 by decide, show NA 10 7 2 = 42 by decide, show NA 10 7 3 = 35 by decide] at hc0
    have : (9 : ℚ) < P0.card := by linarith
    have : 9 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 8
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 8) hT hx (by decide +kernel) B10_8 (by decide +kernel)
      B10_8c (by decide +kernel)
    simp [Fin.sum_univ_succ, B10_8c, lbc, show NA 10 8 0 = 0 by decide, show NA 10 8 1 = 0 by decide, show NA 10 8 2 = 28 by decide, show NA 10 8 3 = 56 by decide] at hc0
    have : (9 : ℚ) < P0.card := by linarith
    have : 9 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 9
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 9) hT hx (by decide +kernel) B10_9 (by decide +kernel)
      B10_9c (by decide +kernel)
    simp [Fin.sum_univ_succ, B10_9c, lbc, show NA 10 9 0 = 0 by decide, show NA 10 9 1 = 0 by decide, show NA 10 9 2 = 0 by decide, show NA 10 9 3 = 84 by decide] at hc0
    have : (9 : ℚ) < P0.card := by linarith
    have : 9 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩

/-- P(11) for an anchor with the most cyclic triples and `2 d⁺(x) ≥ 10`. -/
theorem main11 {adj : Fin 11 → Fin 11 → Prop} (hT : IsTournament adj) (x : Fin 11)
    (hmax : ∀ z, (cycAt adj z).card ≤ (cycAt adj x).card) (ha : 10 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ 13 ≤ P.card := by
  have hy := ybound hT hmax (by norm_num)
  rw [tMin_odd (by decide), show (11 : ℕ).choose 3 = 165 by decide] at hy
  norm_num at hy
  have h0 : (0 : ℚ) ≤ yA adj x 0 := Nat.cast_nonneg _
  have h1 : (0 : ℚ) ≤ yA adj x 1 := Nat.cast_nonneg _
  have h2 : (0 : ℚ) ≤ yA adj x 2 := Nat.cast_nonneg _
  have h3 : (0 : ℚ) ≤ yA adj x 3 := Nat.cast_nonneg _
  have hle : outdeg adj x ≤ 10 := by have := outdeg_rev hT x; omega
  obtain ⟨a, hx⟩ : ∃ a, outdeg adj x = a := ⟨_, rfl⟩
  rw [hx] at ha hle
  rcases (by omega : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10) with h | h | h | h | h | h <;> subst h
  · -- a = 5
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 5) hT hx (by decide +kernel) B11_5_1 (by decide +kernel)
      B11_5_1c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_5_1c, lbc, show NA 11 5 0 = 10 by decide, show NA 11 5 1 = 50 by decide, show NA 11 5 2 = 50 by decide, show NA 11 5 3 = 10 by decide] at hc0
    obtain ⟨P1, hP1, hc1⟩ := case_bound (adj := adj) (x := x) (a := 5) hT hx (by decide +kernel) B11_5_2 (by decide +kernel)
      B11_5_2c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_5_2c, lbc, show NA 11 5 0 = 10 by decide, show NA 11 5 1 = 50 by decide, show NA 11 5 2 = 50 by decide, show NA 11 5 3 = 10 by decide] at hc1
    have : (24 : ℚ) < P0.card + P1.card := by linarith
    have : 24 < P0.card + P1.card := by exact_mod_cast this
    by_cases h : 13 ≤ P0.card
    · exact ⟨P0, hP0, h⟩
    · exact ⟨P1, hP1, by omega⟩
  · -- a = 6
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 6) hT hx (by decide +kernel) B11_6 (by decide +kernel)
      B11_6c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_6c, lbc, show NA 11 6 0 = 4 by decide, show NA 11 6 1 = 36 by decide, show NA 11 6 2 = 60 by decide, show NA 11 6 3 = 20 by decide] at hc0
    have : (12 : ℚ) < P0.card := by linarith
    have : 12 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 7
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 7) hT hx (by decide +kernel) B11_7_1 (by decide +kernel)
      B11_7_1c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_7_1c, lbc, show NA 11 7 0 = 1 by decide, show NA 11 7 1 = 21 by decide, show NA 11 7 2 = 63 by decide, show NA 11 7 3 = 35 by decide] at hc0
    obtain ⟨P1, hP1, hc1⟩ := case_bound (adj := adj) (x := x) (a := 7) hT hx (by decide +kernel) B11_7_2 (by decide +kernel)
      B11_7_2c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_7_2c, lbc, show NA 11 7 0 = 1 by decide, show NA 11 7 1 = 21 by decide, show NA 11 7 2 = 63 by decide, show NA 11 7 3 = 35 by decide] at hc1
    have : (24 : ℚ) < P0.card + P1.card := by linarith
    have : 24 < P0.card + P1.card := by exact_mod_cast this
    by_cases h : 13 ≤ P0.card
    · exact ⟨P0, hP0, h⟩
    · exact ⟨P1, hP1, by omega⟩
  · -- a = 8
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 8) hT hx (by decide +kernel) B11_8 (by decide +kernel)
      B11_8c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_8c, lbc, show NA 11 8 0 = 0 by decide, show NA 11 8 1 = 8 by decide, show NA 11 8 2 = 56 by decide, show NA 11 8 3 = 56 by decide] at hc0
    have : (12 : ℚ) < P0.card := by linarith
    have : 12 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 9
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 9) hT hx (by decide +kernel) B11_9 (by decide +kernel)
      B11_9c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_9c, lbc, show NA 11 9 0 = 0 by decide, show NA 11 9 1 = 0 by decide, show NA 11 9 2 = 36 by decide, show NA 11 9 3 = 84 by decide] at hc0
    have : (12 : ℚ) < P0.card := by linarith
    have : 12 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩
  · -- a = 10
    obtain ⟨P0, hP0, hc0⟩ := case_bound (adj := adj) (x := x) (a := 10) hT hx (by decide +kernel) B11_10 (by decide +kernel)
      B11_10c (by decide +kernel)
    simp [Fin.sum_univ_succ, B11_10c, lbc, show NA 11 10 0 = 0 by decide, show NA 11 10 1 = 0 by decide, show NA 11 10 2 = 0 by decide, show NA 11 10 3 = 120 by decide] at hc0
    have : (12 : ℚ) < P0.card := by linarith
    have : 12 < P0.card := by exact_mod_cast this
    exact ⟨P0, hP0, by omega⟩

/-- **P(10)**: every tournament on 10 vertices has 10 arc-disjoint transitive triples. -/
theorem nuLB_ten : NuLB 10 10 := by
  intro adj hT
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun z => (cycAt adj z).card) univ_nonempty
  by_cases ha : 9 ≤ 2 * outdeg adj x
  · exact main10 hT x (fun z => hx z (mem_univ _)) ha
  · have hr := outdeg_rev hT x
    obtain ⟨P, hP, hc⟩ := main10 hT.rev x (fun z => by simpa only [cycAt_rev] using hx z (mem_univ _))
      (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', by omega⟩

/-- **P(11)**: every tournament on 11 vertices has 13 arc-disjoint transitive triples. -/
theorem nuLB_eleven : NuLB 11 13 := by
  intro adj hT
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun z => (cycAt adj z).card) univ_nonempty
  by_cases ha : 10 ≤ 2 * outdeg adj x
  · exact main11 hT x (fun z => hx z (mem_univ _)) ha
  · have hr := outdeg_rev hT x
    obtain ⟨P, hP, hc⟩ := main11 hT.rev x (fun z => by simpa only [cycAt_rev] using hx z (mem_univ _))
      (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', by omega⟩

end Tuza32

end
