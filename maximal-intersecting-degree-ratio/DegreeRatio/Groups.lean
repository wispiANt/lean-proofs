module

public import DegreeRatio.System

@[expose] public section

/-! The three-group construction. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Nat
namespace DegreeRatio
variable {U R : Type} [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R] {s : ℕ}

/-- Block, three groups of size `s`, and the remainder. -/
abbrev Ground (U R : Type) (s : ℕ) := U ⊕ ((Fin 3 × Fin s) ⊕ R)

/-- The trace on group `i`. -/
def grp (S : Finset (Ground U R s)) (i : Fin 3) : Finset (Fin s) := slice S.toRight.toLeft i

/-- The set with prescribed traces. -/
def mk (L : Finset U) (f : Fin 3 → Finset (Fin s)) (e : Finset R) : Finset (Ground U R s) :=
  disjSum L (disjSum (glue univ f) e)

@[simp] lemma mk_left (L : Finset U) (f : Fin 3 → Finset (Fin s)) (e : Finset R) :
    (mk L f e).toLeft = L := by simp [mk]
@[simp] lemma mk_grp (L : Finset U) (f : Fin 3 → Finset (Fin s)) (e : Finset R) (i : Fin 3) :
    grp (mk L f e) i = f i := by simp [mk, grp, slice_glue]
@[simp] lemma mk_right (L : Finset U) (f : Fin 3 → Finset (Fin s)) (e : Finset R) :
    (mk L f e).toRight.toRight = e := by simp [mk]

lemma card_ground (S : Finset (Ground U R s)) :
    S.card = S.toLeft.card + ((grp S 0).card + (grp S 1).card + (grp S 2).card)
      + S.toRight.toRight.card := by
  rw [← card_toLeft_add_card_toRight, ← card_toLeft_add_card_toRight (u := S.toRight),
    card_eq_sum_slice S.toRight.toLeft, Fin.sum_univ_three]
  unfold grp; ring

lemma mk_subset {L : Finset U} {f : Fin 3 → Finset (Fin s)} {e : Finset R}
    {S : Finset (Ground U R s)} :
    mk L f e ⊆ S ↔ L ⊆ S.toLeft ∧ (∀ i, f i ⊆ grp S i) ∧ e ⊆ S.toRight.toRight := by
  unfold mk
  rw [disjSum_subset, disjSum_subset]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  constructor
  · intro h i x hx
    exact mem_slice.2 (h (by simp [glue, hx]))
  · rintro h ⟨i, x⟩ hx
    exact mem_slice.1 (h i (by simpa [glue] using hx))

lemma grp_mono {S T : Finset (Ground U R s)} (h : S ⊆ T) (i : Fin 3) : grp S i ⊆ grp T i := by
  intro x hx
  simp only [grp, mem_slice, mem_toLeft, mem_toRight] at hx ⊢
  exact h hx

lemma grp_compl (S : Finset (Ground U R s)) (i : Fin 3) : grp Sᶜ i = (grp S i)ᶜ := by
  ext x; simp [grp]

/-- All of group `i` and nothing of the others. -/
def one (s : ℕ) (i j : Fin 3) : Finset (Fin s) := if j = i then univ else ∅

/-- `S` contains some group. -/
def B (S : Finset (Ground U R s)) : Prop := ∃ i, grp S i = univ
/-- `S` meets every group. -/
def C (S : Finset (Ground U R s)) : Prop := ∀ i, (grp S i).Nonempty

/-- `W = (A and C) or (B and Z) or (B and C)`. -/
def Win (A : Finset U → Prop) (z : U) (S : Finset (Ground U R s)) : Prop :=
  (A S.toLeft ∧ C S) ∨ (B S ∧ z ∈ S.toLeft) ∨ (B S ∧ C S)

/-- A full group together with `z`. -/
def core (z : U) (i : Fin 3) : Finset (Ground U R s) := mk {z} (one s i) ∅

lemma card_core (z : U) (i : Fin 3) : (core z i : Finset (Ground U R s)).card = s + 1 := by
  rw [card_ground]
  simp only [core, mk_left, mk_grp, mk_right, card_singleton, card_empty, one]
  fin_cases i <;> simp <;> omega

lemma core_subset {z : U} {i : Fin 3} {S : Finset (Ground U R s)} :
    core z i ⊆ S ↔ z ∈ S.toLeft ∧ grp S i = univ := by
  unfold core
  rw [mk_subset]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨by simpa using h1, univ_subset_iff.1 (by simpa [one] using h2 i)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun j => ?_, empty_subset _⟩
    by_cases h : j = i
    · subst h; simp [h2]
    · simp [one, h]

lemma win_core (A : Finset U → Prop) (z : U) (i : Fin 3) :
    Win A z (core z i : Finset (Ground U R s)) :=
  have h := core_subset.1 (Subset.refl (core z i : Finset (Ground U R s)))
  Or.inr (Or.inl ⟨⟨i, h.2⟩, h.1⟩)

variable {A : Finset U → Prop} {m : ℕ}

lemma win_mono (hA : Sys A m) (z : U) (S T : Finset (Ground U R s)) (h : S ⊆ T) :
    Win A z S → Win A z T := by
  have hB : B S → B T := fun ⟨i, hi⟩ => ⟨i, univ_subset_iff.1 (hi ▸ grp_mono h i)⟩
  have hC : C S → C T := fun hS i => (hS i).mono (grp_mono h i)
  have hL := toLeft_subset_toLeft h
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨hA.mono _ _ hL h1, hC h2⟩
  · exact Or.inr (Or.inl ⟨hB h1, hL h2⟩)
  · exact Or.inr (Or.inr ⟨hB h1, hC h2⟩)

lemma win_dual (hA : Sys A m) (z : U) (S : Finset (Ground U R s)) :
    Win A z Sᶜ ↔ ¬ Win A z S := by
  have hB : B Sᶜ ↔ ¬ C S := by
    simp [B, C, grp_compl, compl_eq_univ_iff, not_nonempty_iff_eq_empty]
  have hC : C Sᶜ ↔ ¬ B S := by
    simp [B, C, grp_compl, nonempty_iff_ne_empty, compl_eq_empty_iff]
  unfold Win
  rw [hB, hC, toLeft_compl, hA.dual, mem_compl]
  tauto

lemma win_small (hA : Sys A m) (z : U) (hs : s = m + 1) (S : Finset (Ground U R s))
    (hS : Win A z S) : ∃ T ⊆ S, Win A z T ∧ T.card ≤ m + 3 := by
  rcases hS with ⟨h1, h2⟩ | ⟨⟨i, hi⟩, h2⟩ | ⟨⟨i, hi⟩, h2⟩
  · obtain ⟨T, hTS, hT, hAT⟩ := hA.small _ h1
    choose x hx using h2
    refine ⟨mk T (fun i => {x i}) ∅, mk_subset.2 ⟨hTS, fun i => by simpa using hx i, empty_subset _⟩,
      Or.inl ⟨by simpa using hAT, fun i => by simp⟩, ?_⟩
    rw [card_ground]; simp [hT]
  · exact ⟨core z i, core_subset.2 ⟨h2, hi⟩, win_core A z i, by rw [card_core]; omega⟩
  · choose x hx using h2
    refine ⟨mk ∅ (fun j => if j = i then univ else {x j}) ∅,
      mk_subset.2 ⟨empty_subset _, fun j => ?_, empty_subset _⟩,
      Or.inr (Or.inr ⟨⟨i, by simp⟩, fun j => ?_⟩), ?_⟩
    · by_cases h : j = i
      · subst h; simp [hi]
      · simpa [h] using hx j
    · by_cases h : j = i
      · subst h; simpa using ⟨x j, mem_univ _⟩
      · simp [h]
    · rw [card_ground]
      simp only [mk_left, mk_grp, mk_right]
      fin_cases i <;> simp <;> omega

lemma win_admissible (hA : Sys A m) (z : U) (hs : s = m + 1)
    (hn : 2 * (m + 3) ≤ Fintype.card (Ground U R s)) :
    Admissible (m + 3) (layer (m + 3) (Win A z : Finset (Ground U R s) → Prop)) := by
  refine layer_admissible hn (win_mono hA z) ?_ ?_ ?_
  · intro S T _ _ hS hT
    by_contra h
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
    exact (win_dual hA z S).1 (win_mono hA z _ _ (subset_compl_iff_disjoint_left.2 h) hT) hS
  · intro S _ hS
    obtain ⟨T, hT, h1, h2⟩ := win_small hA z hs _ ((win_dual hA z S).2 hS)
    exact ⟨T, h1, h2, subset_compl_iff_disjoint_right.1 hT⟩
  · intro x
    refine ⟨insert x (core z 0), win_mono hA z _ _ (subset_insert _ _) (win_core A z 0), ?_,
      mem_insert_self _ _⟩
    refine (card_insert_le _ _).trans ?_
    rw [card_core]; omega

/-- A remainder point has degree exactly three. -/
lemma degree_remainder (hA : Sys A m) (z : U) (hs : s = m + 1) (y : R) :
    degree (layer (m + 3) (Win A z : Finset (Ground U R s) → Prop)) (Sum.inr (Sum.inr y)) = 3 := by
  unfold degree
  refine Eq.trans (Eq.symm ?_) (by simp : (univ : Finset (Fin 3)).card = 3)
  have hc (i : Fin 3) : (mk {z} (one s i) {y} : Finset (Ground U R s)).card = m + 3 := by
    rw [card_ground]
    simp only [mk_left, mk_grp, mk_right, card_singleton, one]
    fin_cases i <;> simp <;> omega
  refine card_bij (fun i _ => mk {z} (one s i) {y}) ?_ ?_ ?_
  · intro i _
    simp only [mem_filter, mem_layer]
    refine ⟨⟨hc i, win_mono hA z _ _ ?_ (win_core A z i)⟩, ?_⟩
    · exact mk_subset.2 ⟨by simp, fun j => by simp, empty_subset _⟩
    · rw [← mem_toRight, ← mem_toRight, mk_right]; simp
  · intro i _ j _ h
    have := congrArg (fun S => grp S i) h
    simp only [mk_grp, one, ite_true] at this
    by_contra hij
    simp only [hij, ite_false] at this
    have h0 := congrArg card this
    simp at h0
    omega
  · intro S hS
    simp only [mem_filter, mem_layer] at hS
    obtain ⟨⟨hS, hw⟩, hy⟩ := hS
    have hy' : y ∈ S.toRight.toRight := by simpa using hy
    have hcy := card_pos.2 ⟨y, hy'⟩
    have hS' := hS
    rw [card_ground] at hS'
    have key : (∃ i, grp S i = univ) → C S → False := by
      rintro ⟨i, hi⟩ hC
      have h0 := (hC 0).card_pos
      have h1 := (hC 1).card_pos
      have h2 := (hC 2).card_pos
      have h3 : (grp S i).card = s := by simp [hi]
      fin_cases i <;> simp at h3 <;> omega
    rcases hw with ⟨h1, h2⟩ | ⟨⟨i, hi⟩, h2⟩ | ⟨h1, h2⟩
    · have := hA.ge _ h1
      have h0 := (h2 0).card_pos
      have h1 := (h2 1).card_pos
      have h2 := (h2 2).card_pos
      omega
    · refine ⟨i, mem_univ _, eq_of_subset_of_card_le (mk_subset.2 ⟨by simpa using h2, fun j => ?_,
        by simpa using hy'⟩) (by rw [hc, hS])⟩
      by_cases h : j = i
      · subst h; simp [hi]
      · simp [one, h]
    · exact (key h1 h2).elim

/-- The exact degree of the marked point `z`. -/
lemma degree_marked (hA : Sys A m) (z : U) (hm : 1 ≤ m) (hs : s = m + 1) :
    degree (layer (m + 3) (Win A z : Finset (Ground U R s) → Prop)) (Sum.inl z)
      = 3 * (Fintype.card (Ground U R s) - (m + 2)) + degree (layer m A) z * s ^ 3 := by
  classical
  let X (i : Fin 3) : Finset (Finset (Ground U R s)) :=
    univ.filter fun S => core z i ⊆ S ∧ S.card = (core z i : Finset (Ground U R s)).card + 1
  let P := ((layer m A).filter fun S => z ∈ S) ×ˢ (univ : Finset (Fin 3 → Fin s))
  let g (p : Finset U × (Fin 3 → Fin s)) : Finset (Ground U R s) := mk p.1 (fun i => {p.2 i}) ∅
  have hX (i) : (X i).card = Fintype.card (Ground U R s) - (m + 2) := by
    rw [card_ext_one, card_core, hs]
  have hmX (i S) : S ∈ X i ↔ (z ∈ S.toLeft ∧ grp S i = univ) ∧ S.card = m + 3 := by
    simp only [X, mem_filter, mem_univ, true_and, core_subset, card_core, hs]
  have hg : Set.InjOn g P := by
    rintro ⟨T, f⟩ - ⟨T', f'⟩ - h
    have h1 := congrArg toLeft h
    have h2 : f = f' := by
      funext i
      have := congrArg (fun S => grp S i) h
      simpa [g] using this
    simp only [g, mk_left] at h1
    rw [h1, h2]
  have hP : (P.image g).card = degree (layer m A) z * s ^ 3 := by
    rw [card_image_of_injOn hg, card_product]
    simp [degree]
  have hdX : 3 * (Fintype.card (Ground U R s) - (m + 2))
      = (univ.biUnion X).card := by
    rw [card_biUnion]
    · simp [hX]
    · intro i _ j _ hij
      refine disjoint_left.2 ?_
      intro S hi hj
      rw [hmX] at hi hj
      have h1 : (grp S i).card = s := by simp [hi.1.2]
      have h2 : (grp S j).card = s := by simp [hj.1.2]
      have h3 := card_pos.2 ⟨z, hi.1.1⟩
      have h4 := hi.2
      rw [card_ground] at h4
      fin_cases i <;> fin_cases j <;> simp at hij h1 h2 <;> omega
  have hd : Disjoint (univ.biUnion X) (P.image g) := by
    rw [disjoint_left]
    intro S hS hS'
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hS
    obtain ⟨p, -, rfl⟩ := mem_image.1 hS'
    have h := ((hmX _ _).1 hi).1.2
    simp only [g, mk_grp] at h
    have := congrArg card h
    simp at this
    omega
  rw [← hP, hdX, ← card_union_of_disjoint hd]
  unfold degree
  congr 1
  ext S
  simp only [mem_filter, mem_layer, mem_union, mem_biUnion, mem_univ, true_and, hmX, mem_image]
  rw [← mem_toLeft]
  constructor
  · rintro ⟨⟨hS, hw⟩, hz⟩
    rcases hw with ⟨h1, h2⟩ | ⟨⟨i, hi⟩, h2⟩ | ⟨⟨i, hi⟩, h2⟩
    · right
      have hS' := hS
      rw [card_ground] at hS'
      have hL := hA.ge _ h1
      have e0 := (h2 0).card_pos
      have e1 := (h2 1).card_pos
      have e2 := (h2 2).card_pos
      choose x hx using h2
      refine ⟨(S.toLeft, x), ?_, ?_⟩
      · simp only [P, mem_product, mem_filter, mem_layer, mem_univ, and_true]
        exact ⟨⟨by omega, h1⟩, hz⟩
      · refine eq_of_subset_of_card_le (mk_subset.2 ⟨Subset.refl _, fun i => by simpa using hx i,
          empty_subset _⟩) ?_
        rw [hS, card_ground]
        simp only [g, mk_left, mk_grp, mk_right, card_singleton, card_empty]
        omega
    · exact Or.inl ⟨i, ⟨hz, hi⟩, hS⟩
    · exact Or.inl ⟨i, ⟨hz, hi⟩, hS⟩
  · rintro (⟨i, ⟨hz, hi⟩, hS⟩ | ⟨⟨T, f⟩, hp, rfl⟩)
    · exact ⟨⟨hS, Or.inr (Or.inl ⟨⟨i, hi⟩, hz⟩)⟩, hz⟩
    · simp only [P, mem_product, mem_filter, mem_layer, mem_univ, and_true] at hp
      refine ⟨⟨?_, Or.inl ⟨by simpa [g] using hp.1.2, fun i => by simp [g]⟩⟩, by simpa [g] using hp.2⟩
      rw [card_ground]
      simp [g, hp.1.1]

/-- The construction on `Fin n`. -/
lemma Good.family {m N D n : ℕ} (h : Good m N D) (hm : 1 ≤ m) (hN : N + 3 * (m + 1) + 1 ≤ n)
    (hn : 2 * (m + 3) ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Admissible (m + 3) F ∧ ∃ x y : Fin n,
      degree F x = 3 ∧ degree F y = 3 * (n - (m + 3) + 1) + D * (m + 1) ^ 3 := by
  obtain ⟨U, _, _, A, z, hA, hU, rfl⟩ := h
  let q := n - (N + 3 * (m + 1)) - 1
  have hV : Fintype.card (Ground U (Fin (q + 1)) (m + 1)) = n := by
    simp [hU, q]; omega
  let e := Fintype.equivFinOfCardEq hV
  refine ⟨transport e (layer (m + 3) (Win A z)), (win_admissible hA z rfl (by omega)).transport e,
    e (Sum.inr (Sum.inr 0)), e (Sum.inl z), ?_, ?_⟩
  · rw [degree_transport, degree_remainder hA z rfl]
  · rw [degree_transport, degree_marked hA z hm rfl, hV]
    congr 2; omega

end DegreeRatio
