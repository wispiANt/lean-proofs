module

public import CancellativeFive.Incidence

@[expose] public section

/-! Link incidence at 16 support points.

For a pair `P`, `F` is the graph on `X = S ∖ P` of pairs covered by no edge
with `P`; a vertex of link degree `deg v` has `13 − 2 deg v` such partners.
Other extensions of a link triple are disjoint `F`-pairs. Leaves (degree six)
have one partner; hubs have more. A triple with five other extensions leaves
one vertex of `X ∖ T` unmatched, which with the hub count gives `h ≤ 12` at
`d = 27` and `h = 0` at `d = 28` (`h` counts link triples with `D(T) = 6`).
Summed, `∑_P (D(P)−28)² + 2∑_T (D(T)−6)² ≤ 134400 − 420 m`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Incidence

open Finset

variable {V : Type*} [DecidableEq V] {G : Finset (Finset V)} {S P : Finset V}

/-- `v, w` are covered by no edge through `P`. -/
def Unc (G : Finset (Finset V)) (P : Finset V) (v w : V) : Prop :=
  ¬∃ C ∈ G, insert v (insert w P) ⊆ C

theorem unc_symm {v w : V} : Unc G P v w ↔ Unc G P w v := by
  unfold Unc; rw [insert_comm]

/-- Uncovered partners of `v` in `S ∖ P`. -/
noncomputable def nbr (G : Finset (Finset V)) (S P : Finset V) (v : V) : Finset V := by
  classical exact ((S \ P).erase v).filter (Unc G P v)

theorem mem_nbr {v w : V} : w ∈ nbr G S P v ↔ w ∈ S \ P ∧ w ≠ v ∧ Unc G P v w := by
  unfold nbr; classical simp only [mem_filter, mem_erase]; tauto

/-- Covered partners are the remainders of the star of `P ∪ {v}`. -/
theorem fdeg (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ S \ P) : (nbr G S P v).card + 2 * D G (insert v P) = 13 := by
  classical
  set A := insert v P with hA
  have cA : A.card = 3 := by rw [hA, card_insert_of_notMem (mem_sdiff.mp hv).2, hP]
  set K := (star G A).biUnion (fun E => E \ A) with hK
  have cK : K.card = 2 * D G A := by
    rw [hK, card_biUnion]
    · rw [sum_congr rfl fun E hE => by
          rw [card_sdiff_of_subset (mem_star.mp hE).2, hs.five E (mem_star.mp hE).1, cA],
        sum_const, smul_eq_mul, mul_comm]; rfl
    · intro E hE F hF h; exact rem_disj hs cA hE hF h
  have split : (S \ P).erase v = nbr G S P v ∪ K := by
    ext w
    simp only [mem_union, mem_nbr, mem_erase, hK, mem_biUnion, mem_sdiff, Unc]
    constructor
    · rintro ⟨hwv, hwS, hwP⟩
      by_cases h : ∃ C ∈ G, insert v (insert w P) ⊆ C
      · right
        obtain ⟨C, hC, hsub⟩ := h
        refine ⟨C, mem_star.mpr ⟨hC, ?_⟩, hsub (mem_insert_of_mem (mem_insert_self _ _)), ?_⟩
        · rw [hA]; intro z hz; rw [mem_insert] at hz
          rcases hz with rfl | hz
          · exact hsub (mem_insert_self _ _)
          · exact hsub (mem_insert_of_mem (mem_insert_of_mem hz))
        · rw [hA, mem_insert]; tauto
      · left; exact ⟨⟨hwS, hwP⟩, hwv, h⟩
    · rintro (⟨⟨hwS, hwP⟩, hwv, _⟩ | ⟨E, hE, hwE, hwA⟩)
      · exact ⟨hwv, hwS, hwP⟩
      · have hE' := mem_star.mp hE
        rw [hA, mem_insert] at hwA
        exact ⟨fun h => hwA (.inl h), hs.sub E hE'.1 hwE, fun h => hwA (.inr h)⟩
  have dj : Disjoint (nbr G S P v) K := by
    rw [disjoint_left]; intro w hw hwK
    rw [mem_nbr] at hw
    obtain ⟨E, hE, hwE⟩ := mem_biUnion.mp hwK
    apply hw.2.2
    have hE' := mem_star.mp hE
    refine ⟨E, hE'.1, ?_⟩
    intro z hz; rw [mem_insert] at hz
    rcases hz with rfl | hz
    · exact hE'.2 (mem_insert_self _ _)
    · rw [mem_insert] at hz; rcases hz with rfl | hz
      · exact (mem_sdiff.mp hwE).1
      · exact hE'.2 (mem_insert_of_mem hz)
  have := congrArg card split
  rw [card_union_of_disjoint dj, cK, card_erase_of_mem hv, card_sdiff_of_subset hPS, hS, hP]
    at this
  omega

theorem deg_le16 (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ S \ P) : D G (insert v P) ≤ 6 := by
  have := fdeg hs hS hP hPS hv; omega

/-- Link degrees sum to `3 d`. -/
theorem sum_deg (hs : Sys G S) (hP : P.card = 2) :
    ∑ v ∈ S \ P, D G (insert v P) = 3 * D G P := by
  rw [← sum_inter]
  have e3 : ∀ E ∈ star G P, ((S \ P) ∩ E).card = 3 := by
    intro E hE
    have : (S \ P) ∩ E = E \ P := by
      ext y; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨hs.sub E (mem_star.mp hE).1 h', h⟩, h'⟩
    rw [this, pair_card hs hP hE]
  rw [sum_congr rfl e3, sum_const, smul_eq_mul, mul_comm]; rfl

/-- Other extensions of the link triple of `E ⊇ P`. -/
def others (G : Finset (Finset V)) (P E : Finset V) : Finset (Finset V) :=
  (star G (E \ P)).erase E

/-- Vertices covered by the other extensions. -/
def mset (G : Finset (Finset V)) (P E : Finset V) : Finset V :=
  (others G P E).biUnion (fun F => F \ (E \ P))

theorem others_card (hs : Sys G S) (hP : P.card = 2) {E F : Finset V} (hE : E ∈ star G P)
    (hF : F ∈ others G P E) : (F \ (E \ P)).card = 2 := by
  have hFs := mem_star.mp (mem_erase.mp hF).2
  rw [card_sdiff_of_subset hFs.2, hs.five F hFs.1, pair_card hs hP hE]

theorem others_disj (hs : Sys G S) (hP : P.card = 2) {E F₁ F₂ : Finset V} (hE : E ∈ star G P)
    (h₁ : F₁ ∈ others G P E) (h₂ : F₂ ∈ others G P E) {x : V}
    (x₁ : x ∈ F₁ \ (E \ P)) (x₂ : x ∈ F₂ \ (E \ P)) : F₁ = F₂ := by
  by_contra h
  exact disjoint_left.mp (rem_disj hs (pair_card hs hP hE) (mem_erase.mp h₁).2
    (mem_erase.mp h₂).2 h) x₁ x₂

theorem mset_sub (hs : Sys G S) (hP : P.card = 2) {E : Finset V} (hE : E ∈ star G P) :
    mset G P E ⊆ S \ E := by
  intro y hy
  obtain ⟨F, hF, hyF⟩ := mem_biUnion.mp hy
  exact mem_sdiff.mpr ⟨hs.sub F (mem_star.mp (mem_erase.mp hF).2).1 (mem_sdiff.mp hyF).1,
    out_edge hs hP hE hF hyF⟩

theorem mset_card (hs : Sys G S) (hP : P.card = 2) {E : Finset V} (hE : E ∈ star G P) :
    (mset G P E).card = 2 * (others G P E).card := by
  unfold mset
  rw [card_biUnion, sum_congr rfl fun F hF => others_card hs hP hE hF, sum_const, smul_eq_mul,
    mul_comm]
  intro F₁ h₁ F₂ h₂ h
  exact rem_disj hs (pair_card hs hP hE) (mem_erase.mp h₁).2 (mem_erase.mp h₂).2 h

/-- Two points of an other extension are uncovered with `P`. -/
theorem ext_unc (hs : Sys G S) (hP : P.card = 2) {E F : Finset V} (hE : E ∈ star G P)
    (hF : F ∈ others G P E) {a b : V} (ha : a ∈ F \ (E \ P)) (hb : b ∈ F \ (E \ P))
    (hab : a ≠ b) : Unc G P a b := by
  rintro ⟨C, hC, hCs⟩
  have hEs := mem_star.mp hE
  have hF' := mem_erase.mp hF
  have hFs := mem_star.mp hF'.2
  have two : F \ (E \ P) = {a, b} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · rw [others_card hs hP hE hF, card_pair hab]
  apply hF'.1
  apply hs.canc C hC F hFs.1 E hEs.1
  ext z; simp only [mem_union]
  constructor
  · rintro (h | h)
    · exact .inl h
    · by_cases zT : z ∈ E \ P
      · exact .inr (mem_sdiff.mp zT).1
      · have : z ∈ F \ (E \ P) := mem_sdiff.mpr ⟨h, zT⟩
        rw [two, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact .inl (hCs (mem_insert_self _ _))
        · exact .inl (hCs (mem_insert_of_mem (mem_insert_self _ _)))
  · rintro (h | h)
    · exact .inl h
    · by_cases zP : z ∈ P
      · exact .inl (hCs (mem_insert_of_mem (mem_insert_of_mem zP)))
      · exact .inr (hFs.2 (mem_sdiff.mpr ⟨h, zP⟩))

/-- Every covered vertex has its mate among the covered vertices. -/
theorem mate (hs : Sys G S) (hP : P.card = 2) {E : Finset V} (hE : E ∈ star G P)
    {a : V} (ha : a ∈ mset G P E) :
    ∃ F ∈ others G P E, ∃ b, a ∈ F \ (E \ P) ∧ b ∈ F \ (E \ P) ∧ b ≠ a ∧
      b ∈ nbr G S P a ∧ b ∈ mset G P E := by
  obtain ⟨F, hF, haF⟩ := mem_biUnion.mp ha
  have c1 : ((F \ (E \ P)).erase a).card = 1 := by
    rw [card_erase_of_mem haF, others_card hs hP hE hF]
  obtain ⟨b, hb⟩ := card_eq_one.mp c1
  have hbF : b ∈ F \ (E \ P) := mem_of_mem_erase (hb ▸ mem_singleton_self b)
  have hba : b ≠ a := ne_of_mem_erase (hb ▸ mem_singleton_self b)
  have hbm : b ∈ mset G P E := mem_biUnion.mpr ⟨F, hF, hbF⟩
  have hbS := mset_sub hs hP hE hbm
  refine ⟨F, hF, b, haF, hbF, hba, mem_nbr.mpr ⟨?_, hba, ext_unc hs hP hE hF haF hbF hba.symm⟩,
    hbm⟩
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hbS).1, fun h => (mem_sdiff.mp hbS).2
    ((mem_star.mp hE).2 h)⟩

section Hubs

variable (G S P)

/-- Link vertices of degree below six. -/
noncomputable def hubs : Finset V := by
  classical exact (S \ P).filter (fun v => D G (insert v P) < 6)

/-- Link vertices of degree six; they have a single uncovered partner. -/
noncomputable def leaves : Finset V := by
  classical exact (S \ P).filter (fun v => D G (insert v P) = 6)

/-- Leaves whose partner is a hub. -/
noncomputable def lh : Finset V := by
  classical exact (leaves G S P).filter (fun v => ∃ w ∈ nbr G S P v, w ∈ hubs G S P)

/-- Leaves whose partner is a leaf. -/
noncomputable def li : Finset V := by
  classical exact (leaves G S P).filter (fun v => ¬∃ w ∈ nbr G S P v, w ∈ hubs G S P)

variable {G S P}

theorem mem_hubs {v : V} : v ∈ hubs G S P ↔ v ∈ S \ P ∧ D G (insert v P) < 6 := by
  unfold hubs; classical exact mem_filter

theorem mem_leaves {v : V} : v ∈ leaves G S P ↔ v ∈ S \ P ∧ D G (insert v P) = 6 := by
  unfold leaves; classical exact mem_filter

theorem mem_lh {v : V} :
    v ∈ lh G S P ↔ v ∈ leaves G S P ∧ ∃ w ∈ nbr G S P v, w ∈ hubs G S P := by
  unfold lh; classical exact mem_filter

theorem mem_li {v : V} :
    v ∈ li G S P ↔ v ∈ leaves G S P ∧ ¬∃ w ∈ nbr G S P v, w ∈ hubs G S P := by
  unfold li; classical exact mem_filter

theorem hub_or_leaf (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ S \ P) : v ∈ hubs G S P ∨ v ∈ leaves G S P := by
  have := deg_le16 hs hS hP hPS hv
  rw [mem_hubs, mem_leaves]
  rcases Nat.lt_or_ge (D G (insert v P)) 6 with h | h
  · exact .inl ⟨hv, h⟩
  · exact .inr ⟨hv, by omega⟩

theorem not_hub_leaf {v : V} (h : v ∈ hubs G S P) (l : v ∈ leaves G S P) : False := by
  have := (mem_hubs.mp h).2; have := (mem_leaves.mp l).2; omega

theorem leaf_card (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ leaves G S P) : (nbr G S P v).card = 1 := by
  have := fdeg hs hS hP hPS (mem_leaves.mp hv).1
  have := (mem_leaves.mp hv).2
  omega

theorem leaf_uniq (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {v w w' : V} (hv : v ∈ leaves G S P) (hw : w ∈ nbr G S P v) (hw' : w' ∈ nbr G S P v) :
    w = w' :=
  card_le_one.mp (leaf_card hs hS hP hPS hv).le w hw w' hw'

theorem nbr_symm {v w : V} (hv : v ∈ S \ P) (hw : w ∈ nbr G S P v) : v ∈ nbr G S P w := by
  rw [mem_nbr] at hw ⊢
  exact ⟨hv, hw.2.1.symm, unc_symm.mp hw.2.2⟩

theorem leaf_nonempty (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {v : V} (hv : v ∈ leaves G S P) : ∃ w, w ∈ nbr G S P v :=
  card_pos.mp (by rw [leaf_card hs hS hP hPS hv]; norm_num)

end Hubs

/-- **Counted triples.** If the link triple of `E` has five other extensions, the
hub-partnered leaves outside it are matched to hubs, and at most one vertex of
`X ∖ T` stays unmatched. -/
theorem counted (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    {E : Finset V} (hE : E ∈ star G P) (h5 : (others G P E).card = 5) :
    (lh G S P \ (E \ P)).card + ((E \ P) ∩ li G S P).card ≤ (hubs G S P \ (E \ P)).card + 1 ∧
      ((E \ P) ∩ li G S P).card ≤ 1 := by
  classical
  have hEs := mem_star.mp hE
  set T := E \ P with hT
  set M := mset G P E with hM
  have MS := mset_sub hs hP hE
  have cM : M.card = 10 := by rw [hM, mset_card hs hP hE, h5]
  have cSE : (S \ E).card = 11 := by
    rw [card_sdiff_of_subset (hs.sub E hEs.1), hs.five E hEs.1, hS]
  set W := (S \ E) \ M with hW
  have cW : W.card = 1 := by rw [hW, card_sdiff_of_subset MS, cSE, cM]
  have MT : ∀ y ∈ M, y ∉ T := fun y hy h => (mem_sdiff.mp (MS hy)).2 (mem_sdiff.mp h).1
  -- leaves in `M` are matched to their partner inside `M`
  have leafM : ∀ ℓ ∈ leaves G S P, ℓ ∈ M → ∀ w ∈ nbr G S P ℓ,
      w ∈ M ∧ ∃ F ∈ others G P E, ℓ ∈ F \ T ∧ w ∈ F \ T := by
    intro ℓ hℓ hℓM w hw
    obtain ⟨F, hF, b, hℓF, hbF, _, hbn, hbM⟩ := mate hs hP hE hℓM
    have := leaf_uniq hs hS hP hPS hℓ hw hbn
    subst this
    exact ⟨hbM, F, hF, hℓF, hbF⟩
  -- part 1: hub-partnered leaves in `M` inject into hubs outside `T`
  set A1 := lh G S P ∩ M with hA1
  have ex1 : ∀ ℓ ∈ A1, ∃ h, h ∈ nbr G S P ℓ ∧ h ∈ hubs G S P := by
    intro ℓ hℓ
    obtain ⟨w, hw, hwh⟩ := (mem_lh.mp (mem_inter.mp hℓ).1).2
    exact ⟨w, hw, hwh⟩
  choose! φ hφn hφh using ex1
  have c1 : A1.card ≤ (hubs G S P \ T).card := by
    apply card_le_card_of_injOn φ
    · intro ℓ hℓ
      have hℓ' := mem_inter.mp hℓ
      have := (leafM ℓ (mem_lh.mp hℓ'.1).1 hℓ'.2 (φ ℓ) (hφn ℓ hℓ)).1
      exact mem_sdiff.mpr ⟨hφh ℓ hℓ, MT _ this⟩
    · intro ℓ hℓ ℓ' hℓ' e
      have a := mem_inter.mp hℓ
      have a' := mem_inter.mp hℓ'
      obtain ⟨-, F, hF, hℓF, hhF⟩ := leafM ℓ (mem_lh.mp a.1).1 a.2 (φ ℓ) (hφn ℓ hℓ)
      obtain ⟨-, F', hF', hℓF', hhF'⟩ := leafM ℓ' (mem_lh.mp a'.1).1 a'.2 (φ ℓ') (hφn ℓ' hℓ')
      rw [← e] at hhF'
      have := others_disj hs hP hE hF hF' hhF hhF'
      subst this
      have hne : ℓ ≠ φ ℓ := fun h => not_hub_leaf (h ▸ hφh ℓ hℓ) (mem_lh.mp a.1).1
      have hne' : ℓ' ≠ φ ℓ := fun h => not_hub_leaf (h ▸ hφh ℓ hℓ) (mem_lh.mp a'.1).1
      have two : F \ T = {ℓ, φ ℓ} := by
        symm; apply eq_of_subset_of_card_le
        · intro z hz; rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [others_card hs hP hE hF, card_pair hne]
      rw [two, mem_insert, mem_singleton] at hℓF'
      rcases hℓF' with h | h
      · exact h.symm
      · exact absurd h hne'
  -- part 2: the rest of the hub-partnered leaves and the partners of `T ∩ li` lie in `W`
  set A2 := (lh G S P \ T) \ M with hA2
  have ex2 : ∀ ℓ ∈ T ∩ li G S P, ∃ q, q ∈ nbr G S P ℓ := fun ℓ hℓ =>
    leaf_nonempty hs hS hP hPS (mem_li.mp (mem_inter.mp hℓ).2).1
  choose! ψ hψ using ex2
  have ψprop : ∀ ℓ ∈ T ∩ li G S P, ψ ℓ ∈ leaves G S P ∧ nbr G S P (ψ ℓ) = {ℓ} := by
    intro ℓ hℓ
    have hℓ' := mem_inter.mp hℓ
    have q := hψ ℓ hℓ
    have qX := (mem_nbr.mp q).1
    have ℓX : ℓ ∈ S \ P := (mem_leaves.mp (mem_li.mp hℓ'.2).1).1
    have ql : ψ ℓ ∈ leaves G S P := by
      rcases hub_or_leaf hs hS hP hPS qX with h | h
      · exact absurd ⟨ψ ℓ, q, h⟩ (mem_li.mp hℓ'.2).2
      · exact h
    refine ⟨ql, ?_⟩
    have := leaf_card hs hS hP hPS ql
    obtain ⟨z, hz⟩ := card_eq_one.mp this
    have : ℓ ∈ nbr G S P (ψ ℓ) := nbr_symm ℓX q
    rw [hz, mem_singleton] at this
    rw [hz, this]
  have c2 : A2.card + (T ∩ li G S P).card ≤ 1 := by
    have inj : Set.InjOn ψ ↑(T ∩ li G S P) := by
      intro ℓ hℓ ℓ' hℓ' e
      have a := (ψprop ℓ hℓ).2
      have a' := (ψprop ℓ' hℓ').2
      rw [e] at a
      have := a.symm.trans a'
      exact singleton_inj.mp this
    have dj : Disjoint A2 ((T ∩ li G S P).image ψ) := by
      rw [disjoint_left]; intro y hy hy'
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hy'
      have hyl := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
      obtain ⟨w, hw, hwh⟩ := (mem_lh.mp hyl).2
      rw [(ψprop ℓ hℓ).2, mem_singleton] at hw
      subst hw
      exact not_hub_leaf hwh (mem_li.mp (mem_inter.mp hℓ).2).1
    have sub : A2 ∪ (T ∩ li G S P).image ψ ⊆ W := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · have a := mem_sdiff.mp hy
        have b := mem_sdiff.mp a.1
        have yX := (mem_leaves.mp (mem_lh.mp b.1).1).1
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp yX).1, fun yE => ?_⟩, a.2⟩
        exact b.2 (mem_sdiff.mpr ⟨yE, (mem_sdiff.mp yX).2⟩)
      · obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hy
        have hℓ' := mem_inter.mp hℓ
        have q := hψ ℓ hℓ
        have qn := mem_nbr.mp q
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp qn.1).1, fun qE => ?_⟩, fun qM => ?_⟩
        · -- `ψ ℓ ∈ T` would cover the pair by `E`
          apply qn.2.2
          refine ⟨E, hEs.1, ?_⟩
          intro z hz; rw [mem_insert, mem_insert] at hz
          rcases hz with rfl | rfl | hz
          · exact (mem_sdiff.mp hℓ'.1).1
          · exact qE
          · exact hEs.2 hz
        · obtain ⟨-, F, _, _, hℓF⟩ := leafM (ψ ℓ) (ψprop ℓ hℓ).1 qM ℓ
            (by rw [(ψprop ℓ hℓ).2]; exact mem_singleton_self ℓ)
          exact (mem_sdiff.mp hℓF).2 hℓ'.1
    have := card_le_card sub
    rw [card_union_of_disjoint dj, card_image_of_injOn inj, cW] at this
    exact this
  have split : lh G S P \ T = A1 ∪ A2 := by
    ext y; simp only [hA1, hA2, mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hy : y ∈ M
      · exact .inl ⟨h1, hy⟩
      · exact .inr ⟨⟨h1, h2⟩, hy⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
      · exact ⟨h1, MT y h2⟩
      · exact ⟨h1, h2⟩
  have dj : Disjoint A1 A2 := by
    rw [disjoint_left]; intro y h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  rw [split, card_union_of_disjoint dj]
  constructor <;> omega

theorem pair_pack' (hs : Sys G S) (hP : P.card = 2) {I : Finset V} (hI : I ⊆ S \ P) :
    ∑ E ∈ star G P, (I ∩ E).card.choose 2 ≤ I.card.choose 2 := by
  have e := card_biUnion (s := star G P) (t := fun E => (I ∩ E).powersetCard 2) (by
    intro E hE F hF hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro Q hQ hQ'
    rw [mem_powersetCard] at hQ hQ'
    apply hne
    have hEs := mem_star.mp hE
    have hFs := mem_star.mp hF
    apply hs.uniq E hEs.1 F hFs.1
    have dj : Disjoint Q P := by
      rw [disjoint_left]; intro v hv hvP
      exact (mem_sdiff.mp (hI (mem_inter.mp (hQ.1 hv)).1)).2 hvP
    have sub : Q ∪ P ⊆ E ∩ F := union_subset
      (fun v hv => mem_inter.mpr ⟨(mem_inter.mp (hQ.1 hv)).2, (mem_inter.mp (hQ'.1 hv)).2⟩)
      (subset_inter hEs.2 hFs.2)
    have := card_le_card sub
    rw [card_union_of_disjoint dj, hQ.2, hP] at this
    exact this)
  simp only [card_powersetCard] at e
  rw [← e, ← card_powersetCard]
  apply card_le_card
  intro Q hQ
  obtain ⟨E, _, hQ⟩ := mem_biUnion.mp hQ
  rw [mem_powersetCard] at hQ ⊢
  exact ⟨hQ.1.trans inter_subset_left, hQ.2⟩

/-- Link edges sharing two points outside `P` coincide. -/
theorem link_two (hs : Sys G S) (hP : P.card = 2) {E F : Finset V} (hE : E ∈ star G P)
    (hF : F ∈ star G P) {a b : V} (hab : a ≠ b) (ha : a ∈ E \ P) (hb : b ∈ E \ P)
    (ha' : a ∈ F) (hb' : b ∈ F) : E = F := by
  have hEs := mem_star.mp hE
  have hFs := mem_star.mp hF
  apply hs.uniq E hEs.1 F hFs.1
  have sub : insert a (insert b P) ⊆ E ∩ F := by
    intro z hz; rw [mem_insert, mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact mem_inter.mpr ⟨(mem_sdiff.mp ha).1, ha'⟩
    · exact mem_inter.mpr ⟨(mem_sdiff.mp hb).1, hb'⟩
    · exact mem_inter.mpr ⟨hEs.2 hz, hFs.2 hz⟩
  have := card_le_card sub
  rwa [card_insert_of_notMem (by rw [mem_insert]; exact fun h => h.elim hab (mem_sdiff.mp ha).2),
    card_insert_of_notMem (mem_sdiff.mp hb).2, hP] at this

/-- Link triples with five other extensions. -/
noncomputable def cnt (G : Finset (Finset V)) (P : Finset V) : Finset (Finset V) := by
  classical exact (star G P).filter (fun E => (others G P E).card = 5)

theorem mem_cnt {E : Finset V} : E ∈ cnt G P ↔ E ∈ star G P ∧ (others G P E).card = 5 := by
  unfold cnt; classical exact mem_filter

/-- **Hub count.** At `d = 28` no link triple has six extensions; at `d = 27` at most
twelve do. -/
theorem cnt_bound (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S)
    (hd : 27 ≤ D G P) : (cnt G P).card ≤ 12 * (28 - D G P) := by
  classical
  set X := S \ P with hX
  have degle := fun v (hv : v ∈ X) => deg_le16 hs hS hP hPS hv
  have sd := sum_deg hs hP
  -- total deficiency
  have def_sum : ∑ v ∈ X, (6 - D G (insert v P)) + 3 * D G P = 84 := by
    rw [← sd, ← sum_add_distrib, sum_congr rfl fun v hv => Nat.sub_add_cancel (degle v hv),
      sum_const, smul_eq_mul, card_sdiff_of_subset hPS, hS, hP]
  have hub_def : ∑ v ∈ hubs G S P, (6 - D G (insert v P)) = 84 - 3 * D G P := by
    have : hubs G S P = X.filter (fun v => 6 - D G (insert v P) ≠ 0) := by
      ext v; rw [mem_hubs, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [this, sum_filter_ne_zero]; omega
  set a := (hubs G S P).card with ha
  set r := (lh G S P).card with hr
  have a_le : a ≤ 84 - 3 * D G P := by
    rw [← hub_def, ha, card_eq_sum_ones]
    exact sum_le_sum fun v hv => by have := (mem_hubs.mp hv).2; omega
  have hubX : hubs G S P ⊆ X := fun v hv => (mem_hubs.mp hv).1
  have lhX : lh G S P ⊆ X := fun v hv => (mem_leaves.mp (mem_lh.mp hv).1).1
  -- r ≤ a + 6
  have r_le : r ≤ a + 2 * (84 - 3 * D G P) := by
    have sub : lh G S P ⊆ (hubs G S P).biUnion (nbr G S P) := by
      intro ℓ hℓ
      obtain ⟨w, hw, hwh⟩ := (mem_lh.mp hℓ).2
      exact mem_biUnion.mpr ⟨w, hwh, nbr_symm (lhX hℓ) hw⟩
    have c := (card_le_card sub).trans card_biUnion_le
    have e : ∀ v ∈ hubs G S P, (nbr G S P v).card = 1 + 2 * (6 - D G (insert v P)) := by
      intro v hv
      have := fdeg hs hS hP hPS (hubX hv); have := degle v (hubX hv); omega
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, hub_def, sum_const, smul_eq_mul,
      mul_one] at c
    exact c
  -- a ≤ r: every hub has a leaf partner
  have a_le_r : a ≤ r := by
    have ex : ∀ h ∈ hubs G S P, ∃ ℓ ∈ nbr G S P h, ℓ ∉ hubs G S P := by
      intro h hh
      by_contra hn
      push Not at hn
      have sub : nbr G S P h ⊆ (hubs G S P).erase h :=
        fun ℓ hℓ => mem_erase.mpr ⟨(mem_nbr.mp hℓ).2.1, hn ℓ hℓ⟩
      have c := card_le_card sub
      rw [card_erase_of_mem hh] at c
      have := fdeg hs hS hP hPS (hubX hh)
      have := (mem_hubs.mp hh).2
      omega
    choose! χ hχn hχh using ex
    apply card_le_card_of_injOn χ
    · intro h hh
      have hn := hχn h hh
      have hX' := (mem_nbr.mp hn).1
      rcases hub_or_leaf hs hS hP hPS hX' with c | c
      · exact absurd c (hχh h hh)
      · exact mem_lh.mpr ⟨c, h, nbr_symm (hubX hh) hn, hh⟩
    · intro h hh h' hh' e
      have l : χ h ∈ leaves G S P := by
        rcases hub_or_leaf hs hS hP hPS (mem_nbr.mp (hχn h hh)).1 with c | c
        · exact absurd c (hχh h hh)
        · exact c
      have n1 := nbr_symm (hubX hh) (hχn h hh)
      have n2 := nbr_symm (hubX hh') (hχn h' hh')
      rw [← e] at n2
      exact leaf_uniq hs hS hP hPS l n1 n2
  -- the three classes partition `X`
  have part : ∀ E ∈ star G P, ((E \ P) ∩ lh G S P).card + ((E \ P) ∩ hubs G S P).card
      + ((E \ P) ∩ li G S P).card = 3 := by
    intro E hE
    rw [← pair_card hs hP hE]
    have u : E \ P = ((E \ P) ∩ lh G S P ∪ (E \ P) ∩ hubs G S P) ∪ (E \ P) ∩ li G S P := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · intro hv
        have vX : v ∈ X := mem_sdiff.mpr ⟨hs.sub E (mem_star.mp hE).1 (mem_sdiff.mp hv).1,
          (mem_sdiff.mp hv).2⟩
        rcases hub_or_leaf hs hS hP hPS vX with c | c
        · exact .inl (.inr ⟨hv, c⟩)
        · by_cases h : ∃ w ∈ nbr G S P v, w ∈ hubs G S P
          · exact .inl (.inl ⟨hv, mem_lh.mpr ⟨c, h⟩⟩)
          · exact .inr ⟨hv, mem_li.mpr ⟨c, h⟩⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    conv_rhs => rw [u]
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · rw [disjoint_left]; intro v h1 h2
      exact not_hub_leaf (mem_inter.mp h2).2 (mem_lh.mp (mem_inter.mp h1).2).1
    · rw [disjoint_left]; intro v h1 h2
      rcases mem_union.mp h1 with h1 | h1
      · exact (mem_li.mp (mem_inter.mp h2).2).2 (mem_lh.mp (mem_inter.mp h1).2).2
      · exact not_hub_leaf (mem_inter.mp h1).2 (mem_li.mp (mem_inter.mp h2).2).1
  have sdc : ∀ E ∈ star G P, ∀ I ⊆ X, (I \ (E \ P)).card + ((E \ P) ∩ I).card = I.card := by
    intro E _ I _
    rw [inter_comm]; exact card_sdiff_add_card_inter I (E \ P)
  have inter_eq : ∀ E ∈ star G P, ∀ I ⊆ X, I ∩ E = (E \ P) ∩ I := by
    intro E _ I hI
    ext v; simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, (mem_sdiff.mp (hI h1)).2⟩, h1⟩
    · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨h1, h2⟩
  -- per counted triple, in terms of the class counts
  have key : ∀ E ∈ cnt G P, r - ((E \ P) ∩ lh G S P).card + ((E \ P) ∩ li G S P).card
      ≤ a - ((E \ P) ∩ hubs G S P).card + 1 ∧ ((E \ P) ∩ li G S P).card ≤ 1 ∧
      ((E \ P) ∩ lh G S P).card ≤ r ∧ ((E \ P) ∩ hubs G S P).card ≤ a := by
    intro E hE
    have hE' := mem_cnt.mp hE
    have c := counted hs hS hP hPS hE'.1 hE'.2
    have s1 := sdc E hE'.1 _ lhX
    have s2 := sdc E hE'.1 _ hubX
    refine ⟨by omega, c.2, by omega, by omega⟩
  have hcard : (cnt G P).card ≤ 12 * (28 - D G P) := by
    rcases (by omega : D G P = 28 ∨ D G P = 27) with h28 | h27
    · -- no hubs: every triple lies in `li`
      have a0 : a = 0 := by omega
      have r0 : r = 0 := by omega
      rw [h28]
      simp only [Nat.sub_self, mul_zero, nonpos_iff_eq_zero, card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro E hE
      have k := key E hE
      have p := part E (mem_cnt.mp hE).1
      omega
    · rw [h27]
      have a3 : a ≤ 3 := by omega
      have rle : r ≤ a + 6 := by omega
      rcases (by omega : 3 ≤ r - a ∨ (1 ≤ r - a ∧ r - a ≤ 2) ∨ r = a) with k3 | k12 | k0
      · -- every counted triple lies in `lh`
        have pp := pair_pack' hs hP lhX
        have t3 : ∀ E ∈ cnt G P, ((lh G S P) ∩ E).card.choose 2 = 3 := by
          intro E hE
          have k := key E hE
          have p := part E (mem_cnt.mp hE).1
          rw [inter_eq E (mem_cnt.mp hE).1 _ lhX, (by omega : ((E \ P) ∩ lh G S P).card = 3)]
          rfl
        have : 3 * (cnt G P).card ≤ r.choose 2 := by
          calc 3 * (cnt G P).card = ∑ E ∈ cnt G P, ((lh G S P) ∩ E).card.choose 2 := by
                rw [sum_congr rfl t3, sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ E ∈ star G P, ((lh G S P) ∩ E).card.choose 2 :=
                sum_le_sum_of_subset fun E hE => (mem_cnt.mp hE).1
            _ ≤ r.choose 2 := pp
        have : r.choose 2 ≤ Nat.choose 9 2 := Nat.choose_le_choose 2 (by omega)
        have : Nat.choose 9 2 = 36 := by norm_num [Nat.choose]
        omega
      · -- every counted triple has two points of `lh`
        have pp := pair_pack' hs hP lhX
        have t2 : ∀ E ∈ cnt G P, 1 ≤ ((lh G S P) ∩ E).card.choose 2 := by
          intro E hE
          have k := key E hE
          have p := part E (mem_cnt.mp hE).1
          rw [inter_eq E (mem_cnt.mp hE).1 _ lhX]
          exact Nat.choose_pos (by omega)
        have : (cnt G P).card ≤ r.choose 2 := by
          calc (cnt G P).card = ∑ _E ∈ cnt G P, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ E ∈ cnt G P, ((lh G S P) ∩ E).card.choose 2 := sum_le_sum t2
            _ ≤ ∑ E ∈ star G P, ((lh G S P) ∩ E).card.choose 2 :=
                sum_le_sum_of_subset fun E hE => (mem_cnt.mp hE).1
            _ ≤ r.choose 2 := pp
        have : r.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
        have : Nat.choose 5 2 = 10 := by norm_num [Nat.choose]
        omega
      · -- each counted triple has a point of `lh` and another of `hubs ∪ lh`
        set C := hubs G S P ∪ lh G S P with hC
        have cC : C.card ≤ a + r := card_union_le _ _
        have ex : ∀ E ∈ cnt G P, ∃ p : V × V, p.1 ∈ (E \ P) ∩ lh G S P ∧
            p.2 ∈ (E \ P) ∩ C ∧ p.1 ≠ p.2 := by
          intro E hE
          have k := key E hE
          have p := part E (mem_cnt.mp hE).1
          obtain ⟨ℓ, hℓ⟩ := card_pos.mp (by omega : 0 < ((E \ P) ∩ lh G S P).card)
          have two : 2 ≤ ((E \ P) ∩ C).card := by
            rw [hC, inter_union_distrib_left, card_union_of_disjoint]
            · omega
            · rw [disjoint_left]; intro v h1 h2
              exact not_hub_leaf (mem_inter.mp h1).2 (mem_lh.mp (mem_inter.mp h2).2).1
          have : 1 ≤ (((E \ P) ∩ C).erase ℓ).card := by
            have := pred_card_le_card_erase (s := (E \ P) ∩ C) (a := ℓ); omega
          obtain ⟨x, hx⟩ := card_pos.mp this
          exact ⟨(ℓ, x), hℓ, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm⟩
        obtain ⟨p0, -⟩ := card_pos.mp (by omega : 0 < P.card)
        have : Nonempty (V × V) := ⟨(p0, p0)⟩
        choose! σ hσ1 hσ2 hσne using ex
        have exw : ∀ ℓ ∈ lh G S P, ∃ w, w ∈ nbr G S P ℓ ∧ w ∈ hubs G S P :=
          fun ℓ hℓ => (mem_lh.mp hℓ).2
        choose! ω hωn hωh using exw
        set Y := (lh G S P).biUnion (fun ℓ => ((C.erase ℓ).erase (ω ℓ)).image (Prod.mk ℓ))
        have cY : Y.card ≤ r * (a + r - 2) := by
          have per : ∀ ℓ ∈ lh G S P,
              (((C.erase ℓ).erase (ω ℓ)).image (Prod.mk ℓ)).card ≤ C.card - 2 := by
            intro ℓ hℓ
            refine card_image_le.trans ?_
            have m1 : ℓ ∈ C := mem_union.mpr (.inr hℓ)
            have m2 : ω ℓ ∈ C.erase ℓ := mem_erase.mpr
              ⟨(mem_nbr.mp (hωn ℓ hℓ)).2.1, mem_union.mpr (.inl (hωh ℓ hℓ))⟩
            rw [card_erase_of_mem m2, card_erase_of_mem m1]
            omega
          refine card_biUnion_le.trans ((sum_le_sum per).trans ?_)
          rw [sum_const, smul_eq_mul, ← hr]
          exact Nat.mul_le_mul_left _ (by omega)
        have : (cnt G P).card ≤ Y.card := by
          apply card_le_card_of_injOn σ
          · intro E hE
            have h1 := mem_inter.mp (hσ1 E hE)
            have h2 := mem_inter.mp (hσ2 E hE)
            refine mem_biUnion.mpr ⟨(σ E).1, h1.2, mem_image.mpr ⟨(σ E).2, ?_, rfl⟩⟩
            refine mem_erase.mpr ⟨fun e => ?_, mem_erase.mpr ⟨(hσne E hE).symm, h2.2⟩⟩
            -- the hub partner is uncovered, but `E` covers the pair
            have u := (mem_nbr.mp (hωn _ h1.2)).2.2
            rw [← e] at u
            apply u
            refine ⟨E, (mem_star.mp (mem_cnt.mp hE).1).1, ?_⟩
            intro z hz; rw [mem_insert, mem_insert] at hz
            rcases hz with rfl | rfl | hz
            · exact (mem_sdiff.mp h1.1).1
            · exact (mem_sdiff.mp h2.1).1
            · exact (mem_star.mp (mem_cnt.mp hE).1).2 hz
          · intro E hE F hF e
            have hE1 := (mem_inter.mp (hσ1 E hE)).1
            have hE2 := (mem_inter.mp (hσ2 E hE)).1
            have hF1 := (mem_inter.mp (hσ1 F hF)).1
            have hF2 := (mem_inter.mp (hσ2 F hF)).1
            rw [e] at hE1 hE2
            exact link_two hs hP (mem_cnt.mp hE).1 (mem_cnt.mp hF).1 (hσne F hF) hE1 hE2
              (mem_sdiff.mp hF1).1 (mem_sdiff.mp hF2).1
        have : r * (a + r - 2) ≤ 12 := by
          rw [k0]
          rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with h | h | h | h <;> rw [h] <;> norm_num
        omega
  exact hcard

/-- **Per-pair incidence bound at 16 points.** -/
theorem pair_bound16 (hs : Sys G S) (hS : S.card = 16) (hP : P.card = 2) (hPS : P ⊆ S) :
    2 * Up G P + ((D G P : ℤ) - 28) ^ 2 ≤ 784 - 20 * (D G P : ℤ) := by
  classical
  set m : Finset V → ℕ := fun E => (others G P E).card with hm
  have eU : Up G P = ((∑ E ∈ star G P, m E : ℕ) : ℤ) := by
    unfold Up; push_cast; exact sum_congr rfl fun E hE => up_term hE
  rw [eU]
  have m5 : ∀ E ∈ star G P, m E ≤ 4 + if E ∈ cnt G P then 1 else 0 := by
    intro E hE
    have hT := pair_card hs hP hE
    have := star3 hs hT ((sdiff_subset).trans (hs.sub E (mem_star.mp hE).1))
    have h1 : E ∈ star G (E \ P) := mem_star.mpr ⟨(mem_star.mp hE).1, sdiff_subset⟩
    have h2 := card_erase_of_mem h1
    unfold D at this
    simp only [hm, others]
    split_ifs with h
    · omega
    · have : (others G P E).card ≠ 5 := fun e => h (mem_cnt.mpr ⟨hE, e⟩)
      unfold others at this; omega
  have sU := sum_le_sum m5
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole] at sU
  have fc : (star G P).filter (· ∈ cnt G P) = cnt G P := by
    ext E; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_cnt.mp h).1, h⟩⟩
  rw [fc, Nat.cast_id] at sU
  have dP : (star G P).card = D G P := rfl
  rw [dP] at sU
  have d28 : D G P ≤ 28 := by
    have sd := sum_deg hs hP
    have : ∑ v ∈ S \ P, D G (insert v P) ≤ ∑ _v ∈ S \ P, 6 :=
      sum_le_sum fun v hv => deg_le16 hs hS hP hPS hv
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset hPS, hS, hP] at this
    omega
  have cd : (cnt G P).card ≤ D G P := card_le_card fun E hE => (mem_cnt.mp hE).1
  by_cases h26 : D G P ≤ 26
  · have c1 : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 5 * (D G P : ℤ) := by
      have : ∑ E ∈ star G P, m E ≤ 5 * D G P := by omega
      exact_mod_cast this
    have c2 : (D G P : ℤ) ≤ 26 := by exact_mod_cast h26
    have c3 : (0 : ℤ) ≤ D G P := by positivity
    nlinarith
  · have cb := cnt_bound hs hS hP hPS (by omega)
    rcases (by omega : D G P = 27 ∨ D G P = 28) with e | e
    · rw [e] at sU cb
      have c : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 120 := by
        have : ∑ E ∈ star G P, m E ≤ 120 := by omega
        exact_mod_cast this
      rw [e]; push_cast at c ⊢; linarith
    · rw [e] at sU cb
      have c : ((∑ E ∈ star G P, m E : ℕ) : ℤ) ≤ 112 := by
        have : ∑ E ∈ star G P, m E ≤ 112 := by omega
        exact_mod_cast this
      rw [e]; push_cast at c ⊢; linarith

/-- **Joint degree variance at 16 points.** -/
theorem variance16 (hs : Sys G S) (hS : S.card = 16) :
    ∑ P ∈ S.powersetCard 2, ((D G P : ℤ) - 28) ^ 2
      + 2 * ∑ T ∈ S.powersetCard 3, ((D G T : ℤ) - 6) ^ 2 ≤ 134400 - 420 * (G.card : ℤ) := by
  have c1 : Nat.choose 16 2 = 120 := by norm_num [Nat.choose]
  have c2 : Nat.choose 16 3 = 560 := by norm_num [Nat.choose]
  have c3 : Nat.choose 5 2 = 10 := by norm_num [Nat.choose]
  have c4 : Nat.choose 5 3 = 10 := by norm_num [Nat.choose]
  have pb : ∀ P ∈ S.powersetCard 2,
      2 * Up G P + ((D G P : ℤ) - 28) ^ 2 ≤ 784 - 20 * (D G P : ℤ) := by
    intro P hP
    rw [mem_powersetCard] at hP
    exact pair_bound16 hs hS hP.2 hP.1
  have sP := sum_le_sum pb
  rw [sum_add_distrib, ← mul_sum] at sP
  have r1 : ∑ P ∈ S.powersetCard 2, (784 - 20 * (D G P : ℤ))
      = 120 * 784 - 20 * ∑ P ∈ S.powersetCard 2, (D G P : ℤ) := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_powersetCard, hS, nsmul_eq_mul, c1]
    norm_num
  have r2 : ∑ T ∈ S.powersetCard 3, ((D G T : ℤ) - 6) ^ 2
      = ∑ T ∈ S.powersetCard 3, (D G T : ℤ) * ((D G T : ℤ) - 1)
        - 11 * ∑ T ∈ S.powersetCard 3, (D G T : ℤ) + 560 * 36 := by
    have : ∀ T ∈ S.powersetCard 3, ((D G T : ℤ) - 6) ^ 2
        = (D G T : ℤ) * ((D G T : ℤ) - 1) - 11 * (D G T : ℤ) + 36 := fun T _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_powersetCard, hS, c2]
    norm_num
  rw [r1, sumUp hs, sumD hs 2, c3] at sP
  rw [r2, sumD hs 3, c4]
  norm_num at sP ⊢
  linarith

section Max

open CancellativeFive.Weighted

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The 16-point variance bound at a minimal-support maximiser. -/
theorem variance16_max {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    (ht : (supp x).card = 16) :
    ∑ P ∈ (supp x).powersetCard 2, ((D (inSupp H x) P : ℤ) - 28) ^ 2
      + 2 * ∑ T ∈ (supp x).powersetCard 3, ((D (inSupp H x) T : ℤ) - 6) ^ 2
      ≤ 134400 - 420 * ((inSupp H x).card : ℤ) :=
  variance16 (sys_of_max hc hx) ht

end Max

end CancellativeFive.Incidence
