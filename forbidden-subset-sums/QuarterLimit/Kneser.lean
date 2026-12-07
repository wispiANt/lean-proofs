module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Stabilizers, quotient counts, and Kneser's theorem for finite abelian groups.
The finite induction follows Matt DeVos, *A short proof of Kneser's addition theorem*.
-/

open scoped Pointwise Classical
open Finset

namespace FiniteKneser

noncomputable section

-- Keep finset operations coherent when a quotient subgroup is unfolded.
local instance (priority := 10000) quotientDecEq {A : Type*} [AddGroup A]
    (H : AddSubgroup A) : DecidableEq (A ⧸ H) := Classical.decEq _
universe u
variable {G : Type u} [AddCommGroup G]

/-- The elements of a subgroup, as a finset. -/
def carrier [Finite G] (H : AddSubgroup G) : Finset G :=
  (Set.toFinite (H : Set G)).toFinset

@[simp] theorem mem_carrier [Finite G] {H : AddSubgroup G} {x : G} :
    x ∈ carrier H ↔ x ∈ H := Set.Finite.mem_toFinset _

@[simp] theorem coe_carrier [Finite G] (H : AddSubgroup G) :
    (carrier H : Set G) = H := Set.Finite.coe_toFinset _

@[simp] theorem card_carrier [Finite G] (H : AddSubgroup G) :
    (carrier H).card = Nat.card H := (Nat.card_eq_card_finite_toFinset _).symm

@[simp] theorem carrier_bot [Finite G] : carrier (⊥ : AddSubgroup G) = 0 := by
  ext; simp [Finset.mem_zero]

variable [DecidableEq G]

/-- The subgroup of translations which preserve `T`. -/
abbrev period (T : Finset G) : AddSubgroup G := AddAction.stabilizer G T

theorem mem_period_iff {T : Finset G} {g : G} :
    g ∈ period T ↔ g +ᵥ T = T := AddAction.mem_stabilizer_iff

theorem mem_period_iff_mem {T : Finset G} {g : G} :
    g ∈ period T ↔ ∀ t, g + t ∈ T ↔ t ∈ T := AddAction.mem_stabilizer_finset

private theorem mem_period_of_add {T : Finset G} {g : G}
    (h : ∀ t ∈ T, g + t ∈ T) : g ∈ period T :=
  AddAction.mem_stabilizer_finset'.2 fun t ht => h t ht

/-- A finset is a union of cosets of its stabilizer. -/
theorem add_period [Finite G] (T : Finset G) : T + carrier (period T) = T := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, g, hg, rfl⟩ := Finset.mem_add.1 ht
    rw [add_comm]
    exact (mem_period_iff_mem.1 (mem_carrier.1 hg) a).2 ha
  · exact fun ht => Finset.mem_add.2 ⟨t, ht, 0, mem_carrier.2 (AddSubgroup.zero_mem _), add_zero _⟩

/-- Pulling the quotient image back gives exactly the saturation by `H`. -/
theorem preimage_quotient_image [Finite G] (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (U : Finset G) :
    (QuotientAddGroup.mk' H) ⁻¹' (↑(U.image (QuotientAddGroup.mk' H)) : Set (G ⧸ H)) =
      (↑(U + carrier H) : Set G) := by
  rw [Finset.coe_image, QuotientAddGroup.coe_mk', QuotientAddGroup.preimage_image_mk_eq_add,
    Finset.coe_add, coe_carrier]

/-- Each occupied quotient fiber contributes exactly `|H|` elements to the saturation. -/
theorem card_add_carrier [Finite G] (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (U : Finset G) :
    (U + carrier H).card = Nat.card H * (U.image (QuotientAddGroup.mk' H)).card := by
  rw [← Nat.card_eq_finsetCard (U + carrier H), ← Nat.card_eq_finsetCard (U.image _)]
  change Nat.card ↥(↑(U + carrier H) : Set G) =
    Nat.card H * Nat.card ↥(↑(U.image (QuotientAddGroup.mk' H)) : Set (G ⧸ H))
  rw [Finset.coe_add, coe_carrier, Finset.coe_image, QuotientAddGroup.coe_mk']
  exact H.card_add_eq_card_addSubgroup_add_card_quotient (U : Set G)

/-- The quotient image of `T` by its period has trivial stabilizer. -/
theorem period_quotient_image [Finite G] (T : Finset G)
    [DecidableEq (G ⧸ period T)] :
    period (T.image (QuotientAddGroup.mk' (period T))) = ⊥ := by
  apply le_antisymm _ bot_le
  intro q hq
  let H := period T
  let : DecidableEq (G ⧸ H) := ‹DecidableEq (G ⧸ period T)›
  let π := QuotientAddGroup.mk' H
  change q ∈ period (T.image π) at hq
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H q
  have mem_iff (x : G) : π x ∈ T.image π ↔ x ∈ T := by
    have he : π ⁻¹' (↑(T.image π) : Set (G ⧸ H)) = (T : Set G) := by
      exact (preimage_quotient_image H T).trans (congrArg (fun s : Finset G => (s : Set G)) (add_period T))
    exact Set.ext_iff.1 he x
  have hg : g ∈ H := by
    apply mem_period_iff_mem.2
    intro t
    rw [← mem_iff (g + t), map_add, mem_period_iff_mem.1 hq, mem_iff]
  exact AddSubgroup.mem_bot.2 (QuotientAddGroup.eq_zero_iff g |>.2 hg)

/-- Quotient images commute with sumsets. -/
theorem quotient_image_add (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (X Y : Finset G) :
    (X + Y).image (QuotientAddGroup.mk' H) =
      X.image (QuotientAddGroup.mk' H) + Y.image (QuotientAddGroup.mk' H) := Finset.image_add (QuotientAddGroup.mk' H)

private theorem period_le_add_right (X Y : Finset G) : period X ≤ period (X + Y) := by
  intro g hg
  apply mem_period_of_add
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 ht
  exact Finset.mem_add.2 ⟨g + a, (mem_period_iff_mem.1 hg a).2 ha, b, hb, (add_assoc ..)⟩

variable [Finite G]

private def coset (P : AddSubgroup G) (a : G) : Finset G := {a} + carrier P

private theorem mem_coset {P : AddSubgroup G} {a x : G} :
    x ∈ coset P a ↔ QuotientAddGroup.mk' P x = QuotientAddGroup.mk' P a := by
  rw [eq_comm, QuotientAddGroup.mk'_eq_mk']
  simp [coset, Finset.mem_add, eq_comm]

private theorem card_coset (P : AddSubgroup G) (a : G) : (coset P a).card = Nat.card P := by
  rw [coset, Finset.card_singleton_add, card_carrier]

private theorem coset_subset_sat {P : AddSubgroup G} {U : Finset G} {a : G} (ha : a ∈ U) :
    coset P a ⊆ U + carrier P := by
  apply Finset.add_subset_add_right
  simpa using ha

private theorem coset_subset_period {C : Finset G} {P : AddSubgroup G} {a : G}
    (hP : P ≤ period C) (ha : a ∈ C) : coset P a ⊆ C := by
  intro b hb
  obtain ⟨g, hg, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' P).1 (mem_coset.1 hb).symm
  rw [add_comm]
  exact (mem_period_iff_mem.1 (hP hg) a).2 ha

private theorem partial_coset {Z : Finset G} {P : AddSubgroup G} (hP : ¬ P ≤ period Z) :
    ∃ z ∈ Z, ∃ w ∈ coset P z, w ∉ Z := by
  by_contra! h
  apply hP
  intro g hg
  apply mem_period_of_add
  intro z hz
  apply h z hz (g + z)
  rw [mem_coset, map_add]
  have hg' : QuotientAddGroup.mk' P g = 0 := QuotientAddGroup.eq_zero_iff g |>.2 hg
  rw [hg', zero_add]

private theorem add_fibers_subset_coset (P : AddSubgroup G) (X Y : Finset G) (x y : G) :
    (X ∩ coset P x) + (Y ∩ coset P y) ⊆ coset P (x + y) := by
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 ht
  rw [mem_coset, map_add, map_add, mem_coset.1 (mem_inter.1 ha).2,
    mem_coset.1 (mem_inter.1 hb).2]

/-- Adding a nonempty part of one previously empty coset leaves precisely the
stabilizer of that part, provided the coset is still not full. -/
private theorem period_union_partial {P : AddSubgroup G} {C D : Finset G} {z w : G}
    (hPC : P ≤ period C) (hD : D.Nonempty) (hDz : D ⊆ coset P z)
    (hw : w ∈ coset P z) (hwU : w ∉ C ∪ D) :
    period (C ∪ D) = period D ∧ period D < P := by
  let π := QuotientAddGroup.mk' P
  have same {d : G} (hd : d ∈ D) : π d = π w :=
    (mem_coset.1 (hDz hd)).trans (mem_coset.1 hw).symm
  have qle : period D ≤ P := by
    intro g hg
    obtain ⟨d, hd⟩ := hD
    have he := same ((mem_period_iff_mem.1 hg d).2 hd)
    change π (g + d) = π w at he
    rw [map_add, same hd, add_eq_right] at he
    exact QuotientAddGroup.eq_zero_iff g |>.1 he
  have eqp : period (C ∪ D) = period D := by
    apply le_antisymm
    · intro g hg
      apply mem_period_of_add
      intro d hd
      have hgd := (mem_period_iff_mem.1 hg d).2 (mem_union_right C hd)
      rcases mem_union.1 hgd with hC | hD'
      · exfalso
        have he : g + w ∈ coset P (g + d) := by
          rw [mem_coset, map_add, map_add, same hd]
        have hgw := coset_subset_period hPC hC he
        exact hwU ((mem_period_iff_mem.1 hg w).1 (mem_union_left D hgw))
      · exact hD'
    · intro g hg
      apply mem_period_of_add
      intro t ht
      rcases mem_union.1 ht with ht | ht
      · exact mem_union_left D ((mem_period_iff_mem.1 (hPC (qle hg)) t).2 ht)
      · exact mem_union_right C ((mem_period_iff_mem.1 hg t).2 ht)
  refine ⟨eqp, lt_of_le_of_ne qle ?_⟩
  intro he
  obtain ⟨d, hd⟩ := hD
  have hz : w ∈ coset P d := mem_coset.2 (same hd).symm
  exact hwU (mem_union_right C (coset_subset_period (le_of_eq he.symm) hd hz))

private theorem sat_inter_coset (U : Finset G) {P Q : AddSubgroup G} (hQP : Q ≤ P) (x : G) :
    (U + carrier Q) ∩ coset P x = (U ∩ coset P x) + carrier Q := by
  have same (u q : G) (hq : q ∈ carrier Q) : u + q ∈ coset P x ↔ u ∈ coset P x := by
    have h0 : QuotientAddGroup.mk' P q = 0 := QuotientAddGroup.eq_zero_iff q |>.2 (hQP (mem_carrier.1 hq))
    simp only [mem_coset, map_add, h0, add_zero]
  ext t
  constructor
  · intro ht
    obtain ⟨hus, hc⟩ := mem_inter.1 ht
    obtain ⟨u, hu, q, hq, rfl⟩ := Finset.mem_add.1 hus
    exact Finset.mem_add.2 ⟨u, mem_inter.2 ⟨hu, (same u q hq).1 hc⟩, q, hq, rfl⟩
  · intro ht
    obtain ⟨u, hu, q, hq, rfl⟩ := Finset.mem_add.1 ht
    exact mem_inter.2 ⟨Finset.mem_add.2 ⟨u, (mem_inter.1 hu).1, q, hq, rfl⟩,
      (same u q hq).2 (mem_inter.1 hu).2⟩

private theorem holes_bound (U : Finset G) {P Q : AddSubgroup G} (hQP : Q ≤ P)
    {a : G} (ha : a ∈ U) :
    Nat.card P + (U + carrier Q).card ≤
      (U + carrier P).card + ((U ∩ coset P a) + carrier Q).card := by
  have hsub : carrier Q ⊆ carrier P := fun _ hg => mem_carrier.2 (hQP (mem_carrier.1 hg))
  have hcard := card_sdiff_add_card_eq_card (Finset.add_subset_add_left hsub (s := U))
  have hholes := card_sdiff_add_card_inter (coset P a) (U + carrier Q)
  have hle := card_le_card (show coset P a \ (U + carrier Q) ⊆ (U + carrier P) \ (U + carrier Q) from
    fun _ ht => mem_sdiff.2 ⟨coset_subset_sat ha (mem_sdiff.1 ht).1, (mem_sdiff.1 ht).2⟩)
  rw [card_coset, inter_comm, sat_inter_coset U hQP] at hholes
  omega

omit [DecidableEq G] in
private theorem card_lt_of_subgroup_lt {P Q : AddSubgroup G} (h : Q < P) : Nat.card Q < Nat.card P := by
  rw [← card_carrier, ← card_carrier]
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun _ ht => mem_carrier.2 (h.le (mem_carrier.1 ht)), ?_⟩
  intro he
  exact h.ne (SetLike.coe_injective ((coe_carrier Q).symm.trans ((congrArg (fun s : Finset G => (s : Set G)) he).trans (coe_carrier P))))

private theorem subset_sat (U : Finset G) (P : AddSubgroup G) : U ⊆ U + carrier P :=
  fun t ht => Finset.mem_add.2 ⟨t, ht, 0, mem_carrier.2 P.zero_mem, add_zero t⟩

private theorem sat_mono (U : Finset G) {P Q : AddSubgroup G} (h : Q ≤ P) :
    U + carrier Q ⊆ U + carrier P :=
  Finset.add_subset_add_left fun _ ht => mem_carrier.2 (h (mem_carrier.1 ht))

omit [DecidableEq G] in
private theorem nat_card_bot : Nat.card (⊥ : AddSubgroup G) = 1 := by
  rw [← card_carrier, carrier_bot, Finset.card_zero]

private theorem fiber_union {α : Type*} [DecidableEq α] (X Y E : Finset α) :
    (X ∪ Y) ∩ E = (X ∩ E) ∪ (Y ∩ E) := by
  ext t
  simp only [mem_inter, mem_union]
  tauto

private theorem coset_holes {α : Type*} [DecidableEq α] (X Y E : Finset α) :
    E.card ≤ (E \ (X ∪ Y)).card + (X ∩ E).card + (Y ∩ E).card := by
  have he := card_sdiff_add_card_inter E (X ∪ Y)
  rw [inter_comm, fiber_union] at he
  have h := card_union_le (X ∩ E) (Y ∩ E)
  omega

private theorem two_coset_holes (U : Finset G) (P : AddSubgroup G) {x y : G}
    (hx : x ∈ U) (hy : y ∈ U) (hne : coset P x ≠ coset P y) :
    U.card + (coset P x \ U).card + (coset P y \ U).card ≤ (U + carrier P).card := by
  have hdisj : Disjoint (coset P x) (coset P y) := by
    apply Finset.disjoint_left.2
    intro w hwx hwy
    have he := (mem_coset.1 hwx).symm.trans (mem_coset.1 hwy)
    apply hne
    ext t
    simp only [mem_coset, he]
  have hd : Disjoint (coset P x \ U) (coset P y \ U) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hdisj)
  have hs : (coset P x \ U) ∪ (coset P y \ U) ⊆ (U + carrier P) \ U := by
    intro t ht
    rcases mem_union.1 ht with ht | ht
    · exact mem_sdiff.2 ⟨coset_subset_sat hx (mem_sdiff.1 ht).1, (mem_sdiff.1 ht).2⟩
    · exact mem_sdiff.2 ⟨coset_subset_sat hy (mem_sdiff.1 ht).1, (mem_sdiff.1 ht).2⟩
  have hle := card_le_card hs
  rw [card_union_of_disjoint hd] at hle
  have he := card_sdiff_add_card_eq_card (subset_sat U P)
  omega

private def KneserBound (X Y : Finset G) : Prop :=
  let H := period (X + Y)
  (X + Y).card + Nat.card H ≥ (X + carrier H).card + (Y + carrier H).card

private def SmallerBounds (X Y : Finset G) : Prop :=
  ∀ A B : Finset G, A.Nonempty → B.Nonempty →
    (A + B).card + A.card < (X + Y).card + X.card → KneserBound A B

private def Admissible (I U Z C : Finset G) : Prop :=
  C.Nonempty ∧ C ⊆ Z ∧ I.card + (U + carrier (period C)).card ≤ C.card + Nat.card (period C)

/-- The minimum-period argument's estimates for one pair of fibers. -/
private theorem fiber_estimates (X Y I U C : Finset G) (ih : SmallerBounds X Y)
    (hC : Admissible I U (X + Y) C)
    (hmin : ∀ W, Admissible I U (X + Y) W → Nat.card (period C) ≤ Nat.card (period W))
    {z w : G} (hw : w ∈ coset (period C) z) (hwZ : w ∉ X + Y)
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hAX : A ⊆ X)
    (hDZ : A + B ⊆ X + Y) (hDz : A + B ⊆ coset (period C) z) :
    let P := period C
    let Q := period (A + B)
    Q ≤ P ∧
      (U + carrier P).card + (A + carrier Q).card + (B + carrier Q).card <
        (U + carrier Q).card + Nat.card P ∧
      A.card + B.card + Nat.card Q ≤ Nat.card P ∧
      (U + carrier P).card + I.card + A.card + B.card ≤
        (X + Y).card + Nat.card P + Nat.card Q := by
  dsimp only
  have hD := hA.add hB
  have hdisj : Disjoint C (A + B) := by
    apply Finset.disjoint_left.2
    intro d hdC hdD
    have hwd : w ∈ coset (period C) d := mem_coset.2 ((mem_coset.1 hw).trans (mem_coset.1 (hDz hdD)).symm)
    exact hwZ (hC.2.1 (coset_subset_period le_rfl hdC hwd))
  have hSub : C ∪ (A + B) ⊆ X + Y := union_subset hC.2.1 hDZ
  have hwU : w ∉ C ∪ (A + B) := fun h => hwZ (hSub h)
  obtain ⟨heq, hlt⟩ := period_union_partial le_rfl hD hDz hw hwU
  have hunion := card_union_of_disjoint hdisj
  have hcard := card_le_card hSub
  have hCpos := card_pos.2 hC.1
  have hAle := card_le_card hAX
  have hk := ih A B hA hB (by omega)
  dsimp only [KneserBound] at hk
  have hNot : ¬ Admissible I U (X + Y) (C ∪ (A + B)) := by
    intro h
    have hh := hmin _ h
    rw [heq] at hh
    exact (Nat.not_le_of_lt (card_lt_of_subgroup_lt hlt)) hh
  have hfail : (C ∪ (A + B)).card + Nat.card (period (A + B)) <
      I.card + (U + carrier (period (A + B))).card := by
    apply Nat.lt_of_not_ge
    intro h
    exact hNot ⟨hC.1.mono subset_union_left, hSub, by rwa [heq]⟩
  have hCnum := hC.2.2
  have hstrict : (U + carrier (period C)).card + (A + carrier (period (A + B))).card +
      (B + carrier (period (A + B))).card < (U + carrier (period (A + B))).card + Nat.card (period C) := by
    omega
  have hsle := card_le_card (sat_mono U hlt.le)
  have hsum : (A + carrier (period (A + B))).card + (B + carrier (period (A + B))).card <
      Nat.card (period C) := by omega
  obtain ⟨m, hm⟩ := AddSubgroup.card_dvd_of_le hlt.le
  have hm' := hsum
  rw [card_add_carrier, card_add_carrier, ← Nat.mul_add, hm] at hm'
  have hnext := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hm')
  have hmul := Nat.mul_le_mul_left (Nat.card (period (A + B))) hnext
  rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.mul_add, ← card_add_carrier,
    ← card_add_carrier, ← hm] at hmul
  have ha := card_le_card (subset_sat A (period (A + B)))
  have hb := card_le_card (subset_sat B (period (A + B)))
  exact ⟨hlt.le, hstrict, by omega, by omega⟩

/-- The aperiodic induction step once the two summands overlap properly. -/
private theorem aperiodic_inter (X Y : Finset G) (hbot : period (X + Y) = ⊥)
    (hinter : (X ∩ Y).Nonempty) (hproper : (X ∩ Y).card < X.card)
    (ih : SmallerBounds X Y) : X.card + Y.card ≤ (X + Y).card + 1 := by
  let I := X ∩ Y
  let U := X ∪ Y
  have htotal : U.card + I.card = X.card + Y.card := card_union_add_card_inter X Y
  by_contra! hfail
  have hIU : I + U ⊆ X + Y := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 ht
    rcases mem_union.1 hb with hb | hb
    · exact Finset.mem_add.2 ⟨b, hb, a, (mem_inter.1 ha).2, add_comm b a⟩
    · exact Finset.mem_add.2 ⟨a, (mem_inter.1 ha).1, b, hb, rfl⟩
  have hUn : U.Nonempty := hinter.mono (inter_subset_left.trans subset_union_left)
  -- The smaller pair (intersection, union) supplies an admissible set.
  have hEx : ∃ n : ℕ, ∃ C, Admissible I U (X + Y) C ∧ Nat.card (period C) = n := by
    have hle := card_le_card hIU
    have hk := ih I U hinter hUn (by change I.card < X.card at hproper; omega)
    dsimp only [KneserBound] at hk
    have hi := card_le_card (subset_sat I (period (I + U)))
    exact ⟨Nat.card (period (I + U)), I + U, ⟨hinter.add hUn, hIU, by omega⟩, rfl⟩
  obtain ⟨C, hC, hc⟩ := Nat.find_spec hEx
  have hmin (W : Finset G) (hW : Admissible I U (X + Y) W) :
      Nat.card (period C) ≤ Nat.card (period W) :=
    hc.symm ▸ Nat.find_min' hEx ⟨W, hW, rfl⟩
  let P := period C
  have hp : P ≠ ⊥ := by
    intro hb
    have hnum := hC.2.2
    change I.card + (U + carrier P).card ≤ C.card + Nat.card P at hnum
    rw [hb, carrier_bot, add_zero, nat_card_bot] at hnum
    have hle := card_le_card hC.2.1
    omega
  -- A nontrivial period of C cannot stabilize the aperiodic sumset.
  have hnp : ¬ P ≤ period (X + Y) := by
    rw [hbot, le_bot_iff]
    exact hp
  obtain ⟨z, hz, w, hw, hwZ⟩ := partial_coset hnp
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
  let E := coset P x
  let F := coset P y
  let A₁ := X ∩ E
  let B₁ := Y ∩ F
  let A₂ := X ∩ F
  let B₂ := Y ∩ E
  have hxU : x ∈ U := mem_union_left Y hx
  have hyU : y ∈ U := mem_union_right X hy
  have ha₁ : A₁.Nonempty := ⟨x, mem_inter.2 ⟨hx, mem_coset.2 rfl⟩⟩
  have hb₁ : B₁.Nonempty := ⟨y, mem_inter.2 ⟨hy, mem_coset.2 rfl⟩⟩
  have est₁ := fiber_estimates X Y I U C ih hC hmin hw hwZ A₁ B₁ ha₁ hb₁
    inter_subset_left (Finset.add_subset_add inter_subset_left inter_subset_left)
    (add_fibers_subset_coset P X Y x y)
  dsimp only at est₁
  let Q := period (A₁ + B₁)
  obtain ⟨hq, hstrict, hsum₁, hsum₁'⟩ := est₁
  change Q ≤ P at hq
  change (U + carrier P).card + (A₁ + carrier Q).card + (B₁ + carrier Q).card <
    (U + carrier Q).card + Nat.card P at hstrict
  have hE : (U ∩ E) + carrier Q = (A₁ + carrier Q) ∪ (B₂ + carrier Q) := by
    simp only [U, fiber_union, Finset.union_add, A₁, B₂]
  have hF : (U ∩ F) + carrier Q = (A₂ + carrier Q) ∪ (B₁ + carrier Q) := by
    simp only [U, fiber_union, Finset.union_add, A₂, B₁]
  have hhE := holes_bound U hq hxU
  have hhF := holes_bound U hq hyU
  change Nat.card P + (U + carrier Q).card ≤ (U + carrier P).card + ((U ∩ E) + carrier Q).card at hhE
  change Nat.card P + (U + carrier Q).card ≤ (U + carrier P).card + ((U ∩ F) + carrier Q).card at hhF
  -- A missing crossed fiber, or coincident cosets, leaves too many holes.
  have hb₂ : B₂.Nonempty := by
    by_contra hn
    have hem := Finset.not_nonempty_iff_eq_empty.1 hn
    rw [hE, hem, Finset.empty_add, union_empty] at hhE
    omega
  have ha₂ : A₂.Nonempty := by
    by_contra hn
    have hem := Finset.not_nonempty_iff_eq_empty.1 hn
    rw [hF, hem, Finset.empty_add, empty_union] at hhF
    omega
  have hEF : E ≠ F := by
    intro he
    have he' : B₂ = B₁ := congrArg (fun S : Finset G => Y ∩ S) he
    rw [hE, he'] at hhE
    have hle := card_union_le (A₁ + carrier Q) (B₁ + carrier Q)
    omega
  have hw' : w ∈ coset P (y + x) := by simpa only [add_comm y x] using hw
  have est₂ := fiber_estimates X Y I U C ih hC hmin hw' hwZ A₂ B₂ ha₂ hb₂
    inter_subset_left (Finset.add_subset_add inter_subset_left inter_subset_left)
    (add_fibers_subset_coset P X Y y x)
  dsimp only at est₂
  obtain ⟨_, _, hsum₂, hsum₂'⟩ := est₂
  change A₁.card + B₁.card + Nat.card Q ≤ Nat.card P at hsum₁
  change (U + carrier P).card + I.card + A₁.card + B₁.card ≤
      (X + Y).card + Nat.card P + Nat.card Q at hsum₁'
  change A₂.card + B₂.card + Nat.card (period (A₂ + B₂)) ≤ Nat.card P at hsum₂
  change (U + carrier P).card + I.card + A₂.card + B₂.card ≤
      (X + Y).card + Nat.card P + Nat.card (period (A₂ + B₂)) at hsum₂'
  -- The two strict numerical estimates contradict coverage of the two cosets.
  have hsat := two_coset_holes U P hxU hyU hEF
  change U.card + (E \ U).card + (F \ U).card ≤ (U + carrier P).card at hsat
  have hcoverE := coset_holes X Y E
  have hcoverF := coset_holes X Y F
  have hEc : E.card = Nat.card P := card_coset P x
  have hFc : F.card = Nat.card P := card_coset P y
  change E.card ≤ (E \ U).card + A₁.card + B₂.card at hcoverE
  change F.card ≤ (F \ U).card + A₂.card + B₁.card at hcoverF
  omega

omit [Finite G] in
private theorem period_translate (T : Finset G) (a : G) :
    period (T + {a}) = period T := by
  refine le_antisymm ?_ (period_le_add_right T {a})
  have h := period_le_add_right (T + {a}) {-a}
  have he : (T + {a}) + {-a} = T := by
    rw [add_assoc, Finset.singleton_add_singleton, add_neg_cancel]
    change T + 0 = T
    exact add_zero T
  rw [he] at h
  exact h

private theorem aperiodic (X Y : Finset G) (hX : X.Nonempty) (hbot : period (X + Y) = ⊥)
    (ih : SmallerBounds X Y) : X.card + Y.card ≤ (X + Y).card + 1 := by
  by_cases hcard : X.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 hcard
    rw [Finset.card_singleton_add, card_singleton, Nat.add_comm]
  obtain ⟨x, hx⟩ := hX
  have hother : ∃ x' ∈ X, x' ≠ x := by
    by_contra! hh
    apply hcard
    apply card_eq_one.2
    refine ⟨x, le_antisymm ?_ ?_⟩
    · exact fun t ht => mem_singleton.2 (hh t ht)
    · exact singleton_subset_iff.2 hx
  obtain ⟨x', hx', hne⟩ := hother
  have hyEx : ∃ y ∈ Y, (x' - x) + y ∉ Y := by
    by_contra! h
    have hgY := mem_period_of_add h
    have hg := period_le_add_right Y X hgY
    rw [add_comm, hbot, AddSubgroup.mem_bot, sub_eq_zero] at hg
    exact hne hg
  obtain ⟨y, hy, hy'⟩ := hyEx
  let a := x - y
  let Y' := Y + {a}
  have hsum : X + Y' = (X + Y) + {a} := (add_assoc ..).symm
  have hcs : (X + Y').card = (X + Y).card := by rw [hsum, Finset.card_add_singleton]
  have hcy : Y'.card = Y.card := Finset.card_add_singleton Y a
  have hb' : period (X + Y') = ⊥ := by rw [hsum, period_translate, hbot]
  have hxy : (X ∩ Y').Nonempty := by
    refine ⟨x, mem_inter.2 ⟨hx, Finset.mem_add.2 ⟨y, hy, a, mem_singleton_self _, ?_⟩⟩⟩
    dsimp [a]
    abel
  have hx'ny : x' ∉ Y' := by
    intro ht
    obtain ⟨t, ht, b, hb, he⟩ := Finset.mem_add.1 ht
    have hab : b = a := mem_singleton.1 hb
    subst b
    have he' : (x' - x) + y = t := by rw [← he]; dsimp [a]; abel
    exact hy' (he'.symm ▸ ht)
  have hlt : (X ∩ Y').card < X.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, ?_⟩
    intro he
    have hf : x' ∈ X ∩ Y' := he.symm ▸ hx'
    exact hx'ny (mem_inter.1 hf).2
  have ih' : SmallerBounds X Y' := by
    intro A B hA hB h
    rw [hcs] at h
    exact ih A B hA hB h
  simpa only [hcs, hcy] using aperiodic_inter X Y' hb' hxy hlt ih'

/-- Strong induction on sumset size plus first-summand size, uniformly in the group. -/
private theorem kneser_measure (n : ℕ) :
    ∀ (A : Type u) [AddCommGroup A] [DecidableEq A] [Finite A], ∀ X Y : Finset A,
      X.Nonempty → Y.Nonempty → (X + Y).card + X.card = n → KneserBound X Y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ _ X Y hX hY hn
    let H := period (X + Y)
    by_cases hb : H = ⊥
    · have hsmall : SmallerBounds X Y := by
        intro V W hV hW hvw
        exact ih _ (hvw.trans_eq hn) A V W hV hW rfl
      have h := aperiodic X Y hX hb hsmall
      change (X + Y).card + Nat.card H ≥ (X + carrier H).card + (Y + carrier H).card
      rwa [hb, carrier_bot, add_zero, add_zero, nat_card_bot]
    · let π := QuotientAddGroup.mk' H
      let V := X.image π
      let W := Y.image π
      have hV : V.Nonempty := hX.image π
      have hW : W.Nonempty := hY.image π
      have hsum : (X + Y).image π = V + W := quotient_image_add H X Y
      have hp : period (V + W) = ⊥ := hsum ▸ period_quotient_image (X + Y)
      have hZ : (X + Y).card = Nat.card H * (V + W).card := by
        rw [← hsum]
        exact (congrArg Finset.card (add_period (X + Y))).symm.trans (card_add_carrier H (X + Y))
      have hbig : 1 < Nat.card H := by
        have h := card_lt_of_subgroup_lt (bot_lt_iff_ne_bot.2 hb)
        rwa [nat_card_bot] at h
      have hlt : (V + W).card < (X + Y).card := by
        rw [hZ]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hbig (card_pos.2 (hV.add hW))
      have hVle : V.card ≤ X.card := card_image_le
      have hquot := ih _ (by omega) (A ⧸ H) V W hV hW rfl
      change (V + W).card + Nat.card (period (V + W)) ≥
        (V + carrier (period (V + W))).card + (W + carrier (period (V + W))).card at hquot
      rw [hp, carrier_bot, add_zero, add_zero, nat_card_bot] at hquot
      change (X + Y).card + Nat.card H ≥ (X + carrier H).card + (Y + carrier H).card
      have hXsat : (X + carrier H).card = Nat.card H * V.card := card_add_carrier H X
      have hYsat : (Y + carrier H).card = Nat.card H * W.card := card_add_carrier H Y
      simpa only [Nat.mul_add, Nat.mul_one, ← hZ, ← hXsat, ← hYsat] using
        Nat.mul_le_mul_left (Nat.card H) hquot

/-- Kneser: `|X + Y| + |H| ≥ |X + H| + |Y + H|`, where `H` stabilizes `X + Y`. -/
theorem kneser (X Y : Finset G) (hX : X.Nonempty) (hY : Y.Nonempty) :
    let H := period (X + Y)
    (X + Y).card + Nat.card H ≥ (X + carrier H).card + (Y + carrier H).card :=
  kneser_measure _ G X Y hX hY rfl

private theorem repeated_aperiodic (V : Finset G) (hV : V.Nonempty) {j : ℕ}
    (hj : 1 ≤ j) (hp : period (j • V) = ⊥) :
    j * V.card ≤ (j • V).card + (j - 1) := by
  have hperiod (n : ℕ) (hn : n ≤ j) : period (n • V) = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      period (n • V) ≤ period (n • V + (j - n) • V) := period_le_add_right ..
      _ = ⊥ := by rw [← add_nsmul, Nat.add_sub_of_le hn, hp]
  have growth (k : ℕ) (hk : k + 1 ≤ j) : (k + 1) * V.card ≤ ((k + 1) • V).card + k := by
    induction k with
    | zero => simp only [Nat.zero_add, Nat.one_mul, one_nsmul, Nat.add_zero, le_refl]
    | succ k ih =>
      have he : (k + 1 + 1) • V = (k + 1) • V + V := succ_nsmul ..
      have hbot : period ((k + 1) • V + V) = ⊥ := he ▸ hperiod _ hk
      have h := kneser ((k + 1) • V) V hV.nsmul hV
      dsimp only at h
      rw [hbot, carrier_bot, add_zero, add_zero, nat_card_bot, ← he] at h
      have hprev := ih (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  simpa only [Nat.sub_add_cancel hj] using growth (j - 1) (by omega)

/-- Repeated Kneser: `|jS| ≥ j|S + H| - (j-1)|H|`, where `H` stabilizes `jS`. -/
theorem kneser_repeated (S : Finset G) (hS : S.Nonempty) {j : ℕ} (hj : 2 ≤ j) :
    let H := period (j • S)
    (j • S).card ≥ j * (S + carrier H).card - (j - 1) * Nat.card H := by
  dsimp only
  let H := period (j • S)
  let π := QuotientAddGroup.mk' H
  let V := S.image π
  have hsum : (j • S).image π = j • V := Finset.image_nsmul π S j
  have hp : period (j • V) = ⊥ := hsum ▸ period_quotient_image (j • S)
  have hZ : (j • S).card = Nat.card H * (j • V).card := by
    rw [← hsum]
    exact (congrArg Finset.card (add_period (j • S))).symm.trans (card_add_carrier H (j • S))
  have hsat : (S + carrier H).card = Nat.card H * V.card := card_add_carrier H S
  have hg := repeated_aperiodic V (hS.image π) (by omega) hp
  have hm := Nat.mul_le_mul_left (Nat.card H) hg
  rw [Nat.mul_add, ← hZ, Nat.mul_left_comm (Nat.card H) j, ← hsat,
    Nat.mul_comm (Nat.card H) (j - 1)] at hm
  exact Nat.sub_le_iff_le_add.2 hm

#print axioms mem_period_iff
#print axioms mem_period_iff_mem
#print axioms add_period
#print axioms preimage_quotient_image
#print axioms card_add_carrier
#print axioms period_quotient_image
#print axioms quotient_image_add
#print axioms kneser
#print axioms kneser_repeated

end
end FiniteKneser
