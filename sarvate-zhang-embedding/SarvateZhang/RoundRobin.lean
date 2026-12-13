module

public import SarvateZhang.Defs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open Function
noncomputable section

/-- The midpoint colors the finite edges; an infinity edge uses its finite endpoint.
The diagonal is immaterial. -/
def roundRobinColor {A : Type*} [AddCommGroup A]
    (d : Bijective (fun x : A => x + x)) : Option A → Option A → A
  | some x, some y => (Equiv.ofBijective _ d).symm (x + y)
  | some x, none | none, some x => x
  | none, none => 0

theorem roundRobinColor_comm {A : Type*} [AddCommGroup A]
    (d : Bijective (fun x : A => x + x)) (x y : Option A) :
    roundRobinColor d x y = roundRobinColor d y x := by
  cases x <;> cases y <;> simp [roundRobinColor, add_comm]

theorem roundRobinColor_some_iff {A : Type*} [AddCommGroup A]
    (d : Bijective (fun x : A => x + x)) (x y c : A) :
    roundRobinColor d (some x) (some y) = c ↔ x + y = c + c := by
  exact (Equiv.ofBijective _ d).symm_apply_eq

theorem roundRobin_factorization {A : Type*} [AddCommGroup A]
    (d : Bijective (fun x : A => x + x)) (x : Option A) (c : A) :
    ∃! y : Option A, y ≠ x ∧ roundRobinColor d x y = c := by
  cases x with
  | none =>
    refine ⟨some c, by simp [roundRobinColor], ?_⟩
    rintro (_ | y) h
    · simp at h
    · simpa [roundRobinColor] using h
  | some x =>
    by_cases h : c = x
    · subst c
      refine ⟨none, by simp [roundRobinColor], ?_⟩
      rintro (_ | y) ⟨hne, hc⟩
      · rfl
      · rw [roundRobinColor_some_iff] at hc
        exact (hne (congrArg some (add_left_cancel hc))).elim
    · have ht : c + c - x ≠ x := by
        intro e
        exact h (d.1 (sub_eq_iff_eq_add.mp e))
      refine ⟨some (c + c - x), ⟨by simpa, (roundRobinColor_some_iff ..).2 (by abel)⟩, ?_⟩
      rintro (_ | y) ⟨_, hc⟩
      · exact (h hc.symm).elim
      · rw [roundRobinColor_some_iff] at hc
        congr 1
        rw [← hc]
        abel

theorem zmod_double_bijective {n : ℕ} (hn : Odd n) :
    Bijective (fun x : ZMod n => x + x) := by
  have h : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_left
  obtain ⟨u, hu⟩ := h
  change (u : ZMod n) = 2 at hu
  let e : ZMod n ≃ ZMod n :=
    { toFun := (↑u * ·)
      invFun := (↑u⁻¹ * ·)
      left_inv := fun x => by dsimp; rw [← mul_assoc]; simp
      right_inv := fun x => by dsimp; rw [← mul_assoc]; simp }
  simpa [e, hu, two_mul] using e.bijective

theorem prod_double_bijective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (dA : Bijective (fun x : A => x + x)) (dB : Bijective (fun x : B => x + x)) :
    Bijective (fun x : A × B => x + x) := by
  refine ⟨fun x y h => Prod.ext (dA.1 (congrArg Prod.fst h)) (dB.1 (congrArg Prod.snd h)), ?_⟩
  intro x
  obtain ⟨a, ha⟩ := dA.2 x.1
  obtain ⟨b, hb⟩ := dB.2 x.2
  exact ⟨(a, b), Prod.ext ha hb⟩

section Shortening

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The surviving finite labels have nonzero group coordinate, or are the origin. -/
def RRSurvives (a : A × B) : Prop := a.1 ≠ 0 ∨ a = 0
abbrev RRFinite (A B : Type*) [AddCommGroup A] [AddCommGroup B] :=
  {a : A × B // RRSurvives a}
abbrev RRVertex (A B : Type*) [AddCommGroup A] [AddCommGroup B] :=
  (A × B) ⊕ Option (RRFinite A B)

private def finV (x : RRFinite A B) : RRVertex A B := .inr (some x)
private def infV : RRVertex A B := .inr none

/-- The hole consists of the zero old group, the new origin, and infinity. -/
def rrOutside : RRVertex A B → Prop
  | .inl a => a.1 ≠ 0
  | .inr (some x) => x.val.1 ≠ 0
  | .inr none => False

def rrAllowed (x y : RRVertex A B) : Prop :=
  (rrOutside x ∨ rrOutside y) ∧
    match x, y with
    | .inl a, .inl b => a.1 = b.1
    | _, _ => True

private def finiteBlock (a : A × B) (x y : RRFinite A B) : Finset (RRVertex A B) := by
  classical exact {Sum.inl a, finV x, finV y}

private def infinityBlock (x : RRFinite A B) : Finset (RRVertex A B) := by
  classical exact {Sum.inl x.val, finV x, infV}

private def repairBlock (a b : A × B) (x : RRFinite A B) : Finset (RRVertex A B) := by
  classical exact {finV x, Sum.inl a, Sum.inl b}

/-- The last constructor indexes repairs by their unordered old pair: the surviving
label is their sum and the two deleted labels are their differences. -/
private inductive RRBlock : Finset (RRVertex A B) → Prop
  | finite (a : A × B) (x y : RRFinite A B) (hxy : x ≠ y)
      (h : x.val + y.val = a + a) : RRBlock (finiteBlock a x y)
  | infinity (x : RRFinite A B) (hx : x.val.1 ≠ 0) : RRBlock (infinityBlock x)
  | repair (a b : A × B) (x : RRFinite A B) (hab : a ≠ b)
      (hg : a.1 = b.1) (ha : a.1 ≠ 0) (hx : x.val = a + b) :
      RRBlock (repairBlock a b x)

private theorem finiteBlock_swap (a : A × B) (x y : RRFinite A B) :
    finiteBlock a x y = finiteBlock a y x := by
  ext z
  simp [finiteBlock, or_comm]

private theorem repairBlock_swap (a b : A × B) (x : RRFinite A B) :
    repairBlock a b x = repairBlock b a x := by
  ext z
  simp [repairBlock, or_comm]

private theorem rrBlock_card {T : Finset (RRVertex A B)} (h : RRBlock T) : T.card = 3 := by
  classical
  cases h with
  | finite a x y hn h => simp [finiteBlock, finV, hn]
  | infinity x hx => simp [infinityBlock, finV, infV]
  | repair a b x hn hg ha hx => simp [repairBlock, finV, hn]

private theorem survivor_eq_zero {x : RRFinite A B} (h : x.val.1 = 0) : x.val = 0 :=
  x.property.resolve_left (not_not_intro h)

private theorem survivor_nonzero {x y : RRFinite A B} (h : x ≠ y) :
    x.val.1 ≠ 0 ∨ y.val.1 ≠ 0 := by
  by_cases hx : x.val.1 = 0
  · exact Or.inr fun hy => h (Subtype.ext ((survivor_eq_zero hx).trans (survivor_eq_zero hy).symm))
  · exact Or.inl hx

private theorem same_group_ne_survives_sub {a b : A × B} (hg : a.1 = b.1) (hn : a ≠ b) :
    ¬ RRSurvives (a - b) := by
  simp [RRSurvives, hg, sub_eq_zero, hn]

private theorem doubled_ne_zero (d : Injective (fun x : A => x + x)) {a : A}
    (ha : a ≠ 0) : a + a ≠ 0 := fun h => ha (d (by simpa using h))

private theorem rr_oldOld_cases {a b : A × B} {T : Finset (RRVertex A B)}
    (hab : a ≠ b) (ht : RRBlock T) (ha : Sum.inl a ∈ T) (hb : Sum.inl b ∈ T) :
    a.1 = b.1 ∧ a.1 ≠ 0 ∧ ∃ x : RRFinite A B, x.val = a + b ∧ T = repairBlock a b x := by
  cases ht with
  | finite c x y hn hc =>
    simp [finiteBlock, finV] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  | infinity x hx =>
    simp [infinityBlock, finV, infV] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  | repair c e x hn hg hc hx =>
    simp [repairBlock, finV] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨hg, hc, x, hx, rfl⟩
    · exact ⟨hg.symm, hg ▸ hc, x, by rwa [add_comm], repairBlock_swap ..⟩
    · exact (hab rfl).elim

private theorem rr_finFin_cases {x y : RRFinite A B} {T : Finset (RRVertex A B)}
    (hxy : x ≠ y) (ht : RRBlock T) (hx : finV x ∈ T) (hy : finV y ∈ T) :
    ∃ a : A × B, x.val + y.val = a + a ∧ T = finiteBlock a x y := by
  cases ht with
  | finite a u v hn ha =>
    simp [finiteBlock, finV] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨a, ha, rfl⟩
    · exact ⟨a, by rwa [add_comm], finiteBlock_swap ..⟩
    · exact (hxy rfl).elim
  | infinity u hu =>
    simp [infinityBlock, finV, infV] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | repair a b u hab hg ha hu =>
    simp [repairBlock, finV] at hx hy
    exact (hxy (hx.trans hy.symm)).elim

private theorem rr_infinity_cases {T : Finset (RRVertex A B)} (ht : RRBlock T) (hi : infV ∈ T) :
    ∃ x : RRFinite A B, x.val.1 ≠ 0 ∧ T = infinityBlock x := by
  cases ht with
  | finite a x y hxy h => simp [infV, finiteBlock, finV] at hi
  | infinity x hx => exact ⟨x, hx, rfl⟩
  | repair a b x hab hg ha hx => simp [infV, repairBlock, finV] at hi

private theorem rr_oldFin_cases {a : A × B} {x : RRFinite A B} {T : Finset (RRVertex A B)}
    (ht : RRBlock T) (ha : Sum.inl a ∈ T) (hx : finV x ∈ T) :
    (∃ y : RRFinite A B, x ≠ y ∧ y.val = a + a - x.val ∧ T = finiteBlock a x y) ∨
    (x.val = a ∧ a.1 ≠ 0 ∧ T = infinityBlock x) ∨
    (¬ RRSurvives (a + a - x.val) ∧ a.1 ≠ 0 ∧ T = repairBlock a (x.val - a) x) := by
  cases ht with
  | finite c u v huv hc =>
    simp [finiteBlock, finV] at ha hx
    subst c
    rcases hx with rfl | rfl
    · exact Or.inl ⟨v, huv, by rw [← hc]; abel, rfl⟩
    · exact Or.inl ⟨u, huv.symm, by rw [← hc]; abel, finiteBlock_swap ..⟩
  | infinity u hu =>
    simp [infinityBlock, finV, infV] at ha hx
    subst u
    exact Or.inr (Or.inl ⟨ha.symm, ha.symm ▸ hu, rfl⟩)
  | repair c b u hcb hg hc hu =>
    simp [repairBlock, finV] at ha hx
    subst u
    rcases ha with rfl | rfl
    · have hm : a + a - x.val = a - b := by rw [hu]; abel
      have hb : x.val - a = b := by rw [hu]; abel
      exact Or.inr (Or.inr ⟨hm ▸ same_group_ne_survives_sub hg hcb, hc, by rw [hb]⟩)
    · have hm : a + a - x.val = a - c := by rw [hu]; abel
      have hb : x.val - a = c := by rw [hu]; abel
      exact Or.inr (Or.inr ⟨hm ▸ same_group_ne_survives_sub hg.symm hcb.symm,
        hg ▸ hc, by rw [hb]; exact repairBlock_swap ..⟩)

private theorem rrAllowed_comm (x y : RRVertex A B) : rrAllowed x y ↔ rrAllowed y x := by
  cases x <;> cases y <;> simp [rrAllowed, or_comm, eq_comm]

private theorem rrBlock_allowed
    {x y : RRVertex A B} {T : Finset (RRVertex A B)}
    (hxy : x ≠ y) (ht : RRBlock T) (hx : x ∈ T) (hy : y ∈ T) : rrAllowed x y := by
  have mixed (a : A × B) (u : RRFinite A B) (ha : Sum.inl a ∈ T) (hu : finV u ∈ T) :
      a.1 ≠ 0 ∨ u.val.1 ≠ 0 := by
    rcases rr_oldFin_cases ht ha hu with ⟨v, hn, he, _⟩ | ⟨_, hn, _⟩ | ⟨_, hn, _⟩
    · by_cases hau : a.1 = 0
      · refine Or.inr fun huz => ?_
        have hvz : v.val.1 = 0 := by
          have h := congrArg Prod.fst he
          simpa [hau, huz] using h
        exact hn (Subtype.ext ((survivor_eq_zero huz).trans (survivor_eq_zero hvz).symm))
      · exact Or.inl hau
    · exact Or.inl hn
    · exact Or.inl hn
  have oldInf (a : A × B) (ha : Sum.inl a ∈ T) (hi : infV ∈ T) : a.1 ≠ 0 := by
    obtain ⟨u, hu, rfl⟩ := rr_infinity_cases ht hi
    have he : a = u.val := by simpa [infinityBlock, finV, infV] using ha
    simpa [he] using hu
  have finInf (u : RRFinite A B) (hu : finV u ∈ T) (hi : infV ∈ T) : u.val.1 ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := rr_infinity_cases ht hi
    have he : u = v := by simpa [infinityBlock, finV, infV] using hu
    simpa [he] using hv
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      obtain ⟨hg, ha, _⟩ := rr_oldOld_cases (fun h => hxy (congrArg Sum.inl h)) ht hx hy
      exact ⟨Or.inl ha, hg⟩
    | inr v =>
      cases v with
      | none => exact ⟨Or.inl (oldInf a hx hy), trivial⟩
      | some v => exact ⟨mixed a v hx hy, trivial⟩
  | inr u =>
    cases y with
    | inl b =>
      apply (rrAllowed_comm _ _).2
      cases u with
      | none => exact ⟨Or.inl (oldInf b hy hx), trivial⟩
      | some u => exact ⟨mixed b u hy hx, trivial⟩
    | inr v =>
      cases u with
      | none =>
        cases v with
        | none => exact (hxy rfl).elim
        | some v => exact ⟨Or.inr (finInf v hy hx), trivial⟩
      | some u =>
        cases v with
        | none => exact ⟨Or.inl (finInf u hx hy), trivial⟩
        | some v => exact ⟨survivor_nonzero (fun h => hxy (congrArg finV h)), trivial⟩

private theorem rr_oldOld_cover (dA : Injective (fun x : A => x + x))
    {a b : A × B} (hab : a ≠ b) (hg : a.1 = b.1) (ha : a.1 ≠ 0) :
    ∃! T, RRBlock T ∧ Sum.inl a ∈ T ∧ Sum.inl b ∈ T := by
  have hs : (a + b).1 ≠ 0 := by
    change a.1 + b.1 ≠ 0
    rw [← hg]
    exact doubled_ne_zero dA ha
  let x : RRFinite A B := ⟨a + b, Or.inl hs⟩
  refine ⟨repairBlock a b x, ⟨.repair a b x hab hg ha rfl, by simp [repairBlock]⟩, ?_⟩
  rintro T ⟨ht, haT, hbT⟩
  obtain ⟨_, _, y, hy, rfl⟩ := rr_oldOld_cases hab ht haT hbT
  rw [show y = x from Subtype.ext hy]

private theorem rr_finFin_cover (d : Bijective (fun x : A × B => x + x))
    {x y : RRFinite A B} (hxy : x ≠ y) :
    ∃! T, RRBlock T ∧ finV x ∈ T ∧ finV y ∈ T := by
  obtain ⟨a, ha⟩ := d.2 (x.val + y.val)
  refine ⟨finiteBlock a x y, ⟨.finite a x y hxy ha.symm, by simp [finiteBlock]⟩, ?_⟩
  rintro T ⟨ht, hx, hy⟩
  obtain ⟨b, hb, rfl⟩ := rr_finFin_cases hxy ht hx hy
  rw [show b = a from d.1 (hb.symm.trans ha.symm)]

private theorem rr_oldInf_cover {a : A × B} (ha : a.1 ≠ 0) :
    ∃! T, RRBlock T ∧ Sum.inl a ∈ T ∧ infV ∈ T := by
  let x : RRFinite A B := ⟨a, Or.inl ha⟩
  refine ⟨infinityBlock x, ⟨.infinity x ha, by simp [infinityBlock, x]⟩, ?_⟩
  rintro T ⟨ht, haT, hiT⟩
  obtain ⟨y, _, rfl⟩ := rr_infinity_cases ht hiT
  have he : a = y.val := by simpa [infinityBlock, finV, infV] using haT
  rw [show y = x from Subtype.ext he.symm]

private theorem rr_finInf_cover {x : RRFinite A B} (hx : x.val.1 ≠ 0) :
    ∃! T, RRBlock T ∧ finV x ∈ T ∧ infV ∈ T := by
  refine ⟨infinityBlock x, ⟨.infinity x hx, by simp [infinityBlock]⟩, ?_⟩
  rintro T ⟨ht, hxT, hiT⟩
  obtain ⟨y, _, rfl⟩ := rr_infinity_cases ht hiT
  have he : x = y := by simpa [infinityBlock, finV, infV] using hxT
  rw [he]

private theorem rr_oldFin_cover (dA : Bijective (fun x : A => x + x))
    (dB : Bijective (fun x : B => x + x)) {a : A × B} {x : RRFinite A B}
    (hax : a.1 ≠ 0 ∨ x.val.1 ≠ 0) : ∃! T, RRBlock T ∧ Sum.inl a ∈ T ∧ finV x ∈ T := by
  classical
  by_cases he : x.val = a
  · have hx : x.val.1 ≠ 0 := hax.elim (fun h => he ▸ h) id
    have hm : a + a - x.val = x.val := by rw [he]; abel
    refine ⟨infinityBlock x, ⟨.infinity x hx, by simp [infinityBlock, he]⟩, ?_⟩
    rintro T ⟨ht, haT, hxT⟩
    rcases rr_oldFin_cases ht haT hxT with ⟨y, hn, hy, _⟩ | ⟨_, _, h⟩ | ⟨hs, _, _⟩
    · exact (hn (Subtype.ext (hy.trans hm).symm)).elim
    · exact h
    · exact (hs (by rw [hm]; exact x.property)).elim
  · let t := a + a - x.val
    have htx : t ≠ x.val := fun h => he ((prod_double_bijective dA dB).1 (sub_eq_iff_eq_add.mp h)).symm
    by_cases hs : RRSurvives t
    · let y : RRFinite A B := ⟨t, hs⟩
      have hxy : x ≠ y := fun h => htx (congrArg Subtype.val h.symm)
      refine ⟨finiteBlock a x y, ⟨.finite a x y hxy (by change x.val + t = a+a; dsimp [t]; abel),
        by simp [finiteBlock]⟩, ?_⟩
      rintro T ⟨ht, haT, hxT⟩
      rcases rr_oldFin_cases ht haT hxT with ⟨z, _, hz, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · rw [show z = y from Subtype.ext hz]
      · exact (he h).elim
      · exact (h hs).elim
    · let b := x.val - a
      have ht0 : t.1 = 0 := not_not.mp (fun h => hs (Or.inl h))
      have htb : t = a - b := by dsimp [t, b]; abel
      have hg : a.1 = b.1 := by
        rw [htb] at ht0
        exact sub_eq_zero.mp ht0
      have ha : a.1 ≠ 0 := by
        intro ha0
        have hx0 : x.val.1 = 0 := by
          change a.1 + a.1 - x.val.1 = 0 at ht0
          simpa [ha0] using ht0
        exact hax.elim (fun h => h ha0) (fun h => h hx0)
      have hab : a ≠ b := by
        intro h
        exact hs (Or.inr (by rw [htb, h, sub_self]))
      refine ⟨repairBlock a b x, ⟨.repair a b x hab hg ha (by dsimp [b]; abel),
        by simp [repairBlock]⟩, ?_⟩
      rintro T ⟨ht, haT, hxT⟩
      rcases rr_oldFin_cases ht haT hxT with ⟨y, _, hy, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
      · exact (hs (by change RRSurvives (a + a - x.val); rw [← hy]; exact y.property)).elim
      · exact (he h).elim
      · exact h

private theorem rrBlock_cover (dA : Bijective (fun x : A => x + x))
    (dB : Bijective (fun x : B => x + x)) {x y : RRVertex A B}
    (hxy : x ≠ y) (h : rrAllowed x y) : ∃! T, RRBlock T ∧ x ∈ T ∧ y ∈ T := by
  have swap (u v : RRVertex A B) :
      (∃! T, RRBlock T ∧ u ∈ T ∧ v ∈ T) → (∃! T, RRBlock T ∧ v ∈ T ∧ u ∈ T) := by
    rintro ⟨T, ⟨ht, hu, hv⟩, huniq⟩
    exact ⟨T, ⟨ht, hv, hu⟩, fun U ⟨hh, hvU, huU⟩ => huniq U ⟨hh, huU, hvU⟩⟩
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      refine rr_oldOld_cover dA.1 (fun e => hxy (congrArg Sum.inl e)) h.2 ?_
      exact h.1.elim id (fun hn => h.2 ▸ hn)
    | inr v =>
      cases v with
      | none => exact rr_oldInf_cover (h.1.resolve_right id)
      | some v => exact rr_oldFin_cover dA dB h.1
  | inr u =>
    cases y with
    | inl b =>
      apply swap
      cases u with
      | none => exact rr_oldInf_cover (h.1.resolve_left id)
      | some u => exact rr_oldFin_cover dA dB h.1.symm
    | inr v =>
      cases u with
      | none =>
        cases v with
        | none => exact (hxy rfl).elim
        | some v => exact swap _ _ (rr_finInf_cover (h.1.resolve_left id))
      | some u =>
        cases v with
        | none => exact rr_finInf_cover (h.1.resolve_right id)
        | some v => exact rr_finFin_cover (prod_double_bijective dA dB) (fun e => hxy (congrArg finV e))

variable [Fintype A] [Fintype B]

/-- The shortened index-one block multiset, before filling the hole. -/
def shortenedRoundRobin : Blocks (RRVertex A B) := by
  classical exact (Finset.univ.filter RRBlock).val

theorem shortenedRoundRobin_isTripleSystem : IsTripleSystem (shortenedRoundRobin (A := A) (B := B)) := by
  classical
  refine Multiset.filter_eq_nil.2 fun T h hn => hn (rrBlock_card ?_)
  exact (Finset.mem_filter.mp h).2

/-- The shortened factors and repairs cover exactly the pairs outside the hole,
except for old pairs in distinct groups, which are never covered. -/
theorem shortenedRoundRobin_pairMultiplicity [DecidableEq (RRVertex A B)]
    (dA : Bijective (fun x : A => x + x)) (dB : Bijective (fun x : B => x + x))
    {x y : RRVertex A B} (hxy : x ≠ y) [Decidable (rrAllowed x y)] :
    pairMultiplicity shortenedRoundRobin x y = if rrAllowed x y then 1 else 0 := by
  classical
  unfold pairMultiplicity shortenedRoundRobin
  rw [← Finset.filter_val]
  change (Finset.filter (fun T => x ∈ T ∧ y ∈ T) (Finset.univ.filter RRBlock)).card = _
  split_ifs with h
  · rw [Finset.card_eq_one_iff_existsUnique]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using rrBlock_cover dA dB hxy h
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ ⟨ht, hx, hy⟩ => h (rrBlock_allowed hxy ht hx hy)

end Shortening
section Completion

open scoped Classical

private theorem rr_triple_map {V W : Type*} (f : V ↪ W) {D : Blocks V}
    (h : IsTripleSystem D) : IsTripleSystem (D.map (Finset.map f)) := by
  refine Multiset.filter_eq_nil.2 fun T ht hn => ?_
  obtain ⟨U, hu, rfl⟩ := Multiset.mem_map.mp ht
  exact (Multiset.filter_eq_nil.mp h U hu) (by simpa using hn)

private theorem rr_triple_add {V : Type*} {D E : Blocks V}
    (hD : IsTripleSystem D) (hE : IsTripleSystem E) : IsTripleSystem (D + E) := by
  unfold IsTripleSystem at *
  rw [Multiset.filter_add, hD, hE, add_zero]

private theorem rr_triple_nsmul {V : Type*} {D : Blocks V}
    (hD : IsTripleSystem D) (k : ℕ) : IsTripleSystem (k • D) := by
  induction k with
  | zero => simp [IsTripleSystem]
  | succ k ih => rw [succ_nsmul]; exact rr_triple_add ih hD

private theorem rr_pair_add {V : Type*} [DecidableEq V] (D E : Blocks V) (x y : V) :
    pairMultiplicity (D + E) x y = pairMultiplicity D x y + pairMultiplicity E x y := by
  simp [pairMultiplicity, Multiset.filter_add]

private theorem rr_pair_nsmul {V : Type*} [DecidableEq V] (D : Blocks V) (x y : V) (k : ℕ) :
    pairMultiplicity (k • D) x y = k * pairMultiplicity D x y := by
  induction k with
  | zero => simp [pairMultiplicity]
  | succ k ih => rw [succ_nsmul, rr_pair_add, ih, Nat.succ_mul]

private theorem rr_pair_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (D : Blocks V) (x y : V) :
    pairMultiplicity (D.map (Finset.map f)) (f x) (f y) = pairMultiplicity D x y := by
  unfold pairMultiplicity
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro T _
  simp

private theorem rr_pair_map_out {V W : Type*} [DecidableEq W] (f : V ↪ W) (D : Blocks V)
    {x y : W} (h : x ∉ Set.range f ∨ y ∉ Set.range f) :
    pairMultiplicity (D.map (Finset.map f)) x y = 0 := by
  unfold pairMultiplicity
  suffices e : (D.map (Finset.map f)).filter (fun b => x ∈ b ∧ y ∈ b) = 0 by rw [e]; rfl
  refine Multiset.filter_eq_nil.2 fun T ht ⟨hx, hy⟩ => ?_
  obtain ⟨U, _, rfl⟩ := Multiset.mem_map.mp ht
  rcases h with h | h
  · obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx
    exact h ⟨u, hu⟩
  · obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hy
    exact h ⟨u, hu⟩

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The vertices of the clique left unfilled by shortening. -/
abbrev RRHole (A B : Type*) [AddCommGroup A] [AddCommGroup B] :=
  {x : RRVertex A B // ¬ rrOutside x}

private def rrOrigin : RRFinite A B := ⟨0, Or.inr rfl⟩

private def rrHoleEquiv : B ⊕ Bool ≃ RRHole A B where
  toFun
    | .inl b => ⟨.inl (0, b), by simp [rrOutside]⟩
    | .inr false => ⟨infV, id⟩
    | .inr true => ⟨finV rrOrigin, by simp [rrOutside, finV, rrOrigin]⟩
  invFun
    | ⟨.inl a, _⟩ => .inl a.2
    | ⟨.inr none, _⟩ => .inr false
    | ⟨.inr (some _), _⟩ => .inr true
  left_inv := by rintro (b | (_ | _)) <;> rfl
  right_inv := by
    rintro ⟨a | (_ | x), h⟩
    · have ha : a.1 = 0 := not_not.mp h
      exact Subtype.ext (congrArg Sum.inl (Prod.ext ha.symm rfl))
    · rfl
    · exact Subtype.ext (congrArg finV (Subtype.ext (survivor_eq_zero (not_not.mp h)).symm))

private def rrFiniteEquiv : ({a : A // a ≠ 0} × B) ⊕ Unit ≃ RRFinite A B := by
  classical
  refine Equiv.ofBijective (fun
    | .inl (a, b) => ⟨(a.val, b), Or.inl a.property⟩
    | .inr _ => rrOrigin) ⟨?_, ?_⟩
  · rintro (⟨a, b⟩ | u) (⟨c, d⟩ | v) h
    · have he : (a.val, b) = (c.val, d) := congrArg Subtype.val h
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun x : A × B => x.2) he))
    · exact (a.property (congrArg (fun x : RRFinite A B => x.val.1) h)).elim
    · exact (c.property (congrArg (fun x : RRFinite A B => x.val.1) h.symm)).elim
    · cases u; cases v; rfl
  · rintro ⟨x, hx⟩
    rcases hx with hn | h0
    · exact ⟨Sum.inl (⟨x.1, hn⟩, x.2), rfl⟩
    · exact ⟨Sum.inr (), Subtype.ext h0.symm⟩

private theorem rr_card {m n : ℕ} [NeZero m] [NeZero n] :
    Fintype.card (RRVertex (ZMod m) (ZMod n)) = m * n + ((m - 1) * n + 2) := by
  classical
  have h0 : Fintype.card {a : ZMod m // a ≠ 0} = m - 1 := by
    rw [Fintype.card_subtype_compl (· = (0 : ZMod m)), Fintype.card_subtype_eq, ZMod.card]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, ← Fintype.card_congr rrFiniteEquiv,
    Fintype.card_sum, Fintype.card_prod, h0]
  simp [ZMod.card, Nat.add_assoc]

def rrCross : RRVertex A B → RRVertex A B → Prop
  | .inl a, .inl b => a.1 ≠ b.1
  | _, _ => False

private theorem rrAllowed_iff (x y : RRVertex A B) :
    rrAllowed x y ↔ (rrOutside x ∨ rrOutside y) ∧ ¬ rrCross x y := by
  cases x <;> cases y <;> simp [rrAllowed, rrCross]

/-- Fill the hole by the supplied Steiner triple system. Only old cross-group pairs
are left uncovered. No Steiner existence result is used. -/
theorem shortenedRoundRobin_fill {m n : ℕ} [NeZero m] [NeZero n] (hm : Odd m) (hn : Odd n)
    (sts : ∃ S : Blocks (Fin (n + 2)), IsBIBD (n + 2) 1 S) :
    ∃ D : Blocks (RRVertex (ZMod m) (ZMod n)), IsTripleSystem D ∧
      ∀ x y : RRVertex (ZMod m) (ZMod n), x ≠ y →
        pairMultiplicity D x y = (if rrCross x y then 0 else 1) := by
  classical
  obtain ⟨S, hS⟩ := sts
  have hc : Fintype.card (RRHole (ZMod m) (ZMod n)) = n + 2 := by
    rw [← Fintype.card_congr rrHoleEquiv, Fintype.card_sum, ZMod.card]
    rfl
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f : Fin (n + 2) ↪ RRVertex (ZMod m) (ZMod n) :=
    e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨shortenedRoundRobin + S.map (Finset.map f),
    rr_triple_add shortenedRoundRobin_isTripleSystem (rr_triple_map f hS.1), ?_⟩
  intro x y hxy
  have hrange (z : RRVertex (ZMod m) (ZMod n)) : z ∈ Set.range f ↔ ¬rrOutside z := by
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).property
    · intro h
      refine ⟨e.symm ⟨z, h⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply _)
  rw [rr_pair_add, shortenedRoundRobin_pairMultiplicity (zmod_double_bijective hm)
    (zmod_double_bijective hn) hxy]
  by_cases ho : rrOutside x ∨ rrOutside y
  · have hz : x ∉ Set.range f ∨ y ∉ Set.range f := ho.elim
      (fun h => Or.inl fun hh => (hrange x).1 hh h) (fun h => Or.inr fun hh => (hrange y).1 hh h)
    rw [rr_pair_map_out f S hz]
    by_cases hcxy : rrCross x y <;> simp [rrAllowed_iff, ho, hcxy]
  · obtain ⟨a, ha⟩ := (hrange x).2 (fun h => ho (Or.inl h))
    obtain ⟨b, hb⟩ := (hrange y).2 (fun h => ho (Or.inr h))
    have hab : a ≠ b := fun h => hxy (ha.symm.trans (h ▸ hb))
    have hcxy : ¬rrCross x y := by
      intro h
      apply ho
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          by_cases hx : x.1 = 0
          · exact Or.inr fun hy => h (hx.trans hy.symm)
          · exact Or.inl hx
        | inr _ => exact h.elim
      | inr _ => cases y <;> exact h.elim
    have hp : pairMultiplicity (S.map (Finset.map f)) x y = 1 := by
      rw [← ha, ← hb, rr_pair_map, hS.2 _ _ hab]
    simp [rrAllowed_iff, ho, hcxy, hp]

/-- Conditional universal upper bound: the sole existence hypothesis is an STS of
order n + 2 on the leftover clique. The supplied GDD is left intact at its index. -/
theorem universal_upper_bound_of_sts {m n lam : ℕ} (h : OpenClass m n lam)
    (sts : ∃ S : Blocks (Fin (n + 2)), IsBIBD (n + 2) 1 S) :
    Works m n lam ((m - 1) * n + 2) := by
  classical
  have hm : Odd m := Nat.odd_iff.mpr (by rcases h.2.1 with h | h <;> omega)
  have hn : Odd n := Nat.odd_iff.mpr (by have := h.2.2.1; omega)
  let _ : NeZero m := ⟨by have := Nat.odd_iff.mp hm; omega⟩
  let _ : NeZero n := ⟨by have := Nat.odd_iff.mp hn; omega⟩
  obtain ⟨D, hD, hpD⟩ := shortenedRoundRobin_fill hm hn sts
  intro G hG
  let em := (ZMod.finEquiv m).toEquiv
  let en := (ZMod.finEquiv n).toEquiv
  let o := em.prodCongr en
  let old : Fin m × Fin n ↪ RRVertex (ZMod m) (ZMod n) :=
    o.toEmbedding.trans Function.Embedding.inl
  let E := G.map (Finset.map old)
  have hcOld (a b : Fin m × Fin n) : rrCross (old a) (old b) ↔ a.1 ≠ b.1 := by
    change em a.1 ≠ em b.1 ↔ a.1 ≠ b.1
    exact not_congr em.injective.eq_iff
  have hnoNew (z : Option (RRFinite (ZMod m) (ZMod n))) :
      Sum.inr z ∉ Set.range old := by
    rintro ⟨a, ha⟩
    cases ha
  have hpE (x y : RRVertex (ZMod m) (ZMod n)) (hxy : x ≠ y) :
      pairMultiplicity E x y = if rrCross x y then lam else 0 := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨a, ha⟩ := o.surjective x
        obtain ⟨b, hb⟩ := o.surjective y
        have hax : old a = Sum.inl x := congrArg Sum.inl ha
        have hby : old b = Sum.inl y := congrArg Sum.inl hb
        have hab : a ≠ b := fun e => hxy (hax.symm.trans (e ▸ hby))
        rw [← hax, ← hby, rr_pair_map, hG.2 _ _ hab]
        by_cases hg : a.1 = b.1 <;> simp [hcOld, hg]
      | inr y =>
        rw [ite_eq_right (show ¬ rrCross (Sum.inl x) (Sum.inr y) from id)]
        exact rr_pair_map_out old G (Or.inr (hnoNew y))
    | inr x =>
      have hc : ¬ rrCross (Sum.inr x) y := by cases y <;> exact id
      rw [ite_eq_right hc]
      exact rr_pair_map_out old G (Or.inl (hnoNew x))
  let F := E + lam • D
  have hpF (x y : RRVertex (ZMod m) (ZMod n)) (hxy : x ≠ y) :
      pairMultiplicity F x y = lam := by
    dsimp only [F]
    rw [rr_pair_add, rr_pair_nsmul, hpE x y hxy, hpD x y hxy]
    by_cases hc : rrCross x y <;> simp [hc]
  let e := Fintype.equivFinOfCardEq (rr_card (m := m) (n := n))
  let f := e.toEmbedding
  refine ⟨F.map (Finset.map f), ⟨rr_triple_map f (rr_triple_add
    (rr_triple_map old hG.1) (rr_triple_nsmul hD lam)), ?_⟩, ⟨old.trans f, ?_⟩⟩
  · intro x y hxy
    obtain ⟨a, ha⟩ := e.surjective x
    obtain ⟨b, hb⟩ := e.surjective y
    change f a = x at ha
    change f b = y at hb
    have hab : a ≠ b := fun h => hxy (ha.symm.trans (h ▸ hb))
    rw [← ha, ← hb, rr_pair_map, hpF a b hab]
  · simp only [F, E, Multiset.map_add, Multiset.map_map, Function.comp_def, Finset.map_map]
    exact le_self_add

end Completion

#print axioms roundRobin_factorization
#print axioms zmod_double_bijective
#print axioms shortenedRoundRobin_isTripleSystem
#print axioms shortenedRoundRobin_pairMultiplicity
#print axioms shortenedRoundRobin_fill
#print axioms universal_upper_bound_of_sts

end
end SarvateZhang
