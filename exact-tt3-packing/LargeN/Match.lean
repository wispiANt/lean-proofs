module

public import LargeN.CoverDefs
public import LargeN.OneVertex

@[expose] public section

/-! # Lemma 4.4: perfect matchings are spread -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

lemma mem_pms {Γ : V → V → Prop} {X : Finset V} {M : Finset (Finset V)} :
    M ∈ pms Γ X ↔ (∀ e ∈ M, e ⊆ X) ∧ (∀ e ∈ M, ∃ x y, x ≠ y ∧ Γ x y ∧ e = {x, y}) ∧
      ∀ x ∈ X, ∃! e, e ∈ M ∧ x ∈ e := by
  simp only [pms, mem_filter, mem_powerset]
  refine and_congr_left fun _ => ⟨fun h e he => mem_powerset.1 (h he),
    fun h e he => mem_powerset.2 (h e he)⟩

/-- Two members that share a vertex are equal. -/
lemma pms_eq {Γ : V → V → Prop} {X : Finset V} {M : Finset (Finset V)} (h : M ∈ pms Γ X)
    {e f : Finset V} (he : e ∈ M) (hf : f ∈ M) {x : V} (hx : x ∈ e) (hx' : x ∈ f) : e = f :=
  ((mem_pms.1 h).2.2 x ((mem_pms.1 h).1 e he hx)).unique ⟨he, hx⟩ ⟨hf, hx'⟩

/-- The partner of a vertex. -/
lemma pms_mate {Γ : V → V → Prop} {X : Finset V} {M : Finset (Finset V)} (h : M ∈ pms Γ X)
    (x : V) (hx : x ∈ X) : ∃ y, x ≠ y ∧ y ∈ X ∧ ({x, y} : Finset V) ∈ M := by
  obtain ⟨e, ⟨he, hxe⟩, -⟩ := (mem_pms.1 h).2.2 x hx
  obtain ⟨a, b, hab, -, rfl⟩ := (mem_pms.1 h).2.1 e he
  have hs := (mem_pms.1 h).1 _ he
  simp only [mem_insert, mem_singleton] at hxe
  rcases hxe with rfl | rfl
  · exact ⟨b, hab, hs (by simp), he⟩
  · exact ⟨a, hab.symm, hs (by simp), by rwa [pair_comm]⟩

/-- The switch along `w w'` and `u u'`. -/
def msw (M : Finset (Finset V)) (w w' u u' : V) : Finset (Finset V) :=
  (M \ {{w, w'}, {u, u'}}) ∪ {{w, u}, {w', u'}}

lemma mem_msw {M : Finset (Finset V)} {w w' u u' : V} {f : Finset V} :
    f ∈ msw M w w' u u' ↔
      (f ∈ M ∧ f ≠ {w, w'} ∧ f ≠ {u, u'}) ∨ f = {w, u} ∨ f = {w', u'} := by
  simp only [msw, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]

/-- The admissible pairs for the switch. -/
def mpr (Γ : V → V → Prop) (X : Finset V) (J M : Finset (Finset V)) (w w' : V) :
    Finset (V × V) :=
  {p ∈ X ×ˢ X | p.1 ≠ p.2 ∧ {p.1, p.2} ∈ M ∧ {p.1, p.2} ∉ insert {w, w'} J ∧ Γ w p.1 ∧ Γ w' p.2}

/-- The four vertices of a switch are different. -/
lemma mpr_ne {Γ : V → V → Prop} {X : Finset V} {M J : Finset (Finset V)} (h : M ∈ pms Γ X)
    {w w' u u' : V} (he : {w, w'} ∈ M) (hp : (u, u') ∈ mpr Γ X J M w w') :
    u ≠ w ∧ u ≠ w' ∧ u' ≠ w ∧ u' ≠ w' := by
  simp only [mpr, mem_filter, mem_insert, not_or] at hp
  obtain ⟨-, -, hM, ⟨hn, -⟩, -⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact hn (pms_eq h hM he (x := u) (by simp) (by simp))
  · exact hn (pms_eq h hM he (x := u) (by simp) (by simp))
  · exact hn (pms_eq h hM he (x := u') (by simp) (by simp))
  · exact hn (pms_eq h hM he (x := u') (by simp) (by simp))

/-- The switch gives a perfect matching. -/
lemma msw_mem {Γ : V → V → Prop} {X : Finset V} {M J : Finset (Finset V)} (h : M ∈ pms Γ X)
    {w w' u u' : V} (hw : w ≠ w') (he : {w, w'} ∈ M) (hp : (u, u') ∈ mpr Γ X J M w w') :
    msw M w w' u u' ∈ pms Γ X := by
  obtain ⟨n1, n2, n3, n4⟩ := mpr_ne h he hp
  simp only [mpr, mem_filter, mem_product] at hp
  obtain ⟨⟨hu, hu'⟩, huu, hM, -, g, g'⟩ := hp
  obtain ⟨h1, h2, h3⟩ := mem_pms.1 h
  have hwX : w ∈ X := h1 _ he (by simp)
  have hwX' : w' ∈ X := h1 _ he (by simp)
  refine mem_pms.2 ⟨fun f hf => ?_, fun f hf => ?_, fun x hx => ?_⟩
  · rcases mem_msw.1 hf with hf | rfl | rfl
    · exact h1 f hf.1
    · simp [insert_subset_iff, *]
    · simp [insert_subset_iff, *]
  · rcases mem_msw.1 hf with hf | rfl | rfl
    · exact h2 f hf.1
    · exact ⟨w, u, n1.symm, g, rfl⟩
    · exact ⟨w', u', n4.symm, g', rfl⟩
  · have key : ∀ f, f ∈ M → f ≠ {w, w'} → f ≠ {u, u'} → x ∈ f →
        x ≠ w ∧ x ≠ w' ∧ x ≠ u ∧ x ≠ u' := by
      intro f hf a b hxf
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · exact a (pms_eq h hf he hxf (by simp))
      · exact a (pms_eq h hf he hxf (by simp))
      · exact b (pms_eq h hf hM hxf (by simp))
      · exact b (pms_eq h hf hM hxf (by simp))
    by_cases c1 : x = w ∨ x = u
    · refine ⟨{w, u}, ⟨mem_msw.2 (by simp), by simpa using c1⟩, ?_⟩
      rintro f ⟨hf, hxf⟩
      rcases mem_msw.1 hf with hf | rfl | rfl
      · have := key f hf.1 hf.2.1 hf.2.2 hxf; tauto
      · rfl
      · simp only [mem_insert, mem_singleton] at hxf
        rcases c1 with rfl | rfl <;> rcases hxf with r | r <;> first | exact absurd r ‹_› | exact absurd r.symm ‹_›
    by_cases c2 : x = w' ∨ x = u'
    · refine ⟨{w', u'}, ⟨mem_msw.2 (by simp), by simpa using c2⟩, ?_⟩
      rintro f ⟨hf, hxf⟩
      rcases mem_msw.1 hf with hf | rfl | rfl
      · have := key f hf.1 hf.2.1 hf.2.2 hxf; tauto
      · simp only [mem_insert, mem_singleton] at hxf; tauto
      · rfl
    obtain ⟨f, ⟨hf, hxf⟩, huq⟩ := h3 x hx
    refine ⟨f, ⟨mem_msw.2 (.inl ⟨hf, ?_, ?_⟩), hxf⟩, ?_⟩
    · rintro rfl; simp only [mem_insert, mem_singleton] at hxf; tauto
    · rintro rfl; simp only [mem_insert, mem_singleton] at hxf; tauto
    · rintro f' ⟨hf', hxf'⟩
      rcases mem_msw.1 hf' with hf' | rfl | rfl
      · exact huq f' ⟨hf'.1, hxf'⟩
      · simp only [mem_insert, mem_singleton] at hxf'; tauto
      · simp only [mem_insert, mem_singleton] at hxf'; tauto

lemma pair_right {a b c : V} (h : ({a, b} : Finset V) = {a, c}) (hb : b ≠ a) : b = c := by
  have : b ∈ ({a, c} : Finset V) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at this
  tauto

/-- The switch can be undone. -/
lemma msw_undo {Γ : V → V → Prop} {X : Finset V} {M J : Finset (Finset V)} (h : M ∈ pms Γ X)
    {w w' u u' : V} (he : {w, w'} ∈ M) (hp : (u, u') ∈ mpr Γ X J M w w') (f : Finset V) :
    f ∈ M ↔ (f ∈ msw M w w' u u' ∧ f ≠ {w, u} ∧ f ≠ {w', u'}) ∨ f = {w, w'} ∨ f = {u, u'} := by
  obtain ⟨n1, n2, n3, n4⟩ := mpr_ne h he hp
  simp only [mpr, mem_filter, mem_product] at hp
  have a1 : f = {w, u} → f ∉ M := by
    rintro rfl hf
    exact n2 (pair_right (pms_eq h hf he (x := w) (by simp) (by simp)) n1)
  have a2 : f = {w', u'} → f ∉ M := by
    rintro rfl hf
    have := pms_eq h hf he (x := w') (by simp) (by simp)
    rw [pair_comm w w'] at this
    exact n3 (pair_right this n4)
  have a3 : f = {w, w'} → f ∈ M := by rintro rfl; exact he
  have a4 : f = {u, u'} → f ∈ M := by rintro rfl; exact hp.2.2.1
  rw [mem_msw]
  tauto

/-- Injectivity of the switch. -/
lemma msw_inj {Γ : V → V → Prop} {X : Finset V} {M N J : Finset (Finset V)} (h : M ∈ pms Γ X)
    (h' : N ∈ pms Γ X) {w w' u u' v v' : V} (hw : w ≠ w') (he : {w, w'} ∈ M) (he' : {w, w'} ∈ N)
    (hp : (u, u') ∈ mpr Γ X J M w w') (hq : (v, v') ∈ mpr Γ X J N w w')
    (hS : msw M w w' u u' = msw N w w' v v') : M = N ∧ u = v ∧ u' = v' := by
  have hm := msw_mem h hw he hp
  obtain ⟨n1, n2, n3, n4⟩ := mpr_ne h he hp
  have e1 : u = v := pair_right (pms_eq hm (e := {w, u}) (f := {w, v}) (x := w)
    (mem_msw.2 (by simp)) (hS ▸ mem_msw.2 (by simp)) (by simp) (by simp)) n1
  have e2 : u' = v' := pair_right (pms_eq hm (e := {w', u'}) (f := {w', v'}) (x := w')
    (mem_msw.2 (by simp)) (hS ▸ mem_msw.2 (by simp)) (by simp) (by simp)) n4
  subst e1 e2
  refine ⟨?_, rfl, rfl⟩
  ext f
  rw [msw_undo h he hp, msw_undo h' he' hq, hS]

/-- Many admissible pairs. -/
lemma mpr_card {Γ : V → V → Prop} {X : Finset V} {M J : Finset (Finset V)} (h : M ∈ pms Γ X)
    {w w' : V} (he : insert {w, w'} J ⊆ M) (hJ : 4 * (#J + 1) ≤ #X)
    (hd : ∀ x ∈ X, 10 * #{y ∈ X | y ≠ x ∧ ¬ Γ x y} ≤ #X) :
    #X ≤ 10 * #(mpr Γ X J M w w') := by
  obtain ⟨h1, h2, h3⟩ := mem_pms.1 h
  have he0 : {w, w'} ∈ M := he (by simp)
  have hwX : w ∈ X := h1 _ he0 (by simp)
  have hwX' : w' ∈ X := h1 _ he0 (by simp)
  choose! m m1 m2 m3 using pms_mate h
  have minj : ∀ x ∈ X, ∀ y ∈ X, m x = m y → x = y := by
    intro x hx y hy hxy
    have := pms_eq h (m3 x hx) (m3 y hy) (x := m x) (by simp) (by simp [hxy])
    have hh : x ∈ ({y, m y} : Finset V) := this ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with hh | hh
    · exact hh
    · exact absurd (hh.trans hxy.symm) (m1 x hx)
  have b1 : #((insert {w, w'} J).biUnion id) ≤ (#J + 1) * 2 := by
    refine (card_biUnion_le_card_mul _ _ 2 fun f hf => ?_).trans
      (Nat.mul_le_mul_right _ (card_insert_le _ _))
    obtain ⟨a, b, -, -, rfl⟩ := h2 f (he hf)
    exact card_le_two
  have b2 : #{u ∈ X | m u ≠ w' ∧ ¬ Γ w' (m u)} ≤ #{y ∈ X | y ≠ w' ∧ ¬ Γ w' y} := by
    refine card_le_card_of_injOn m (fun u hu => ?_) fun x hx y hy => ?_
    · simp only [coe_filter, Set.mem_setOf_eq] at hu ⊢
      exact ⟨m2 u hu.1, hu.2⟩
    · simp only [coe_filter, Set.mem_setOf_eq] at hx hy
      exact minj x hx.1 y hy.1
  have b3 : #{u ∈ X | (u, m u) ∈ mpr Γ X J M w w'} ≤ #(mpr Γ X J M w w') :=
    card_le_card_of_injOn (fun u => (u, m u)) (fun u hu => by simpa using (mem_filter.1 hu).2)
      fun x _ y _ hxy => (Prod.ext_iff.1 hxy).1
  have cov : X ⊆ ({u ∈ X | (u, m u) ∈ mpr Γ X J M w w'} ∪ (insert {w, w'} J).biUnion id) ∪
      ({u ∈ X | u ≠ w ∧ ¬ Γ w u} ∪ {u ∈ X | m u ≠ w' ∧ ¬ Γ w' (m u)}) := by
    intro u hu
    by_cases c : u ∈ (insert {w, w'} J).biUnion id
    · simp only [mem_union]; tauto
    have c' : ({u, m u} : Finset V) ∉ insert {w, w'} J := fun hh =>
      c (mem_biUnion.2 ⟨_, hh, by simp⟩)
    have c1 : u ≠ w := by
      rintro rfl; exact c (mem_biUnion.2 ⟨{u, w'}, by simp, by simp⟩)
    have c2 : m u ≠ w' := fun hh => c' (by
      rw [pms_eq h (m3 u hu) he0 (x := w') (by simp [hh]) (by simp)]; simp)
    have := m1 u hu
    have := m2 u hu
    have := m3 u hu
    simp only [mem_union, mem_filter, mpr, mem_product]
    tauto
  have t := card_le_card cov
  have t1 := card_union_le ({u ∈ X | (u, m u) ∈ mpr Γ X J M w w'} ∪ (insert {w, w'} J).biUnion id)
    ({u ∈ X | u ≠ w ∧ ¬ Γ w u} ∪ {u ∈ X | m u ≠ w' ∧ ¬ Γ w' (m u)})
  have t2 := card_union_le {u ∈ X | (u, m u) ∈ mpr Γ X J M w w'} ((insert {w, w'} J).biUnion id)
  have t3 := card_union_le {u ∈ X | u ≠ w ∧ ¬ Γ w u} {u ∈ X | m u ≠ w' ∧ ¬ Γ w' (m u)}
  have d1 := hd w hwX
  have d2 := hd w' hwX'
  omega

/-- One step of the induction. -/
lemma pms_step {Γ : V → V → Prop} {X : Finset V} {J : Finset (Finset V)} {e : Finset V}
    (heJ : e ∉ J) (hJ : 4 * (#J + 1) ≤ #X)
    (hd : ∀ x ∈ X, 10 * #{y ∈ X | y ≠ x ∧ ¬ Γ x y} ≤ #X) :
    #X * #{M ∈ pms Γ X | insert e J ⊆ M} ≤ 10 * #{M ∈ pms Γ X | J ⊆ M} := by
  rcases eq_empty_or_nonempty {M ∈ pms Γ X | insert e J ⊆ M} with h0 | ⟨M₀, h0⟩
  · simp [h0]
  obtain ⟨h0, h0'⟩ := mem_filter.1 h0
  obtain ⟨w, w', hw, -, rfl⟩ := (mem_pms.1 h0).2.1 e (h0' (by simp))
  have key : #({M ∈ pms Γ X | insert {w, w'} J ⊆ M}.sigma fun M => mpr Γ X J M w w') ≤
      #{M ∈ pms Γ X | J ⊆ M} := by
    refine card_le_card_of_injOn (fun q => msw q.1 w w' q.2.1 q.2.2) ?_ ?_
    · rintro ⟨M, u, u'⟩ hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at hq ⊢
      obtain ⟨⟨hM, hs⟩, hp⟩ := hq
      refine ⟨msw_mem hM hw (hs (by simp)) hp, fun f hf => mem_msw.2 (.inl ⟨hs (by simp [hf]), ?_, ?_⟩)⟩
      · rintro rfl; exact heJ hf
      · rintro rfl
        simp only [mpr, mem_filter, mem_insert, not_or] at hp
        exact hp.2.2.2.1.2 hf
    · rintro ⟨M, u, u'⟩ hq ⟨N, v, v'⟩ hq' hS
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at hq hq'
      obtain ⟨rfl, rfl, rfl⟩ := msw_inj hq.1.1 hq'.1.1 hw (hq.1.2 (by simp)) (hq'.1.2 (by simp))
        hq.2 hq'.2 hS
      rfl
  rw [card_sigma] at key
  have : #{M ∈ pms Γ X | insert {w, w'} J ⊆ M} * #X ≤
      ∑ M ∈ pms Γ X with insert {w, w'} J ⊆ M, 10 * #(mpr Γ X J M w w') := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun M hM => ?_
    exact mpr_card (mem_filter.1 hM).1 (mem_filter.1 hM).2 hJ hd
  rw [← mul_sum] at this
  rw [mul_comm]
  omega

/-- Existence of a perfect matching. -/
lemma pms_nonempty {Γ : V → V → Prop} {X : Finset V} (hs : ∀ x y, Γ x y → Γ y x) (hX : Even #X)
    (h40 : 40 ≤ #X) (hd : ∀ x ∈ X, 10 * #{y ∈ X | y ≠ x ∧ ¬ Γ x y} ≤ #X) :
    (pms Γ X).Nonempty := by
  obtain ⟨M, hM, hG, hc⟩ := ov_dense X Γ hs (#X / 10) (fun v hv => by have := hd v hv; omega)
    (.inr (by omega))
  have hsub : ovs M ⊆ X := fun x hx => by
    obtain ⟨p, hp, rfl | rfl⟩ := mem_ovs.1 hx
    · exact (hG p hp).1
    · exact (hG p hp).2.1
  have hall : ovs M = X := eq_of_subset_of_card_le hsub (by
    rw [hM.card_ovs]; obtain ⟨k, hk⟩ := hX; omega)
  refine ⟨M.image fun p => {p.1, p.2}, mem_pms.2 ⟨fun e he => ?_, fun e he => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    simp [insert_subset_iff, (hG p hp).1, (hG p hp).2.1]
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact ⟨p.1, p.2, hM.1 p hp, (hG p hp).2.2, rfl⟩
  · obtain ⟨p, hp, hxp⟩ := mem_ovs.1 (hall ▸ hx)
    refine ⟨{p.1, p.2}, ⟨mem_image_of_mem _ hp, by simpa using hxp⟩, ?_⟩
    rintro f ⟨hf, hxf⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hf
    simp only [mem_insert, mem_singleton] at hxf
    by_cases n : p = q
    · rw [n]
    · have a := hM.2 p hp q hq n
      have b := hM.2 q hq p hp (Ne.symm n)
      rcases hxp with r | r <;> rcases hxf with r' | r' <;> have r'' := r.symm.trans r'
      · exact absurd r'' a.1
      · exact absurd r'' a.2.1
      · exact absurd r''.symm b.2.1
      · exact absurd r'' a.2.2

/-- Lemma 4.4. -/
theorem matchSpread : MatchStmt := by
  intro V Γ X hs hX h40 hd'
  have hd : ∀ x ∈ X, 10 * #{y ∈ X | y ≠ x ∧ ¬ Γ x y} ≤ #X := fun x hx => by
    have := hd' x hx
    have : (10 : ℝ) * #{y ∈ X | y ≠ x ∧ ¬ Γ x y} ≤ #X := by linarith
    exact_mod_cast this
  refine ⟨pms_nonempty hs hX h40 hd, fun J => ?_⟩
  have hpos : (0 : ℝ) < #X := by exact_mod_cast (by omega : 0 < #X)
  induction J using Finset.induction_on with
  | empty => simp
  | insert e J he ih =>
    intro hJ
    rw [card_insert_of_notMem he] at hJ ⊢
    have h1 : (#X : ℝ) * #{M ∈ pms Γ X | insert e J ⊆ M} ≤ 10 * #{M ∈ pms Γ X | J ⊆ M} := by
      exact_mod_cast pms_step he hJ hd
    calc (#{M ∈ pms Γ X | insert e J ⊆ M} : ℝ) ≤ 10 / #X * #{M ∈ pms Γ X | J ⊆ M} := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
      _ ≤ 10 / #X * ((10 / #X) ^ #J * #(pms Γ X)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = _ := by ring

end LargeN
