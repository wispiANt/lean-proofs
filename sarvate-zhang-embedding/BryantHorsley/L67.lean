module

public import BryantHorsley.SGood
public import BryantHorsley.L66

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset BryantHorsley.Graph SG

namespace L67

private theorem top {X : Type*} [DecidableEq X] (f : X → ℤ) (S : Finset X) (n : ℕ)
    (hn : n ≤ S.card) : ∃ P ⊆ S, P.card = n ∧
      ∀ x ∈ P, ∀ y ∈ S, y ∉ P → f y ≤ f x := by
  induction n generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    classical
    obtain ⟨a, ha, hmax⟩ := exists_max_image S f (card_pos.mp (by omega))
    have hn' : n ≤ (S.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨P, hP, hcard, htop⟩ := ih (S.erase a) hn'
    have haP : a ∉ P := fun h => (mem_erase.mp (hP h)).1 rfl
    refine ⟨insert a P, insert_subset ha (hP.trans (erase_subset _ _)), by simp [haP, hcard], ?_⟩
    intro x hx y hy hyP
    have hya : y ≠ a := fun e => hyP (e.symm ▸ mem_insert_self a P)
    have hyP' : y ∉ P := fun h => hyP (mem_insert_of_mem h)
    rcases mem_insert.mp hx with rfl | hx
    · exact hmax y hy
    · exact htop x hx y (mem_erase.mpr ⟨hya, hy⟩) hyP'

private theorem selected_lower {X : Type*} [DecidableEq X] {f : X → ℤ} {S P : Finset X}
    {w u : ℕ} (hPS : P ⊆ S) (hP : P.card = w) (hs : S.card < u)
    (_hw : w + 3 ≤ u) (hb : ∀ x ∈ S, f x ≤ (u : ℤ) + 1 - w)
    (htop : ∀ x ∈ P, ∀ y ∈ S, y ∉ P → f y ≤ f x)
    (hsum : (w : ℤ) * ((u : ℤ) + 1 - w) ≤ ∑ x ∈ S, f x) :
    ∀ x ∈ P, 2 ≤ f x := by
  classical
  intro x hx
  by_contra! hsmall
  let M : ℤ := (u : ℤ) + 1 - w
  have hsub : P.erase x ⊆ S := (erase_subset _ _).trans hPS
  have hsplit := sum_sdiff (f := f) hsub
  have hcard := card_sdiff_add_card_eq_card hsub
  have hpx : (P.erase x).card + 1 = w := by rw [card_erase_of_mem hx, ← hP]; have := card_pos.mpr ⟨x, hx⟩; omega
  have h₁ : ∑ y ∈ P.erase x, f y ≤ ∑ _y ∈ P.erase x, M :=
    sum_le_sum fun y hy => hb y (hsub hy)
  have h₂ : ∑ y ∈ S \ P.erase x, f y ≤ ∑ _y ∈ S \ P.erase x, (1 : ℤ) := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hyS, hyE⟩ := mem_sdiff.mp hy
    by_cases hyx : y = x
    · simpa [hyx] using (show f x ≤ 1 by omega)
    · have hyP : y ∉ P := fun h => hyE (mem_erase.mpr ⟨hyx, h⟩)
      have := htop x hx y hyS hyP
      omega
  simp only [sum_const, nsmul_eq_mul, mul_one] at h₁ h₂
  have he : (((P.erase x).card : ℤ) + 1) = w := by exact_mod_cast hpx
  have he' : (((S \ P.erase x).card : ℤ) + (P.erase x).card) = S.card := by exact_mod_cast hcard
  change (w : ℤ) * M ≤ _ at hsum
  have he'' := congrArg (fun a : ℤ => a * M) he
  simp only [add_mul, one_mul] at he''
  dsimp [M] at *
  omega

/-- Counting the points that can reach the new cap. A failure forces more total slack
on `S` than either bound on the number of internal leave edges permits. -/
private theorem cap_count {X : Type*} [DecidableEq X] {f : X → ℤ} {S P : Finset X}
    {u w r E : ℕ} (hPS : P ⊆ S) (hP : P.card = w) (hrs : S.card + r = u)
    (hr : 1 ≤ r) (hr' : r ≤ 5) (hw : w + 3 ≤ u)
    (hb : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ (u : ℤ) + 1 - w)
    (htop : ∀ x ∈ P, ∀ y ∈ S, y ∉ P → f y ≤ f x)
    (hsum : ∑ x ∈ S, f x = (w : ℤ) * ((u : ℤ) + 1 - w) + E - w * r)
    (hE : E ≤ 3 * u - 21) (hu : 9 ≤ u) (hEr : E ≤ (u - 3) * r) :
    (S.filter (fun x => (if x ∈ P then f x - 1 else f x + 1) = (u : ℤ) - w)).card ≤ w + 1 := by
  classical
  let M : ℤ := (u : ℤ) + 1 - w
  let H := P.filter (fun x => f x = M)
  let J := (S \ P).filter (fun x => f x = M - 2)
  have hHS : H ⊆ S := (filter_subset _ _).trans hPS
  have hJS : J ⊆ S := (filter_subset _ _).trans sdiff_subset
  have hdis : Disjoint P J := by
    rw [disjoint_left]
    intro x hx hj
    exact (mem_sdiff.mp (mem_filter.mp hj).1).2 hx
  have hdis' : Disjoint H J := hdis.mono_left (filter_subset _ _)
  have he : S.filter (fun x => (if x ∈ P then f x - 1 else f x + 1) = (u : ℤ) - w) = H ∪ J := by
    ext x
    simp only [mem_filter, mem_union, mem_sdiff, H, J]
    by_cases hx : x ∈ P
    · simp [hx, M, hPS hx] <;> omega
    · simp [hx, M] <;> omega
  rw [he, card_union_of_disjoint hdis']
  by_contra! hbad
  have hHw : H.card ≤ w := hP ▸ card_le_card (filter_subset _ _)
  have hJ₂ : 2 ≤ J.card := by omega
  have hsize : w + J.card ≤ S.card := by
    rw [← hP, ← card_union_of_disjoint hdis]
    exact card_le_card (union_subset hPS hJS)
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < J.card)
  have hy' := mem_filter.mp hy
  have hpmin (x : X) (hx : x ∈ P) : M - 2 ≤ f x := by
    rw [← hy'.2]
    exact htop x hx y (hJS hy) (mem_sdiff.mp hy'.1).2
  have hpoint (x : X) (hx : x ∈ S) :
      1 + (if x ∈ P ∪ J then M - 3 else 0) + (if x ∈ H then 2 else 0) ≤ f x := by
    by_cases hp : x ∈ P
    · by_cases hh : x ∈ H
      · simp [hp, hh, (mem_filter.mp hh).2] <;> omega
      · simp [hp, hh]
        have := hpmin x hp
        omega
    · have hh : x ∉ H := fun hx => hp (mem_filter.mp hx).1
      by_cases hj : x ∈ J
      · simp [hp, hj, hh, (mem_filter.mp hj).2] <;> omega
      · simpa [hp, hj, hh] using (hb x hx).1
  have hi {T : Finset X} (hT : T ⊆ S) (c : ℤ) :
      ∑ x ∈ S, (if x ∈ T then c else 0) = (T.card : ℤ) * c := by
    rw [← sum_filter]
    have hf : S.filter (fun x => x ∈ T) = T := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun hx => mem_filter.mpr ⟨hT hx, hx⟩⟩
    simp [hf]
  have hsumlow := sum_le_sum (s := S) hpoint
  rw [sum_add_distrib, sum_add_distrib, hi (union_subset hPS hJS), hi hHS,
    card_union_of_disjoint hdis, hP] at hsumlow
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_add] at hsumlow
  have hlinear : (S.card : ℤ) + (w : ℤ) * M + 2 * M - w - 6 ≤ ∑ x ∈ S, f x := by
    have hcount : (w : ℤ) + 2 ≤ (H.card : ℤ) + J.card := by omega
    have hnonneg : 0 ≤ ((J.card : ℤ) - 2) * (M - 5) := by
      by_cases hM : 5 ≤ M
      · exact mul_nonneg (by omega) (by omega)
      · have hj : J.card = 2 := by dsimp [M] at hM; omega
        simp [hj]
    nlinarith only [hsumlow, hcount, hnonneg]
  change ∑ x ∈ S, f x = (w : ℤ) * M + E - w * r at hsum
  have hineq : (S.card : ℤ) + 2 * M - w - 6 ≤ (E : ℤ) - w * r := by
    -- The term `w * M` cancels; the product on the right is kept intact.
    have : (S.card : ℤ) + 2 * M - w - 6 + (w : ℤ) * M ≤
        (E : ℤ) - w * r + (w : ℤ) * M := by linarith only [hlinear, hsum]
    exact le_of_add_le_add_right this
  -- Expanding the cap gives the paper's bound `2u - 3w - 4 + |S|`.
  by_cases hbig : 3 ≤ r
  · have hmul : (3 : ℤ) * w ≤ (r : ℤ) * w := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hEc : (E : ℤ) ≤ 3 * (u : ℤ) - 21 := by omega
    dsimp [M] at hineq
    nlinarith only [hineq, hEc, hmul, show (S.card : ℤ) + r = u by exact_mod_cast hrs,
      show (r : ℤ) ≤ 5 by exact_mod_cast hr', show (w : ℤ) ≤ u by omega]
  · have hEc : (E : ℤ) ≤ ((u : ℤ) - 3) * r := by
      have huc : ((u - 3 : ℕ) : ℤ) = (u : ℤ) - 3 := by omega
      exact (by exact_mod_cast hEr : (E : ℤ) ≤ ((u - 3 : ℕ) : ℤ) * r) |>.trans_eq (by rw [huc])
    have hr12 : r = 1 ∨ r = 2 := by omega
    dsimp [M] at hineq
    have hs : (S.card : ℤ) + r = u := by exact_mod_cast hrs
    have hwc : (w : ℤ) + 3 ≤ u := by omega
    rcases hr12 with h | h <;> rw [h] at hineq hEc hs <;>
      norm_num at hineq hEc hs <;> linarith only [hineq, hEc, hs, hwc]

section Extension

variable {X : Type*} [Fintype X] [DecidableEq X]

private def lift : X ↪ Option X := ⟨some, Option.some_injective _⟩

omit [Fintype X] [DecidableEq X] in
private theorem mem_lift {F : Finset X} {x : X} : some x ∈ F.map lift ↔ x ∈ F :=
  mem_map' lift

omit [Fintype X] [DecidableEq X] in
private theorem none_not_lift (F : Finset X) : none ∉ F.map lift := by
  rintro h
  obtain ⟨_, _, h⟩ := mem_map.mp h
  cases h

private theorem lift_compl (U : Finset X) : (U.map lift)ᶜ = insert none (Uᶜ.map lift) := by
  ext x
  cases x with
  | none => simp only [mem_compl, none_not_lift, not_false_eq_true, mem_insert_self]
  | some x => simp only [mem_compl, mem_insert, mem_lift, Option.some_ne_none, false_or]

private theorem extend (B : PSTS X) {U P : Finset X} (hP : P ⊆ U) (hcard : P.card = Uᶜ.card)
    (g : P ↪ X) (hg : ∀ p : P, g p ∉ U ∧ B.leave.Adj p (g p))
    (hW : ∀ x, x ∉ U → ∀ y, y ∉ U → ¬ B.leave.Adj x y) :
    ∃ D : PSTS (Option X),
      (∀ t ∈ B.blocks, t.map lift ∈ D.blocks) ∧
      (∀ x ∈ U, ∀ y ∈ U, D.leave.Adj (some x) (some y) ↔ B.leave.Adj x y) ∧
      (∀ x, x ∉ U.map lift → ∀ y, y ∉ U.map lift → ¬ D.leave.Adj x y) ∧
      (∀ x ∈ U, (dX D.leave (U.map lift) (some x) : ℤ) =
        dX B.leave U x + if x ∈ P then -1 else 1) := by
  classical
  let T (p : P) : Finset (Option X) := {none, some p.val, some (g p)}
  have hu (p : P) : p.val ∈ U := hP p.property
  have hne (p : P) : p.val ≠ g p := fun h => (hg p).1 (h ▸ hu p)
  have hmem (p : P) (x : X) : some x ∈ T p ↔ x = p.val ∨ x = g p := by simp [T]
  have hn (p : P) : none ∈ T p := mem_insert_self _ _
  have huniq {p q : P} {x : X} (hp : some x ∈ T p) (hq : some x ∈ T q) : p = q := by
    rcases (hmem p x).mp hp with h | h <;> rcases (hmem q x).mp hq with k | k
    · exact Subtype.ext (h.symm.trans k)
    · exact ((hg q).1 (k ▸ h.symm ▸ hu p)).elim
    · exact ((hg p).1 (h ▸ k.symm ▸ hu q)).elim
    · exact g.injective (h.symm.trans k)
  let C : PSTS (Option X) :=
    { blocks := univ.image T
      triple := by
        intro t ht
        obtain ⟨p, _, rfl⟩ := mem_image.mp ht
        simp [T, card_insert_of_notMem, hne p]
      pair_unique := by
        intro s t x y hs ht hxy hxs hys hxt hyt
        obtain ⟨p, _, rfl⟩ := mem_image.mp hs
        obtain ⟨q, _, rfl⟩ := mem_image.mp ht
        congr 1
        cases x with
        | some z => exact huniq hxs hxt
        | none =>
          cases y with
          | some z => exact huniq hys hyt
          | none => exact (hxy rfl).elim }
  have hc {x y : Option X} : C.Covered x y ↔ ∃ p, x ∈ T p ∧ y ∈ T p := by
    constructor
    · rintro ⟨t, ht, hx, hy⟩
      obtain ⟨p, _, rfl⟩ := mem_image.mp ht
      exact ⟨p, hx, hy⟩
    · rintro ⟨p, hx, hy⟩
      exact ⟨T p, mem_image_of_mem T (mem_univ p), hx, hy⟩
  have hm {x y : X} : (AHM.mapPSTS B lift).Covered (some x) (some y) ↔ B.Covered x y :=
    AHM.covered_mapPSTS_iff (f := lift)
  have hconflict (x y : Option X) (hxy : x ≠ y)
      (hm' : (AHM.mapPSTS B lift).Covered x y) (hc' : C.Covered x y) : False := by
    obtain ⟨a, b, rfl, rfl, hab⟩ := AHM.covered_map_range hm'
    obtain ⟨p, ha, hb⟩ := hc.mp hc'
    rcases (hmem p a).mp ha with rfl | rfl <;> rcases (hmem p b).mp hb with rfl | rfl
    · exact hxy rfl
    · exact (hg p).2.2 hab
    · exact (hg p).2.2 ((B.covered_comm _ _).mp hab)
    · exact hxy rfl
  let D := AHM.unionPSTS (AHM.mapPSTS B lift) C hconflict
  have hd {x y : Option X} : D.Covered x y ↔ (AHM.mapPSTS B lift).Covered x y ∨ C.Covered x y :=
    AHM.covered_unionPSTS
  have hold {x y : X} : D.leave.Adj (some x) (some y) ↔
      B.leave.Adj x y ∧ ¬ C.Covered (some x) (some y) := by
    change (some x ≠ some y ∧ ¬ D.Covered (some x) (some y)) ↔ _
    rw [hd, hm, not_or]
    change (some x ≠ some y ∧ (¬ B.Covered x y ∧ ¬ C.Covered (some x) (some y))) ↔
      (x ≠ y ∧ ¬ B.Covered x y) ∧ ¬ C.Covered (some x) (some y)
    simp [and_assoc]
  have hnew (x : X) : D.leave.Adj (some x) none ↔ ¬ C.Covered (some x) none := by
    have hno : ¬ (AHM.mapPSTS B lift).Covered (some x) none := by
      rintro h
      obtain ⟨_, _, _, he, _⟩ := AHM.covered_map_range h
      cases he
    change (some x ≠ none ∧ ¬ D.Covered (some x) none) ↔ _
    rw [hd]
    simp [hno]
  have hcross {x y : X} (hx : x ∈ U) (hy : y ∉ U) :
      C.Covered (some x) (some y) ↔ ∃ p : P, x = p.val ∧ y = g p := by
    rw [hc]
    apply exists_congr
    intro p
    simp only [hmem]
    have hx' : x ≠ g p := fun h => (hg p).1 (h ▸ hx)
    have hy' : y ≠ p.val := fun h => hy (h.symm ▸ hu p)
    simp [hx', hy']
  have hnewU (x : X) (hx : x ∈ U) : D.leave.Adj (some x) none ↔ x ∉ P := by
    rw [hnew]
    constructor
    · intro h hp
      exact h (hc.mpr ⟨⟨x, hp⟩, (hmem _ _).mpr (Or.inl rfl), hn _⟩)
    · intro h hp
      obtain ⟨p, hp, _⟩ := hc.mp hp
      rcases (hmem p x).mp hp with e | e
      · exact h (e.symm ▸ p.property)
      · exact (hg p).1 (e ▸ hx)
  have hsurj (y : X) (hy : y ∉ U) : ∃ p : P, g p = y := by
    have hsub : (univ : Finset P).map g ⊆ Uᶜ := by
      rintro z hz
      obtain ⟨p, _, rfl⟩ := mem_map.mp hz
      exact mem_compl.mpr (hg p).1
    have he : (univ : Finset P).map g = Uᶜ := eq_of_subset_of_card_le hsub (by simp [hcard])
    have hy' : y ∈ (univ : Finset P).map g := he ▸ mem_compl.mpr hy
    obtain ⟨p, _, hp⟩ := mem_map.mp hy'
    exact ⟨p, hp⟩
  have hnone (y : X) (hy : y ∉ U) : ¬ D.leave.Adj (some y) none := by
    obtain ⟨p, rfl⟩ := hsurj y hy
    exact fun h => (hnew _).mp h (hc.mpr ⟨p, (hmem _ _).mpr (Or.inr rfl), hn _⟩)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact mem_union_left _ (AHM.mem_mapPSTS.mpr ⟨t, ht, rfl⟩)
  · intro x hx y hy
    rw [hold]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rintro hc'
    obtain ⟨p, ha, hb⟩ := hc.mp hc'
    have e₁ : x = p.val := ((hmem p x).mp ha).resolve_right (fun e => (hg p).1 (e ▸ hx))
    have e₂ : y = p.val := ((hmem p y).mp hb).resolve_right (fun e => (hg p).1 (e ▸ hy))
    exact h.1 (e₁.trans e₂.symm)
  · intro x hx y hy hxy
    cases x with
    | none =>
      cases y with
      | none => exact D.leave.irrefl hxy
      | some y => exact hnone y (fun h => hy (mem_lift.mpr h)) hxy.symm
    | some x =>
      cases y with
      | none => exact hnone x (fun h => hx (mem_lift.mpr h)) hxy
      | some y => exact hW x (fun h => hx (mem_lift.mpr h)) y (fun h => hy (mem_lift.mpr h)) (hold.mp hxy).1
  · intro x hx
    let N := neighborsWithin B.leave Uᶜ x
    let N' := neighborsWithin D.leave (U.map lift)ᶜ (some x)
    change (N'.card : ℤ) = N.card + _
    by_cases hp : x ∈ P
    · let p : P := ⟨x, hp⟩
      have hmN : g p ∈ N := mem_neighborsWithin.mpr ⟨mem_compl.mpr (hg p).1, (hg p).2⟩
      have he : N' = (N.erase (g p)).map lift := by
        ext z
        cases z with
        | none => simp only [N', mem_neighborsWithin, mem_compl, none_not_lift, hnewU x hx, hp,
            not_true_eq_false, not_false_eq_true, true_and, mem_insert_self]
        | some y =>
          simp only [N', N, mem_neighborsWithin, mem_lift, mem_compl, mem_erase, hold]
          by_cases hy : y ∈ U
          · simp [hy]
          · rw [hcross hx hy]
            have hif : (∃ q : P, x = q.val ∧ y = g q) ↔ y = g p := by
              constructor
              · rintro ⟨q, hq, e⟩
                have hqp : q = p := Subtype.ext hq.symm
                simpa [hqp] using e
              · exact fun e => ⟨p, rfl, e⟩
            rw [hif]
            tauto
      rw [he, card_map, card_erase_of_mem hmN, ite_eq_left hp]
      have := card_pos.mpr ⟨g p, hmN⟩
      omega
    · have he : N' = insert none (N.map lift) := by
        ext z
        cases z with
        | none => simp only [N', mem_neighborsWithin, mem_compl, none_not_lift, hnewU x hx, hp,
            not_true_eq_false, not_false_eq_true, true_and, mem_insert_self]
        | some y =>
          simp only [N', N, mem_neighborsWithin, mem_lift, mem_compl, mem_insert, hold]
          by_cases hy : y ∈ U
          · simp [hy]
          · rw [hcross hx hy]
            have hn' : ¬ ∃ q : P, x = q.val ∧ y = g q := by
              rintro ⟨q, hq, _⟩
              exact hp (hq.symm ▸ q.property)
            simp [hy, hn']
      simp [he, card_insert_of_notMem (none_not_lift N), hp]

end Extension

private theorem internal_sums {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    {U S : Finset X} (hSU : S ⊆ U)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hR : ∀ x ∈ U \ S, ∀ y ∈ U \ S, ¬ G.Adj x y) :
    ∑ x ∈ U \ S, dU G U x = edgeCount (induced G U) := by
  classical
  let R := U \ S
  have hsplit := sum_sdiff (f := dU G U) hSU
  have hs (x : X) (hx : x ∈ S) : dU G U x = (neighborsWithin G R x).card := by
    unfold dU
    congr 1
    ext y
    simp only [mem_neighborsWithin, R, mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, fun hy => hS x hx y hy h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hr (x : X) (hx : x ∈ R) : dU G U x = (neighborsWithin G S x).card := by
    unfold dU
    congr 1
    ext y
    simp only [mem_neighborsWithin]
    exact ⟨fun h => ⟨by by_contra hy; exact hR x hx y (mem_sdiff.mpr ⟨h.1, hy⟩) h.2, h.2⟩,
      fun h => ⟨hSU h.1, h.2⟩⟩
  have hf (T : Finset X) (x : X) : (neighborsWithin G T x).card = ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    rw [← sum_filter]
    simp [neighborsWithin]
  have he : ∑ x ∈ R, dU G U x = ∑ x ∈ S, dU G U x := by
    calc
      _ = ∑ x ∈ R, ∑ y ∈ S, if G.Adj x y then 1 else 0 := sum_congr rfl fun x hx => (hr x hx).trans (hf S x)
      _ = ∑ y ∈ S, ∑ x ∈ R, if G.Adj x y then 1 else 0 := sum_comm
      _ = _ := sum_congr rfl fun y hy => by
        rw [hs y hy, hf]
        exact sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
  change ∑ x ∈ R, _ = _
  have hhand := sum_dU G U
  change (∑ x ∈ R, _) + _ = _ at hsplit
  omega

private theorem internal_le {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {A : PSTS V} {e : V ↪ X} {U S : Finset X} {B : PSTS X} (h : SGood A e U B S) (a : V) :
    dU B.leave U (e a) ≤ degree A.leave a := by
  unfold dU degree
  rw [← card_map (f := e)]
  apply card_le_card
  intro y hy
  obtain ⟨hyU, hay⟩ := mem_neighborsWithin.mp hy
  rw [h.hU] at hyU
  obtain ⟨b, _, rfl⟩ := mem_map.mp hyU
  exact mem_map_of_mem e (mem_neighborsWithin.mpr ⟨mem_univ _, ((h.c5 a b).mp hay).1⟩)

end L67

open L67 in
/-- Lemma 6.7. Suppose a partial Steiner triple system of order `u ≥ 9` has an `S`-good embedding
with `w` outside points, `S ≠ U`, and every point in `U \ S` has internal leave degree at least
`w`. Then it has an `S`-good embedding with `w + 1` outside points. -/
theorem lemma_6_7 {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {A : PSTS V} {e : V ↪ X} {U S : Finset X} {B : PSTS X}
    (hu : 9 ≤ Fintype.card V) (h : SGood A e U B S) (hSU : S ≠ U)
    (hdeg : ∀ x ∈ U, x ∉ S → Uᶜ.card ≤ dU B.leave U x) :
    let i : X ↪ Option X := ⟨some, Option.some_injective _⟩
    ∃ D : PSTS (Option X), SGood A (e.trans i) (U.map i) D (S.map i) ∧
      (U.map i)ᶜ.card = Uᶜ.card + 1 := by
  classical
  change ∃ D : PSTS (Option X), SGood A (e.trans lift) (U.map lift) D (S.map lift) ∧ _
  let u := Fintype.card V
  let w := Uᶜ.card
  let R := U \ S
  let r := R.card
  let E := edgeCount (induced B.leave U)
  let f := fv B.leave U
  let M : ℤ := (u : ℤ) + 1 - w
  have hUcard : U.card = u := by simp [h.hU, u]
  have hXcard : Fintype.card X = u + w := by
    simpa only [hUcard, w] using (card_add_card_compl U).symm
  have hRcard : S.card + r = u := by
    have he := card_sdiff_add_card_eq_card h.hS
    dsimp [r, R]
    omega
  have hRpos : 1 ≤ r := by
    have hlt := card_lt_card (ssubset_of_subset_of_ne h.hS hSU)
    omega
  have hRmax : r ≤ 5 := by have := h.c4; change u - 5 ≤ S.card at this; omega
  have hdeg_le (x : X) (hx : x ∈ U) : dU B.leave U x ≤ u - 3 := by
    rw [h.hU] at hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact (internal_le h a).trans ((le_sup (f := degree A.leave) (mem_univ a)).trans h.c1)
  have hcapS : w ≤ S.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < R.card by exact hRpos)
    obtain ⟨hxU, hxS⟩ := mem_sdiff.mp hx
    have hn : neighborsWithin B.leave U x ⊆ S := by
      intro y hy
      obtain ⟨hyU, hadj⟩ := mem_neighborsWithin.mp hy
      by_contra hyS
      exact h.c6 x hxU y hyU hxS hyS hadj
    exact (hdeg x hxU hxS).trans (card_le_card hn)
  have hw : w + 3 ≤ u := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < R.card by exact hRpos)
    obtain ⟨hxU, hxS⟩ := mem_sdiff.mp hx
    have hh := (hdeg x hxU hxS).trans (hdeg_le x hxU)
    change w ≤ u - 3 at hh
    omega
  have hwpos : 0 < w := by have := h.c3.1; change (u + 2) / 2 ≤ w at this; omega
  have hRsum : ∑ x ∈ R, dU B.leave U x = E := by
    apply internal_sums B.leave h.hS
    · intro x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := mem_map.mp (h.hU ▸ h.hS hx)
      obtain ⟨b, _, rfl⟩ := mem_map.mp (h.hU ▸ h.hS hy)
      exact ((h.c5 a b).mp hxy).2 ⟨hx, hy⟩
    · intro x hx y hy
      exact h.c6 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have hEr : E ≤ (u - 3) * r := by
    rw [← hRsum]
    simpa [sum_const, mul_comm, r] using
      (sum_le_sum (s := R) fun x hx => hdeg_le x (mem_sdiff.mp hx).1)
  have hE : E ≤ 3 * u - 21 := by
    have he : ∑ x ∈ U, dU B.leave U x ≤ ∑ a, degree A.leave a := by
      calc
        _ = ∑ a, dU B.leave U (e a) := by
          rw [← sum_map]
          exact sum_congr h.hU (fun _ _ => rfl)
        _ ≤ _ := sum_le_sum fun a _ => internal_le h a
    rw [sum_dU, sum_degree] at he
    exact (show E ≤ edgeCount A.leave by dsimp [E]; omega).trans h.c2
  have hsum_d : ∑ x ∈ U, dX B.leave U x = w * (u + 1 - w) + 2 * E := by
    simpa only [sum_dU] using h.sum_form
  have hsum_f : ∑ x ∈ U, f x = (w : ℤ) * M := by
    change ∑ x ∈ U, ((dX B.leave U x : ℤ) - dU B.leave U x) = _
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum_d, sum_dU]
    have hle : w ≤ u + 1 := by omega
    simp [M, E, Nat.cast_sub hle]
  have hRcross : ∑ x ∈ R, dX B.leave U x = r * w := by
    calc
      _ = ∑ _x ∈ R, w := sum_congr rfl fun x hx => h.c8 x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      _ = _ := by simp [r]
  have hsumS : ∑ x ∈ S, f x = (w : ℤ) * M + E - w * r := by
    have he := sum_sdiff (f := f) h.hS
    have hRf : ∑ x ∈ R, f x = (r : ℤ) * w - E := by
      change ∑ x ∈ R, ((dX B.leave U x : ℤ) - dU B.leave U x) = _
      rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hRcross, hRsum, Nat.cast_mul]
    change (∑ x ∈ R, f x) + _ = _ at he
    rw [hRf, hsum_f] at he
    linarith only [he]
  have htotal : (w : ℤ) * M ≤ ∑ x ∈ S, f x := by
    have hnonpos : ∑ x ∈ R, f x ≤ 0 := by
      rw [← sum_const_zero]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hxU, hxS⟩ := mem_sdiff.mp hx
      have := hdeg x hxU hxS
      dsimp [f, fv]
      rw [h.c8 x hxU hxS]
      omega
    have he := sum_sdiff (f := f) h.hS
    change (∑ x ∈ R, f x) + _ = _ at he
    rw [hsum_f] at he
    linarith only [he, hnonpos]
  obtain ⟨P, hPS, hP, htop⟩ := top f S w hcapS
  have hPU := hPS.trans h.hS
  have hPmin := selected_lower hPS hP (by omega : S.card < u) hw h.c10 htop htotal
  have hout (x : X) (hx : x ∈ S) (hxP : x ∉ P) : f x ≤ M - 2 := by
    have hf := h.c10 x hx
    have hlt : f x < M := by
      by_contra! hn
      have hfx : f x = M := by change f x ≤ M at hf; omega
      have hsub : insert x P ⊆ S.filter (fun y => f y = M) := by
        refine insert_subset (mem_filter.mpr ⟨hx, hfx⟩) ?_
        intro y hy
        have ht := htop y hy x hx hxP
        have hb := h.c10 y (hPS hy)
        change f y ≤ M at hb
        exact mem_filter.mpr ⟨hPS hy, by omega⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hxP, hP] at hc
      exact Nat.not_succ_le_self w (hc.trans h.c12)
    have hp := B.leave_degree_add x
    rw [← dU_add_dX B.leave U x, hXcard] at hp
    dsimp [f, fv, M] at *
    omega
  have hnewcap := cap_count hPS hP hRcard hRpos hRmax hw
    (fun x hx => ⟨h.c11 x hx, h.c10 x hx⟩) htop hsumS hE hu hEr
  obtain ⟨C, hrep, g, hg⟩ := lemma_6_6 B hPU hP.le (by
    intro x hx
    rw [degree_cross_eq _ hx]
    by_cases hs : x ∈ S
    · have := h.c11 x hs
      unfold fv at this
      omega
    · rw [h.c8 x hx hs]
      exact hwpos) (by
    intro x hx
    rw [degree_cross_eq _ (hPU hx)]
    have := hPmin x hx
    dsimp [f, fv] at this
    omega)
  have hC := h.repack hrep
  obtain ⟨D, hemb, hinside, houtside, hdx⟩ := extend C hPU hP g hg hC.c7
  have hw' : (U.map lift)ᶜ.card = w + 1 := by
    rw [lift_compl, card_insert_of_notMem (none_not_lift _), card_map]
  have hdU (x : X) (hx : x ∈ U) : dU D.leave (U.map lift) (lift x) = dU B.leave U x := by
    rw [← repack_dU hrep hx]
    unfold dU
    have he : neighborsWithin D.leave (U.map lift) (lift x) =
        (neighborsWithin C.leave U x).map lift := by
      ext y
      cases y with
      | none => simp only [mem_neighborsWithin, none_not_lift, false_and]
      | some y =>
        simp only [mem_neighborsWithin, mem_lift]
        exact and_congr_right (hinside x hx y)
    rw [he, card_map]
  have hdX (x : X) (hx : x ∈ U) : (dX D.leave (U.map lift) (lift x) : ℤ) =
      dX B.leave U x + if x ∈ P then -1 else 1 := by
    change (dX D.leave (U.map lift) (some x) : ℤ) = _
    rw [hdx x hx, repack_dX hrep hx]
  have hfv (x : X) (hx : x ∈ U) : fv D.leave (U.map lift) (lift x) =
      if x ∈ P then f x - 1 else f x + 1 := by
    unfold f fv
    rw [hdU x hx, hdX x hx]
    split <;> omega
  refine ⟨D, ?_, hw'⟩
  refine
    { hU := by rw [h.hU, map_map]
      emb := ?_
      hS := map_subset_map.mpr h.hS
      c1 := h.c1
      c2 := h.c2
      c3 := ?_
      c4 := by simpa using h.c4
      c5 := ?_
      c6 := ?_
      c7 := houtside
      c8 := ?_
      c9 := ?_
      c10 := ?_
      c11 := ?_
      c12 := ?_
      c13 := ?_ }
  · intro t ht
    rw [← map_map]
    exact hemb _ (hC.emb t ht)
  · rw [hw']
    have := h.c3.1
    change (u + 2) / 2 ≤ w at this
    change (u + 2) / 2 ≤ w + 1 ∧ w + 1 ≤ u - 2
    omega
  · intro a b
    exact (hinside (e a) (h.mem_U a) (e b) (h.mem_U b)).trans (by simpa [mem_lift] using hC.c5 a b)
  · intro x hx y hy hxS hyS
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact fun hxy => hC.c6 a ha b hb (fun h => hxS (mem_lift.mpr h)) (fun h => hyS (mem_lift.mpr h))
      ((hinside a ha b hb).mp hxy)
  · intro x hx hxS
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    have hnS : a ∉ S := fun h => hxS (mem_lift.mpr h)
    have hnP : a ∉ P := fun h => hnS (hPS h)
    have hh := hdX a ha
    rw [ite_eq_right hnP, h.c8 a ha hnS] at hh
    rw [hw']
    omega
  · rw [hw', ← sum_dX, ← sum_dU, sum_map, sum_map]
    have huEq : ∑ x ∈ U, dU D.leave (U.map lift) (lift x) = 2 * E := by
      rw [← sum_dU]
      exact sum_congr rfl hdU
    rw [huEq]
    have hXEq : (∑ x ∈ U, (dX D.leave (U.map lift) (lift x) : ℤ)) =
        (∑ x ∈ U, (dX B.leave U x : ℤ)) + (u : ℤ) - 2 * w := by
      calc
        _ = ∑ x ∈ U, ((dX B.leave U x : ℤ) + if x ∈ P then -1 else 1) := sum_congr rfl hdX
        _ = _ := by
          rw [sum_add_distrib]
          have hf : U.filter (fun x => x ∈ P) = P := by
            ext x
            exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hPU h, h⟩⟩
          have hff : U.filter (fun x => x ∉ P) = U \ P := by ext x; simp
          have hc := card_sdiff_add_card_eq_card hPU
          have hc' : (((U \ P).card : ℤ) + (P.card : ℤ)) = u := by exact_mod_cast (hc.trans hUcard)
          rw [sum_ite, hf, hff]
          simp only [sum_const, nsmul_eq_mul, mul_one, hP] at *
          linarith only [hc']
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_d] at hXEq
    have hle : w ≤ u + 1 := by omega
    have hle' : w + 1 ≤ u + 1 := by omega
    have hle₀ : w ≤ u := by omega
    apply Int.ofNat_inj.mp
    change ((∑ x ∈ U, dX D.leave (U.map lift) (lift x) : ℕ) : ℤ) =
      (((w + 1) * (u + 1 - (w + 1)) + 2 * E : ℕ) : ℤ)
    push_cast [Nat.cast_sub hle, Nat.cast_sub hle', Nat.cast_sub hle₀] at hXEq ⊢
    rw [hXEq]
    ring
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    rw [hfv a (h.hS ha), hw']
    by_cases hp : a ∈ P
    · rw [ite_eq_left hp]
      have hb : f a ≤ (u : ℤ) + 1 - w := h.c10 a ha
      omega
    · rw [ite_eq_right hp]
      have := hout a ha hp
      dsimp [M] at this
      omega
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    rw [hfv a (h.hS ha)]
    by_cases hp : a ∈ P
    · rw [ite_eq_left hp]
      have hl : 2 ≤ f a := hPmin a hp
      omega
    · rw [ite_eq_right hp]
      have := h.c11 a ha
      exact le_add_of_le_of_nonneg this (by norm_num)
  · rw [hw']
    have he : (S.map lift).filter (fun x => fv D.leave (U.map lift) x = (u : ℤ) + 1 - (w + 1 : ℕ)) =
        (S.filter (fun x => (if x ∈ P then f x - 1 else f x + 1) = (u : ℤ) - w)).map lift := by
      ext x
      cases x with
      | none => simp only [mem_filter, none_not_lift, false_and]
      | some a =>
        simp only [mem_filter, mem_lift]
        exact and_congr_right fun ha => by
          have hf := hfv a (h.hS ha)
          change fv D.leave (U.map lift) (some a) = _ at hf
          rw [hf]
          push_cast
          omega
    change _ ≤ w + 1
    rw [he, card_map]
    exact hnewcap
  · intro x hx hxS
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    rw [hw', hdU a ha]
    exact hdeg a ha (fun h => hxS (mem_lift.mpr h))

#print axioms BryantHorsley.lemma_6_7

end BryantHorsley
