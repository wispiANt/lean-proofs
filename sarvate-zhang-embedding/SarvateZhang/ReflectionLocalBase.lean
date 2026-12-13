module

public import SarvateZhang.CyclicNearSeed
public import SarvateZhang.Leave

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem sum_diffCount_row {n : ℕ} [NeZero n] (d x : ZMod n) (hd : d ≠ 0) :
    (∑ y : ZMod n, if x = y then 0 else diffCount d x y) = 2 := by
  have he (y : ZMod n) : (if x = y then 0 else diffCount d x y) = diffCount d x y := by
    by_cases h : x = y
    · subst y
      simp [diffCount, hd]
    · simp [h]
  rw [Finset.sum_congr rfl (fun y _ => he y)]
  change (∑ y : ZMod n, ((if d = y - x then 1 else 0) + (if d = x - y then 1 else 0))) = 2
  rw [Finset.sum_add_distrib]
  have h₁ (y : ZMod n) : d = y - x ↔ y = x + d := by
    constructor <;> intro h <;> linear_combination -h
  have h₂ (y : ZMod n) : d = x - y ↔ y = x - d := by
    constructor <;> intro h <;> linear_combination h
  simp [h₁, h₂]

private theorem finEquiv_eq_cast {n : ℕ} [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = (x.val : ZMod n) := by
  have hv : (ZMod.finEquiv n x).val = x.val := by
    cases n with
    | zero => exact x.elim0
    | succ n => rfl
  rw [← hv]
  exact (ZMod.natCast_zmod_val (ZMod.finEquiv n x)).symm

/-- The consecutive hub triples use differences one, two, and three.
They give each hub exactly two old-pair incidences. -/
theorem exists_consecutiveHubTriangles {n u : ℕ} [NeZero n] (hsize : 4 * u ≤ n) :
    ∃ hub : Fin (6 * u / 2) ↪ Fin n, ∃ H : Blocks (Fin n), IsTripleSystem H ∧
      (∀ {x y : Fin n}, x ≠ y → pairMultiplicity H x y ≤
        ∑ d ∈ ({1, 2, 3} : Finset ℕ), diffCount (d : ZMod n) (ZMod.finEquiv n x) (ZMod.finEquiv n y)) ∧
      (∀ x : Fin n, (∑ y : Fin n, if x = y then 0 else pairMultiplicity H x y) =
        if x ∈ Set.range hub then 2 else 0) := by
  let s := 6 * u
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let offset (r : ℕ) := if r % 3 = 2 then 3 else r % 3
  let hub : Fin (s / 2) ↪ Fin n :=
    ⟨fun i => ⟨4 * (i.val / 3) + offset i.val, by
      have := i.isLt; dsimp [offset]; split_ifs <;> omega⟩, by
      intro i j h
      have hh := congrArg Fin.val h
      change 4 * (i.val / 3) + offset i.val = 4 * (j.val / 3) + offset j.val at hh
      apply Fin.ext
      dsimp [offset] at hh
      split_ifs at hh <;> omega⟩
  let place (i : Fin u) : Fin 3 ↪ Fin n :=
    ⟨fun a => hub ⟨3 * i.val + a.val, by have := i.isLt; have := a.isLt; omega⟩, by
      intro a c h
      have hh := congrArg Fin.val (hub.injective h)
      exact Fin.ext (by dsimp at hh; omega)⟩
  have hval (i : Fin u) (a : Fin 3) : (place i a).val =
      4 * i.val + (if a.val = 2 then 3 else a.val) := by
    change 4 * ((3*i.val + a.val) / 3) + offset (3*i.val + a.val) = _
    have := a.isLt
    dsimp [offset]
    split_ifs <;> omega
  let U (i : Fin u) : Finset (Fin n) := Finset.univ.map (place i)
  have hUcard (i : Fin u) : (U i).card = 3 := by simp [U]
  have hmem (i : Fin u) (x : Fin n) : x ∈ U i ↔ ∃ a, place i a = x := by simp [U]
  have huniq {i j : Fin u} {x : Fin n} (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    obtain ⟨a, ha⟩ := (hmem i x).mp hi
    obtain ⟨c, hc⟩ := (hmem j x).mp hj
    have hh := congrArg Fin.val (hub.injective (ha.trans hc.symm))
    change 3 * i.val + a.val = 3 * j.val + c.val at hh
    have := a.isLt
    have := c.isLt
    exact Fin.ext (by omega)
  have hrange (x : Fin n) : x ∈ Set.range hub ↔ ∃ i, x ∈ U i := by
    constructor
    · rintro ⟨a, rfl⟩
      let i : Fin u := ⟨a.val / 3, by have := a.isLt; omega⟩
      let z : Fin 3 := ⟨a.val % 3, by omega⟩
      exact ⟨i, (hmem _ _).mpr ⟨z, congrArg hub (Fin.ext (by dsimp [i, z]; omega))⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨z, rfl⟩ := (hmem _ _).mp hi
      exact ⟨_, rfl⟩
  let H : Blocks (Fin n) := ∑ i : Fin u, ({U i} : Blocks (Fin n))
  have hH : IsTripleSystem H := isTripleSystem_sum _ _ fun i _ =>
    isTripleSystem_iff_mem.mpr (by simp [hUcard])
  have hHcount (x y : Fin n) : pairMultiplicity H x y =
      ∑ i : Fin u, (if x ∈ U i ∧ y ∈ U i then 1 else 0) := by
    rw [show H = _ from rfl, pairMultiplicity_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x ∈ U i ∧ y ∈ U i <;> simp [pairMultiplicity, Multiset.filter_singleton, h]
  have hHsupport {x y : Fin n} (hxy : x ≠ y) :
      pairMultiplicity H x y ≤ ∑ d ∈ ({1, 2, 3} : Finset ℕ), diffCount (d : ZMod n) (e x) (e y) := by
    rw [hHcount]
    by_cases h : ∃ i, x ∈ U i ∧ y ∈ U i
    · obtain ⟨i, hxi, hyi⟩ := h
      have he (j : Fin u) : x ∈ U j ∧ y ∈ U j ↔ j = i :=
        ⟨fun hj => huniq hj.1 hxi, fun hj => hj.symm ▸ ⟨hxi, hyi⟩⟩
      simp only [he]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      obtain ⟨a, rfl⟩ := (hmem i x).mp hxi
      obtain ⟨c, rfl⟩ := (hmem i y).mp hyi
      have hnac : a ≠ c := fun h => hxy (congrArg (place i) h)
      have h1 := hval i a
      have h2 := hval i c
      have ha := a.isLt
      have hc := c.isLt
      have hac : a.val ≠ c.val := fun h => hnac (Fin.ext h)
      obtain ⟨d, hd, hdiff⟩ : ∃ d : ℕ, d ∈ ({1, 2, 3} : Finset ℕ) ∧
          ((place i a).val + d = (place i c).val ∨ (place i c).val + d = (place i a).val) := by
        have hbound : (place i a).val < (place i c).val ∧ (place i c).val ≤ (place i a).val + 3 ∨
            (place i c).val < (place i a).val ∧ (place i a).val ≤ (place i c).val + 3 := by
          split_ifs at h1 h2 <;> omega
        rcases hbound with h | h
        · refine ⟨(place i c).val - (place i a).val, ?_, Or.inl (by omega)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · refine ⟨(place i a).val - (place i c).val, ?_, Or.inr (by omega)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      apply Nat.le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd)
      have hcZ : (d : ZMod n) = e (place i c) - e (place i a) ∨
          (d : ZMod n) = e (place i a) - e (place i c) := by
        rcases hdiff with h | h
        · left
          have hz := congrArg (fun x : ℕ => (x : ZMod n)) h
          simpa [e, finEquiv_eq_cast, Nat.cast_add, eq_sub_iff_add_eq, add_comm] using hz
        · right
          have hz := congrArg (fun x : ℕ => (x : ZMod n)) h
          simpa [e, finEquiv_eq_cast, Nat.cast_add, eq_sub_iff_add_eq, add_comm] using hz
      rcases hcZ with h | h <;> simp [diffCount, h]
    · simp [show ∀ i, ¬ (x ∈ U i ∧ y ∈ U i) from fun i hi => h ⟨i, hi⟩]
  have hHdegree (x : Fin n) :
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity H x y) =
        if x ∈ Set.range hub then 2 else 0 := by
    have he : (∑ y : Fin n, if x = y then 0 else pairMultiplicity H x y) =
        ∑ y ∈ (Finset.univ : Finset (Fin n)).erase x, pairMultiplicity H x y := by
      rw [← Finset.filter_ne', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : x = y <;> simp [h, eq_comm]
    rw [he, sum_pairMultiplicity_erase H hH _ x (fun _ _ _ => Finset.subset_univ _)]
    have hv : vertexMultiplicity H x = ∑ i : Fin u, (if x ∈ U i then 1 else 0) := by
      have haux (I : Finset (Fin u)) : vertexMultiplicity (∑ i ∈ I, ({U i} : Blocks (Fin n))) x =
          ∑ i ∈ I, (if x ∈ U i then 1 else 0) := by
        induction I using Finset.induction_on with
        | empty => simp [vertexMultiplicity]
        | insert i I hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
          by_cases h : x ∈ U i <;> simp [vertexMultiplicity, Multiset.filter_singleton, h, Nat.add_comm]
      exact haux _
    rw [hv]
    by_cases h : x ∈ Set.range hub
    · rw [ite_eq_left h]
      obtain ⟨i, hi⟩ := (hrange x).mp h
      have hj (j : Fin u) : x ∈ U j ↔ j = i := ⟨fun hj => huniq hj hi, fun hj => hj.symm ▸ hi⟩
      simp [hj]
    · simp [h, show ∀ i, x ∉ U i from fun i hi => h ((hrange x).mpr ⟨i, hi⟩)]
  exact ⟨hub, H, hH, hHsupport, hHdegree⟩

/-- The initial residue-zero local bases. The cyclic old-only triples
use differences at least four, leaving room for a disjoint triangle
on each triple of hubs. -/
theorem localMatchingThree_initial {u j : ℕ} (hu : 5 ≤ u)
    (hclass : 4 * (2 + 3 * j) + 5 ≤ (6 * u + 5 + 6 * j - 1) / 2) :
    ∃ B : Blocks (Fin (6 * u + 5 + 6 * j) ⊕ Fin (6 * u)),
      IsLocalFill 3 (fun x y : Fin (6 * u) => Shape.matching.mult x.val y.val) B := by
  let s := 6 * u
  let n := s + 5 + 6 * j
  let b := 2 + 3 * j
  have hn : 9 ≤ n := by omega
  have hodd : n % 2 = 1 := by omega
  letI : NeZero n := ⟨by omega⟩
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  obtain ⟨hub, H, hH, hHsupport, hHdegree⟩ :=
    exists_consecutiveHubTriangles (n := n) (u := u) (by omega)
  let D := genericDiffs b
  let R : Blocks (Fin n) := (genericBlocks n b).map (Finset.map e.symm.toEmbedding)
  have hR : IsTripleSystem R := (isTripleSystem_map _ _).mpr (isTripleSystem_genericBlocks (by omega))
  have hD : D ⊆ Finset.Icc 1 ((n - 1) / 2) := genericDiffs_subset hclass
  have hRcount {x y : Fin n} (hxy : x ≠ y) :
      pairMultiplicity R x y = ∑ d ∈ D, diffCount (d : ZMod n) (e x) (e y) := by
    have he : e x ≠ e y := fun h => hxy (e.injective h)
    have hp := pairMultiplicity_map e.symm.toEmbedding (genericBlocks n b) (e x) (e y)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hp
    rw [show R = _ from rfl, hp, pairMultiplicity_genericBlocks (by omega) he]
  have hRdegree (x : Fin n) :
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity R x y) = 6 * b := by
    have he (y : Fin n) : (if x = y then 0 else pairMultiplicity R x y) =
        ∑ d ∈ D, (if x = y then 0 else diffCount (d : ZMod n) (e x) (e y)) := by
      by_cases h : x = y
      · simp [h]
      · simp [h, hRcount h]
    simp only [he]
    rw [Finset.sum_comm]
    have hh (d : ℕ) (hd : d ∈ D) :
        (∑ y : Fin n, if x = y then 0 else diffCount (d : ZMod n) (e x) (e y)) = 2 := by
      simp only [← e.apply_eq_iff_eq (x := x)]
      rw [Equiv.sum_comp e (fun y => if e x = y then 0 else diffCount (d : ZMod n) (e x) y)]
      have hd' := Finset.mem_Icc.mp (hD hd)
      exact sum_diffCount_row _ _ (zmod_natCast_ne_zero hd'.1 (by omega))
    rw [Finset.sum_const_nat hh, show D.card = 3 * b from card_genericDiffs b]
    omega
  refine localMatchingThree_of_reflection_seed hodd (by omega) hub (R + H) (hR.add hH) ?_ ?_
  · intro x y hxy
    have hsupp := hHsupport hxy
    let L : Finset ℕ := {1, 2, 3}
    have hdisj : Disjoint D L := by
      rw [Finset.disjoint_left]
      intro d hd hL
      have hD' := mem_genericDiffs.mp hd
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hL
      omega
    have hsub : D ∪ L ⊆ Finset.Icc 1 ((n - 1) / 2) := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hD hd
      · simp only [L, Finset.mem_insert, Finset.mem_singleton] at hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [pairMultiplicity_add, hRcount hxy]
    calc
      _ ≤ (∑ d ∈ D, diffCount (d : ZMod n) (e x) (e y)) +
          ∑ d ∈ L, diffCount (d : ZMod n) (e x) (e y) := Nat.add_le_add_left hsupp _
      _ = ∑ d ∈ D ∪ L, diffCount (d : ZMod n) (e x) (e y) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ d ∈ Finset.Icc 1 ((n - 1) / 2), diffCount (d : ZMod n) (e x) (e y) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 1 := sum_diffCount_odd hodd (fun h => hxy (e.injective h))
  · intro x
    have he (y : Fin n) : (if x = y then 0 else pairMultiplicity (R + H) x y) =
        (if x = y then 0 else pairMultiplicity R x y) + (if x = y then 0 else pairMultiplicity H x y) := by
      by_cases h : x = y <;> simp [h, pairMultiplicity_add]
    rw [Finset.sum_congr rfl (fun y _ => he y), Finset.sum_add_distrib, hRdegree, hHdegree]
    dsimp [b, n, s]
    omega

#print axioms localMatchingThree_initial

end SarvateZhang
