module

public import SarvateZhang.STS
public import SarvateZhang.RoundRobin

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open Finset
open scoped Classical
noncomputable section

private def roles {V : Type*} {L : Finset V} (hL : L.card = 3) : Fin 3 ≃ ↥L :=
  (Fintype.equivFinOfCardEq (by simpa using hL)).symm

private def entry {n : ℕ} (p : Fin n × Fin n) : Fin 3 → Fin n :=
  ![p.1, p.2, p.1 + p.2]

private theorem entry_cover {n : ℕ} {i j : Fin 3} (hij : i ≠ j) (a b : Fin n) :
    ∃! p : Fin n × Fin n, entry p i = a ∧ entry p j = b := by
  have he (k : Fin 3) (c : Fin n) (p : Fin n × Fin n) :
      (Sum.inr (k, c) : Unit ⊕ (Fin 3 × Fin n)) ∈
        STS.Construction.T (fun x y => x + y) p ↔ entry p k = c := by
    rw [STS.Construction.inr_mem_T]
    fin_cases k <;> simp [entry, eq_comm]
  simpa only [he] using
    STS.Construction.latin_cover (W := Unit) (STS.isLatin_add n) i j a b hij

private def liftCell {V : Type*} [DecidableEq V] {n : ℕ} {L : Finset V} (hL : L.card = 3)
    (p : Fin n × Fin n) : Finset (V × Fin n) :=
  univ.image fun i => ((roles hL i).val, entry p i)

private theorem liftCell_card {V : Type*} [DecidableEq V] {n : ℕ} {L : Finset V} (hL : L.card = 3)
    (p : Fin n × Fin n) : (liftCell hL p).card = 3 := by
  rw [liftCell, card_image_of_injective]
  · simp
  · intro i j h
    exact (roles hL).injective (Subtype.ext (congrArg Prod.fst h))

private theorem mem_liftCell {V : Type*} [DecidableEq V] {n : ℕ} {L : Finset V} (hL : L.card = 3)
    (p : Fin n × Fin n) (x : V × Fin n) :
    x ∈ liftCell hL p ↔ ∃ i, (roles hL i).val = x.1 ∧ entry p i = x.2 := by
  simp [liftCell, Prod.ext_iff]

/-- Inflate an index-one cross-group design by a cyclic Latin square. -/
theorem inflateCross {V G : Type*} [DecidableEq V] [DecidableEq G]
    {n : ℕ} (g : V → G) (S : Finset (Finset V))
    (hS : ∀ L ∈ S, L.card = 3)
    (hhit : ∀ {a b}, g a ≠ g b → ∃! L, L ∈ S ∧ a ∈ L ∧ b ∈ L)
    (hmiss : ∀ {a b L}, L ∈ S → a ≠ b → g a = g b → a ∈ L → b ∈ L → False) :
    ∃ D : Blocks (V × Fin n), IsTripleSystem D ∧ ∀ x y, x ≠ y →
      pairMultiplicity D x y = if g x.1 = g y.1 then 0 else 1 := by
  classical
  let D : Finset (Finset (V × Fin n)) := S.attach.biUnion fun L =>
    univ.image (liftCell (hS L.val L.property))
  have hm (T : Finset (V × Fin n)) : T ∈ D ↔
      ∃ (L : ↥S) (p : Fin n × Fin n), liftCell (hS L.val L.property) p = T := by
    simp [D]
  refine ⟨D.val, isTripleSystem_iff_mem.mpr ?_, ?_⟩
  · intro T hT
    obtain ⟨L, p, rfl⟩ := (hm T).1 hT
    exact liftCell_card _ _
  · intro x y hxy
    rw [pairMultiplicity, ← Finset.filter_val]
    change (D.filter (fun T => x ∈ T ∧ y ∈ T)).card = _
    split_ifs with hgroup
    · have hz : (D.filter (fun T => x ∈ T ∧ y ∈ T)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro T hT
        obtain ⟨hT, hx, hy⟩ := mem_filter.mp hT
        obtain ⟨L, p, rfl⟩ := (hm T).1 hT
        obtain ⟨i, hi, hix⟩ := (mem_liftCell _ _ _).1 hx
        obtain ⟨j, hj, hjy⟩ := (mem_liftCell _ _ _).1 hy
        by_cases he : x.1 = y.1
        · have e : i = j := (roles _).injective (Subtype.ext (hi.trans (he.trans hj.symm)))
          subst j
          exact hxy (Prod.ext he (hix.symm.trans hjy))
        · exact hmiss L.property he hgroup
            (hi ▸ (roles (hS L.val L.property) i).property)
            (hj ▸ (roles (hS L.val L.property) j).property)
      exact hz
    · suffices hu : ∃! T, T ∈ D ∧ x ∈ T ∧ y ∈ T by
        rw [show (D.filter (fun T => x ∈ T ∧ y ∈ T)).card = 1 from
          card_eq_one_iff_existsUnique.2 (by simpa only [mem_filter] using hu)]
      obtain ⟨L, ⟨hL, hxL, hyL⟩, huniq⟩ := hhit hgroup
      let r := roles (hS L hL)
      obtain ⟨i, hi⟩ := r.surjective ⟨x.1, hxL⟩
      obtain ⟨j, hj⟩ := r.surjective ⟨y.1, hyL⟩
      have hix : (r i).val = x.1 := congrArg Subtype.val hi
      have hjy : (r j).val = y.1 := congrArg Subtype.val hj
      have hij : i ≠ j := fun e => hgroup (congrArg g (hix.symm.trans (e ▸ hjy)))
      obtain ⟨p, ⟨hp, hp'⟩, hpuniq⟩ := entry_cover hij x.2 y.2
      refine ⟨liftCell (hS L hL) p, ⟨(hm _).2 ⟨⟨L, hL⟩, p, rfl⟩,
        (mem_liftCell _ _ _).2 ⟨i, hix, hp⟩, (mem_liftCell _ _ _).2 ⟨j, hjy, hp'⟩⟩, ?_⟩
      rintro T ⟨hT, hx, hy⟩
      obtain ⟨⟨K, hK⟩, q, rfl⟩ := (hm T).1 hT
      obtain ⟨u, hu, hux⟩ := (mem_liftCell _ _ _).1 hx
      obtain ⟨v, hv, hvy⟩ := (mem_liftCell _ _ _).1 hy
      have hKL : K = L := huniq K ⟨hK,
        hu ▸ (roles (hS K hK) u).property, hv ▸ (roles (hS K hK) v).property⟩
      subst K
      have hui : u = i := r.injective (Subtype.ext (hu.trans hix.symm))
      have hvj : v = j := r.injective (Subtype.ext (hv.trans hjy.symm))
      subst u; subst v
      rw [hpuniq q ⟨hux, hvy⟩]

/-- Lift each label triple by the cyclic Latin square, then repeat the blocks. -/
theorem gdd_exists {m n lam : ℕ} (h : OpenClass m n lam) :
    ∃ B : Blocks (Fin m × Fin n), IsGDD m n lam B := by
  classical
  obtain ⟨S, hS⟩ := (_root_.STS.sts_exists_iff m (by have := h.1; omega)).2 h.2.1
  obtain ⟨D, hD, hp⟩ := inflateCross (n := n) id S hS.1
    (fun {_ _} hne => hS.2 _ _ hne) (fun _ hne he _ _ => hne he)
  refine ⟨lam • D, hD.nsmul lam, ?_⟩
  intro x y hxy
  rw [pairMultiplicity_nsmul, hp x y hxy]
  by_cases he : x.1 = y.1 <;> simp [he]

#print axioms inflateCross

/-- The universal construction, with the hole now filled unconditionally. -/
theorem universal_upper_bound_from_inputs {m n lam : ℕ} (h : OpenClass m n lam) :
    Works m n lam ((m - 1) * n + 2) := by
  apply universal_upper_bound_of_sts h
  apply sts_exists
  left
  have := h.2.2.1
  omega

#print axioms gdd_exists
#print axioms universal_upper_bound_from_inputs

end
end SarvateZhang
