module

public import SarvateZhang.ConsGlue
public import SarvateZhang.GlueLocal
public import SarvateZhang.GlueFactor

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open GapPartition
open scoped BigOperators

private theorem factor_relabel {V W : Type*} (e : W ≃ V) {F : V → V → Prop}
    (h : Factor F) : Factor (fun x y => F (e x) (e y)) := by
  obtain ⟨a,b,d,c, hsym, hirr, hbd, hdc, hcb, hstar, huniq⟩ := h
  refine ⟨e.symm a, e.symm b, e.symm d, e.symm c, fun x y => hsym (e x) (e y),
    fun x => hirr (e x), by simpa using hbd, by simpa using hdc, by simpa using hcb, ?_, ?_⟩
  · intro y
    simpa [← e.apply_eq_iff_eq] using hstar (e y)
  · intro x hx
    have hxa : e x ≠ a := fun h => hx (e.injective (h.trans (e.apply_symm_apply a).symm))
    obtain ⟨y, hy, hu⟩ := huniq (e x) hxa
    refine ⟨e.symm y, by simpa using hy, fun z hz => e.injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hu (e z) hz

/-- Sum the local fills and the indexed new-only triangles. -/
private theorem works_of_gapPartition {m n s t : ℕ} (hst : s = 2*t+4) (ht : 6 ≤ t) (hd : 3 ∣ t)
    (hv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3) (hsize : 2*s+1 ≤ n+s)
    (P : NewPairs (Fin m) (Fin s)) : Works m n 1 s := by
  classical
  obtain ⟨q,F,tri,hF,htri,hC⟩ := P
  let quota (i : Fin m) (x y : Fin s) := if F i x y then 1 else 0
  have hlocal (i : Fin m) : ∃ A : Blocks (Fin n ⊕ Fin s), IsLocalFill 1 (quota i) A := by
    obtain ⟨e, he⟩ := labelLocalFactor hst (hF i)
    obtain ⟨A, hA⟩ := fillLocalFactor ht hd hv hsize e
    refine ⟨A, hA.1, fun x y hxy => ?_⟩
    rw [hA.2 x y hxy]
    cases x <;> cases y <;> simp [localMultiplicity, quota, ← he]
  choose A hA using hlocal
  let block (i : Fin q) : Finset (Fin s) := {(tri i).a, (tri i).b, (tri i).c}
  let single (i : Fin q) : Blocks (Fin s) := {block i}
  have htr (i : Fin q) : IsTripleSystem (single i) := by
    apply isTripleSystem_iff_mem.mpr
    intro b hb
    obtain rfl := Multiset.mem_singleton.mp hb
    rcases htri i with ⟨hab,hbc,hca⟩
    simp [block, Finset.card_insert_of_notMem, hab, hbc, hca.symm]
  have hs (i : Fin q) (x y : Fin s) (hxy : x ≠ y) :
      pairMultiplicity (single i) x y = if (tri i).Has x y then 1 else 0 := by
    have hmem : x ∈ block i ∧ y ∈ block i ↔ (tri i).Has x y := by
      simp only [block, Finset.mem_insert, Finset.mem_singleton, Triangle.Has, Edge]
      grind
    unfold pairMultiplicity single
    rw [Multiset.filter_singleton]
    by_cases h : (tri i).Has x y
    · simp [h, hmem.mpr h]
    · simp [h, show ¬(x ∈ block i ∧ y ∈ block i) from fun hm => h (hmem.mp hm)]
  apply works_of_localFills A hA (∑ i, single i) (isTripleSystem_sum _ _ (fun i _ => htr i))
  intro x y hxy
  rw [pairMultiplicity_sum]
  simp_rw [hs _ _ _ hxy]
  obtain ⟨j, hj, hu⟩ := hC x y hxy
  cases j with
  | inl i =>
    change F i x y at hj
    have h0 (t : Fin q) : ¬ (tri t).Has x y := fun h => by
      cases hu (.inr t) h
    have hq (k : Fin m) (hk : k ≠ i) : quota k x y = 0 := by
      apply if_neg
      exact fun h => hk (Sum.inl.inj (hu (.inl k) h))
    rw [Finset.sum_eq_single i (fun k _ hk => hq k hk) (by simp)]
    simp [quota, hj, h0]
  | inr i =>
    change (tri i).Has x y at hj
    have h0 (k : Fin m) : ¬ F k x y := fun h => by
      cases hu (.inl k) h
    have hq (t : Fin q) (ht : t ≠ i) : ¬ (tri t).Has x y :=
      fun h => ht (Sum.inr.inj (hu (.inr t) h))
    rw [Finset.sum_eq_single i (fun t _ ht => if_neg (hq t ht)) (by simp)]
    simp [quota, h0, hj]

/-- For sufficiently large groups, `m+7` new points suffice at index one. -/
theorem works_mod_three_large {m n : ℕ} (hm9 : 9 ≤ m) (hm : m % 6 = 3)
    (hn : n % 6 = 5) (hsize : m+8 ≤ n) : Works m n 1 (m+7) := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let g : Fin m ≃ ZMod m := (ZMod.finEquiv m).toEquiv
  let e : Fin (m+7) ≃ ZMod m ⊕ Fin 7 := Fintype.equivOfCardEq (by simp [ZMod.card])
  obtain ⟨q,F,tri,hF,htri,hC⟩ := gapPartition hm9 hm
  let T (i : Fin q) : Triangle (Fin (m+7)) :=
    ⟨e.symm (tri i).a, e.symm (tri i).b, e.symm (tri i).c⟩
  have hT (i : Fin q) : (T i).Valid := by
    simpa [T, Triangle.Valid] using htri i
  have hHas (i : Fin q) (x y : Fin (m+7)) : (T i).Has x y ↔ (tri i).Has (e x) (e y) := by
    simp [T, Triangle.Has, Edge, ← e.apply_eq_iff_eq]
  apply works_of_gapPartition (m := m) (n := n) (s := m+7) (t := (m+3)/2)
    (by omega) (by omega) ⟨(m+3)/6, by omega⟩
    (Or.inr (by omega)) (by omega)
  refine ⟨q, fun i x y => F (g i) (e x) (e y), T, fun i => factor_relabel e (hF (g i)), hT, ?_⟩
  intro x y hxy
  let f := Equiv.sumCongr g (Equiv.refl (Fin q))
  obtain ⟨j, hj, hu⟩ := hC (e x) (e y) (fun h => hxy (e.injective h))
  have hh (i : Fin m ⊕ Fin q) :
      Sum.elim (fun c => F (g c) (e x) (e y)) (fun t => (T t).Has x y) i ↔
        Sum.elim (fun c => F c (e x) (e y)) (fun t => (tri t).Has (e x) (e y)) (f i) := by
    cases i with
    | inl c => rfl
    | inr t => exact hHas t x y
  refine ⟨f.symm j, (hh _).2 (by simpa using hj), fun i hi => f.injective ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hu (f i) ((hh i).1 hi)

#print axioms works_mod_three_large

end SarvateZhang
