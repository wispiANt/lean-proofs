module

public import SarvateZhang.FillsFour
public import SarvateZhang.RoundRobin
public import SarvateZhang.StarResidue

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- Use the midpoint of each near-matching as its star center, with three
common hole leaves. The hole itself contributes one triangle. -/
theorem starPartition_roundRobin {s : ℕ} (hs : s % 2 = 0) (hsize : 4 ≤ s) :
    NewPairPartition 1 s (s - 3) (· = .star) := by
  classical
  let q := s - 3
  let : NeZero q := ⟨by omega⟩
  let d := zmod_double_bijective (n := q) (by rw [Nat.odd_iff]; omega)
  let e : (ZMod q ⊕ Fin 3) ≃ Fin s := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    omega)
  let H (c : ZMod q) : Fin 4 ↪ Fin s :=
    { toFun := fun i => e (Fin.cases (.inl c) (fun j => .inr j) i)
      inj' := by
        intro i j he
        have he' := e.injective he
        revert he'
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp }
  have hH0 (c : ZMod q) : H c 0 = e (.inl c) := rfl
  have hHs (c : ZMod q) (i : Fin 3) : H c i.succ = e (.inr i) := rfl
  have hnot (c x : ZMod q) (hx : x ≠ c) : e (.inl x) ∉ Set.range (H c) := by
    rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact hx (Sum.inl.inj (e.injective hi)).symm
    | succ j => exact Sum.inr_ne_inl (e.injective hi)
  let R (c : ZMod q) (x : ZMod q ⊕ Fin 3) : ZMod q ⊕ Fin 3 :=
    match x with
    | .inl a => .inl (c + c - a)
    | .inr b => .inr b
  let p (c : ZMod q) (x : Fin s) := e (R c (e.symm x))
  have hp (c : ZMod q) (x : Fin s) (hx : x ∉ Set.range (H c)) :
      p c x ∉ Set.range (H c) ∧ p c x ≠ x ∧ p c (p c x) = x := by
    obtain ⟨x, rfl⟩ := e.surjective x
    cases x with
    | inr j => exact (hx ⟨j.succ, hHs c j⟩).elim
    | inl a =>
      have ha : a ≠ c := fun h => hx ⟨0, (hH0 c).trans (congrArg e (congrArg Sum.inl h.symm))⟩
      have hneq : c + c - a ≠ c := by
        intro h
        apply ha
        calc
          a = (c + c) - (c + c - a) := by abel
          _ = c := by rw [h]; abel
      have hfix : c + c - a ≠ a := by
        intro h
        exact ha (d.1 (by linear_combination -h))
      simp only [p, R, Equiv.symm_apply_apply]
      exact ⟨hnot c _ hneq, fun h => hfix (Sum.inl.inj (e.injective h)),
        congrArg e (congrArg Sum.inl (by abel))⟩
  choose A hA using fun c => Alloc.exists_of_partner .star ⟨hs, hsize⟩ (H c) (p c) (hp c)
  have hhead (i j : Fin 3) : Shape.star.mult i.succ.val j.succ.val = 0 := by revert i j; decide +kernel
  have hstar (i : Fin 3) : Shape.star.mult 0 i.succ.val = 1 := by revert i; decide +kernel
  have hff (c x y : ZMod q) (hxy : x ≠ y) :
      (A c).mult (e (.inl x)) (e (.inl y)) = if c + c = x + y then 1 else 0 := by
    by_cases hxc : x = c
    · subst x
      have hy := hnot c y hxy.symm
      rw [Alloc.mult_comm, (hA c).2.2.2 _ hy]
      have hn : c + c ≠ c + y := fun h => hxy (add_left_cancel h)
      have hn' : p c (e (.inl y)) ≠ e (.inl c) := by
        intro h
        apply (hp c _ hy).1
        exact ⟨0, (hH0 c).trans h.symm⟩
      simp [hn, hn']
    · rw [(hA c).2.2.2 _ (hnot c x hxc)]
      simp only [p, R, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
      exact if_congr (sub_eq_iff_eq_add.trans (by rw [add_comm x y])) rfl rfl
  have hfh (c x : ZMod q) (i : Fin 3) :
      (A c).mult (e (.inl x)) (e (.inr i)) = if c = x then 1 else 0 := by
    by_cases hxc : x = c
    · subst x
      rw [← hH0 c, ← hHs c i, ite_eq_left rfl]
      exact ((hA c).2.2.1 (0 : Fin 4) i.succ).trans (hstar i)
    · rw [(hA c).2.2.2 _ (hnot c x hxc)]
      simp [p, R, Ne.symm hxc]
  have hhh (c : ZMod q) (i j : Fin 3) : (A c).mult (e (.inr i)) (e (.inr j)) = 0 := by
    rw [← hHs c i, ← hHs c j]
    exact ((hA c).2.2.1 i.succ j.succ).trans (hhead i j)
  let U : Multiset (Alloc s) := (Finset.univ : Finset (ZMod q)).val.map A
  let emb : Fin 3 ↪ Fin s := Function.Embedding.inr.trans e.toEmbedding
  let T : Blocks (Fin s) := ({Finset.univ} : Blocks (Fin 3)).map (Finset.map emb)
  have ht : IsTripleSystem T := by
    apply (isTripleSystem_map emb _).mpr
    exact isTripleSystem_iff_mem.mpr (by simp)
  refine ⟨U, T, by simp [U, ZMod.card, q], ?_, ?_, ht, ?_⟩
  · intro a ha
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (hA c).1
  · intro a ha
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (hA c).2.1
  · intro x y hxy
    have hzero (x : ZMod q) (y : Fin s) : pairMultiplicity T (e (.inl x)) y = 0 := by
      apply pairMultiplicity_map_of_not_mem_range
      rintro ⟨i, hi⟩
      exact Sum.inr_ne_inl (e.injective hi)
    simp only [U, Multiset.map_map, Function.comp_def]
    change (∑ c : ZMod q, (A c).mult x y) + pairMultiplicity T x y = 1
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    cases x with
    | inl x =>
      rw [hzero, add_zero]
      cases y with
      | inl y =>
        have hn : x ≠ y := fun h => hxy (congrArg e (congrArg Sum.inl h))
        obtain ⟨c, hc⟩ := d.2 (x + y)
        have hi (i : ZMod q) : i + i = x + y ↔ i = c :=
          ⟨fun h => d.1 (h.trans hc.symm), fun h => h.symm ▸ hc⟩
        simp [hff, hn, hi]
      | inr y => simp [hfh]
    | inr x =>
      cases y with
      | inl y =>
        rw [pairMultiplicity_comm T, hzero, add_zero]
        simp [show ∀ c, (A c).mult (e (.inr x)) (e (.inl y)) = if c = y then 1 else 0 from
          fun c => (Alloc.mult_comm ..).trans (hfh c y x)]
      | inr y =>
        change (∑ c : ZMod q, (A c).mult (e (.inr x)) (e (.inr y))) +
          pairMultiplicity (({Finset.univ} : Blocks (Fin 3)).map (Finset.map emb)) (emb x) (emb y) = 1
        rw [pairMultiplicity_map]
        simp [hhh, pairMultiplicity, Multiset.filter_singleton]

/-- At index lam, the ordinary cyclic layers give the star fill at the
group count lam times (s - 3), for sizes four modulo six. -/
theorem works_star_roundRobin_mod_four {m n lam s : ℕ} (h : OpenClass m n lam)
    (hs : s % 6 = 4) (hs10 : 10 ≤ s) (hn : s ≤ n - 1) (hm : m = lam * (s - 3)) :
    Works m n lam s := by
  apply works_of_starPartition_mod_four h hs hs10 hn
  exact ((starPartition_roundRobin (by omega) (by omega)).nsmul lam).cast (Nat.mul_one lam) hm.symm

#print axioms starPartition_roundRobin

end SarvateZhang
